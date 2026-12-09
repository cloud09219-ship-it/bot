"""
Telegram shop bot (manual deposit verification)
-----------------------------------------------
- Users browse products and buy them from a wallet balance.
- Users top up by paying to YOUR UPI / bank / wallet details, then submit the
  transaction ID (UTR) and/or a screenshot in the bot.
- Every admin gets the proof with Approve / Reject buttons. Approve credits the
  wallet instantly and notifies the user.
- Purchases are atomic (balance, stock and order update in one DB transaction)
  and the product is delivered instantly in the chat.
"""
import asyncio
import io
import logging
import os
import re
import shutil
import sqlite3
import tempfile
from contextlib import contextmanager
from datetime import datetime, timezone
from urllib.parse import quote

import segno
from dotenv import load_dotenv
from telegram import InlineKeyboardButton as Btn
from telegram import InlineKeyboardMarkup as Markup
from telegram import Update
from telegram.error import BadRequest
from telegram.ext import (
    Application,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    filters,
)

load_dotenv()
logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
log = logging.getLogger("shopbot")
# httpx logs every request URL, and Telegram URLs contain the bot token. Keep those lines out of the logs.
for _noisy in ("httpx", "httpcore"):
    logging.getLogger(_noisy).setLevel(logging.WARNING)

BOT_TOKEN = os.environ["BOT_TOKEN"]
ADMIN_IDS = {int(x) for x in os.getenv("ADMIN_IDS", "").split(",") if x.strip()}
SHOP_NAME = os.getenv("SHOP_NAME", "My Shop")
DB_PATH = os.getenv("DB_PATH", "shop.db")
# Your UPI details. A QR with the chosen amount pre-filled is generated for every deposit.
UPI_ID = os.getenv("UPI_ID", "").strip()
UPI_NAME = os.getenv("UPI_NAME", SHOP_NAME).strip()
# Optional extra text shown with the QR (bank details, support note...). Use \n for new lines.
PAYMENT_INFO = os.getenv("PAYMENT_INFO", "").replace("\\n", "\n")

# Cloud hosting. If WEBHOOK_URL is set the bot runs in webhook mode (lets the service sleep
# between messages); otherwise it uses long polling (fine for a VPS or your own PC).
WEBHOOK_URL = os.getenv("WEBHOOK_URL", "").strip()
WEBHOOK_SECRET = os.getenv("WEBHOOK_SECRET", "").strip()  # letters, digits, _ and - only
PORT = int(os.getenv("PORT", "8080"))
BACKUP_DELAY = int(os.getenv("BACKUP_DELAY", "60"))  # seconds to wait after a change before backing up

MIN_DEPOSIT = 1000        # paise  (Rs 10)
MAX_DEPOSIT = 5_000_000   # paise  (Rs 50,000)
MAX_PENDING_PER_USER = 3  # deposits waiting for admin review at the same time

# ----------------------------------------------------------------------------
# Database (amounts are stored as integer paise to avoid float errors)
# ----------------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY,
    username TEXT,
    balance INTEGER NOT NULL DEFAULT 0,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
);
CREATE TABLE IF NOT EXISTS products (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    description TEXT DEFAULT '',
    price INTEGER NOT NULL,
    kind TEXT NOT NULL CHECK (kind IN ('stock', 'static')),
    content TEXT,
    file_id TEXT,
    active INTEGER NOT NULL DEFAULT 1
);
CREATE TABLE IF NOT EXISTS stock (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    product_id INTEGER NOT NULL REFERENCES products(id),
    data TEXT NOT NULL,
    sold INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS orders (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    product_id INTEGER NOT NULL,
    price INTEGER NOT NULL,
    delivered TEXT,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
);
-- status: awaiting_proof -> pending_review -> approved | rejected   (or cancelled)
CREATE TABLE IF NOT EXISTS deposits (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    amount INTEGER NOT NULL,
    status TEXT NOT NULL DEFAULT 'awaiting_proof',
    utr TEXT UNIQUE,
    proof_file_id TEXT,
    proof_type TEXT,
    reviewed_by INTEGER,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
);
"""


def connect():
    conn = sqlite3.connect(DB_PATH, isolation_level=None, timeout=30)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    conn = connect()
    conn.executescript(SCHEMA)
    conn.close()


def q(sql, args=(), one=False):
    conn = connect()
    try:
        rows = conn.execute(sql, args).fetchall()
    finally:
        conn.close()
    if one:
        return rows[0] if rows else None
    return rows


def run(sql, args=()):
    conn = connect()
    try:
        cur = conn.execute(sql, args)
        return cur.lastrowid
    finally:
        conn.close()


@contextmanager
def tx():
    """One atomic write transaction. Locks the DB up front so two buyers can
    never receive the same stock item or spend the same balance twice."""
    conn = connect()
    conn.execute("BEGIN IMMEDIATE")
    try:
        yield conn
        conn.execute("COMMIT")
    except BaseException:
        conn.execute("ROLLBACK")
        raise
    finally:
        conn.close()


def inr(paise: int) -> str:
    return f"Rs {paise / 100:,.2f}"


def to_paise(text: str) -> int:
    return int(round(float(text.replace(",", "").replace("Rs", "").strip()) * 100))


def ensure_user(user):
    run(
        "INSERT INTO users (id, username) VALUES (?, ?) "
        "ON CONFLICT(id) DO UPDATE SET username=excluded.username",
        (user.id, user.username),
    )


def balance_of(uid: int) -> int:
    row = q("SELECT balance FROM users WHERE id=?", (uid,), one=True)
    return row["balance"] if row else 0


def stock_left(pid: int) -> int:
    return q("SELECT COUNT(*) n FROM stock WHERE product_id=? AND sold=0", (pid,), one=True)["n"]


def purchase(uid: int, product_id: int) -> dict:
    with tx() as c:
        p = c.execute("SELECT * FROM products WHERE id=? AND active=1", (product_id,)).fetchone()
        if not p:
            return {"status": "unavailable"}
        u = c.execute("SELECT balance FROM users WHERE id=?", (uid,)).fetchone()
        if not u or u["balance"] < p["price"]:
            return {"status": "insufficient", "product": p}

        if p["kind"] == "stock":
            s = c.execute(
                "SELECT id, data FROM stock WHERE product_id=? AND sold=0 ORDER BY id LIMIT 1",
                (product_id,),
            ).fetchone()
            if not s:
                return {"status": "out_of_stock", "product": p}
            c.execute("UPDATE stock SET sold=1 WHERE id=?", (s["id"],))
            delivered = s["data"]
        else:
            delivered = p["content"]

        c.execute("UPDATE users SET balance = balance - ? WHERE id=?", (p["price"], uid))
        cur = c.execute(
            "INSERT INTO orders (user_id, product_id, price, delivered) VALUES (?,?,?,?)",
            (uid, product_id, p["price"], delivered),
        )
        return {"status": "ok", "product": p, "delivered": delivered, "order_id": cur.lastrowid}


def review_deposit(dep_id: int, admin_id: int, approve: bool):
    """Approve or reject a deposit exactly once.
    Returns (deposit_row, new_balance) or None if it was already handled."""
    with tx() as c:
        d = c.execute("SELECT * FROM deposits WHERE id=?", (dep_id,)).fetchone()
        if not d or d["status"] != "pending_review":
            return None
        if approve:
            c.execute("UPDATE deposits SET status='approved', reviewed_by=? WHERE id=?", (admin_id, dep_id))
            c.execute("UPDATE users SET balance = balance + ? WHERE id=?", (d["amount"], d["user_id"]))
        else:
            c.execute("UPDATE deposits SET status='rejected', reviewed_by=? WHERE id=?", (admin_id, dep_id))
        bal = c.execute("SELECT balance FROM users WHERE id=?", (d["user_id"],)).fetchone()["balance"]
        return d, bal


# ----------------------------------------------------------------------------
# Backups: cloud disks can vanish, so the database is mirrored to the admins' Telegram chat
# ----------------------------------------------------------------------------

_backup_task = None
_dirty = False


def snapshot_db(dest: str):
    """Consistent copy of the live database (safe even while it is being written)."""
    src = connect()
    dst = sqlite3.connect(dest)
    try:
        src.backup(dst)
    finally:
        dst.close()
        src.close()


def valid_db(path: str) -> bool:
    try:
        c = sqlite3.connect(path)
        try:
            names = {r[0] for r in c.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            ok = c.execute("PRAGMA integrity_check").fetchone()[0] == "ok"
        finally:
            c.close()
        return ok and {"users", "products", "stock", "orders", "deposits"} <= names
    except sqlite3.Error:
        return False


async def send_backup(bot, targets=None, note="Backup"):
    stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
    path = os.path.join(tempfile.gettempdir(), f"shop-backup-{stamp}.db")
    await asyncio.to_thread(snapshot_db, path)
    try:
        for admin in targets or ADMIN_IDS:
            try:
                with open(path, "rb") as f:
                    msg = await bot.send_document(
                        admin,
                        f,
                        filename=f"shop-backup-{stamp}.db",
                        caption=f"{note} {stamp} UTC. The bot restores itself from the pinned copy.",
                    )
                await bot.unpin_all_chat_messages(admin)
                await bot.pin_chat_message(admin, msg.message_id, disable_notification=True)
            except Exception:
                log.exception("Backup to admin %s failed", admin)
    finally:
        os.remove(path)


def schedule_backup(bot):
    """Call after any change. Changes are batched into one backup BACKUP_DELAY seconds later."""
    global _backup_task, _dirty
    _dirty = True
    if _backup_task and not _backup_task.done():
        return

    async def job():
        global _dirty
        while True:
            await asyncio.sleep(BACKUP_DELAY)
            _dirty = False
            await send_backup(bot, note="Auto backup")
            if not _dirty:
                return

    _backup_task = asyncio.create_task(job())


async def restore_if_missing(bot):
    """If the database file is gone (fresh disk), restore it from the copy pinned in an admin chat."""
    if os.path.exists(DB_PATH) and os.path.getsize(DB_PATH) > 0:
        return
    for admin in ADMIN_IDS:
        try:
            chat = await bot.get_chat(admin)
            doc = chat.pinned_message.document if chat.pinned_message else None
            if not doc:
                continue
            tmp = DB_PATH + ".restore"
            tg_file = await bot.get_file(doc.file_id)
            await tg_file.download_to_drive(tmp)
            if valid_db(tmp):
                os.replace(tmp, DB_PATH)
                log.info("Database restored from the backup pinned in chat %s", admin)
                return
            os.remove(tmp)
        except Exception:
            log.exception("Restore from admin %s failed", admin)
    log.warning("No backup found; starting with an empty database")


# ----------------------------------------------------------------------------
# Telegram UI
# ----------------------------------------------------------------------------

def home_kb():
    return [
        [Btn("Shop", callback_data="shop"), Btn("Wallet", callback_data="wallet")],
        [Btn("My orders", callback_data="orders")],
    ]


def back_kb(target="home"):
    return [[Btn("Back", callback_data=target)]]


async def show(update: Update, text: str, kb=None):
    markup = Markup(kb) if kb else None
    if update.callback_query:
        try:
            await update.callback_query.edit_message_text(text, reply_markup=markup)
        except BadRequest:
            pass  # "message is not modified"
    else:
        await update.effective_message.reply_text(text, reply_markup=markup)


async def start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    ensure_user(update.effective_user)
    context.user_data.pop("await_amount", None)
    await show(
        update,
        f"Welcome to {SHOP_NAME}!\nBalance: {inr(balance_of(update.effective_user.id))}",
        home_kb(),
    )


# ---- deposits (manual verification) -----------------------------------------

def upi_qr_png(amount: int, dep_id: int) -> io.BytesIO:
    """QR for a UPI payment request with the amount and a reference note pre-filled."""
    uri = (
        f"upi://pay?pa={quote(UPI_ID, safe='@.-_')}"
        f"&pn={quote(UPI_NAME)}"
        f"&am={amount / 100:.2f}"
        f"&cu=INR"
        f"&tn={quote(f'DEP{dep_id}')}"
    )
    buf = io.BytesIO()
    segno.make(uri, error="m").save(buf, kind="png", scale=10, border=4)
    buf.seek(0)
    buf.name = f"deposit_{dep_id}.png"
    return buf


async def start_deposit(update: Update, context: ContextTypes.DEFAULT_TYPE, user, amount: int):
    if not MIN_DEPOSIT <= amount <= MAX_DEPOSIT:
        await context.bot.send_message(
            user.id, f"Amount must be between {inr(MIN_DEPOSIT)} (minimum) and {inr(MAX_DEPOSIT)}."
        )
        return
    pending = q(
        "SELECT COUNT(*) n FROM deposits WHERE user_id=? AND status='pending_review'", (user.id,), one=True
    )["n"]
    if pending >= MAX_PENDING_PER_USER:
        await context.bot.send_message(
            user.id, "You already have deposits waiting for review. Please wait for them to be processed."
        )
        return

    run("UPDATE deposits SET status='cancelled' WHERE user_id=? AND status='awaiting_proof'", (user.id,))
    dep_id = run("INSERT INTO deposits (user_id, amount) VALUES (?, ?)", (user.id, amount))

    lines = [f"Deposit #{dep_id}: {inr(amount)}", ""]
    if UPI_ID:
        await context.bot.send_photo(
            user.id,
            upi_qr_png(amount, dep_id),
            caption=f"Deposit #{dep_id}: scan to pay {inr(amount)}",
        )
        lines += [
            f"Scan the QR with any UPI app (GPay, PhonePe, Paytm, BHIM...). "
            f"The amount {inr(amount)} is filled in automatically; do not change it.",
            f"Or pay manually to UPI ID: {UPI_ID}",
        ]
    else:
        lines.append(f"Pay exactly {inr(amount)}.")
    if PAYMENT_INFO:
        lines += ["", PAYMENT_INFO]
    lines += [
        "",
        "After paying, send the transaction ID (UTR) here as a message, or send a screenshot "
        "of the payment (add the UTR in the caption if you can).",
        "An admin will verify it and credit your wallet.",
    ]
    await context.bot.send_message(
        user.id, "\n".join(lines), reply_markup=Markup([[Btn("Cancel", callback_data="dcancel")]])
    )


def _proof_text(msg) -> str:
    return (msg.caption if (msg.photo or msg.document) else msg.text) or ""


async def on_proof(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """User sends UTR text and/or a screenshot for their open deposit."""
    msg = update.message
    user = update.effective_user
    d = q(
        "SELECT * FROM deposits WHERE user_id=? AND status='awaiting_proof' ORDER BY id DESC LIMIT 1",
        (user.id,),
        one=True,
    )
    if not d:
        return  # not expecting anything from this user

    file_id = ptype = None
    if msg.photo:
        file_id, ptype = msg.photo[-1].file_id, "photo"
    elif msg.document:
        file_id, ptype = msg.document.file_id, "document"

    cand = re.sub(r"[\s-]", "", _proof_text(msg)).upper()
    utr = cand if re.fullmatch(r"[A-Z0-9]{6,30}", cand) else None

    if not utr and not file_id:
        await msg.reply_text("Please send a valid transaction ID (6-30 letters/digits) or a payment screenshot.")
        return

    try:
        run(
            "UPDATE deposits SET status='pending_review', utr=?, proof_file_id=?, proof_type=? WHERE id=?",
            (utr, file_id, ptype, d["id"]),
        )
    except sqlite3.IntegrityError:
        await msg.reply_text("That transaction ID was already submitted. Each payment can only be used once.")
        return

    await msg.reply_text(
        f"Deposit #{d['id']} submitted for review ({inr(d['amount'])}).\n"
        "You will get a message as soon as it is approved.",
        reply_markup=Markup(home_kb()),
    )
    schedule_backup(context.bot)
    await notify_admins(context.bot, d["id"])


async def notify_admins(bot, dep_id: int, targets=None):
    d = q(
        "SELECT d.*, u.username FROM deposits d JOIN users u ON u.id=d.user_id WHERE d.id=?",
        (dep_id,),
        one=True,
    )
    if not d:
        return
    text = (
        f"Deposit #{d['id']} to review\n"
        f"User: {d['user_id']} (@{d['username'] or 'no username'})\n"
        f"Amount: {inr(d['amount'])}\n"
        f"UTR: {d['utr'] or 'not given'}\n\n"
        "Confirm this exact amount (and UTR) in your bank/UPI app before approving."
    )
    kb = Markup([[Btn("Approve", callback_data=f"ok:{dep_id}"), Btn("Reject", callback_data=f"no:{dep_id}")]])
    for admin in targets or ADMIN_IDS:
        try:
            if d["proof_type"] == "photo":
                await bot.send_photo(admin, d["proof_file_id"], caption=text, reply_markup=kb)
            elif d["proof_type"] == "document":
                await bot.send_document(admin, d["proof_file_id"], caption=text, reply_markup=kb)
            else:
                await bot.send_message(admin, text, reply_markup=kb)
        except Exception:
            log.exception("Could not notify admin %s", admin)


# ---- buttons -----------------------------------------------------------------

async def on_button(update: Update, context: ContextTypes.DEFAULT_TYPE):
    qy = update.callback_query
    await qy.answer()
    user = qy.from_user
    ensure_user(user)
    action, _, arg = qy.data.partition(":")

    if action == "home":
        context.user_data.pop("await_amount", None)
        await show(update, f"{SHOP_NAME}\nBalance: {inr(balance_of(user.id))}", home_kb())

    elif action == "shop":
        products = q("SELECT * FROM products WHERE active=1 ORDER BY id")
        if not products:
            await show(update, "No products yet. Check back soon.", back_kb())
            return
        kb = []
        for p in products:
            label = f"{p['name']} - {inr(p['price'])}"
            if p["kind"] == "stock":
                n = stock_left(p["id"])
                label += f" ({n} left)" if n else " (sold out)"
            kb.append([Btn(label, callback_data=f"p:{p['id']}")])
        kb += back_kb()
        await show(update, "Choose a product:", kb)

    elif action == "p":
        p = q("SELECT * FROM products WHERE id=? AND active=1", (int(arg),), one=True)
        if not p:
            await show(update, "That product is no longer available.", back_kb("shop"))
            return
        text = f"{p['name']}\n{inr(p['price'])}\n\n{p['description'] or ''}".strip()
        if p["kind"] == "stock":
            text += f"\n\nIn stock: {stock_left(p['id'])}"
        text += f"\n\nYour balance: {inr(balance_of(user.id))}"
        await show(update, text, [[Btn("Buy now", callback_data=f"buy:{p['id']}")], *back_kb("shop")])

    elif action == "buy":
        res = await asyncio.to_thread(purchase, user.id, int(arg))
        if res["status"] == "ok":
            p = res["product"]
            text = f"Order #{res['order_id']} complete: {p['name']}"
            if res["delivered"]:
                text += f"\n\n{res['delivered']}"
            await context.bot.send_message(user.id, text)
            if p["file_id"]:
                await context.bot.send_document(user.id, p["file_id"])
            schedule_backup(context.bot)
            await show(update, f"Purchased {p['name']}. Balance: {inr(balance_of(user.id))}", home_kb())
        elif res["status"] == "insufficient":
            need = res["product"]["price"] - balance_of(user.id)
            await show(
                update,
                f"Not enough balance. You need {inr(need)} more.",
                [[Btn("Deposit", callback_data="wallet")], *back_kb("shop")],
            )
        elif res["status"] == "out_of_stock":
            await show(update, "Sorry, this item just sold out.", back_kb("shop"))
        else:
            await show(update, "That product is no longer available.", back_kb("shop"))

    elif action == "wallet":
        pending = q(
            "SELECT COUNT(*) n FROM deposits WHERE user_id=? AND status='pending_review'", (user.id,), one=True
        )["n"]
        text = f"Wallet balance: {inr(balance_of(user.id))}"
        if pending:
            text += f"\nDeposits awaiting review: {pending}"
        kb = [
            [Btn("Rs 50", callback_data="dep:5000"), Btn("Rs 100", callback_data="dep:10000")],
            [Btn("Rs 500", callback_data="dep:50000"), Btn("Rs 1000", callback_data="dep:100000")],
            [Btn("Custom Rs...", callback_data="dep:custom")],
            *back_kb(),
        ]
        await show(
            update,
            text + f"\n\nChoose an amount to deposit (minimum {inr(MIN_DEPOSIT)}):",
            kb,
        )

    elif action == "dep":
        if arg == "custom":
            context.user_data["await_amount"] = True
            await show(
                update,
                f"Send the amount in rupees you want to deposit.\n"
                f"Minimum: {inr(MIN_DEPOSIT)}   Maximum: {inr(MAX_DEPOSIT)}\n\nExample: 250",
                back_kb("wallet"),
            )
        else:
            await start_deposit(update, context, user, int(arg))

    elif action == "dcancel":
        run("UPDATE deposits SET status='cancelled' WHERE user_id=? AND status='awaiting_proof'", (user.id,))
        await show(update, "Deposit cancelled.", home_kb())

    elif action == "orders":
        rows = q(
            "SELECT o.*, p.name FROM orders o JOIN products p ON p.id=o.product_id "
            "WHERE o.user_id=? ORDER BY o.id DESC LIMIT 10",
            (user.id,),
        )
        if not rows:
            await show(update, "No orders yet.", back_kb())
            return
        lines = []
        for o in rows:
            d = o["delivered"] or ""
            d = d if len(d) <= 120 else d[:117] + "..."
            lines.append(f"#{o['id']} {o['name']} - {inr(o['price'])} ({o['created_at'][:10]})\n{d}")
        await show(update, "Your last orders:\n\n" + "\n\n".join(lines), back_kb())

    elif action in ("ok", "no"):  # admin approve / reject
        if user.id not in ADMIN_IDS:
            return
        res = await asyncio.to_thread(review_deposit, int(arg), user.id, action == "ok")
        try:
            await qy.edit_message_reply_markup(reply_markup=None)
        except BadRequest:
            pass
        if not res:
            await context.bot.send_message(user.id, f"Deposit #{arg} was already processed (or not found).")
            return
        d, bal = res
        schedule_backup(context.bot)
        if action == "ok":
            await context.bot.send_message(
                d["user_id"],
                f"Deposit #{d['id']} approved: {inr(d['amount'])} added.\nNew balance: {inr(bal)}",
            )
            await context.bot.send_message(user.id, f"Deposit #{d['id']} approved ({inr(d['amount'])}).")
        else:
            await context.bot.send_message(
                d["user_id"],
                f"Deposit #{d['id']} ({inr(d['amount'])}) was rejected. "
                "If you believe this is a mistake, contact support with your payment proof.",
            )
            await context.bot.send_message(user.id, f"Deposit #{d['id']} rejected.")


async def on_text(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if context.user_data.get("await_amount"):
        try:
            amount = to_paise(update.message.text)
        except (ValueError, OverflowError):
            await update.message.reply_text(f"Please send a number, for example 250 (minimum {inr(MIN_DEPOSIT)}).")
            return
        context.user_data.pop("await_amount", None)
        ensure_user(update.effective_user)
        await start_deposit(update, context, update.effective_user, amount)
        return
    await on_proof(update, context)  # otherwise: maybe a UTR for an open deposit


# ----------------------------------------------------------------------------
# Admin commands
# ----------------------------------------------------------------------------

def admin_only(fn):
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE):
        if update.effective_user.id not in ADMIN_IDS:
            return
        try:
            await fn(update, context)
        except (ValueError, IndexError):
            await update.message.reply_text("Invalid input. Send /admin to see the formats.")

    return wrapper


@admin_only
async def admin_help(update, context):
    await update.message.reply_text(
        "Admin commands\n\n"
        "/pending   re-send deposits waiting for approval\n"
        "/addproduct Name | price | stock\n"
        "   (each buyer gets one unique line from the stock you add, e.g. keys/accounts)\n"
        "/addproduct Name | price | static | text or link to deliver\n"
        "/addfile Name | price   (send as the caption of a document/file)\n"
        "/addstock <product_id>\\nline1\\nline2   (one stock item per line)\n"
        "/products   list all products\n"
        "/toggle <product_id>   show/hide a product\n"
        "/price <product_id> <price>\n"
        "/credit <user_id> <amount>   manual wallet credit\n"
        "/backup   send the database to you now\n"
        "/restore   send a backup file with this as its caption to restore it\n"
        "/stats"
    )


@admin_only
async def pending(update, context):
    rows = q("SELECT id FROM deposits WHERE status='pending_review' ORDER BY id")
    if not rows:
        await update.message.reply_text("No deposits waiting for review.")
        return
    for r in rows:
        await notify_admins(context.bot, r["id"], targets=[update.effective_user.id])


@admin_only
async def add_product(update, context):
    raw = update.message.text.split(None, 1)[1]
    parts = [p.strip() for p in raw.split("|")]
    name, price, kind = parts[0], to_paise(parts[1]), parts[2].lower()
    if kind not in ("stock", "static"):
        raise ValueError
    content = parts[3] if kind == "static" else None
    pid = run(
        "INSERT INTO products (name, price, kind, content) VALUES (?,?,?,?)", (name, price, kind, content)
    )
    schedule_backup(context.bot)
    await update.message.reply_text(f"Added product #{pid}: {name} at {inr(price)} ({kind}).")


@admin_only
async def add_file(update, context):
    caption = update.message.caption or ""
    raw = caption.split(None, 1)[1]
    name, price = [p.strip() for p in raw.split("|")][:2]
    pid = run(
        "INSERT INTO products (name, price, kind, file_id) VALUES (?,?,?,?)",
        (name, to_paise(price), "static", update.message.document.file_id),
    )
    schedule_backup(context.bot)
    await update.message.reply_text(f"Added file product #{pid}: {name} at {price}.")


@admin_only
async def add_stock(update, context):
    lines = update.message.text.split("\n")
    pid = int(lines[0].split()[1])
    items = [l.strip() for l in lines[1:] if l.strip()]
    p = q("SELECT * FROM products WHERE id=? AND kind='stock'", (pid,), one=True)
    if not p or not items:
        raise ValueError
    conn = connect()
    try:
        conn.executemany("INSERT INTO stock (product_id, data) VALUES (?,?)", [(pid, i) for i in items])
    finally:
        conn.close()
    schedule_backup(context.bot)
    await update.message.reply_text(f"Added {len(items)} items to {p['name']}. In stock: {stock_left(pid)}")


@admin_only
async def list_products(update, context):
    rows = q("SELECT * FROM products ORDER BY id")
    if not rows:
        await update.message.reply_text("No products.")
        return
    out = []
    for p in rows:
        extra = f" | stock {stock_left(p['id'])}" if p["kind"] == "stock" else ""
        out.append(f"#{p['id']} {p['name']} - {inr(p['price'])} [{p['kind']}{extra}] {'ON' if p['active'] else 'OFF'}")
    await update.message.reply_text("\n".join(out))


@admin_only
async def toggle(update, context):
    pid = int(context.args[0])
    run("UPDATE products SET active = 1 - active WHERE id=?", (pid,))
    schedule_backup(context.bot)
    await update.message.reply_text("Toggled.")


@admin_only
async def set_price(update, context):
    run("UPDATE products SET price=? WHERE id=?", (to_paise(context.args[1]), int(context.args[0])))
    schedule_backup(context.bot)
    await update.message.reply_text("Price updated.")


@admin_only
async def credit(update, context):
    uid, amount = int(context.args[0]), to_paise(context.args[1])
    run("UPDATE users SET balance = balance + ? WHERE id=?", (amount, uid))
    schedule_backup(context.bot)
    await update.message.reply_text(f"Credited {inr(amount)}. New balance: {inr(balance_of(uid))}")


@admin_only
async def stats(update, context):
    users = q("SELECT COUNT(*) n FROM users", one=True)["n"]
    orders = q("SELECT COUNT(*) n, COALESCE(SUM(price),0) s FROM orders", one=True)
    deps = q("SELECT COALESCE(SUM(amount),0) s FROM deposits WHERE status='approved'", one=True)["s"]
    waiting = q("SELECT COUNT(*) n FROM deposits WHERE status='pending_review'", one=True)["n"]
    await update.message.reply_text(
        f"Users: {users}\nOrders: {orders['n']} ({inr(orders['s'])})\n"
        f"Deposits approved: {inr(deps)}\nDeposits awaiting review: {waiting}"
    )


@admin_only
async def backup_cmd(update, context):
    await send_backup(context.bot, targets=[update.effective_user.id], note="Manual backup")


@admin_only
async def restore_cmd(update, context):
    doc = update.message.document
    if doc.file_size and doc.file_size > 20 * 1024 * 1024:
        raise ValueError
    tmp = DB_PATH + ".upload"
    tg_file = await context.bot.get_file(doc.file_id)
    await tg_file.download_to_drive(tmp)
    if not valid_db(tmp):
        os.remove(tmp)
        await update.message.reply_text("That file is not a valid shop database. Nothing was changed.")
        return
    if os.path.exists(DB_PATH):
        shutil.copy(DB_PATH, DB_PATH + ".before-restore")
    os.replace(tmp, DB_PATH)
    await update.message.reply_text("Database restored from the file you sent.")


# ----------------------------------------------------------------------------
# Entry point
# ----------------------------------------------------------------------------

async def post_init(app):
    os.makedirs(os.path.dirname(os.path.abspath(DB_PATH)), exist_ok=True)
    await restore_if_missing(app.bot)
    init_db()


def main():
    app = Application.builder().token(BOT_TOKEN).post_init(post_init).build()

    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/restore"), restore_cmd))
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("admin", admin_help))
    app.add_handler(CommandHandler("pending", pending))
    app.add_handler(CommandHandler("backup", backup_cmd))
    app.add_handler(CommandHandler("addproduct", add_product))
    app.add_handler(CommandHandler("addstock", add_stock))
    app.add_handler(CommandHandler("products", list_products))
    app.add_handler(CommandHandler("toggle", toggle))
    app.add_handler(CommandHandler("price", set_price))
    app.add_handler(CommandHandler("credit", credit))
    app.add_handler(CommandHandler("stats", stats))
    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/addfile"), add_file))
    app.add_handler(MessageHandler(filters.PHOTO | filters.Document.IMAGE, on_proof))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))

    if WEBHOOK_URL:
        if not re.fullmatch(r"[A-Za-z0-9_-]{16,256}", WEBHOOK_SECRET):
            raise SystemExit("Set WEBHOOK_SECRET (16+ letters/digits/_/-) when WEBHOOK_URL is used.")
        log.info("Bot running in webhook mode on port %s", PORT)
        app.run_webhook(
            listen="0.0.0.0",
            port=PORT,
            url_path=WEBHOOK_SECRET,
            webhook_url=f"{WEBHOOK_URL.rstrip('/')}/{WEBHOOK_SECRET}",
            secret_token=WEBHOOK_SECRET,
        )
    else:
        log.info("Bot running in polling mode.")
        app.run_polling()


if __name__ == "__main__":
    main()
