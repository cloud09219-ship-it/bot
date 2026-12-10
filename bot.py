"""
Telegram shop bot
=================
Customers : shop with categories, wallet, UPI-QR deposits (manual approval), instant delivery,
            order history.
Admins    : full button-based admin panel (/admin) - products (guided wizard), stock, categories,
            deposits review, orders and refunds, users (balance, ban, message), broadcast,
            statistics, settings, backup / restore.
Safety    : atomic purchases, one-time deposit approval, unique UTRs, automatic database
            backups to the admins' Telegram chat with automatic restore on a fresh disk.
"""
import asyncio
import html
import io
import logging
import math
import os
import re
import shutil
import sqlite3
import tempfile
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from urllib.parse import quote

import segno
from dotenv import load_dotenv
from telegram import BotCommand, BotCommandScopeChat, InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.constants import ParseMode
from telegram.error import BadRequest, TelegramError
from telegram.ext import (
    Application,
    ApplicationHandlerStop,
    CallbackQueryHandler,
    CommandHandler,
    ContextTypes,
    Defaults,
    MessageHandler,
    TypeHandler,
    filters,
)

load_dotenv()
logging.basicConfig(format="%(asctime)s %(levelname)s %(name)s: %(message)s", level=logging.INFO)
log = logging.getLogger("shopbot")
# httpx logs every request URL and Telegram URLs contain the bot token: keep them out of the logs.
for _noisy in ("httpx", "httpcore"):
    logging.getLogger(_noisy).setLevel(logging.WARNING)

# ----------------------------------------------------------------------------
# Configuration (environment variables)
# ----------------------------------------------------------------------------
BOT_TOKEN = os.environ["BOT_TOKEN"]
ADMIN_IDS = {int(x) for x in os.getenv("ADMIN_IDS", "").split(",") if x.strip()}
DB_PATH = os.getenv("DB_PATH", "shop.db")
WEBHOOK_URL = os.getenv("WEBHOOK_URL", "").strip()
WEBHOOK_SECRET = os.getenv("WEBHOOK_SECRET", "").strip()
PORT = int(os.getenv("PORT", "8080"))
BACKUP_DELAY = int(os.getenv("BACKUP_DELAY", "120"))  # seconds after a change before auto-backup
TZ_MIN = int(os.getenv("TZ_OFFSET_MINUTES", "330"))  # shown times, default India (UTC+5:30)

PAGE = 8                   # rows per list page
LOW_STOCK = 3              # admins get an alert at or below this many items
MAX_PENDING_PER_USER = 3   # deposits a user can have waiting for review
LINE = "━━━━━━━━━━━━━━━━━━"

# key, emoji, label, kind, default   (admins can change all of these inside the bot)
SETTINGS = [
    ("shop_name", "🏪", "Shop name", "text", os.getenv("SHOP_NAME", "My Shop")),
    ("welcome", "👋", "Welcome message", "text",
     "Welcome! Browse our products, top up your wallet and get instant delivery. ⚡"),
    ("support", "🆘", "Support text", "text", "Need help? Contact the shop owner."),
    ("upi_id", "🏦", "UPI ID", "text", os.getenv("UPI_ID", "").strip()),
    ("upi_name", "🪪", "UPI display name", "text", os.getenv("UPI_NAME", os.getenv("SHOP_NAME", "My Shop")).strip()),
    ("pay_note", "📝", "Extra payment note", "text", os.getenv("PAYMENT_INFO", "").replace("\\n", "\n")),
    ("min_dep", "⬇️", "Minimum deposit (Rs)", "number", "10"),
    ("max_dep", "⬆️", "Maximum deposit (Rs)", "number", "50000"),
    ("shop_open", "🛒", "Shop open for orders", "toggle", "1"),
    ("notify", "🔔", "Order alerts to admins", "toggle", "1"),
]
SETTING = {s[0]: s for s in SETTINGS}

# ----------------------------------------------------------------------------
# Database
# ----------------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    id INTEGER PRIMARY KEY,
    username TEXT,
    first_name TEXT,
    balance INTEGER NOT NULL DEFAULT 0,
    banned INTEGER NOT NULL DEFAULT 0,
    created_at TEXT DEFAULT CURRENT_TIMESTAMP
);
CREATE TABLE IF NOT EXISTS categories (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS products (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    name TEXT NOT NULL,
    description TEXT DEFAULT '',
    price INTEGER NOT NULL,
    kind TEXT NOT NULL CHECK (kind IN ('stock', 'static')),
    content TEXT,
    file_id TEXT,
    file_type TEXT,
    active INTEGER NOT NULL DEFAULT 1,
    deleted INTEGER NOT NULL DEFAULT 0,
    category_id INTEGER
);
CREATE TABLE IF NOT EXISTS stock (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    product_id INTEGER NOT NULL REFERENCES products(id),
    data TEXT NOT NULL DEFAULT '',
    file_id TEXT,
    file_type TEXT,
    order_id INTEGER,
    sold INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS orders (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id INTEGER NOT NULL,
    product_id INTEGER NOT NULL,
    qty INTEGER NOT NULL DEFAULT 1,
    price INTEGER NOT NULL,
    delivered TEXT,
    refunded INTEGER NOT NULL DEFAULT 0,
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
CREATE TABLE IF NOT EXISTS settings (
    key TEXT PRIMARY KEY,
    value TEXT
);
"""
# Columns added after the first version; applied to an existing database automatically.
MIGRATIONS = [
    ("users", "first_name", "TEXT"),
    ("users", "banned", "INTEGER NOT NULL DEFAULT 0"),
    ("products", "file_type", "TEXT"),
    ("products", "deleted", "INTEGER NOT NULL DEFAULT 0"),
    ("products", "category_id", "INTEGER"),
    ("orders", "qty", "INTEGER NOT NULL DEFAULT 1"),
    ("orders", "refunded", "INTEGER NOT NULL DEFAULT 0"),
    ("stock", "file_id", "TEXT"),
    ("stock", "file_type", "TEXT"),
    ("stock", "order_id", "INTEGER"),
]

_LOOP = None
_BOT = None
_backup_task = None
_dirty = False


def connect():
    conn = sqlite3.connect(DB_PATH, isolation_level=None, timeout=30)
    conn.row_factory = sqlite3.Row
    return conn


def init_db():
    conn = connect()
    try:
        conn.executescript(SCHEMA)
        for table, col, ddl in MIGRATIONS:
            cols = {r["name"] for r in conn.execute(f"PRAGMA table_info({table})")}
            if col not in cols:
                conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {ddl}")
    finally:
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


def scalar(sql, args=()):
    row = q(sql, args, one=True)
    return row[0] if row and row[0] is not None else 0


def run(sql, args=()):
    conn = connect()
    try:
        before = conn.total_changes
        cur = conn.execute(sql, args)
        last = cur.lastrowid
        changed = conn.total_changes != before
    finally:
        conn.close()
    if changed:
        mark_dirty()
    return last


def run_many(sql, rows):
    conn = connect()
    try:
        before = conn.total_changes
        conn.executemany(sql, rows)
        changed = conn.total_changes != before
    finally:
        conn.close()
    if changed:
        mark_dirty()


@contextmanager
def tx():
    """One atomic write transaction. The DB is locked up front so two buyers can never get
    the same stock item or spend the same balance twice."""
    conn = connect()
    conn.execute("BEGIN IMMEDIATE")
    before = conn.total_changes
    try:
        yield conn
        changed = conn.total_changes != before
        conn.execute("COMMIT")
    except BaseException:
        conn.execute("ROLLBACK")
        raise
    finally:
        conn.close()
    if changed:
        mark_dirty()


# ---- settings -----------------------------------------------------------------

def get_setting(key):
    row = q("SELECT value FROM settings WHERE key=?", (key,), one=True)
    return row["value"] if row and row["value"] is not None else SETTING[key][4]


def set_setting(key, value):
    run(
        "INSERT INTO settings (key, value) VALUES (?, ?) "
        "ON CONFLICT(key) DO UPDATE SET value=excluded.value",
        (key, value),
    )


def _rupees_setting(key, fallback):
    try:
        return max(1, int(float(get_setting(key))))
    except (TypeError, ValueError):
        return fallback


def min_dep():
    return _rupees_setting("min_dep", 10) * 100


def max_dep():
    return max(min_dep(), _rupees_setting("max_dep", 50000) * 100)


def shop_open():
    return get_setting("shop_open") == "1"


# ---- users --------------------------------------------------------------------

def ensure_user(user):
    row = q("SELECT username, first_name FROM users WHERE id=?", (user.id,), one=True)
    if not row:
        run("INSERT INTO users (id, username, first_name) VALUES (?,?,?)", (user.id, user.username, user.first_name))
    elif row["username"] != user.username or row["first_name"] != user.first_name:
        run("UPDATE users SET username=?, first_name=? WHERE id=?", (user.username, user.first_name, user.id))


def balance_of(uid):
    return scalar("SELECT balance FROM users WHERE id=?", (uid,))


def is_banned(uid):
    return bool(scalar("SELECT banned FROM users WHERE id=?", (uid,)))


def adjust_balance(uid, delta):
    """Add (or subtract) wallet money. Returns the new balance, or None if not possible."""
    with tx() as c:
        u = c.execute("SELECT balance FROM users WHERE id=?", (uid,)).fetchone()
        if not u or u["balance"] + delta < 0:
            return None
        c.execute("UPDATE users SET balance = balance + ? WHERE id=?", (delta, uid))
        return u["balance"] + delta


# ---- products / categories ----------------------------------------------------

def get_product(pid):
    return q("SELECT * FROM products WHERE id=? AND deleted=0", (pid,), one=True)


def stock_left(pid):
    return scalar("SELECT COUNT(*) FROM stock WHERE product_id=? AND sold=0", (pid,))


def stock_sold(pid):
    return scalar("SELECT COUNT(*) FROM stock WHERE product_id=? AND sold=1", (pid,))


def products_in(cid="all", active_only=True):
    sql = "SELECT * FROM products WHERE deleted=0"
    args = []
    if active_only:
        sql += " AND active=1"
    if cid == "0" or cid == 0:
        sql += " AND category_id IS NULL"
    elif cid != "all":
        sql += " AND category_id=?"
        args.append(int(cid))
    return q(sql + " ORDER BY id", tuple(args))


def categories_with_counts(active_only=True):
    cond = "AND p.active=1" if active_only else ""
    rows = q(
        "SELECT c.id, c.name, "
        f"(SELECT COUNT(*) FROM products p WHERE p.category_id=c.id AND p.deleted=0 {cond}) AS n "
        "FROM categories c ORDER BY c.id"
    )
    return [r for r in rows if r["n"] > 0] if active_only else rows


def create_product(d):
    with tx() as c:
        cur = c.execute(
            "INSERT INTO products (name, description, price, kind, content, file_id, file_type, category_id) "
            "VALUES (?,?,?,?,?,?,?,?)",
            (
                d["name"], d.get("desc", ""), d["price"], d["kind"], d.get("content"),
                d.get("file_id"), d.get("file_type"), d.get("cat") or None,
            ),
        )
        pid = cur.lastrowid
        for it in d.get("items", []):
            c.execute("INSERT INTO stock (product_id, data, file_id, file_type) VALUES (?,?,?,?)",
                      (pid, it.get("data") or "", it.get("file_id"), it.get("file_type")))
        return pid


# ---- purchases / refunds ------------------------------------------------------

def purchase(uid, pid, qty):
    with tx() as c:
        p = c.execute("SELECT * FROM products WHERE id=? AND active=1 AND deleted=0", (pid,)).fetchone()
        if not p:
            return {"status": "unavailable"}
        if p["kind"] != "stock":
            qty = 1
        total = p["price"] * qty
        u = c.execute("SELECT balance FROM users WHERE id=?", (uid,)).fetchone()
        if not u or u["balance"] < total:
            return {"status": "insufficient", "product": p, "total": total}
        items, stock_ids = [], []
        if p["kind"] == "stock":
            rows = c.execute(
                "SELECT id, data, file_id, file_type FROM stock WHERE product_id=? AND sold=0 ORDER BY id LIMIT ?",
                (pid, qty),
            ).fetchall()
            if len(rows) < qty:
                return {"status": "out_of_stock", "product": p, "available": len(rows)}
            stock_ids = [r["id"] for r in rows]
            items = [{"data": r["data"], "file_id": r["file_id"], "file_type": r["file_type"]} for r in rows]
        elif p["content"] or p["file_id"]:
            items = [{"data": p["content"], "file_id": p["file_id"], "file_type": p["file_type"]}]
        delivered = "\n".join(i["data"] for i in items if i["data"])
        c.execute("UPDATE users SET balance = balance - ? WHERE id=?", (total, uid))
        cur = c.execute(
            "INSERT INTO orders (user_id, product_id, qty, price, delivered) VALUES (?,?,?,?,?)",
            (uid, pid, qty, total, delivered),
        )
        oid = cur.lastrowid
        for sid in stock_ids:
            c.execute("UPDATE stock SET sold=1, order_id=? WHERE id=?", (oid, sid))
        return {"status": "ok", "product": p, "items": items, "order_id": oid, "qty": qty, "total": total}


def refund_order(oid):
    """Return the paid amount to the buyer's wallet. Returns (order, new_balance) or None."""
    with tx() as c:
        o = c.execute("SELECT * FROM orders WHERE id=?", (oid,)).fetchone()
        if not o or o["refunded"]:
            return None
        c.execute("UPDATE orders SET refunded=1 WHERE id=?", (oid,))
        c.execute("UPDATE users SET balance = balance + ? WHERE id=?", (o["price"], o["user_id"]))
        bal = c.execute("SELECT balance FROM users WHERE id=?", (o["user_id"],)).fetchone()["balance"]
        return o, bal


def review_deposit(dep_id, admin_id, approve):
    """Approve or reject a deposit exactly once. Returns (deposit_row, new_balance) or None."""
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


def get_stats():
    off = f"{TZ_MIN:+d} minutes"
    today = f"date(created_at,'{off}')=date('now','{off}')"
    s = {
        "users": scalar("SELECT COUNT(*) FROM users"),
        "users_today": scalar(f"SELECT COUNT(*) FROM users WHERE {today}"),
        "orders": scalar("SELECT COUNT(*) FROM orders WHERE refunded=0"),
        "revenue": scalar("SELECT COALESCE(SUM(price),0) FROM orders WHERE refunded=0"),
        "orders_today": scalar(f"SELECT COUNT(*) FROM orders WHERE refunded=0 AND {today}"),
        "revenue_today": scalar(f"SELECT COALESCE(SUM(price),0) FROM orders WHERE refunded=0 AND {today}"),
        "refunds": scalar("SELECT COUNT(*) FROM orders WHERE refunded=1"),
        "dep_total": scalar("SELECT COALESCE(SUM(amount),0) FROM deposits WHERE status='approved'"),
        "dep_today": scalar(f"SELECT COALESCE(SUM(amount),0) FROM deposits WHERE status='approved' AND {today}"),
        "pending": scalar("SELECT COUNT(*) FROM deposits WHERE status='pending_review'"),
        "wallets": scalar("SELECT COALESCE(SUM(balance),0) FROM users"),
    }
    s["low"] = q(
        "SELECT p.id, p.name, (SELECT COUNT(*) FROM stock s WHERE s.product_id=p.id AND s.sold=0) AS n "
        "FROM products p WHERE p.kind='stock' AND p.active=1 AND p.deleted=0 AND n <= ? ORDER BY n, p.id LIMIT 8",
        (LOW_STOCK,),
    )
    s["top"] = q(
        "SELECT p.name, SUM(o.qty) AS n FROM orders o JOIN products p ON p.id=o.product_id "
        "WHERE o.refunded=0 GROUP BY p.id ORDER BY n DESC LIMIT 5"
    )
    return s


# ----------------------------------------------------------------------------
# Formatting helpers
# ----------------------------------------------------------------------------

def esc(text):
    return html.escape("" if text is None else str(text), quote=False)


def inr(paise):
    paise = int(paise)
    sign = "-" if paise < 0 else ""
    paise = abs(paise)
    if paise % 100 == 0:
        return f"{sign}₹{paise // 100:,}"
    return f"{sign}₹{paise / 100:,.2f}"


def parse_amount(text):
    """'250', 'Rs 49.50', '₹1,000' -> paise, or None when it is not a valid positive amount."""
    try:
        cleaned = text.replace("₹", "").replace("Rs", "").replace("rs", "").replace(",", "").strip()
        value = int(round(float(cleaned) * 100))
    except (ValueError, OverflowError, AttributeError):
        return None
    return value if value > 0 else None


def fmt_dt(s):
    try:
        d = datetime.strptime(s, "%Y-%m-%d %H:%M:%S") + timedelta(minutes=TZ_MIN)
        return d.strftime("%d %b, %I:%M %p")
    except (TypeError, ValueError):
        return s or ""


def person(username, first_name, uid):
    if username:
        return f"@{username}"
    return first_name or str(uid)


def person_of(row):
    return person(row["username"], row["first_name"], row["id"])


STATUS_ICON = {"pending_review": "⏳", "approved": "✅", "rejected": "❌", "awaiting_proof": "🕒", "cancelled": "🚫"}
STATUS_TEXT = {
    "pending_review": "Under review", "approved": "Approved", "rejected": "Rejected",
    "awaiting_proof": "Waiting for your proof", "cancelled": "Cancelled",
}


def product_icon(p):
    if p["kind"] == "stock":
        return "🔑"
    return "📁" if p["file_id"] else "📄"


def kind_label(p):
    if p["kind"] == "stock":
        return "🔑 Unique for each buyer (stock items)"
    parts = []
    if p["content"]:
        parts.append("text")
    if p["file_id"]:
        parts.append(f"file: {p['file_type'] or 'document'}")
    return "🔁 Same for everyone (" + (" + ".join(parts) or "nothing set yet") + ")"


def product_label(p):
    label = f"{product_icon(p)} {p['name']} · {inr(p['price'])}"
    if p["kind"] == "stock":
        n = stock_left(p["id"])
        label += f"  ({n} left)" if n else "  ❌ sold out"
    return label


def B(text, data=None, url=None):
    if url:
        return InlineKeyboardButton(text, url=url)
    return InlineKeyboardButton(text, callback_data=data)


def paginate(items, page, per=PAGE):
    pages = max(1, math.ceil(len(items) / per))
    page = max(0, min(page, pages - 1))
    return items[page * per:(page + 1) * per], page, pages


def nav_row(prefix, page, pages):
    if pages <= 1:
        return []
    return [[
        B("◀️", f"{prefix}:{page - 1}") if page > 0 else B("▫️", "noop"),
        B(f"Page {page + 1}/{pages}", "noop"),
        B("▶️", f"{prefix}:{page + 1}") if page < pages - 1 else B("▫️", "noop"),
    ]]


def is_admin(uid):
    return uid in ADMIN_IDS


# ----------------------------------------------------------------------------
# Sending helpers
# ----------------------------------------------------------------------------

async def show(update, context, text, rows=None):
    """Edit the current menu message in place (for button taps) or send a new message."""
    markup = InlineKeyboardMarkup(rows) if rows else None
    cq = update.callback_query
    if cq:
        try:
            await cq.edit_message_text(text, reply_markup=markup)
            return
        except BadRequest as e:
            if "not modified" in str(e).lower():
                return
            log.info("edit failed (%s); sending a new message instead", e)
    await context.bot.send_message(update.effective_chat.id, text, reply_markup=markup)


async def safe_send(bot, chat_id, text, rows=None):
    try:
        await bot.send_message(chat_id, text, reply_markup=InlineKeyboardMarkup(rows) if rows else None)
        return True
    except TelegramError:
        log.info("Could not message %s", chat_id)
        return False


async def send_long(bot, chat_id, text, rows=None):
    """Send text, splitting at line breaks when it is longer than Telegram allows."""
    chunks, cur = [], ""
    for line in text.split("\n"):
        if cur and len(cur) + len(line) + 1 > 3500:
            chunks.append(cur)
            cur = line
        else:
            cur = f"{cur}\n{line}" if cur else line
    chunks.append(cur)
    for i, chunk in enumerate(chunks):
        markup = InlineKeyboardMarkup(rows) if rows and i == len(chunks) - 1 else None
        try:
            await bot.send_message(chat_id, chunk, reply_markup=markup)
        except BadRequest:  # a split inside a formatting tag: send it as plain text instead
            plain = html.unescape(re.sub(r"<[^>]+>", "", chunk))
            await bot.send_message(chat_id, plain, reply_markup=markup, parse_mode=None)


FILE_SENDERS = {
    "document": "send_document", "photo": "send_photo", "video": "send_video", "audio": "send_audio",
    "voice": "send_voice", "animation": "send_animation", "video_note": "send_video_note", "sticker": "send_sticker",
}


async def send_file(bot, chat_id, file_id, file_type):
    await getattr(bot, FILE_SENDERS.get(file_type or "document", "send_document"))(chat_id, file_id)


async def notify_admins(bot, text, rows=None):
    for admin in ADMIN_IDS:
        await safe_send(bot, admin, text, rows)


# ----------------------------------------------------------------------------
# Backups: cloud disks can vanish, so the database is mirrored to the admins' Telegram chat
# ----------------------------------------------------------------------------

def snapshot_db(dest):
    """Consistent copy of the live database (safe even while it is being written)."""
    src = connect()
    dst = sqlite3.connect(dest)
    try:
        src.backup(dst)
    finally:
        dst.close()
        src.close()


def valid_db(path):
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
    fd, path = tempfile.mkstemp(prefix="shop-backup-", suffix=".db")  # unique file: backups may overlap
    os.close(fd)
    await asyncio.to_thread(snapshot_db, path)
    try:
        for admin in targets or ADMIN_IDS:
            try:
                with open(path, "rb") as f:
                    msg = await bot.send_document(
                        admin, f, filename=f"shop-backup-{stamp}.db",
                        caption=f"💾 {note} · {stamp} UTC\nThe bot restores itself from the pinned copy.",
                    )
                await bot.unpin_all_chat_messages(admin)
                await bot.pin_chat_message(admin, msg.message_id, disable_notification=True)
            except Exception:
                log.exception("Backup to admin %s failed", admin)
    finally:
        os.remove(path)


def mark_dirty():
    """Called whenever data changes. Changes are batched into one backup BACKUP_DELAY seconds later."""
    global _dirty
    _dirty = True
    if _LOOP is not None and ADMIN_IDS:
        try:
            _LOOP.call_soon_threadsafe(_ensure_backup_task)
        except RuntimeError:
            pass


def _ensure_backup_task():
    global _backup_task
    if _BOT is None or (_backup_task and not _backup_task.done()):
        return
    _backup_task = asyncio.get_running_loop().create_task(_backup_job())


async def _backup_job():
    global _dirty
    while True:
        await asyncio.sleep(BACKUP_DELAY)
        _dirty = False
        await send_backup(_BOT, note="Auto backup")
        if not _dirty:
            return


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
            log.warning("Restore from admin %s was not possible (they may not have started the bot yet)", admin)
    log.warning("No backup found; starting with an empty database")


# ----------------------------------------------------------------------------
# Blocked users gate (runs before every handler)
# ----------------------------------------------------------------------------

async def gate(update, context):
    user = update.effective_user
    if not user:
        return
    ensure_user(user)
    if is_admin(user.id) or not is_banned(user.id):
        return
    try:
        if update.callback_query:
            await update.callback_query.answer("🚫 You are blocked.", show_alert=True)
        elif update.effective_message:
            await update.effective_message.reply_text("🚫 You are blocked from using this bot.")
    except TelegramError:
        pass
    raise ApplicationHandlerStop


# ----------------------------------------------------------------------------
# UPI QR
# ----------------------------------------------------------------------------

def upi_qr_png(amount, dep_id):
    """QR for a UPI payment request with the amount and a reference note pre-filled."""
    uri = (
        f"upi://pay?pa={quote(get_setting('upi_id'), safe='@.-_')}"
        f"&pn={quote(get_setting('upi_name'))}"
        f"&am={amount / 100:.2f}&cu=INR&tn={quote(f'DEP{dep_id}')}"
    )
    buf = io.BytesIO()
    segno.make(uri, error="m").save(buf, kind="png", scale=10, border=4)
    buf.seek(0)
    buf.name = f"deposit_{dep_id}.png"
    return buf


# ----------------------------------------------------------------------------
# Customer pages
# ----------------------------------------------------------------------------

def home_rows(uid=None):
    return [
        [B("🛍 Shop", "shop"), B("💰 Wallet", "wallet")],
        [B("📦 My Orders", "orders:0"), B("🆘 Support", "support")],
    ]


async def page_home(update, context):
    user = update.effective_user
    lines = [
        f"🏪 <b>{esc(get_setting('shop_name'))}</b>", LINE,
        esc(get_setting("welcome")), "",
        f"👤 <b>{esc(user.first_name or 'Friend')}</b>",
        f"💰 Wallet balance: <b>{inr(balance_of(user.id))}</b>",
    ]
    if not shop_open():
        lines += ["", "🔒 <i>Orders are paused right now.</i>"]
    if is_admin(user.id):
        lines += ["", "<i>🔧 Admin: send /admin to open the admin panel</i>"]
    lines.append(LINE)
    await show(update, context, "\n".join(lines), home_rows(user.id))


async def page_support(update, context):
    text = f"🆘 <b>Support</b>\n{LINE}\n{esc(get_setting('support'))}"
    await show(update, context, text, [[B("🏠 Home", "home")]])


async def page_shop(update, context, cid="root", page=0):
    user = update.effective_user
    if not shop_open() and not is_admin(user.id):
        await show(update, context, "🔒 <b>Orders are paused</b>\nThe shop is closed right now. Please come back soon!",
                   [[B("🏠 Home", "home")]])
        return
    cats = categories_with_counts(active_only=True)
    if cid == "root":
        if cats:
            rows = [[B(f"📂 {c['name']} ({c['n']})", f"cat:{c['id']}:0")] for c in cats]
            other = len(products_in("0"))
            if other:
                rows.append([B(f"🗂 Other products ({other})", "cat:0:0")])
            rows.append([B("⬅️ Back", "home")])
            await show(update, context, f"🛍 <b>Shop</b>\n{LINE}\nChoose a category 👇", rows)
            return
        cid = "all"
    items = products_in(cid)
    chunk, page, pages = paginate(items, page)
    title = "🛍 <b>All products</b>"
    if cid not in ("all", "0"):
        row = q("SELECT name FROM categories WHERE id=?", (int(cid),), one=True)
        title = f"📂 <b>{esc(row['name'] if row else 'Category')}</b>"
    elif cid == "0":
        title = "🗂 <b>Other products</b>"
    if not items:
        await show(update, context, f"{title}\n{LINE}\n😕 Nothing here yet. Check back soon!",
                   [[B("⬅️ Back", "shop" if cats else "home")]])
        return
    rows = [[B(product_label(p), f"p:{p['id']}:{cid}")] for p in chunk]
    rows += nav_row(f"cat:{cid}", page, pages)
    rows.append([B("⬅️ Back", "shop" if cats else "home")])
    await show(update, context, f"{title}\n{LINE}\nTap a product to see details 👇", rows)


async def page_product(update, context, pid, cid="all"):
    user = update.effective_user
    back = [B("⬅️ Back", f"cat:{cid}:0"), B("🏠 Home", "home")]
    p = get_product(pid)
    if not p or not p["active"]:
        await show(update, context, "😕 This product is no longer available.", [back])
        return
    lines = [f"{product_icon(p)} <b>{esc(p['name'])}</b>", LINE]
    if p["description"]:
        lines += [esc(p["description"]), ""]
    lines.append(f"💵 Price: <b>{inr(p['price'])}</b>")
    n = stock_left(pid) if p["kind"] == "stock" else None
    if n is None:
        lines.append("⚡ Instant delivery")
    elif n > 0:
        lines.append(f"📦 Stock: <b>{n} available</b>")
    else:
        lines.append("📦 Stock: <b>sold out ❌</b>")
    lines.append(f"💰 Your balance: <b>{inr(balance_of(user.id))}</b>")
    rows = []
    if n is None:
        rows.append([B(f"🛒 Buy now · {inr(p['price'])}", f"buy:{pid}:1:{cid}")])
    elif n > 0:
        opts = [x for x in (1, 2, 3, 5, 10) if x <= n]
        rows.append([B(f"🛒 ×{x}", f"buy:{pid}:{x}:{cid}") for x in opts])
        lines.append("\n👇 Choose how many you want")
    rows.append(back)
    await show(update, context, "\n".join(lines), rows)


async def page_confirm(update, context, pid, qty, cid="all"):
    user = update.effective_user
    p = get_product(pid)
    if not p or not p["active"]:
        await show(update, context, "😕 This product is no longer available.", [[B("🏠 Home", "home")]])
        return
    if not shop_open() and not is_admin(user.id):
        await show(update, context, "🔒 <b>Orders are paused</b>\nPlease come back soon!", [[B("🏠 Home", "home")]])
        return
    if p["kind"] != "stock":
        qty = 1
    total = p["price"] * qty
    bal = balance_of(user.id)
    lines = [
        "🧾 <b>Confirm your order</b>", LINE,
        f"{product_icon(p)} {esc(p['name'])}", f"🔢 Quantity: <b>{qty}</b>",
        f"💵 Total: <b>{inr(total)}</b>", f"💰 Your balance: <b>{inr(bal)}</b>",
    ]
    if bal < total:
        lines += ["", f"⚠️ You need <b>{inr(total - bal)}</b> more to buy this."]
        rows = [[B("💳 Add money", "wallet")], [B("⬅️ Back", f"p:{pid}:{cid}")]]
    else:
        lines.append(f"✅ Balance after purchase: <b>{inr(bal - total)}</b>")
        rows = [[B("✅ Confirm & Pay", f"cf:{pid}:{qty}")], [B("❌ Cancel", f"p:{pid}:{cid}")]]
    await show(update, context, "\n".join(lines), rows)


async def deliver(bot, uid, p, items, order_id, qty, total):
    texts = [it["data"] for it in items if it.get("data")]
    files = [it for it in items if it.get("file_id")]
    lines = [
        f"✅ <b>Order #{order_id} successful!</b>", LINE,
        f"📦 {esc(p['name'])} × {qty}", f"💵 Paid: <b>{inr(total)}</b>",
    ]
    if texts:
        lines += ["", "🔑 <b>Your delivery</b> (tap to copy):"] + [f"<code>{esc(t)}</code>" for t in texts]
    if files:
        lines += ["", f"📎 <b>{len(files)} file(s)</b> are sent below 👇"]
    lines += ["", "Thank you for shopping with us! ❤️"]
    await send_long(bot, uid, "\n".join(lines))
    for it in files:
        await send_file(bot, uid, it["file_id"], it["file_type"])


async def do_purchase(update, context, pid, qty):
    user = update.effective_user
    if not shop_open() and not is_admin(user.id):
        await show(update, context, "🔒 <b>Orders are paused</b>\nPlease come back soon!", [[B("🏠 Home", "home")]])
        return
    res = await asyncio.to_thread(purchase, user.id, pid, qty)
    st = res["status"]
    if st == "ok":
        p = res["product"]
        await deliver(context.bot, user.id, p, res["items"], res["order_id"], res["qty"], res["total"])
        await show(
            update, context,
            f"🎉 <b>Purchase complete!</b>\nOrder #{res['order_id']} · {inr(res['total'])}\n"
            f"💰 New balance: <b>{inr(balance_of(user.id))}</b>\n\nYour item was sent in the message above ☝️",
            [[B("🛍 Keep shopping", "shop"), B("📦 My Orders", "orders:0")], [B("🏠 Home", "home")]],
        )
        if get_setting("notify") == "1":
            who = person(user.username, user.first_name, user.id)
            await notify_admins(
                context.bot,
                f"🛒 <b>New order #{res['order_id']}</b>\n👤 {esc(who)} (<code>{user.id}</code>)\n"
                f"📦 {esc(p['name'])} × {res['qty']}\n💵 {inr(res['total'])}",
            )
        if p["kind"] == "stock":
            left = stock_left(p["id"])
            if left <= LOW_STOCK:
                await notify_admins(context.bot, f"⚠️ <b>Low stock</b>: {esc(p['name'])} has only <b>{left}</b> left.",
                                    [[B("➕ Add stock", f"a:psadd:{p['id']}")]])
    elif st == "insufficient":
        need = res["total"] - balance_of(user.id)
        await show(update, context, f"⚠️ <b>Not enough balance</b>\nYou need <b>{inr(need)}</b> more.",
                   [[B("💳 Add money", "wallet")], [B("🏠 Home", "home")]])
    elif st == "out_of_stock":
        await show(update, context, f"😕 <b>Not enough stock</b>\nOnly {res['available']} left right now.",
                   [[B("🛍 Back to shop", "shop")]])
    else:
        await show(update, context, "😕 This product is no longer available.", [[B("🛍 Back to shop", "shop")]])


async def page_wallet(update, context):
    uid = update.effective_user.id
    pending = scalar("SELECT COUNT(*) FROM deposits WHERE user_id=? AND status='pending_review'", (uid,))
    lines = ["💰 <b>My Wallet</b>", LINE, f"Balance: <b>{inr(balance_of(uid))}</b>"]
    if pending:
        lines.append(f"⏳ Deposits under review: <b>{pending}</b>")
    lines += ["", f"⬇️ Minimum deposit: <b>{inr(min_dep())}</b>", "", "Choose an amount to add 👇"]
    quick = [a for a in (50, 100, 500, 1000) if min_dep() <= a * 100 <= max_dep()]
    rows = [[B(f"₹{a}", f"dep:{a * 100}") for a in quick[i:i + 2]] for i in range(0, len(quick), 2)]
    rows.append([B("✏️ Custom Rs...", "dep:custom")])
    rows.append([B("🧾 Deposit history", "dhist")])
    rows.append([B("⬅️ Back", "home")])
    await show(update, context, "\n".join(lines), rows)


async def page_deposit_history(update, context):
    rows_ = q("SELECT * FROM deposits WHERE user_id=? AND status!='awaiting_proof' ORDER BY id DESC LIMIT 10",
              (update.effective_user.id,))
    lines = ["🧾 <b>Deposit history</b>", LINE]
    if not rows_:
        lines.append("No deposits yet.")
    for d in rows_:
        lines.append(f"{STATUS_ICON.get(d['status'], '•')} #{d['id']} · <b>{inr(d['amount'])}</b> · "
                     f"{STATUS_TEXT.get(d['status'], d['status'])} · {fmt_dt(d['created_at'])}")
    await show(update, context, "\n".join(lines), [[B("⬅️ Back", "wallet")]])


async def start_deposit(update, context, user, amount):
    lo, hi = min_dep(), max_dep()
    if not lo <= amount <= hi:
        await safe_send(context.bot, user.id,
                        f"⚠️ Please choose an amount between <b>{inr(lo)}</b> (minimum) and <b>{inr(hi)}</b>.",
                        [[B("💰 Wallet", "wallet")]])
        return
    if scalar("SELECT COUNT(*) FROM deposits WHERE user_id=? AND status='pending_review'", (user.id,)) >= MAX_PENDING_PER_USER:
        await safe_send(context.bot, user.id,
                        "⏳ You already have deposits waiting for review. Please wait until they are processed.",
                        [[B("💰 Wallet", "wallet")]])
        return
    run("UPDATE deposits SET status='cancelled' WHERE user_id=? AND status='awaiting_proof'", (user.id,))
    dep_id = run("INSERT INTO deposits (user_id, amount) VALUES (?, ?)", (user.id, amount))
    upi = get_setting("upi_id")
    lines = [f"💳 <b>Deposit #{dep_id}</b>", LINE, f"Amount: <b>{inr(amount)}</b>", ""]
    if upi:
        await context.bot.send_photo(user.id, upi_qr_png(amount, dep_id), caption=f"📲 Scan to pay <b>{inr(amount)}</b>")
        lines += [
            "1️⃣ Scan the QR above with any UPI app",
            f"2️⃣ Pay exactly <b>{inr(amount)}</b> (do not change the amount)",
            "3️⃣ Send the <b>UTR / transaction ID</b> here, or a screenshot of the payment",
            "", f"UPI ID: <code>{esc(upi)}</code>",
        ]
    else:
        lines += [f"1️⃣ Pay exactly <b>{inr(amount)}</b>", "2️⃣ Send the <b>UTR / transaction ID</b> here, or a screenshot"]
    note = get_setting("pay_note")
    if note:
        lines += ["", esc(note)]
    lines += ["", "An admin will verify it and add the money to your wallet. ✅"]
    await context.bot.send_message(user.id, "\n".join(lines),
                                   reply_markup=InlineKeyboardMarkup([[B("❌ Cancel deposit", "dcancel")]]))


async def on_proof(update, context):
    """The customer sends a UTR (text) and/or a screenshot for their open deposit."""
    msg = update.message
    user = update.effective_user
    d = q("SELECT * FROM deposits WHERE user_id=? AND status='awaiting_proof' ORDER BY id DESC LIMIT 1",
          (user.id,), one=True)
    if not d:
        await msg.reply_text("👋 Tap below to open the menu.", reply_markup=InlineKeyboardMarkup([[B("🏠 Menu", "home")]]))
        return
    file_id = ptype = None
    if msg.photo:
        file_id, ptype = msg.photo[-1].file_id, "photo"
    elif msg.document:
        file_id, ptype = msg.document.file_id, "document"
    text = (msg.caption if file_id else msg.text) or ""
    cand = re.sub(r"[\s-]", "", text).upper()
    # A real UTR / reference number is 6-30 letters or digits and contains at least 6 digits.
    utr = cand if re.fullmatch(r"[A-Z0-9]{6,30}", cand) and sum(ch.isdigit() for ch in cand) >= 6 else None
    if not utr and not file_id:
        await msg.reply_text("⚠️ Please send a valid <b>transaction ID (UTR)</b> — the number shown in your payment app "
                             "(for example <code>412398765432</code>) — or a payment <b>screenshot</b>.")
        return
    try:
        run("UPDATE deposits SET status='pending_review', utr=?, proof_file_id=?, proof_type=? WHERE id=?",
            (utr, file_id, ptype, d["id"]))
    except sqlite3.IntegrityError:
        await msg.reply_text("⚠️ This transaction ID was already submitted. Each payment can be used only once.")
        return
    await msg.reply_text(
        f"✅ <b>Proof received!</b>\nDeposit #{d['id']} · {inr(d['amount'])} is now <b>under review</b> ⏳\n"
        "You will get a message as soon as it is approved.",
        reply_markup=InlineKeyboardMarkup([[B("💰 Wallet", "wallet"), B("🏠 Home", "home")]]),
    )
    for admin in ADMIN_IDS:
        await send_deposit_card(context.bot, admin, d["id"], headline="🔔 New deposit to review")


async def send_deposit_card(bot, admin, dep_id, headline="💳 Deposit"):
    d = q("SELECT d.*, u.username, u.first_name FROM deposits d JOIN users u ON u.id=d.user_id WHERE d.id=?",
          (dep_id,), one=True)
    if not d:
        return
    lines = [
        f"{headline} <b>#{d['id']}</b>", LINE,
        f"👤 {esc(person(d['username'], d['first_name'], d['user_id']))} (<code>{d['user_id']}</code>)",
        f"💵 Amount: <b>{inr(d['amount'])}</b>",
        f"🔖 UTR: <code>{esc(d['utr'])}</code>" if d["utr"] else "🔖 UTR: not given (see screenshot)",
        f"🕒 {fmt_dt(d['created_at'])}",
        f"{STATUS_ICON.get(d['status'], '')} Status: <b>{STATUS_TEXT.get(d['status'], d['status'])}</b>",
    ]
    rows = None
    if d["status"] == "pending_review":
        lines += ["", "⚠️ Check the exact amount and UTR in your own bank/UPI app before approving."]
        rows = [[B("✅ Approve", f"ok:{d['id']}"), B("❌ Reject", f"no:{d['id']}")]]
    text = "\n".join(lines)
    markup = InlineKeyboardMarkup(rows) if rows else None
    try:
        if d["proof_type"] == "photo":
            await bot.send_photo(admin, d["proof_file_id"], caption=text, reply_markup=markup)
        elif d["proof_type"] == "document":
            await bot.send_document(admin, d["proof_file_id"], caption=text, reply_markup=markup)
        else:
            await bot.send_message(admin, text, reply_markup=markup)
    except TelegramError:
        log.exception("Could not send deposit card to admin %s", admin)


async def page_orders(update, context, page=0):
    uid = update.effective_user.id
    rows_ = q("SELECT o.*, p.name FROM orders o JOIN products p ON p.id=o.product_id WHERE o.user_id=? ORDER BY o.id DESC",
              (uid,))
    if not rows_:
        await show(update, context, f"📦 <b>My Orders</b>\n{LINE}\nYou have no orders yet.",
                   [[B("🛍 Start shopping", "shop")], [B("⬅️ Back", "home")]])
        return
    chunk, page, pages = paginate(rows_, page)
    rows = [[B(f"{'↩️' if o['refunded'] else '🧾'} #{o['id']} · {o['name']} ×{o['qty']} · {inr(o['price'])}", f"o:{o['id']}")]
            for o in chunk]
    rows += nav_row("orders", page, pages)
    rows.append([B("⬅️ Back", "home")])
    await show(update, context, f"📦 <b>My Orders</b>\n{LINE}\nTap an order to see it 👇", rows)


async def page_order(update, context, oid):
    uid = update.effective_user.id
    o = q("SELECT o.*, p.name FROM orders o JOIN products p ON p.id=o.product_id WHERE o.id=? AND o.user_id=?",
          (oid, uid), one=True)
    if not o:
        await show(update, context, "😕 Order not found.", [[B("⬅️ Back", "orders:0")]])
        return
    lines = [f"🧾 <b>Order #{o['id']}</b>", LINE, f"📦 {esc(o['name'])} × {o['qty']}",
             f"💵 Paid: <b>{inr(o['price'])}</b>", f"🕒 {fmt_dt(o['created_at'])}"]
    if o["refunded"]:
        lines.append("↩️ <b>Refunded</b> to your wallet")
    rows = []
    if not o["refunded"]:
        rows.append([B("📩 Show my delivery again", f"od:{o['id']}")])
    rows.append([B("⬅️ Back", "orders:0")])
    await show(update, context, "\n".join(lines), rows)


async def resend_delivery(update, context, oid):
    uid = update.effective_user.id
    o = q("SELECT o.*, p.name, p.kind, p.content, p.file_id, p.file_type FROM orders o JOIN products p ON p.id=o.product_id "
          "WHERE o.id=? AND o.user_id=? AND o.refunded=0", (oid, uid), one=True)
    if not o:
        return
    items = [dict(r) for r in q("SELECT data, file_id, file_type FROM stock WHERE order_id=? ORDER BY id", (oid,))]
    if not items:
        if o["kind"] == "static":
            items = [{"data": o["content"], "file_id": o["file_id"], "file_type": o["file_type"]}]
        else:  # older orders: only the text was saved
            items = [{"data": ln, "file_id": None, "file_type": None} for ln in (o["delivered"] or "").split("\n") if ln]
    texts = [i["data"] for i in items if i.get("data")]
    files = [i for i in items if i.get("file_id")]
    lines = [f"📩 <b>Delivery for order #{o['id']}</b>", LINE, f"📦 {esc(o['name'])} × {o['qty']}"]
    if texts:
        lines += [""] + [f"<code>{esc(t)}</code>" for t in texts]
    await send_long(context.bot, uid, "\n".join(lines))
    for it in files:
        await send_file(context.bot, uid, it["file_id"], it["file_type"])


async def user_router(update, context, parts):
    cmd = parts[0]
    uid = update.effective_user.id
    if cmd == "noop":
        return
    if cmd == "home":
        context.user_data.pop("await_amount", None)
        await page_home(update, context)
    elif cmd == "shop":
        await page_shop(update, context)
    elif cmd == "cat":
        await page_shop(update, context, parts[1], int(parts[2]) if len(parts) > 2 else 0)
    elif cmd == "p":
        await page_product(update, context, int(parts[1]), parts[2] if len(parts) > 2 else "all")
    elif cmd == "buy":
        await page_confirm(update, context, int(parts[1]), int(parts[2]), parts[3] if len(parts) > 3 else "all")
    elif cmd == "cf":
        await do_purchase(update, context, int(parts[1]), int(parts[2]))
    elif cmd == "wallet":
        context.user_data.pop("await_amount", None)
        await page_wallet(update, context)
    elif cmd == "dhist":
        await page_deposit_history(update, context)
    elif cmd == "dep":
        if parts[1] == "custom":
            context.user_data["await_amount"] = True
            await show(update, context,
                       f"✏️ <b>Custom amount</b>\n{LINE}\nSend the amount in rupees you want to add.\n"
                       f"⬇️ Minimum: <b>{inr(min_dep())}</b>   ⬆️ Maximum: <b>{inr(max_dep())}</b>\n\nExample: <code>250</code>",
                       [[B("❌ Cancel", "wallet")]])
        else:
            await start_deposit(update, context, update.effective_user, int(parts[1]))
    elif cmd == "dcancel":
        run("UPDATE deposits SET status='cancelled' WHERE user_id=? AND status='awaiting_proof'", (uid,))
        await show(update, context, "🚫 Deposit cancelled.", [[B("💰 Wallet", "wallet"), B("🏠 Home", "home")]])
    elif cmd == "orders":
        await page_orders(update, context, int(parts[1]) if len(parts) > 1 else 0)
    elif cmd == "o":
        await page_order(update, context, int(parts[1]))
    elif cmd == "od":
        await resend_delivery(update, context, int(parts[1]))
    elif cmd == "support":
        await page_support(update, context)


# ----------------------------------------------------------------------------
# Admin panel: pages
# ----------------------------------------------------------------------------

def cancel_row():
    return [B("❌ Cancel", "a:cancel")]


def to_panel():
    return [B("⬅️ Admin Panel", "a:home")]


async def admin_home(update, context, note=None):
    pending = scalar("SELECT COUNT(*) FROM deposits WHERE status='pending_review'")
    off = f"{TZ_MIN:+d} minutes"
    orders_today = scalar(f"SELECT COUNT(*) FROM orders WHERE refunded=0 AND date(created_at,'{off}')=date('now','{off}')")
    lines = []
    if note:
        lines += [note, ""]
    lines += [
        "⚙️ <b>Admin Panel</b>", LINE,
        f"👥 Users: <b>{scalar('SELECT COUNT(*) FROM users')}</b>",
        f"🛒 Orders today: <b>{orders_today}</b>",
        f"⏳ Deposits to review: <b>{pending}</b>",
        f"🏪 Shop is <b>{'OPEN 🟢' if shop_open() else 'CLOSED 🔴'}</b>",
        "", "Choose what you want to manage 👇",
    ]
    dep_label = f"💳 Deposits ({pending})" if pending else "💳 Deposits"
    rows = [
        [B("📦 Products", "a:prods:0"), B("📂 Categories", "a:cats")],
        [B(dep_label, "a:deps"), B("🧾 Orders", "a:orders:0")],
        [B("👥 Users", "a:users:0"), B("📢 Broadcast", "a:bc")],
        [B("📊 Statistics", "a:stats"), B("⚙️ Settings", "a:set")],
        [B("💾 Backup", "a:bk"), B("🏠 Shop view", "home")],
    ]
    await show(update, context, "\n".join(lines), rows)


# ---- products -----------------------------------------------------------------

async def ap_list(update, context, page=0):
    items = products_in("all", active_only=False)
    chunk, page, pages = paginate(items, page)
    rows = [[B("➕ Add product", "a:padd")]]
    for p in chunk:
        extra = f" · {stock_left(p['id'])} left" if p["kind"] == "stock" else ""
        rows.append([B(f"{'🟢' if p['active'] else '🔴'} #{p['id']} {p['name']} · {inr(p['price'])}{extra}", f"a:p:{p['id']}")])
    rows += nav_row("a:prods", page, pages)
    rows.append(to_panel())
    text = (f"📦 <b>Products</b> ({len(items)})\n{LINE}\n🟢 visible to customers · 🔴 hidden\n"
            + ("Tap a product to manage it 👇" if items else "No products yet. Tap <b>Add product</b> to create one."))
    await show(update, context, text, rows)


async def ap_manage(update, context, pid, note=None):
    p = get_product(pid)
    if not p:
        await show(update, context, "😕 Product not found.", [[B("⬅️ Products", "a:prods:0")]])
        return
    cat = q("SELECT name FROM categories WHERE id=?", (p["category_id"],), one=True) if p["category_id"] else None
    sold = scalar("SELECT COALESCE(SUM(qty),0) FROM orders WHERE product_id=? AND refunded=0", (pid,))
    lines = []
    if note:
        lines += [note, ""]
    lines += [
        f"🔧 <b>Product #{pid}</b>", LINE,
        f"📝 Name: <b>{esc(p['name'])}</b>",
        f"ℹ️ Description: {esc(p['description']) or '<i>none</i>'}",
        f"💵 Price: <b>{inr(p['price'])}</b>",
        f"🧩 Type: {kind_label(p)}",
        f"📂 Category: {esc(cat['name']) if cat else '<i>none</i>'}",
        f"👁 Status: {'🟢 Visible' if p['active'] else '🔴 Hidden'}",
        f"🛒 Units sold: <b>{sold}</b>",
    ]
    rows = [
        [B("✏️ Name", f"a:pe:{pid}:name"), B("📝 Description", f"a:pe:{pid}:desc")],
        [B("💵 Price", f"a:pe:{pid}:price"), B("📂 Category", f"a:pcat:{pid}")],
    ]
    if p["kind"] == "stock":
        lines.insert(len(lines) - 1, f"📦 Stock: <b>{stock_left(pid)}</b> available · {stock_sold(pid)} sold")
        rows.append([B("➕ Add stock", f"a:psadd:{pid}"), B("📋 View stock", f"a:psview:{pid}")])
        rows.append([B("🗑 Clear unsold stock", f"a:pclr:{pid}")])
    else:
        rows.append([B("✏️ Edit text / link", f"a:pe:{pid}:content"), B("📁 Set / replace file", f"a:pfile:{pid}")])
        if p["file_id"]:
            rows.append([B("🗑 Remove file", f"a:pfdel:{pid}")])
    rows.append([B("🔴 Hide" if p["active"] else "🟢 Show", f"a:ptog:{pid}"), B("🗑 Delete", f"a:pdel:{pid}")])
    rows.append([B("⬅️ Products", "a:prods:0")])
    await show(update, context, "\n".join(lines), rows)


async def ap_stock_view(update, context, pid):
    p = get_product(pid)
    if not p:
        return
    items = q("SELECT data, file_id, file_type FROM stock WHERE product_id=? AND sold=0 ORDER BY id", (pid,))
    lines = [f"📋 <b>Stock — {esc(p['name'])}</b>", LINE, f"Unsold items: <b>{len(items)}</b>", ""]
    for r in items[:25]:
        tag = f"📁 {r['file_type']} " if r["file_id"] else ""
        lines.append(f"{tag}<code>{esc(r['data'][:80])}</code>" if r["data"] else tag.strip())
    if len(items) > 25:
        lines.append(f"… and {len(items) - 25} more")
    await show(update, context, "\n".join(lines), [[B("➕ Add stock", f"a:psadd:{pid}")], [B("⬅️ Back", f"a:p:{pid}")]])


async def ap_cat_pick(update, context, pid):
    rows = [[B("🚫 No category", f"a:pcs:{pid}:0")]]
    for c in categories_with_counts(active_only=False):
        rows.append([B(f"📂 {c['name']}", f"a:pcs:{pid}:{c['id']}")])
    rows.append([B("⬅️ Back", f"a:p:{pid}")])
    await show(update, context, f"📂 <b>Choose a category</b>\n{LINE}\nFor product #{pid}", rows)


# ---- categories ---------------------------------------------------------------

async def ac_list(update, context):
    cats = categories_with_counts(active_only=False)
    rows = [[B("➕ Add category", "a:cadd")]]
    rows += [[B(f"📂 {c['name']} ({c['n']})", f"a:c:{c['id']}")] for c in cats]
    rows.append(to_panel())
    text = (f"📂 <b>Categories</b> ({len(cats)})\n{LINE}\nCategories group your products in the shop.\n"
            + ("Tap one to rename or delete it 👇" if cats else "No categories yet."))
    await show(update, context, text, rows)


async def ac_manage(update, context, cid, note=None):
    c = q("SELECT * FROM categories WHERE id=?", (cid,), one=True)
    if not c:
        await ac_list(update, context)
        return
    n = scalar("SELECT COUNT(*) FROM products WHERE category_id=? AND deleted=0", (cid,))
    lines = ([note, ""] if note else []) + [f"📂 <b>{esc(c['name'])}</b>", LINE, f"Products inside: <b>{n}</b>"]
    rows = [[B("✏️ Rename", f"a:cren:{cid}"), B("🗑 Delete", f"a:cdel:{cid}")], [B("⬅️ Categories", "a:cats")]]
    await show(update, context, "\n".join(lines), rows)


# ---- deposits -----------------------------------------------------------------

async def ad_menu(update, context):
    pending = scalar("SELECT COUNT(*) FROM deposits WHERE status='pending_review'")
    approved = scalar("SELECT COUNT(*) FROM deposits WHERE status='approved'")
    rejected = scalar("SELECT COUNT(*) FROM deposits WHERE status='rejected'")
    text = f"💳 <b>Deposits</b>\n{LINE}\n⏳ Waiting for review: <b>{pending}</b>\n✅ Approved: {approved}\n❌ Rejected: {rejected}"
    rows = [
        [B(f"⏳ Pending ({pending})", "a:dl:pending_review:0")],
        [B("✅ Approved", "a:dl:approved:0"), B("❌ Rejected", "a:dl:rejected:0")],
        to_panel(),
    ]
    await show(update, context, text, rows)


async def ad_list(update, context, status, page=0):
    items = q("SELECT d.*, u.username, u.first_name FROM deposits d JOIN users u ON u.id=d.user_id "
              "WHERE d.status=? ORDER BY d.id DESC", (status,))
    chunk, page, pages = paginate(items, page)
    rows = [[B(f"{STATUS_ICON[status]} #{d['id']} · {inr(d['amount'])} · {person(d['username'], d['first_name'], d['user_id'])}",
               f"a:dv:{d['id']}")] for d in chunk]
    rows += nav_row(f"a:dl:{status}", page, pages)
    rows.append([B("⬅️ Deposits", "a:deps")])
    title = {"pending_review": "⏳ Pending deposits", "approved": "✅ Approved deposits", "rejected": "❌ Rejected deposits"}[status]
    hint = "Tap one to open the proof and decide 👇" if status == "pending_review" else "Tap one to view the details 👇"
    await show(update, context, f"<b>{title}</b> ({len(items)})\n{LINE}\n" + (hint if items else "Nothing here."), rows)


# ---- users --------------------------------------------------------------------

async def au_list(update, context, page=0):
    items = q("SELECT * FROM users ORDER BY id DESC")
    chunk, page, pages = paginate(items, page)
    rows = [[B("🔎 Search user (id or @username)", "a:usearch")]]
    for u in chunk:
        rows.append([B(f"{'🚫' if u['banned'] else '👤'} {person_of(u)} · {inr(u['balance'])}", f"a:u:{u['id']}")])
    rows += nav_row("a:users", page, pages)
    rows.append(to_panel())
    await show(update, context, f"👥 <b>Users</b> ({len(items)})\n{LINE}\nNewest first. Tap a user to manage 👇", rows)


async def au_manage(update, context, uid, note=None):
    u = q("SELECT * FROM users WHERE id=?", (uid,), one=True)
    if not u:
        await show(update, context, "😕 User not found.", [[B("⬅️ Users", "a:users:0")]])
        return
    n_orders = scalar("SELECT COUNT(*) FROM orders WHERE user_id=? AND refunded=0", (uid,))
    spent = scalar("SELECT COALESCE(SUM(price),0) FROM orders WHERE user_id=? AND refunded=0", (uid,))
    dep = scalar("SELECT COALESCE(SUM(amount),0) FROM deposits WHERE user_id=? AND status='approved'", (uid,))
    lines = ([note, ""] if note else []) + [
        f"👤 <b>{esc(u['first_name'] or 'User')}</b> {('@' + esc(u['username'])) if u['username'] else ''}",
        LINE, f"🆔 <code>{uid}</code>", f"💰 Balance: <b>{inr(u['balance'])}</b>",
        f"🛒 Orders: <b>{n_orders}</b> · spent {inr(spent)}", f"💳 Deposited: <b>{inr(dep)}</b>",
        f"📅 Joined: {fmt_dt(u['created_at'])}", f"🚦 Status: {'🚫 <b>Banned</b>' if u['banned'] else '🟢 Active'}",
    ]
    rows = [
        [B("➕ Add balance", f"a:ubal:{uid}:add"), B("➖ Deduct", f"a:ubal:{uid}:sub")],
        [B("✅ Unban" if u["banned"] else "🚫 Ban", f"a:uban:{uid}"), B("✉️ Message", f"a:udm:{uid}")],
        [B("🧾 Orders", f"a:uord:{uid}:0")],
        [B("⬅️ Users", "a:users:0")],
    ]
    await show(update, context, "\n".join(lines), rows)


# ---- orders -------------------------------------------------------------------

async def ao_list(update, context, page=0, uid=None):
    sql = ("SELECT o.*, p.name, u.username, u.first_name FROM orders o JOIN products p ON p.id=o.product_id "
           "JOIN users u ON u.id=o.user_id")
    args = ()
    if uid:
        sql += " WHERE o.user_id=?"
        args = (uid,)
    items = q(sql + " ORDER BY o.id DESC", args)
    chunk, page, pages = paginate(items, page)
    rows = [[B(f"{'↩️' if o['refunded'] else '🧾'} #{o['id']} · {o['name']} ×{o['qty']} · {inr(o['price'])} · "
               f"{person(o['username'], o['first_name'], o['user_id'])}", f"a:o:{o['id']}")] for o in chunk]
    prefix = f"a:uord:{uid}" if uid else "a:orders"
    rows += nav_row(prefix, page, pages)
    rows.append([B("⬅️ User", f"a:u:{uid}")] if uid else to_panel())
    await show(update, context, f"🧾 <b>Orders</b> ({len(items)})\n{LINE}\n" + ("Newest first 👇" if items else "No orders yet."), rows)


async def ao_view(update, context, oid, note=None):
    o = q("SELECT o.*, p.name, u.username, u.first_name FROM orders o JOIN products p ON p.id=o.product_id "
          "JOIN users u ON u.id=o.user_id WHERE o.id=?", (oid,), one=True)
    if not o:
        await show(update, context, "😕 Order not found.", [[B("⬅️ Orders", "a:orders:0")]])
        return
    delivered = o["delivered"] or ""
    shown = delivered if len(delivered) <= 600 else delivered[:600] + "…"
    lines = ([note, ""] if note else []) + [
        f"🧾 <b>Order #{oid}</b>", LINE,
        f"👤 {esc(person(o['username'], o['first_name'], o['user_id']))} (<code>{o['user_id']}</code>)",
        f"📦 {esc(o['name'])} × {o['qty']}", f"💵 Paid: <b>{inr(o['price'])}</b>", f"🕒 {fmt_dt(o['created_at'])}",
    ]
    if o["refunded"]:
        lines.append("↩️ <b>Refunded</b>")
    if shown:
        lines += ["", "🔑 Delivered:", f"<code>{esc(shown)}</code>"]
    rows = []
    if not o["refunded"]:
        rows.append([B("↩️ Refund to wallet", f"a:ref:{oid}")])
    rows.append([B("👤 User", f"a:u:{o['user_id']}"), B("⬅️ Orders", "a:orders:0")])
    await show(update, context, "\n".join(lines), rows)


# ---- statistics / settings / backup -------------------------------------------

async def a_stats(update, context):
    s = get_stats()
    lines = [
        "📊 <b>Statistics</b>", LINE,
        f"👥 Users: <b>{s['users']}</b> (+{s['users_today']} today)",
        f"🛒 Orders: <b>{s['orders']}</b> (+{s['orders_today']} today)",
        f"💵 Revenue: <b>{inr(s['revenue'])}</b> (today {inr(s['revenue_today'])})",
        f"↩️ Refunded orders: {s['refunds']}",
        f"💳 Deposits approved: <b>{inr(s['dep_total'])}</b> (today {inr(s['dep_today'])})",
        f"⏳ Deposits pending: <b>{s['pending']}</b>",
        f"👛 Money in customer wallets: <b>{inr(s['wallets'])}</b>",
    ]
    if s["top"]:
        lines += ["", "🏆 <b>Top products</b>"] + [f"• {esc(t['name'])} — {t['n']} sold" for t in s["top"]]
    if s["low"]:
        lines += ["", f"⚠️ <b>Low stock</b> (≤ {LOW_STOCK})"] + [f"• {esc(p['name'])} — {p['n']} left" for p in s["low"]]
    await show(update, context, "\n".join(lines), [[B("🔄 Refresh", "a:stats")], to_panel()])


async def a_settings(update, context, note=None):
    lines = ([note, ""] if note else []) + ["⚙️ <b>Settings</b>", LINE]
    buttons = []
    for key, emoji, label, kind, _ in SETTINGS:
        val = get_setting(key)
        if kind == "toggle":
            lines.append(f"{emoji} {label}: <b>{'🟢 ON' if val == '1' else '🔴 OFF'}</b>")
            buttons.append(B(f"{emoji} {label}: {'ON' if val == '1' else 'OFF'}", f"a:se:{key}"))
        else:
            short = val if len(val) <= 40 else val[:37] + "…"
            lines.append(f"{emoji} {label}: <b>{esc(short) if short else '<i>not set</i>'}</b>")
            buttons.append(B(f"✏️ {label}", f"a:se:{key}"))
    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]
    rows.append(to_panel())
    lines += ["", "Tap a setting to change it 👇"]
    await show(update, context, "\n".join(lines), rows)


async def a_backup(update, context):
    text = (f"💾 <b>Backup &amp; Restore</b>\n{LINE}\n"
            "• The bot sends a backup of the whole database to every admin automatically after changes, "
            "and pins the latest one.\n"
            "• If the server disk is ever wiped, the bot restores itself from that pinned backup.\n"
            "• To restore manually: send a backup file here with the caption <code>/restore</code>.\n\n"
            "⚠️ The backup contains balances and stock keys, so keep this chat private.")
    await show(update, context, text, [[B("📤 Send backup now", "a:bks")], to_panel()])


# ----------------------------------------------------------------------------
# Admin panel: guided flows (wizards)
# ----------------------------------------------------------------------------

STEP_ORDER = ["name", "desc", "price", "kind", "content", "cat", "preview"]


def extract_file(msg):
    """(file_id, file_type) for any media a customer can receive, or (None, None)."""
    for attr, ftype in (("animation", "animation"), ("sticker", "sticker"), ("video_note", "video_note"),
                        ("voice", "voice"), ("audio", "audio"), ("video", "video"), ("document", "document")):
        obj = getattr(msg, attr, None)   # animation is checked before document: GIFs carry both
        if obj:
            return obj.file_id, ftype
    photo = getattr(msg, "photo", None)
    if photo:
        return photo[-1].file_id, "photo"
    return None, None


async def items_from_message(bot, msg, text):
    """Stock items from one admin message: text lines, a .txt list, or a single file (caption = its text)."""
    doc = getattr(msg, "document", None)
    if doc and (doc.file_name or "").lower().endswith(".txt"):
        if doc.file_size and doc.file_size > 1_000_000:
            return []
        tg_file = await bot.get_file(doc.file_id)
        raw = bytes(await tg_file.download_as_bytearray()).decode("utf-8", errors="ignore")
        return [{"data": ln.strip()[:1000], "file_id": None, "file_type": None} for ln in raw.splitlines() if ln.strip()][:5000]
    fid, ftype = extract_file(msg)
    if fid:
        return [{"data": text[:1000], "file_id": fid, "file_type": ftype}]
    return [{"data": ln.strip()[:1000], "file_id": None, "file_type": None} for ln in text.splitlines() if ln.strip()][:5000]


def next_step(current):
    nxt = STEP_ORDER[STEP_ORDER.index(current) + 1]
    if nxt == "cat" and not categories_with_counts(active_only=False):
        nxt = "preview"
    return nxt


async def padd_prompt(update, context):
    flow = context.user_data["flow"]
    step, d = flow["step"], flow["d"]
    head = f"➕ <b>Add product</b> — step {STEP_ORDER.index(step) + 1}/7\n{LINE}\n"
    cancel = cancel_row()
    if step == "name":
        await show(update, context, head + "📝 Send the <b>product name</b>.\nExample: <code>Netflix Premium 1 Month</code>", [cancel])
    elif step == "desc":
        await show(update, context, head + "ℹ️ Send a short <b>description</b> (what the customer gets, validity, rules).\nOr tap Skip.",
                   [[B("⏭ Skip", "a:wskip")], cancel])
    elif step == "price":
        await show(update, context, head + "💵 Send the <b>price in rupees</b>.\nExamples: <code>199</code> or <code>49.50</code>", [cancel])
    elif step == "kind":
        await show(update, context, head + "🧩 <b>How is this product delivered?</b>\n\n"
                   "🔁 <b>Same for everyone</b> — you upload ONE thing and every buyer gets the same.\n"
                   "<i>Example: a shared Netflix login, a link, a PDF.</i>\n\n"
                   "🔑 <b>Unique for each buyer</b> — you upload MANY items and each buyer gets a different one.\n"
                   "<i>Example: Prime Video IDs, license keys, personal files.</i>", [
                       [B("🔁 Same for everyone", "a:wk:same")],
                       [B("🔑 Unique for each buyer", "a:wk:unique")],
                       cancel])
    elif step == "content":
        if d["mode"] == "same":
            have = []
            if d.get("content"):
                have.append("📄 text")
            if d.get("file_id"):
                have.append(f"📁 {d['file_type']}")
            status = ("✅ <b>Saved:</b> " + " + ".join(have)) if have else "Nothing added yet."
            rows = ([[B("✅ Done — continue", "a:wdone")]] if have else []) + [cancel]
            await show(update, context, head + "🔁 <b>Same for everyone</b>\nSend what every buyer will receive:\n"
                       "• text or a link\n"
                       "• any file: document, photo, video, audio, voice, GIF, video note or sticker\n"
                       "• a file with a caption delivers both\n\n"
                       "You can send a text <b>and</b> a file, then tap Done.\n\n" + status, rows)
        else:
            n = len(d.get("items", []))
            await show(update, context, head + "🔑 <b>Unique for each buyer</b>\nSend the items one by one. Each item goes to exactly one buyer:\n"
                       "• text — many lines in one message = many items\n"
                       "• a file of any format = one item (its caption becomes the item's text)\n"
                       "• a <b>.txt</b> file = a list, one item per line\n\n"
                       f"📦 Items added so far: <b>{n}</b>\nTap Done when finished (you can also add stock later).",
                       [[B("✅ Done — continue", "a:wdone")], cancel])
    elif step == "cat":
        rows = [[B("🚫 No category", "a:wc:0")]]
        rows += [[B(f"📂 {c['name']}", f"a:wc:{c['id']}")] for c in categories_with_counts(active_only=False)]
        rows.append(cancel)
        await show(update, context, head + "📂 Choose a <b>category</b> for this product.", rows)
    elif step == "preview":
        cat = q("SELECT name FROM categories WHERE id=?", (d.get("cat"),), one=True) if d.get("cat") else None
        if d["mode"] == "unique":
            files = sum(1 for i in d.get("items", []) if i.get("file_id"))
            delivery = f"🔑 Unique for each buyer — {len(d.get('items', []))} item(s)" + (f", {files} file(s)" if files else "")
        else:
            parts = (["📄 text"] if d.get("content") else []) + ([f"📁 {d['file_type']}"] if d.get("file_id") else [])
            delivery = "🔁 Same for everyone — " + " + ".join(parts)
        lines = [
            "👀 <b>Preview</b> — check everything", LINE,
            f"📝 Name: <b>{esc(d['name'])}</b>", f"ℹ️ Description: {esc(d.get('desc')) or '<i>none</i>'}",
            f"💵 Price: <b>{inr(d['price'])}</b>", f"🚚 Delivery: {delivery}",
            f"📂 Category: {esc(cat['name']) if cat else '<i>none</i>'}",
        ]
        await show(update, context, "\n".join(lines), [[B("✅ Publish product", "a:wpub")], cancel])


async def padd_input(update, context, flow, msg, text):
    step, d = flow["step"], flow["d"]
    if step == "name":
        if not text:
            await show(update, context, "⚠️ Please send the name as text.", [cancel_row()])
            return
        d["name"] = text[:100]
    elif step == "desc":
        d["desc"] = text[:500]
    elif step == "price":
        amt = parse_amount(text)
        if not amt or amt > 100_000_000:
            await show(update, context, "⚠️ That is not a valid price. Send a number like <code>199</code>.", [cancel_row()])
            return
        d["price"] = amt
    elif step == "content":
        if d["mode"] == "same":
            fid, ftype = extract_file(msg)
            if fid:
                d["file_id"], d["file_type"] = fid, ftype
                if text and not d.get("content"):
                    d["content"] = text[:3500]   # a caption becomes the text part
            elif text:
                d["content"] = text[:3500]
            else:
                await show(update, context, "⚠️ Send a text or a file.", [cancel_row()])
                return
        else:
            items = await items_from_message(context.bot, msg, text)
            if not items:
                await show(update, context, "⚠️ I could not find any items in that message. Send text lines, a file, or a .txt list.",
                           [[B("✅ Done — continue", "a:wdone")], cancel_row()])
                return
            d.setdefault("items", []).extend(items)
            d["items"] = d["items"][:5000]
        await padd_prompt(update, context)   # stay on this step and show what has been collected
        return
    else:
        return  # steps answered with buttons only
    flow["step"] = next_step(step)
    await padd_prompt(update, context)


async def flow_pedit(update, context, flow, text):
    pid, field = flow["pid"], flow["field"]
    if not get_product(pid):
        context.user_data.pop("flow", None)
        return
    if field == "name":
        if not text:
            await show(update, context, "⚠️ Please send the new name as text.", [cancel_row()])
            return
        run("UPDATE products SET name=? WHERE id=?", (text[:100], pid))
    elif field == "desc":
        run("UPDATE products SET description=? WHERE id=?", ("" if text == "-" else text[:500], pid))
    elif field == "price":
        amt = parse_amount(text)
        if not amt or amt > 100_000_000:
            await show(update, context, "⚠️ That is not a valid price. Send a number like <code>199</code>.", [cancel_row()])
            return
        run("UPDATE products SET price=? WHERE id=?", (amt, pid))
    elif field == "content":
        has_file = bool(get_product(pid)["file_id"])
        if text == "-" and has_file:
            run("UPDATE products SET content=NULL WHERE id=?", (pid,))
        elif not text or text == "-":
            await show(update, context, "⚠️ Please send the new text or link.", [cancel_row()])
            return
        else:
            run("UPDATE products SET content=? WHERE id=?", (text[:3500], pid))
    context.user_data.pop("flow", None)
    await ap_manage(update, context, pid, note="✅ <b>Updated!</b>")


async def admin_flow(update, context):
    flow = context.user_data["flow"]
    msg = update.message
    text = (msg.text or msg.caption or "").strip()
    t = flow["t"]
    uid = update.effective_user.id

    if t == "padd":
        await padd_input(update, context, flow, msg, text)
    elif t == "pedit":
        await flow_pedit(update, context, flow, text)
    elif t == "pstock":
        pid = flow["pid"]
        items = await items_from_message(context.bot, msg, text)
        if not items:
            await show(update, context, "⚠️ I could not find any items. Send text lines, a file, or a .txt list.",
                       [[B("✅ Done", f"a:psdone:{pid}")]])
            return
        run_many("INSERT INTO stock (product_id, data, file_id, file_type) VALUES (?,?,?,?)",
                 [(pid, i["data"] or "", i["file_id"], i["file_type"]) for i in items])
        await show(update, context, f"✅ <b>{len(items)} item(s) added.</b>\nUnsold stock now: <b>{stock_left(pid)}</b>\n\n"
                   "Send more items, or tap Done.", [[B("✅ Done", f"a:psdone:{pid}")]])
    elif t == "pfile":
        fid, ftype = extract_file(msg)
        if not fid:
            await show(update, context, "⚠️ Please send a file (any format).", [cancel_row()])
            return
        run("UPDATE products SET file_id=?, file_type=? WHERE id=?", (fid, ftype, flow["pid"]))
        context.user_data.pop("flow", None)
        await ap_manage(update, context, flow["pid"], note="✅ <b>File saved.</b>")
    elif t == "cat_add":
        if not text:
            return
        cid = run("INSERT INTO categories (name) VALUES (?)", (text[:60],))
        context.user_data.pop("flow", None)
        await ac_manage(update, context, cid, note="✅ <b>Category created.</b>")
    elif t == "cat_ren":
        if not text:
            return
        run("UPDATE categories SET name=? WHERE id=?", (text[:60], flow["cid"]))
        context.user_data.pop("flow", None)
        await ac_manage(update, context, flow["cid"], note="✅ <b>Category renamed.</b>")
    elif t == "ubal":
        amt = parse_amount(text)
        if not amt:
            await show(update, context, "⚠️ Send a valid amount in rupees, for example <code>100</code>.", [cancel_row()])
            return
        delta = amt * flow["sign"]
        new = await asyncio.to_thread(adjust_balance, flow["uid"], delta)
        context.user_data.pop("flow", None)
        if new is None:
            await au_manage(update, context, flow["uid"], note="⚠️ <b>Not possible</b> — the balance cannot go below zero.")
            return
        verb = "added to" if delta > 0 else "deducted from"
        await safe_send(context.bot, flow["uid"], f"💰 <b>{inr(abs(delta))}</b> was {verb} your wallet by the shop.\nNew balance: <b>{inr(new)}</b>",
                        [[B("🏠 Home", "home")]])
        await au_manage(update, context, flow["uid"], note=f"✅ <b>{inr(abs(delta))} {verb} the wallet.</b> New balance {inr(new)}")
    elif t == "udm":
        if not text:
            return
        ok = await safe_send(context.bot, flow["uid"], f"📩 <b>Message from the shop</b>\n{LINE}\n{esc(text)}")
        context.user_data.pop("flow", None)
        await au_manage(update, context, flow["uid"], note="✅ <b>Message sent.</b>" if ok else "⚠️ Could not deliver (user may have blocked the bot).")
    elif t == "usearch":
        key = text.lstrip("@")
        row = (q("SELECT id FROM users WHERE id=?", (int(key),), one=True) if key.isdigit()
               else q("SELECT id FROM users WHERE lower(username)=lower(?)", (key,), one=True))
        context.user_data.pop("flow", None)
        if not row:
            await show(update, context, "😕 No user found with that id or username.", [[B("⬅️ Users", "a:users:0")]])
            return
        await au_manage(update, context, row["id"])
    elif t == "bc":
        if not text:
            return
        flow["t"], flow["text"] = "bc_ok", text
        n = scalar("SELECT COUNT(*) FROM users WHERE banned=0")
        await show(update, context, f"📢 <b>Preview</b>\n{LINE}\n{esc(text)}\n{LINE}\nThis will be sent to <b>{n}</b> user(s).",
                   [[B(f"✅ Send to {n} users", "a:bcgo")], cancel_row()])
    elif t == "set":
        await flow_setting(update, context, flow, text)


async def flow_setting(update, context, flow, text):
    key = flow["key"]
    _, _, label, kind, _ = SETTING[key]
    value = text.strip()
    if kind == "number":
        if not value.isdigit() or int(value) < 1:
            await show(update, context, "⚠️ Send a whole number of rupees (1 or more).", [cancel_row()])
            return
        other = int(get_setting("max_dep" if key == "min_dep" else "min_dep"))
        if (key == "min_dep" and int(value) > other) or (key == "max_dep" and int(value) < other):
            await show(update, context, "⚠️ Minimum deposit cannot be higher than the maximum.", [cancel_row()])
            return
    else:
        if value == "-":
            value = ""
        if key == "upi_id" and value and not re.fullmatch(r"[A-Za-z0-9._\-]{2,}@[A-Za-z0-9]{2,}", value):
            await show(update, context, "⚠️ That does not look like a UPI ID (example: <code>name@okaxis</code>).", [cancel_row()])
            return
        if key in ("shop_name", "welcome") and not value:
            await show(update, context, "⚠️ This cannot be empty.", [cancel_row()])
            return
    set_setting(key, value)
    context.user_data.pop("flow", None)
    await a_settings(update, context, note=f"✅ <b>{esc(label)} updated.</b>")


# ----------------------------------------------------------------------------
# Admin panel: button router
# ----------------------------------------------------------------------------

async def start_flow(update, context, flow, prompt, rows=None):
    context.user_data["flow"] = flow
    await show(update, context, prompt, rows or [cancel_row()])


async def admin_router(update, context, p):
    act = p[0]
    ctx = context.user_data
    uid = update.effective_user.id
    page = int(p[-1]) if len(p) > 1 and p[-1].isdigit() else 0

    if act in ("home", "cancel"):
        ctx.pop("flow", None)
        await admin_home(update, context)

    # ---- products
    elif act == "prods":
        await ap_list(update, context, page)
    elif act == "p":
        await ap_manage(update, context, int(p[1]))
    elif act == "padd":
        ctx["flow"] = {"t": "padd", "step": "name", "d": {}}
        await padd_prompt(update, context)
    elif act == "wskip":
        flow = ctx.get("flow")
        if flow and flow["t"] == "padd" and flow["step"] == "desc":
            flow["d"]["desc"] = ""
            flow["step"] = next_step("desc")
            await padd_prompt(update, context)
    elif act == "wdone":
        flow = ctx.get("flow")
        if flow and flow["t"] == "padd" and flow["step"] == "content":
            d = flow["d"]
            if d["mode"] == "same" and not (d.get("content") or d.get("file_id")):
                await show(update, context, "⚠️ Send the text or file first, then tap Done.", [cancel_row()])
                return
            flow["step"] = next_step("content")
            await padd_prompt(update, context)
    elif act == "wk":
        flow = ctx.get("flow")
        if flow and flow["t"] == "padd":
            mode = p[1]
            flow["d"]["mode"] = mode
            flow["d"]["kind"] = "stock" if mode == "unique" else "static"
            flow["step"] = "content"
            await padd_prompt(update, context)
    elif act == "wc":
        flow = ctx.get("flow")
        if flow and flow["t"] == "padd":
            flow["d"]["cat"] = int(p[1]) or None
            flow["step"] = "preview"
            await padd_prompt(update, context)
    elif act == "wpub":
        flow = ctx.get("flow")
        if flow and flow["t"] == "padd" and flow["step"] == "preview":
            pid = await asyncio.to_thread(create_product, flow["d"])
            ctx.pop("flow", None)
            await ap_manage(update, context, pid, note="🎉 <b>Product published!</b>")
    elif act == "pe":
        pid, field = int(p[1]), p[2]
        label = {"name": "new name", "desc": "new description (send <code>-</code> to remove it)",
                 "price": "new price in rupees", "content": "new text or link"}[field]
        await start_flow(update, context, {"t": "pedit", "pid": pid, "field": field}, f"✏️ Send the <b>{label}</b> for product #{pid}.")
    elif act == "pcat":
        await ap_cat_pick(update, context, int(p[1]))
    elif act == "pcs":
        run("UPDATE products SET category_id=? WHERE id=?", (int(p[2]) or None, int(p[1])))
        await ap_manage(update, context, int(p[1]), note="✅ <b>Category updated.</b>")
    elif act == "ptog":
        run("UPDATE products SET active = 1 - active WHERE id=?", (int(p[1]),))
        await ap_manage(update, context, int(p[1]), note="✅ <b>Visibility changed.</b>")
    elif act == "pdel":
        pid = int(p[1])
        await show(update, context, f"⚠️ <b>Delete product #{pid}?</b>\nCustomers will no longer see it. Past orders stay in history.",
                   [[B("🗑 Yes, delete", f"a:pdely:{pid}")], [B("⬅️ No, go back", f"a:p:{pid}")]])
    elif act == "pdely":
        run("UPDATE products SET deleted=1, active=0 WHERE id=?", (int(p[1]),))
        await ap_list(update, context, 0)
    elif act == "psadd":
        pid = int(p[1])
        await start_flow(update, context, {"t": "pstock", "pid": pid},
                         f"➕ <b>Add stock</b> to product #{pid}\n{LINE}\nSend the items one by one:\n"
                         "• text — many lines = many items\n• a file of any format = one item\n• a <b>.txt</b> file = a list, one item per line\n\n"
                         "Tap Done when finished.", [[B("✅ Done", f"a:psdone:{pid}")]])
    elif act == "psdone":
        ctx.pop("flow", None)
        await ap_manage(update, context, int(p[1]), note="✅ <b>Stock updated.</b>")
    elif act == "psview":
        await ap_stock_view(update, context, int(p[1]))
    elif act == "pclr":
        pid = int(p[1])
        await show(update, context, f"⚠️ <b>Remove all {stock_left(pid)} unsold items</b> of product #{pid}?",
                   [[B("🗑 Yes, clear", f"a:pclry:{pid}")], [B("⬅️ No, go back", f"a:p:{pid}")]])
    elif act == "pclry":
        run("DELETE FROM stock WHERE product_id=? AND sold=0", (int(p[1]),))
        await ap_manage(update, context, int(p[1]), note="✅ <b>Unsold stock cleared.</b>")
    elif act == "pfile":
        pid = int(p[1])
        await start_flow(update, context, {"t": "pfile", "pid": pid},
                         f"📁 Send the <b>file</b> for product #{pid} — any format: document, photo, video, audio, voice, GIF, video note or sticker.")
    elif act == "pfdel":
        pid = int(p[1])
        prod = get_product(pid)
        if prod and prod["content"]:
            run("UPDATE products SET file_id=NULL, file_type=NULL WHERE id=?", (pid,))
            await ap_manage(update, context, pid, note="✅ <b>File removed.</b>")
        else:
            await ap_manage(update, context, pid, note="⚠️ Add a text first — a product needs text or a file.")

    # ---- categories
    elif act == "cats":
        await ac_list(update, context)
    elif act == "cadd":
        await start_flow(update, context, {"t": "cat_add"}, "📂 Send the <b>name</b> of the new category.")
    elif act == "c":
        await ac_manage(update, context, int(p[1]))
    elif act == "cren":
        await start_flow(update, context, {"t": "cat_ren", "cid": int(p[1])}, "✏️ Send the <b>new name</b> for this category.")
    elif act == "cdel":
        cid = int(p[1])
        await show(update, context, "⚠️ <b>Delete this category?</b>\nIts products stay in the shop under “Other products”.",
                   [[B("🗑 Yes, delete", f"a:cdely:{cid}")], [B("⬅️ No, go back", f"a:c:{cid}")]])
    elif act == "cdely":
        run("UPDATE products SET category_id=NULL WHERE category_id=?", (int(p[1]),))
        run("DELETE FROM categories WHERE id=?", (int(p[1]),))
        await ac_list(update, context)

    # ---- deposits
    elif act == "deps":
        await ad_menu(update, context)
    elif act == "dl":
        await ad_list(update, context, p[1], int(p[2]) if len(p) > 2 else 0)
    elif act == "dv":
        await send_deposit_card(context.bot, uid, int(p[1]))

    # ---- users
    elif act == "users":
        await au_list(update, context, page)
    elif act == "u":
        await au_manage(update, context, int(p[1]))
    elif act == "usearch":
        await start_flow(update, context, {"t": "usearch"}, "🔎 Send the user's <b>Telegram id</b> or <b>@username</b>.")
    elif act == "ubal":
        sign = 1 if p[2] == "add" else -1
        await start_flow(update, context, {"t": "ubal", "uid": int(p[1]), "sign": sign},
                         f"{'➕ Add to' if sign > 0 else '➖ Deduct from'} wallet\n{LINE}\nSend the amount in rupees.")
    elif act == "uban":
        target = int(p[1])
        if target in ADMIN_IDS:
            await au_manage(update, context, target, note="⚠️ Admins cannot be banned.")
        else:
            run("UPDATE users SET banned = 1 - banned WHERE id=?", (target,))
            await au_manage(update, context, target, note="✅ <b>Status changed.</b>")
    elif act == "udm":
        await start_flow(update, context, {"t": "udm", "uid": int(p[1])}, "✉️ Send the <b>message</b> for this user.")
    elif act == "uord":
        await ao_list(update, context, int(p[2]) if len(p) > 2 else 0, uid=int(p[1]))

    # ---- orders
    elif act == "orders":
        await ao_list(update, context, page)
    elif act == "o":
        await ao_view(update, context, int(p[1]))
    elif act == "ref":
        oid = int(p[1])
        await show(update, context, f"⚠️ <b>Refund order #{oid}?</b>\nThe paid amount goes back to the customer's wallet. "
                   "The delivered item is NOT taken back.", [[B("↩️ Yes, refund", f"a:refy:{oid}")], [B("⬅️ No, go back", f"a:o:{oid}")]])
    elif act == "refy":
        res = await asyncio.to_thread(refund_order, int(p[1]))
        if not res:
            await ao_view(update, context, int(p[1]), note="⚠️ Already refunded.")
        else:
            o, bal = res
            await safe_send(context.bot, o["user_id"], f"↩️ <b>Order #{o['id']} was refunded.</b>\n{inr(o['price'])} was added to your wallet.\n"
                            f"New balance: <b>{inr(bal)}</b>", [[B("🏠 Home", "home")]])
            await ao_view(update, context, o["id"], note=f"✅ <b>Refunded {inr(o['price'])}.</b>")

    # ---- broadcast / stats / settings / backup
    elif act == "bc":
        await start_flow(update, context, {"t": "bc"}, f"📢 <b>Broadcast</b>\n{LINE}\nSend the message you want to deliver to <b>all users</b>.")
    elif act == "bcgo":
        flow = ctx.get("flow")
        if flow and flow["t"] == "bc_ok":
            ctx.pop("flow", None)
            users = q("SELECT id FROM users WHERE banned=0")
            await show(update, context, f"📤 Sending to {len(users)} users… please wait.")
            sent = failed = 0
            for u in users:
                ok = await safe_send(context.bot, u["id"], f"📢 <b>{esc(get_setting('shop_name'))}</b>\n{LINE}\n{esc(flow['text'])}")
                sent += ok
                failed += not ok
                await asyncio.sleep(0.05)
            await safe_send(context.bot, uid, f"📢 <b>Broadcast finished</b>\n✅ Delivered: {sent}\n❌ Failed: {failed}", [to_panel()])
    elif act == "stats":
        await a_stats(update, context)
    elif act == "set":
        ctx.pop("flow", None)
        await a_settings(update, context)
    elif act == "se":
        key = p[1]
        if key not in SETTING:
            return
        _, emoji, label, kind, _ = SETTING[key]
        if kind == "toggle":
            set_setting(key, "0" if get_setting(key) == "1" else "1")
            await a_settings(update, context, note=f"✅ <b>{esc(label)} changed.</b>")
        else:
            cur = get_setting(key)
            hint = "Send a whole number of rupees." if kind == "number" else "Send the new value. Send <code>-</code> to clear it."
            await start_flow(update, context, {"t": "set", "key": key},
                             f"{emoji} <b>{esc(label)}</b>\n{LINE}\nCurrent: <b>{esc(cur) or 'not set'}</b>\n\n{hint}")
    elif act == "bk":
        await a_backup(update, context)
    elif act == "bks":
        await show(update, context, "📤 Sending the backup to this chat…")
        await send_backup(context.bot, targets=[uid], note="Manual backup")


async def review_callback(update, context, parts):
    qy = update.callback_query
    admin = update.effective_user
    approve = parts[0] == "ok"
    res = await asyncio.to_thread(review_deposit, int(parts[1]), admin.id, approve)
    try:
        await qy.edit_message_reply_markup(reply_markup=None)
    except BadRequest:
        pass
    if not res:
        await safe_send(context.bot, admin.id, f"ℹ️ Deposit #{parts[1]} was already processed (or not found).")
        return
    d, bal = res
    if approve:
        await safe_send(context.bot, d["user_id"],
                        f"✅ <b>Deposit approved!</b>\n{inr(d['amount'])} was added to your wallet.\n💰 New balance: <b>{inr(bal)}</b>",
                        [[B("🛍 Shop now", "shop"), B("🏠 Home", "home")]])
        await safe_send(context.bot, admin.id, f"✅ Deposit #{d['id']} approved · {inr(d['amount'])}", [[B("💳 Deposits", "a:deps")]])
    else:
        await safe_send(context.bot, d["user_id"],
                        f"❌ <b>Deposit rejected</b>\nDeposit #{d['id']} ({inr(d['amount'])}) could not be verified.\n"
                        "If you believe this is a mistake, contact support with your payment proof.",
                        [[B("🆘 Support", "support")]])
        await safe_send(context.bot, admin.id, f"❌ Deposit #{d['id']} rejected.", [[B("💳 Deposits", "a:deps")]])


# ----------------------------------------------------------------------------
# Telegram entry points
# ----------------------------------------------------------------------------

async def on_button(update, context):
    qy = update.callback_query
    await qy.answer()
    parts = (qy.data or "").split(":")
    uid = qy.from_user.id
    try:
        if parts[0] == "a":
            if is_admin(uid):
                await admin_router(update, context, parts[1:])
        elif parts[0] in ("ok", "no"):
            if is_admin(uid):
                await review_callback(update, context, parts)
        else:
            await user_router(update, context, parts)
    except Exception:
        log.exception("Button handler failed for %s", qy.data)
        await safe_send(context.bot, uid, "⚠️ Something went wrong. Please try again.", [[B("🏠 Home", "home")]])


async def on_message(update, context):
    msg = update.message
    user = update.effective_user
    if not msg or not user:
        return
    try:
        if is_admin(user.id) and context.user_data.get("flow"):
            await admin_flow(update, context)
            return
        if context.user_data.get("await_amount"):
            amt = parse_amount(msg.text or "")
            if amt is None:
                await msg.reply_text("⚠️ Please send a number, for example <code>250</code>")
                return
            if not min_dep() <= amt <= max_dep():
                await msg.reply_text(f"⚠️ Amount must be between <b>{inr(min_dep())}</b> (minimum) and <b>{inr(max_dep())}</b>.")
                return
            context.user_data.pop("await_amount", None)
            await start_deposit(update, context, user, amt)
            return
        await on_proof(update, context)
    except Exception:
        log.exception("Message handler failed")
        await safe_send(context.bot, user.id, "⚠️ Something went wrong. Please try again.", [[B("🏠 Home", "home")]])


async def cmd_start(update, context):
    context.user_data.pop("flow", None)
    context.user_data.pop("await_amount", None)
    await page_home(update, context)


async def cmd_help(update, context):
    await page_support(update, context)


async def cmd_cancel(update, context):
    context.user_data.pop("flow", None)
    context.user_data.pop("await_amount", None)
    await safe_send(context.bot, update.effective_user.id, "🚫 Cancelled.", home_rows(update.effective_user.id))


async def cmd_admin(update, context):
    if is_admin(update.effective_user.id):
        context.user_data.pop("flow", None)
        await admin_home(update, context)


async def cmd_backup(update, context):
    if is_admin(update.effective_user.id):
        await send_backup(context.bot, targets=[update.effective_user.id], note="Manual backup")


async def restore_cmd(update, context):
    if not is_admin(update.effective_user.id):
        return
    doc = update.message.document
    if doc.file_size and doc.file_size > 20 * 1024 * 1024:
        await update.message.reply_text("⚠️ That file is too large.")
        return
    tmp = DB_PATH + ".upload"
    tg_file = await context.bot.get_file(doc.file_id)
    await tg_file.download_to_drive(tmp)
    if not valid_db(tmp):
        os.remove(tmp)
        await update.message.reply_text("⚠️ That file is not a valid shop database. Nothing was changed.")
        return
    if os.path.exists(DB_PATH):
        shutil.copy(DB_PATH, DB_PATH + ".before-restore")
    os.replace(tmp, DB_PATH)
    init_db()  # bring an older backup up to the current structure
    await update.message.reply_text("✅ <b>Database restored</b> from the file you sent.", reply_markup=InlineKeyboardMarkup(home_rows(update.effective_user.id)))


async def on_error(update, context):
    log.error("Unhandled error", exc_info=context.error)


async def post_init(app):
    global _LOOP, _BOT
    _LOOP, _BOT = asyncio.get_running_loop(), app.bot
    os.makedirs(os.path.dirname(os.path.abspath(DB_PATH)), exist_ok=True)
    await restore_if_missing(app.bot)
    init_db()
    public = [BotCommand("start", "Open the shop"), BotCommand("help", "Support"), BotCommand("cancel", "Cancel what you are doing")]
    try:
        await app.bot.set_my_commands(public)
    except TelegramError:
        pass
    for admin in ADMIN_IDS:  # the /admin entry appears only in the admins' own command menu
        try:
            await app.bot.set_my_commands(public + [BotCommand("admin", "Open the admin panel")], scope=BotCommandScopeChat(admin))
        except TelegramError:
            pass
    if not ADMIN_IDS:
        log.warning("ADMIN_IDS is empty: nobody can open the admin panel.")


def main():
    app = Application.builder().token(BOT_TOKEN).defaults(Defaults(parse_mode=ParseMode.HTML)).post_init(post_init).build()

    app.add_handler(TypeHandler(Update, gate), group=-1)
    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/restore"), restore_cmd))
    app.add_handler(CommandHandler("start", cmd_start))
    app.add_handler(CommandHandler("admin", cmd_admin))
    app.add_handler(CommandHandler("backup", cmd_backup))
    app.add_handler(CommandHandler("cancel", cmd_cancel))
    app.add_handler(CommandHandler("help", cmd_help))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(
        ~filters.COMMAND & (filters.TEXT | filters.PHOTO | filters.Document.ALL | filters.VIDEO | filters.AUDIO
                            | filters.VOICE | filters.VIDEO_NOTE | filters.ANIMATION | filters.Sticker.ALL), on_message))
    app.add_error_handler(on_error)

    if WEBHOOK_URL:
        if not re.fullmatch(r"[A-Za-z0-9_-]{16,256}", WEBHOOK_SECRET):
            raise SystemExit("Set WEBHOOK_SECRET (16+ letters/digits/_/-) when WEBHOOK_URL is used.")
        log.info("Bot running in webhook mode on port %s", PORT)
        app.run_webhook(
            listen="0.0.0.0", port=PORT, url_path=WEBHOOK_SECRET,
            webhook_url=f"{WEBHOOK_URL.rstrip('/')}/{WEBHOOK_SECRET}", secret_token=WEBHOOK_SECRET,
        )
    else:
        log.info("Bot running in polling mode.")
        app.run_polling()


if __name__ == "__main__":
    main()
