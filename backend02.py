"""
OneGov India — Single-File FastAPI + SQLite Backend
===================================================
Drop this file next to `demo02-mxof6o.html` and run:

    pip install fastapi uvicorn pydantic python-multipart
    python3 onegov_backend.py

Then open:
    - Interactive API Docs (Swagger UI): http://localhost:8000/docs
    - Health Check:                      http://localhost:8000/api/health
    - Prototype Preview:                 http://localhost:8000/

Demo Accounts:
    - Citizen (#IND-7821): aarav.sharma@onegov.in / citizen123
    - Officer (#OFF-1042): k.rao@onegov.in        / officer123
"""
from __future__ import annotations

import ast
import base64
import hashlib
import hmac
import json
import operator
import os
import re
import secrets
import sqlite3
import time
from contextlib import asynccontextmanager, contextmanager
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterator, Literal, Optional

import uvicorn
from fastapi import Depends, FastAPI, File, Header, HTTPException, Query, UploadFile, status
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, JSONResponse
from pydantic import BaseModel, Field

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------
BASE_DIR = Path(__file__).resolve().parent
DEMO_HTML_PATH = Path(os.getenv("ONEGOV_DEMO_HTML", str(BASE_DIR / "demo02.html")))
DB_PATH = Path(os.getenv("ONEGOV_DB_PATH", str(BASE_DIR / "onegov.db")))
UPLOAD_DIR = Path(os.getenv("ONEGOV_UPLOAD_DIR", str(BASE_DIR / "uploads")))
UPLOAD_DIR.mkdir(parents=True, exist_ok=True)

SECRET_KEY = os.getenv("ONEGOV_SECRET_KEY", "onegov-india-dev-secret-change-in-production")
TOKEN_TTL_SECONDS = int(os.getenv("ONEGOV_TOKEN_TTL_SECONDS", str(7 * 24 * 3600)))
MAX_UPLOAD_BYTES = int(os.getenv("ONEGOV_MAX_UPLOAD_BYTES", str(10 * 1024 * 1024)))
ALLOWED_UPLOAD_EXTENSIONS = {".pdf", ".png", ".jpg", ".jpeg", ".webp", ".txt", ".csv", ".doc", ".docx"}
ALLOWED_ORIGINS = [o.strip() for o in os.getenv("ONEGOV_CORS_ORIGINS", "*").split(",") if o.strip()]

SERVICE_DEFAULTS = {
    "sla": "24h SLA",
    "slaSeconds": 86400,
    "helpline": "1915",
    "stats": {"avg": "6.4 hrs", "online": "96%", "centers": "1,240"},
    "workflow": [
        "Submit request with reference ID & supporting proof",
        "Automated department verification & AI triage",
        "Assigned officer action under live SLA timer",
        "Digital resolution or instant L2 appellate escalation",
    ],
}

PORTAL_LABELS = {
    "en": {"central": "Central Govt", "state": "State Govt"},
    "hi": {"central": "केंद्र सरकार", "state": "राज्य सरकार"},
    "te": {"central": "కేంద్ర ప్రభుత్వం", "state": "రాష్ట్ర ప్రభుత్వం"},
    "ta": {"central": "மத்திய அரசு", "state": "மாநில அரசு"},
}

# ---------------------------------------------------------------------------
# Security helpers (PBKDF2 + HMAC-signed bearer tokens, stdlib only)
# ---------------------------------------------------------------------------
def hash_password(password: str, salt: Optional[str] = None) -> str:
    actual_salt = salt or secrets.token_hex(16)
    dk = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), actual_salt.encode("utf-8"), 100_000)
    return f"{actual_salt}${dk.hex()}"


def verify_password(password: str, stored_hash: str) -> bool:
    try:
        salt, digest_hex = stored_hash.split("$", 1)
    except ValueError:
        return False
    return hmac.compare_digest(hash_password(password, salt), f"{salt}${digest_hex}")


def _b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _b64url_decode(text: str) -> bytes:
    return base64.urlsafe_b64decode(text + "=" * (-len(text) % 4))


def create_token(user_id: str, role: str) -> str:
    payload = {"sub": user_id, "role": role, "exp": int(time.time()) + TOKEN_TTL_SECONDS}
    payload_b64 = _b64url_encode(json.dumps(payload, separators=(",", ":")).encode("utf-8"))
    sig = hmac.new(SECRET_KEY.encode("utf-8"), payload_b64.encode("ascii"), hashlib.sha256).digest()
    return f"{payload_b64}.{_b64url_encode(sig)}"


def decode_token(token: str) -> dict:
    try:
        payload_b64, sig_b64 = token.split(".", 1)
    except ValueError as exc:
        raise HTTPException(status_code=401, detail="Invalid token format") from exc
    expected = hmac.new(SECRET_KEY.encode("utf-8"), payload_b64.encode("ascii"), hashlib.sha256).digest()
    if not hmac.compare_digest(expected, _b64url_decode(sig_b64)):
        raise HTTPException(status_code=401, detail="Invalid token signature")
    try:
        payload = json.loads(_b64url_decode(payload_b64).decode("utf-8"))
    except (ValueError, json.JSONDecodeError) as exc:
        raise HTTPException(status_code=401, detail="Malformed token payload") from exc
    if int(payload.get("exp", 0)) < int(time.time()):
        raise HTTPException(status_code=401, detail="Token expired")
    return payload


def optional_token(authorization: Optional[str] = Header(default=None)) -> Optional[dict]:
    if not authorization:
        return None
    parts = authorization.split(" ", 1)
    if len(parts) != 2 or parts[0].lower() != "bearer":
        return None
    return decode_token(parts[1].strip())


# ---------------------------------------------------------------------------
# Pure-Python extractor for demo02-mxof6o.html seed data
# ---------------------------------------------------------------------------
_SAFE_OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}


def _safe_eval_int(expr: str) -> int:
    def _eval(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return int(node.value)
        if isinstance(node, ast.BinOp) and type(node.op) in _SAFE_OPS:
            return int(_SAFE_OPS[type(node.op)](_eval(node.left), _eval(node.right)))
        raise ValueError(f"Unsupported expression: {expr}")

    return _eval(ast.parse(expr, mode="eval").body)


def _strip_call_wrapper(text: str, fn_name: str) -> str:
    """Replace fn_name({...}) with {...} using balanced parenthesis matching."""
    pattern = re.compile(rf"\b{fn_name}\s*\(")
    while True:
        m = pattern.search(text)
        if not m:
            break
        start = m.start()
        open_idx = m.end() - 1
        depth = 0
        i = open_idx
        in_str = False
        while i < len(text):
            ch = text[i]
            if ch == '"':
                in_str = not in_str
            elif ch == "\\" and in_str:
                i += 1
            elif not in_str:
                if ch == "(":
                    depth += 1
                elif ch == ")":
                    depth -= 1
                    if depth == 0:
                        text = text[:start] + text[open_idx + 1 : i] + text[i + 1 :]
                        break
            i += 1
        else:
            break
    return text


def _js_to_json(src: str) -> str:
    out: list[str] = []
    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        if ch in ("'", '"'):
            quote = ch
            i += 1
            buf: list[str] = []
            while i < n:
                c = src[i]
                if c == "\\":
                    nxt = src[i + 1] if i + 1 < n else ""
                    if nxt == "'":
                        buf.append("'")
                    elif nxt in ('"', "\\", "/", "b", "f", "n", "r", "t"):
                        buf.append("\\" + nxt)
                    elif nxt == "u":
                        buf.append("\\u" + src[i + 2 : i + 6])
                        i += 4
                    else:
                        buf.append(nxt)
                    i += 2
                    continue
                if c == quote:
                    i += 1
                    break
                if c == '"':
                    buf.append('\\"')
                elif c == "\n":
                    buf.append("\\n")
                elif c != "\r":
                    buf.append(c)
                i += 1
            out.append('"' + "".join(buf) + '"')
        elif ch == "/" and i + 1 < n and src[i + 1] == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                i += 1
            i += 2
        else:
            out.append(ch)
            i += 1

    text = "".join(out)
    text = _strip_call_wrapper(text, "makeSvc")
    text = re.sub(
        r"\bnow\s*\+\s*\(([^)]+)\)\s*\*\s*1000",
        lambda m: str(_safe_eval_int(m.group(1)) * 1000),
        text,
    )

    res: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text[i] == '"':
            res.append(text[i])
            i += 1
            while i < n:
                res.append(text[i])
                if text[i] == "\\" and i + 1 < n:
                    i += 1
                    res.append(text[i])
                elif text[i] == '"':
                    i += 1
                    break
                i += 1
        elif text[i].isalpha() or text[i] in "_$":
            j = i
            while j < n and (text[j].isalnum() or text[j] in "_$"):
                j += 1
            word = text[i:j]
            k = j
            while k < n and text[k].isspace():
                k += 1
            res.append(f'"{word}"' if k < n and text[k] == ":" and word not in ("true", "false", "null") else word)
            i = j
        else:
            res.append(text[i])
            i += 1

    text = re.sub(r",\s*([}\]])", r"\1", "".join(res))
    return text.strip().rstrip(";").strip()


def load_seed_from_html(html_path: Path) -> dict[str, Any]:
    html = html_path.read_text(encoding="utf-8")

    def between(start: str, end: str) -> str:
        i = html.index(start) + len(start)
        j = html.index(end, i)
        return html[i:j]

    def parse(start: str, end: str) -> Any:
        return json.loads(_js_to_json(between(start, end)))

    raw_svcs = parse("const SERVICES =", "const STATES =")
    services = [{**SERVICE_DEFAULTS, **s} for s in raw_svcs]
    sb = between("const state = {", "const CATS =")
    ni = sb.index("notifications: [") + len("notifications: ")
    ti = sb.index("tickets: [")
    notifs = json.loads(_js_to_json(sb[ni:ti].strip().rstrip(",")))
    tk_raw = sb[ti + len("tickets: ") :].strip()
    tickets = json.loads(_js_to_json(tk_raw[: tk_raw.rfind("}")].strip()))
    for tk in tickets:
        tk["deadline_offset_seconds"] = round(tk.pop("deadline", 86400000) / 1000)

    return {
        "services": services,
        "states": parse("const STATES =", "const SCHEMES ="),
        "schemes": parse("const SCHEMES =", "const JOBS ="),
        "jobs": parse("const JOBS =", "const now = Date.now();"),
        "categories": parse("const CATS =", "const esc ="),
        "languages": parse("const LANGS =", "const I18N ="),
        "svc_i18n": parse("const SVC_I18N =", "const t ="),
        "agent_i18n": parse("const AGENT_I18N =", "const at ="),
        "svc_keywords": parse("const SVC_KEYWORDS =", "function matchServicesForQuery"),
        "notifications": notifs,
        "tickets": tickets,
    }


# ---------------------------------------------------------------------------
# Database (SQLite + idempotent seeding)
# ---------------------------------------------------------------------------
AGENT_I18N: dict[str, dict[str, str]] = {}


def _connect() -> sqlite3.Connection:
    conn = sqlite3.connect(str(DB_PATH), check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON;")
    conn.execute("PRAGMA journal_mode = WAL;")
    return conn


@contextmanager
def get_db() -> Iterator[sqlite3.Connection]:
    conn = _connect()
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def init_db() -> None:
    global AGENT_I18N
    with get_db() as conn:
        conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS users (
                id TEXT PRIMARY KEY,
                name TEXT NOT NULL,
                email TEXT UNIQUE NOT NULL,
                password_hash TEXT NOT NULL,
                role TEXT NOT NULL CHECK (role IN ('citizen', 'officer')),
                citizen_code TEXT NOT NULL,
                verified_badge TEXT DEFAULT 'DigiLocker Verified',
                department TEXT DEFAULT '',
                preferred_state TEXT NOT NULL DEFAULT 'Karnataka',
                preferred_lang TEXT NOT NULL DEFAULT 'en',
                created_at INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS states (name TEXT PRIMARY KEY);
            CREATE TABLE IF NOT EXISTS categories (id TEXT PRIMARY KEY, label TEXT NOT NULL, sort_order INTEGER DEFAULT 0);
            CREATE TABLE IF NOT EXISTS languages (code TEXT PRIMARY KEY, short TEXT NOT NULL, label TEXT NOT NULL, native TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS services (
                id TEXT PRIMARY KEY,
                portal TEXT NOT NULL CHECK (portal IN ('central', 'state')),
                title TEXT NOT NULL,
                ministry TEXT NOT NULL,
                icon TEXT NOT NULL,
                sla TEXT NOT NULL,
                sla_seconds INTEGER NOT NULL,
                helpline TEXT NOT NULL,
                cat TEXT NOT NULL,
                summary TEXT NOT NULL,
                actions_json TEXT NOT NULL,
                lookup_label TEXT NOT NULL,
                lookup_placeholder TEXT NOT NULL,
                sample_ref TEXT NOT NULL,
                sample_status_json TEXT NOT NULL,
                docs_json TEXT NOT NULL,
                ai_tip TEXT NOT NULL,
                stats_json TEXT NOT NULL,
                workflow_json TEXT NOT NULL,
                keywords_json TEXT NOT NULL DEFAULT '[]',
                i18n_titles_json TEXT NOT NULL DEFAULT '{}'
            );
            CREATE TABLE IF NOT EXISTS schemes (
                id TEXT PRIMARY KEY, level TEXT NOT NULL, svc_id TEXT NOT NULL,
                title TEXT NOT NULL, ministry TEXT NOT NULL, benefit TEXT NOT NULL,
                target_group TEXT NOT NULL, status TEXT NOT NULL, description TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS jobs (
                id TEXT PRIMARY KEY, level TEXT NOT NULL, board TEXT NOT NULL,
                title TEXT NOT NULL, posts TEXT NOT NULL, deadline TEXT NOT NULL,
                qualification TEXT NOT NULL, status TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS tickets (
                id TEXT PRIMARY KEY, portal TEXT NOT NULL, svc_id TEXT NOT NULL, cat TEXT NOT NULL,
                title TEXT NOT NULL, badge TEXT NOT NULL, scope TEXT NOT NULL, priority TEXT NOT NULL,
                dept TEXT NOT NULL, state_name TEXT NOT NULL, sla_label TEXT NOT NULL,
                deadline_ms INTEGER NOT NULL, created_label TEXT NOT NULL, created_at INTEGER NOT NULL,
                status TEXT NOT NULL, mediation TEXT NOT NULL, escalated INTEGER NOT NULL DEFAULT 0,
                ref_no TEXT DEFAULT '', citizen_json TEXT NOT NULL, official_json TEXT NOT NULL,
                other_json TEXT NOT NULL, user_id TEXT
            );
            CREATE TABLE IF NOT EXISTS ticket_messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT, ticket_id TEXT NOT NULL,
                msg_type TEXT NOT NULL, sender TEXT NOT NULL, time_label TEXT NOT NULL,
                text TEXT NOT NULL, file_label TEXT, created_at INTEGER NOT NULL,
                FOREIGN KEY (ticket_id) REFERENCES tickets(id) ON DELETE CASCADE
            );
            CREATE TABLE IF NOT EXISTS attachments (
                id TEXT PRIMARY KEY, ticket_id TEXT NOT NULL, original_filename TEXT NOT NULL,
                stored_filename TEXT NOT NULL, content_type TEXT, size_bytes INTEGER NOT NULL,
                uploaded_by TEXT NOT NULL, created_at INTEGER NOT NULL,
                FOREIGN KEY (ticket_id) REFERENCES tickets(id) ON DELETE CASCADE
            );
            CREATE TABLE IF NOT EXISTS notifications (
                id TEXT PRIMARY KEY, user_id TEXT, text TEXT NOT NULL, time_label TEXT NOT NULL,
                unread INTEGER NOT NULL DEFAULT 1, ticket_id TEXT, created_at INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS agent_messages (
                id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT NOT NULL, role TEXT NOT NULL,
                time_label TEXT NOT NULL, text TEXT NOT NULL, matched INTEGER, svc_id TEXT,
                related_ids_json TEXT, ticket_id TEXT, query TEXT, created_at INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS doc_checklist_state (
                user_id TEXT NOT NULL, svc_id TEXT NOT NULL, doc_index INTEGER NOT NULL,
                checked INTEGER NOT NULL DEFAULT 0, PRIMARY KEY (user_id, svc_id, doc_index)
            );
            CREATE TABLE IF NOT EXISTS reference_records (
                svc_id TEXT NOT NULL, ref_no TEXT NOT NULL, stage TEXT NOT NULL,
                detail TEXT NOT NULL, pct INTEGER NOT NULL, updated_at INTEGER NOT NULL,
                PRIMARY KEY (svc_id, ref_no)
            );
            """
        )

        if not DEMO_HTML_PATH.exists():
            raise FileNotFoundError(
                f"Could not find {DEMO_HTML_PATH}. Place demo02-mxof6o.html next to onegov_backend.py "
                "or set ONEGOV_DEMO_HTML=/path/to/demo02-mxof6o.html"
            )
        seed = load_seed_from_html(DEMO_HTML_PATH)
        AGENT_I18N = seed.get("agent_i18n", {})

        if conn.execute("SELECT COUNT(*) AS c FROM services").fetchone()["c"] > 0:
            return

        now_s = int(time.time())
        now_ms = now_s * 1000
        conn.executemany(
            """INSERT OR IGNORE INTO users
               (id, name, email, password_hash, role, citizen_code, verified_badge, department, preferred_state, preferred_lang, created_at)
               VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)""",
            [
                ("u-citizen-7821", "Aarav Sharma", "aarav.sharma@onegov.in", hash_password("citizen123"), "citizen", "#IND-7821", "DigiLocker Verified", "", "Karnataka", "en", now_s),
                ("u-officer-kra", "K. Rao", "k.rao@onegov.in", hash_password("officer123"), "officer", "#OFF-1042", "Govt Nodal Officer", "State Revenue & Land Records Dept", "Karnataka", "en", now_s),
            ],
        )
        conn.executemany("INSERT OR IGNORE INTO states (name) VALUES (?)", [(s,) for s in seed["states"]])
        conn.executemany("INSERT OR IGNORE INTO categories (id, label, sort_order) VALUES (?, ?, ?)", [(c["id"], c["label"], i) for i, c in enumerate(seed["categories"])])
        conn.executemany("INSERT OR IGNORE INTO languages (code, short, label, native) VALUES (?, ?, ?, ?)", [(l["code"], l["short"], l["label"], l["native"]) for l in seed["languages"]])

        svc_i18n, svc_kws = seed.get("svc_i18n", {}), seed.get("svc_keywords", {})
        for svc in seed["services"]:
            titles = {lg: svc_i18n.get(lg, {}).get(svc["id"], svc["title"]) for lg in ("en", "hi", "te", "ta")}
            conn.execute(
                """INSERT OR IGNORE INTO services VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (
                    svc["id"], svc["portal"], svc["title"], svc["ministry"], svc["icon"],
                    svc["sla"], int(svc["slaSeconds"]), svc["helpline"], svc["cat"], svc["summary"],
                    json.dumps(svc["actions"], ensure_ascii=False), svc["lookupLabel"],
                    svc["lookupPlaceholder"], svc["sampleRef"],
                    json.dumps(svc["sampleStatus"], ensure_ascii=False),
                    json.dumps(svc["docs"], ensure_ascii=False), svc["aiTip"],
                    json.dumps(svc["stats"], ensure_ascii=False),
                    json.dumps(svc["workflow"], ensure_ascii=False),
                    json.dumps(svc_kws.get(svc["id"], []), ensure_ascii=False),
                    json.dumps(titles, ensure_ascii=False),
                ),
            )
            st = svc["sampleStatus"]
            conn.execute(
                "INSERT OR IGNORE INTO reference_records VALUES (?,?,?,?,?,?)",
                (svc["id"], svc["sampleRef"], st["stage"], st["detail"], int(st["pct"]), now_s),
            )

        conn.executemany(
            "INSERT OR IGNORE INTO schemes VALUES (?,?,?,?,?,?,?,?,?)",
            [(s["id"], s["level"], s["svcId"], s["title"], s["ministry"], s["benefit"], s["group"], s["status"], s["desc"]) for s in seed["schemes"]],
        )
        conn.executemany(
            "INSERT OR IGNORE INTO jobs VALUES (?,?,?,?,?,?,?,?)",
            [(j["id"], j["level"], j["board"], j["title"], j["posts"], j["deadline"], j["qual"], j["status"]) for j in seed["jobs"]],
        )
        for tk in seed["tickets"]:
            conn.execute(
                "INSERT OR IGNORE INTO tickets VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (
                    tk["id"], tk["portal"], tk["svcId"], tk["cat"], tk["title"], tk["badge"],
                    tk["scope"], tk["priority"], tk["dept"], tk["state"], tk["slaLabel"],
                    now_ms + int(tk["deadline_offset_seconds"]) * 1000, tk["created"], now_s,
                    tk["status"], tk["mediation"], 1 if tk.get("escalated") else 0, tk.get("refNo", ""),
                    json.dumps(tk["citizen"], ensure_ascii=False),
                    json.dumps(tk["official"], ensure_ascii=False),
                    json.dumps(tk["other"], ensure_ascii=False), "u-citizen-7821",
                ),
            )
            for idx, m in enumerate(tk.get("messages", [])):
                conn.execute(
                    "INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)",
                    (tk["id"], m["type"], m["sender"], m["time"], m["text"], m.get("file"), now_s + idx),
                )
        for n in seed["notifications"]:
            conn.execute(
                "INSERT OR IGNORE INTO notifications VALUES (?,?,?,?,?,?,?)",
                (n["id"], "u-citizen-7821", n["text"], n["time"], 1 if n.get("unread") else 0, n.get("ticketId"), now_s),
            )


# ---------------------------------------------------------------------------
# Serializers & helpers
# ---------------------------------------------------------------------------
def hm_now() -> str:
    return datetime.now().strftime("%H:%M")


def public_user(r) -> dict:
    return {
        "id": r["id"], "name": r["name"], "email": r["email"], "role": r["role"],
        "citizenCode": r["citizen_code"], "verifiedBadge": r["verified_badge"],
        "department": r["department"], "preferredState": r["preferred_state"],
        "preferredLang": r["preferred_lang"],
    }


def resolve_user(conn, payload: Optional[dict]):
    if payload:
        row = conn.execute("SELECT * FROM users WHERE id = ?", (payload["sub"],)).fetchone()
        if row:
            return row
    return conn.execute("SELECT * FROM users WHERE id = 'u-citizen-7821'").fetchone()


def compute_sla(deadline_ms: int) -> dict:
    diff_s = int((deadline_ms - time.time() * 1000) / 1000)
    if diff_s <= 0:
        return {"remainingSeconds": 0, "state": "breached", "label": "SLA Breached — Escalated", "text": "00:00:00"}
    h, m, s = diff_s // 3600, (diff_s % 3600) // 60, diff_s % 60
    st = "urgent" if diff_s <= 180 else "warning" if diff_s <= 3600 else "ok"
    return {"remainingSeconds": diff_s, "state": st, "label": "Urgent SLA" if st == "urgent" else "SLA Active", "text": f"{h:02d}:{m:02d}:{s:02d}"}


def serialize_service(r, lang: str = "en") -> dict:
    titles = json.loads(r["i18n_titles_json"])
    return {
        "id": r["id"], "portal": r["portal"], "title": titles.get(lang, r["title"]),
        "defaultTitle": r["title"], "i18nTitles": titles, "ministry": r["ministry"],
        "icon": r["icon"], "sla": r["sla"], "slaSeconds": r["sla_seconds"],
        "helpline": r["helpline"], "cat": r["cat"], "summary": r["summary"],
        "actions": json.loads(r["actions_json"]), "lookupLabel": r["lookup_label"],
        "lookupPlaceholder": r["lookup_placeholder"], "sampleRef": r["sample_ref"],
        "sampleStatus": json.loads(r["sample_status_json"]), "docs": json.loads(r["docs_json"]),
        "aiTip": r["ai_tip"], "stats": json.loads(r["stats_json"]), "workflow": json.loads(r["workflow_json"]),
    }


def serialize_ticket(r, msgs=None, atts=None) -> dict:
    d = {
        "id": r["id"], "portal": r["portal"], "svcId": r["svc_id"], "cat": r["cat"],
        "title": r["title"], "badge": r["badge"], "scope": r["scope"], "priority": r["priority"],
        "dept": r["dept"], "state": r["state_name"], "slaLabel": r["sla_label"],
        "deadline": r["deadline_ms"], "sla": compute_sla(r["deadline_ms"]), "created": r["created_label"],
        "status": r["status"], "mediation": r["mediation"], "escalated": bool(r["escalated"]),
        "refNo": r["ref_no"] or "", "citizen": json.loads(r["citizen_json"]),
        "official": json.loads(r["official_json"]), "other": json.loads(r["other_json"]),
    }
    if msgs is not None:
        d["messages"] = [{"id": m["id"], "type": m["msg_type"], "sender": m["sender"], "time": m["time_label"], "text": m["text"], "file": m["file_label"]} for m in msgs]
    if atts is not None:
        d["attachments"] = [{
            "id": a["id"], "ticketId": a["ticket_id"], "filename": a["original_filename"],
            "contentType": a["content_type"], "sizeBytes": a["size_bytes"], "uploadedBy": a["uploaded_by"],
            "createdAt": datetime.fromtimestamp(a["created_at"], tz=timezone.utc).isoformat(),
            "downloadUrl": f"/api/tickets/{a['ticket_id']}/attachments/{a['id']}",
        } for a in atts]
    return d


def fetch_full_ticket(conn, ticket_id: str) -> dict:
    r = conn.execute("SELECT * FROM tickets WHERE id = ?", (ticket_id,)).fetchone()
    if not r:
        raise HTTPException(status_code=404, detail=f"Ticket '{ticket_id}' not found")
    msgs = conn.execute("SELECT * FROM ticket_messages WHERE ticket_id = ? ORDER BY id ASC", (ticket_id,)).fetchall()
    atts = conn.execute("SELECT * FROM attachments WHERE ticket_id = ? ORDER BY created_at DESC", (ticket_id,)).fetchall()
    return serialize_ticket(r, msgs, atts)


# ---------------------------------------------------------------------------
# Pydantic Models
# ---------------------------------------------------------------------------
class LoginReq(BaseModel):
    email: str
    password: str


class RegisterReq(BaseModel):
    name: str = Field(..., min_length=2, max_length=120)
    email: str = Field(..., min_length=5, max_length=160)
    password: str = Field(..., min_length=6, max_length=128)
    preferred_state: str = "Karnataka"
    preferred_lang: Literal["en", "hi", "te", "ta"] = "en"


class RoleReq(BaseModel):
    role: Literal["citizen", "officer"]


class PrefsReq(BaseModel):
    preferred_state: Optional[str] = None
    preferred_lang: Optional[Literal["en", "hi", "te", "ta"]] = None


class ChecklistReq(BaseModel):
    doc_index: int = Field(..., ge=0)
    checked: bool


class LookupReq(BaseModel):
    ref_no: str = Field(..., min_length=1, max_length=80)


class TicketCreateReq(BaseModel):
    svc_id: str
    title: str = Field(..., min_length=3, max_length=240)
    description: str = Field(..., min_length=5, max_length=4000)
    sla_seconds: int = Field(default=86400, ge=60, le=30 * 86400)
    ref_no: str = ""
    state_name: Optional[str] = None
    attached_docs: list[str] = Field(default_factory=list)


class TicketMsgReq(BaseModel):
    text: str = Field(..., min_length=1, max_length=4000)
    role: Optional[Literal["citizen", "officer"]] = None
    file: Optional[str] = None


class StatusReq(BaseModel):
    status: Literal["Assigned", "Reviewing", "In Verification", "Escalated", "Resolved", "Closed"]


class TimerReq(BaseModel):
    seconds: int = Field(default=165, ge=1, le=30 * 86400)


class EligibilityReq(BaseModel):
    state: str = "Karnataka"
    annual_income: int = Field(default=250000, ge=0)
    category: Optional[Literal["general", "obc", "sc", "st", "ews"]] = "general"
    is_farmer: bool = False
    is_student: bool = False
    is_woman_head: bool = False
    has_bpl_card: bool = False


class AgentReq(BaseModel):
    query: str = Field(..., min_length=1, max_length=1000)
    lang: Literal["en", "hi", "te", "ta"] = "en"
    session_id: str = "default"


# ---------------------------------------------------------------------------
# FastAPI App & Endpoints
# ---------------------------------------------------------------------------
@asynccontextmanager
async def lifespan(_app: FastAPI):
    init_db()
    yield


app = FastAPI(title="OneGov India API", version="1.0.0", lifespan=lifespan)
app.add_middleware(CORSMiddleware, allow_origins=ALLOWED_ORIGINS, allow_credentials=True, allow_methods=["*"], allow_headers=["*"])


@app.get("/api/health")
def health():
    return {"status": "ok", "service": "onegov-india-backend", "version": "1.0.0"}


@app.get("/")
def root():
    if DEMO_HTML_PATH.exists():
        return FileResponse(DEMO_HTML_PATH, media_type="text/html")
    return JSONResponse({"message": "OneGov India Backend running", "docs": "/docs"})


# --- Metadata & Auth ---
@app.get("/api/meta")
def get_meta():
    with get_db() as conn:
        return {
            "states": [r["name"] for r in conn.execute("SELECT name FROM states ORDER BY name").fetchall()],
            "languages": [dict(r) for r in conn.execute("SELECT * FROM languages").fetchall()],
            "categories": [dict(r) for r in conn.execute("SELECT id, label FROM categories ORDER BY sort_order").fetchall()],
        }


@app.post("/api/auth/register", status_code=201)
def register(body: RegisterReq):
    uid, code = f"u-{secrets.token_hex(6)}", f"#IND-{secrets.randbelow(9000) + 1000}"
    with get_db() as conn:
        if conn.execute("SELECT 1 FROM users WHERE lower(email) = lower(?)", (body.email,)).fetchone():
            raise HTTPException(status_code=409, detail="Email is already registered")
        conn.execute(
            "INSERT INTO users VALUES (?,?,?,?,?,?,?,?,?,?,?)",
            (uid, body.name.strip(), body.email.strip().lower(), hash_password(body.password), "citizen", code, "DigiLocker Pending", "", body.preferred_state, body.preferred_lang, int(time.time())),
        )
        row = conn.execute("SELECT * FROM users WHERE id = ?", (uid,)).fetchone()
    return {"token": create_token(uid, "citizen"), "user": public_user(row)}


@app.post("/api/auth/login")
def login(body: LoginReq):
    with get_db() as conn:
        row = conn.execute("SELECT * FROM users WHERE lower(email) = lower(?)", (body.email.strip(),)).fetchone()
        if not row or not verify_password(body.password, row["password_hash"]):
            raise HTTPException(status_code=401, detail="Invalid email or password")
    return {"token": create_token(row["id"], row["role"]), "user": public_user(row)}


@app.get("/api/auth/me")
def me(payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        return {"user": public_user(resolve_user(conn, payload))}


@app.post("/api/auth/switch-role")
def switch_role(body: RoleReq):
    tid = "u-officer-kra" if body.role == "officer" else "u-citizen-7821"
    with get_db() as conn:
        row = conn.execute("SELECT * FROM users WHERE id = ?", (tid,)).fetchone()
    return {"token": create_token(row["id"], row["role"]), "user": public_user(row)}


@app.patch("/api/auth/preferences")
def update_prefs(body: PrefsReq, payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        u = resolve_user(conn, payload)
        new_state = body.preferred_state or u["preferred_state"]
        new_lang = body.preferred_lang or u["preferred_lang"]
        if body.preferred_state and not conn.execute("SELECT 1 FROM states WHERE name = ?", (body.preferred_state,)).fetchone():
            raise HTTPException(status_code=400, detail=f"Unsupported state: {body.preferred_state}")
        conn.execute("UPDATE users SET preferred_state = ?, preferred_lang = ? WHERE id = ?", (new_state, new_lang, u["id"]))
        return {"user": public_user(conn.execute("SELECT * FROM users WHERE id = ?", (u["id"],)).fetchone())}


# --- Services ---
@app.get("/api/services")
def list_services(
    portal: Optional[str] = Query(default=None, pattern="^(central|state)$"),
    cat: Optional[str] = None,
    q: Optional[str] = None,
    lang: str = Query(default="en", pattern="^(en|hi|te|ta)$"),
):
    clauses, params = [], []
    if portal:
        clauses.append("portal = ?")
        params.append(portal)
    if cat and cat != "all":
        clauses.append("cat = ?")
        params.append(cat)
    sql = "SELECT * FROM services" + (" WHERE " + " AND ".join(clauses) if clauses else "") + " ORDER BY portal, title"
    with get_db() as conn:
        rows = conn.execute(sql, params).fetchall()
    items = [serialize_service(r, lang) for r in rows]
    if q and q.strip():
        needle = q.strip().lower()
        items = [
            it for it, r in zip(items, rows)
            if needle in f"{' '.join(it['i18nTitles'].values())} {it['ministry']} {it['summary']} {' '.join(a['title'] for a in it['actions'])} {' '.join(json.loads(r['keywords_json']))}".lower()
        ]
    return {"total": len(items), "items": items}


@app.get("/api/services/{svc_id}")
def get_service(svc_id: str, lang: str = "en", payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        r = conn.execute("SELECT * FROM services WHERE id = ?", (svc_id,)).fetchone()
        if not r:
            raise HTTPException(status_code=404, detail=f"Service '{svc_id}' not found")
        u = resolve_user(conn, payload)
        tks = conn.execute("SELECT * FROM tickets WHERE svc_id = ? ORDER BY created_at DESC", (svc_id,)).fetchall()
        chk = conn.execute("SELECT doc_index, checked FROM doc_checklist_state WHERE user_id = ? AND svc_id = ?", (u["id"], svc_id)).fetchall()
    return {"service": serialize_service(r, lang), "relatedTickets": [serialize_ticket(t) for t in tks], "checklist": {f"{svc_id}_{c['doc_index']}": bool(c["checked"]) for c in chk}}


def _lookup(svc_id: str, ref_no: Optional[str]) -> dict:
    with get_db() as conn:
        svc = conn.execute("SELECT * FROM services WHERE id = ?", (svc_id,)).fetchone()
        if not svc:
            raise HTTPException(status_code=404, detail=f"Service '{svc_id}' not found")
        target = (ref_no or "").strip() or svc["sample_ref"]
        rec = conn.execute("SELECT * FROM reference_records WHERE svc_id = ? AND lower(ref_no) = lower(?)", (svc_id, target)).fetchone()
        if rec:
            return {"svcId": svc_id, "ref": rec["ref_no"], "stage": rec["stage"], "detail": rec["detail"], "pct": rec["pct"], "source": "department_registry"}
        tk = conn.execute("SELECT * FROM tickets WHERE svc_id = ? AND (lower(ref_no) = lower(?) OR lower(id) = lower(?))", (svc_id, target, target)).fetchone()
        if tk:
            return {"svcId": svc_id, "ref": target, "ticketId": tk["id"], "stage": f"{tk['status']} ({tk['mediation']})", "detail": f"Linked ticket #{tk['id']}: {tk['title']}", "pct": 90 if tk["status"] in ("Resolved", "Closed") else 72 if tk["escalated"] else 58, "source": "live_ticket"}
        sample = json.loads(svc["sample_status_json"])
        return {"svcId": svc_id, "ref": target, **sample, "source": "simulated_department_api"}


@app.get("/api/services/{svc_id}/lookup")
def lookup_get(svc_id: str, ref: Optional[str] = None):
    return _lookup(svc_id, ref)


@app.post("/api/services/{svc_id}/lookup")
def lookup_post(svc_id: str, body: LookupReq):
    return _lookup(svc_id, body.ref_no)


@app.put("/api/services/{svc_id}/checklist")
def update_checklist(svc_id: str, body: ChecklistReq, payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        svc = conn.execute("SELECT docs_json FROM services WHERE id = ?", (svc_id,)).fetchone()
        if not svc:
            raise HTTPException(status_code=404, detail="Service not found")
        docs = json.loads(svc["docs_json"])
        if body.doc_index >= len(docs):
            raise HTTPException(status_code=400, detail="doc_index out of range")
        u = resolve_user(conn, payload)
        conn.execute(
            "INSERT INTO doc_checklist_state VALUES (?,?,?,?) ON CONFLICT(user_id,svc_id,doc_index) DO UPDATE SET checked=excluded.checked",
            (u["id"], svc_id, body.doc_index, 1 if body.checked else 0),
        )
    return {"key": f"{svc_id}_{body.doc_index}", "checked": body.checked, "document": docs[body.doc_index]}


# --- Tickets, Dashboard & Tracking ---
@app.get("/api/dashboard/summary")
def dashboard_summary():
    with get_db() as conn:
        c = lambda sql: conn.execute(sql).fetchone()["c"]
        return {
            "counts": {
                "totalTickets": c("SELECT COUNT(*) AS c FROM tickets"),
                "centralTickets": c("SELECT COUNT(*) AS c FROM tickets WHERE portal='central'"),
                "stateTickets": c("SELECT COUNT(*) AS c FROM tickets WHERE portal='state'"),
                "escalatedTickets": c("SELECT COUNT(*) AS c FROM tickets WHERE escalated=1"),
                "resolvedTickets": c("SELECT COUNT(*) AS c FROM tickets WHERE status IN ('Resolved','Closed')"),
                "totalServices": c("SELECT COUNT(*) AS c FROM services"),
                "openSchemes": c("SELECT COUNT(*) AS c FROM schemes"),
                "activeJobs": c("SELECT COUNT(*) AS c FROM jobs"),
                "unreadNotifications": c("SELECT COUNT(*) AS c FROM notifications WHERE unread=1"),
            },
            "ticketsByCategory": [dict(r) for r in conn.execute("SELECT cat, COUNT(*) AS count FROM tickets GROUP BY cat ORDER BY count DESC").fetchall()],
            "recentTickets": [serialize_ticket(r) for r in conn.execute("SELECT * FROM tickets ORDER BY created_at DESC LIMIT 6").fetchall()],
        }


@app.get("/api/track")
def track(q: str = Query(..., min_length=1)):
    needle = q.strip().lower()
    with get_db() as conn:
        for r in conn.execute("SELECT * FROM tickets ORDER BY created_at DESC").fetchall():
            if needle in f"{r['id']} {r['ref_no'] or ''} {r['title']} {r['badge']}".lower():
                tk = fetch_full_ticket(conn, r["id"])
                done = 4 if tk["status"] in ("Resolved", "Closed") else 3 if (tk["escalated"] or tk["status"] == "Reviewing") else 2
                return {"ticket": tk, "steps": ["Submitted Online", "AI Triage & Routing", "Officer Action (SLA)", "Resolved / Certified"], "completedSteps": done}
    raise HTTPException(status_code=404, detail=f"No ticket matching '{q}'")


@app.get("/api/tickets")
def list_tickets(cat: Optional[str] = None, portal: Optional[str] = None, svc_id: Optional[str] = None, status_filter: Optional[str] = Query(default=None, alias="status"), q: Optional[str] = None):
    clauses, params = [], []
    if cat and cat != "all":
        clauses.append("cat = ?"); params.append(cat)
    if portal:
        clauses.append("portal = ?"); params.append(portal)
    if svc_id:
        clauses.append("svc_id = ?"); params.append(svc_id)
    if status_filter:
        clauses.append("status = ?"); params.append(status_filter)
    sql = "SELECT * FROM tickets" + (" WHERE " + " AND ".join(clauses) if clauses else "") + " ORDER BY created_at DESC"
    with get_db() as conn:
        rows = conn.execute(sql, params).fetchall()
        if q and q.strip():
            needle = q.strip().lower()
            rows = [r for r in rows if needle in f"{r['id']} {r['title']} {r['badge']} {r['dept']} {r['ref_no'] or ''}".lower()]
        items = [fetch_full_ticket(conn, r["id"]) for r in rows]
    return {"total": len(items), "items": items}


@app.post("/api/tickets", status_code=201)
def create_ticket(body: TicketCreateReq, payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        svc = conn.execute("SELECT * FROM services WHERE id = ?", (body.svc_id,)).fetchone()
        if not svc:
            raise HTTPException(status_code=404, detail=f"Service '{body.svc_id}' not found")
        u = resolve_user(conn, payload)
        tid = f"IND-{4200 + secrets.randbelow(5400)}"
        while conn.execute("SELECT 1 FROM tickets WHERE id = ?", (tid,)).fetchone():
            tid = f"IND-{4200 + secrets.randbelow(5400)}"
        officer = {"railways": "S. Kulkarni", "passports": "M. Deshmukh"}.get(svc["id"], "A. Verma") if svc["portal"] == "central" else {"land": "K. Rao", "rto": "R. Hegde"}.get(svc["id"], "P. Nair")
        now_s = int(time.time())
        ref = body.ref_no.strip() or svc["sample_ref"]
        sla_label = "3 Min Reply" if body.sla_seconds <= 180 else "4 Hrs" if body.sla_seconds <= 14400 else "12 Hrs" if body.sla_seconds <= 43200 else f"{max(1, round(body.sla_seconds / 3600))} Hrs"
        conn.execute(
            "INSERT INTO tickets VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (
                tid, svc["portal"], svc["id"], svc["cat"], body.title.strip(), svc["title"],
                "State Dispute" if svc["portal"] == "state" else "Central Service",
                "High Priority" if body.sla_seconds <= 14400 else "Normal", svc["ministry"],
                (body.state_name or u["preferred_state"]) if svc["portal"] == "state" else "All India",
                sla_label, now_s * 1000 + body.sla_seconds * 1000, datetime.now().strftime("%b %d, %Y"),
                now_s, "Assigned", "Active", 0, ref,
                json.dumps({"name": u["name"], "id": u["citizen_code"], "status": "Active (Connected)"}),
                json.dumps({"name": officer, "role": "Assigned Nodal Officer", "status": "Online (Notified)"}),
                json.dumps({"name": f"{svc['title']} Desk", "role": "Department Verification", "status": "Queued · Verifying", "tone": "blue"}),
                u["id"],
            ),
        )
        t_hm = hm_now()
        sla_txt = "3-minute" if body.sla_seconds == 180 else f"{max(1, round(body.sla_seconds / 3600))}-hour"
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (tid, "ai", "AI Assistant (Instant Reply)", t_hm, f"Ticket #{tid} filed under {svc['title']} ({svc['ministry']}) · Ref: {ref}. Assigned to {officer} with a live {sla_txt} SLA response timer.", None, now_s))
        file_lbl = f"{len(body.attached_docs)} doc(s): {', '.join(body.attached_docs)}" if body.attached_docs else None
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (tid, "citizen", "You", t_hm, body.description.strip(), file_lbl, now_s + 1))
        conn.execute("INSERT INTO notifications VALUES (?,?,?,?,?,?,?)", (f"n-{now_s}-{secrets.token_hex(3)}", u["id"], f"Filed #{tid} under {svc['title']}", "Just now", 1, tid, now_s))
        return fetch_full_ticket(conn, tid)


@app.get("/api/tickets/{ticket_id}")
def get_ticket(ticket_id: str):
    with get_db() as conn:
        return fetch_full_ticket(conn, ticket_id)


@app.post("/api/tickets/{ticket_id}/messages", status_code=201)
def add_message(ticket_id: str, body: TicketMsgReq, payload: Optional[dict] = Depends(optional_token)):
    with get_db() as conn:
        tk = conn.execute("SELECT * FROM tickets WHERE id = ?", (ticket_id,)).fetchone()
        if not tk:
            raise HTTPException(status_code=404, detail="Ticket not found")
        u = resolve_user(conn, payload)
        role = body.role or u["role"]
        official = json.loads(tk["official_json"])
        now_s, t_hm = int(time.time()), hm_now()
        if role == "officer":
            conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "officer", f"Department Official ({official['name']})", t_hm, body.text.strip(), body.file, now_s))
            if tk["status"] == "Assigned":
                conn.execute("UPDATE tickets SET status='Reviewing' WHERE id=?", (ticket_id,))
            conn.execute("INSERT INTO notifications VALUES (?,?,?,?,?,?,?)", (f"n-{now_s}-{secrets.token_hex(3)}", tk["user_id"], f"Officer {official['name']} replied on #{ticket_id}", "Just now", 1, ticket_id, now_s))
        else:
            conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "citizen", "You", t_hm, body.text.strip(), body.file, now_s))
            conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "ai", "AI Assistant (Instant Reply)", t_hm, f"Delivered to {official['name']}. Live SLA timer remains active until official action is completed.", None, now_s + 1))
        return fetch_full_ticket(conn, ticket_id)


@app.post("/api/tickets/{ticket_id}/summon")
def summon_party(ticket_id: str):
    with get_db() as conn:
        tk = conn.execute("SELECT * FROM tickets WHERE id = ?", (ticket_id,)).fetchone()
        if not tk:
            raise HTTPException(status_code=404, detail="Ticket not found")
        other = json.loads(tk["other_json"])
        other["status"], other["tone"] = "Summoned • Link Sent", "blue"
        conn.execute("UPDATE tickets SET other_json=?, mediation='3-Way Notice Sent' WHERE id=?", (json.dumps(other), ticket_id))
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "system", "Three-Way Mediation Notice", hm_now(), f"Digital summons sent to {other['name']} ({other['role']}). 24 hours granted to respond or upload records.", None, int(time.time())))
        return fetch_full_ticket(conn, ticket_id)


@app.post("/api/tickets/{ticket_id}/escalate")
def escalate(ticket_id: str):
    with get_db() as conn:
        tk = conn.execute("SELECT * FROM tickets WHERE id = ?", (ticket_id,)).fetchone()
        if not tk:
            raise HTTPException(status_code=404, detail="Ticket not found")
        now_s = int(time.time())
        cap = min(int(tk["deadline_ms"]), now_s * 1000 + 7200 * 1000)
        conn.execute("UPDATE tickets SET escalated=1, priority='Urgent SLA', deadline_ms=? WHERE id=?", (cap, ticket_id))
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "system", "Automatic Escalation Triggered", hm_now(), f"Ticket #{ticket_id} escalated to District Collector / Appellate Authority with capped 2-hour SLA.", None, now_s))
        conn.execute("INSERT INTO notifications VALUES (?,?,?,?,?,?,?)", (f"n-{now_s}-{secrets.token_hex(3)}", tk["user_id"], f"Escalated #{ticket_id} to Appellate Authority (2h SLA cap)", "Just now", 1, ticket_id, now_s))
        return fetch_full_ticket(conn, ticket_id)


@app.patch("/api/tickets/{ticket_id}/status")
def set_status(ticket_id: str, body: StatusReq):
    with get_db() as conn:
        if not conn.execute("SELECT 1 FROM tickets WHERE id = ?", (ticket_id,)).fetchone():
            raise HTTPException(status_code=404, detail="Ticket not found")
        conn.execute("UPDATE tickets SET status=? WHERE id=?", (body.status, ticket_id))
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "system", "Status Updated", hm_now(), f"Ticket status updated to {body.status}.", None, int(time.time())))
        return fetch_full_ticket(conn, ticket_id)


@app.post("/api/tickets/{ticket_id}/timer")
def reset_timer(ticket_id: str, body: TimerReq):
    with get_db() as conn:
        if not conn.execute("SELECT 1 FROM tickets WHERE id = ?", (ticket_id,)).fetchone():
            raise HTTPException(status_code=404, detail="Ticket not found")
        conn.execute("UPDATE tickets SET deadline_ms=? WHERE id=?", (int(time.time() * 1000) + body.seconds * 1000, ticket_id))
        return fetch_full_ticket(conn, ticket_id)


@app.post("/api/tickets/{ticket_id}/attachments", status_code=201)
async def upload_attachment(ticket_id: str, file: UploadFile = File(...), note: str = "Uploaded supporting verification document.", payload: Optional[dict] = Depends(optional_token)):
    orig = Path(file.filename or "evidence.pdf").name
    ext = Path(orig).suffix.lower()
    if ext not in ALLOWED_UPLOAD_EXTENSIONS:
        raise HTTPException(status_code=400, detail=f"File type '{ext}' not allowed")
    data = await file.read()
    if len(data) > MAX_UPLOAD_BYTES:
        raise HTTPException(status_code=413, detail="File too large")
    aid = f"att-{secrets.token_hex(6)}"
    stored = f"{aid}{ext}"
    dest = UPLOAD_DIR / stored
    dest.write_bytes(data)
    with get_db() as conn:
        tk = conn.execute("SELECT * FROM tickets WHERE id = ?", (ticket_id,)).fetchone()
        if not tk:
            dest.unlink(missing_ok=True)
            raise HTTPException(status_code=404, detail="Ticket not found")
        u = resolve_user(conn, payload)
        official = json.loads(tk["official_json"])
        now_s = int(time.time())
        conn.execute("INSERT INTO attachments VALUES (?,?,?,?,?,?,?,?)", (aid, ticket_id, orig, stored, file.content_type or "application/octet-stream", len(data), u["name"], now_s))
        conn.execute("INSERT INTO ticket_messages (ticket_id, msg_type, sender, time_label, text, file_label, created_at) VALUES (?,?,?,?,?,?,?)", (ticket_id, "officer" if u["role"] == "officer" else "citizen", f"Department Official ({official['name']})" if u["role"] == "officer" else "You", hm_now(), note, f"{orig} ({max(1, round(len(data)/1024))} KB)", now_s))
        return {"attachment": {"id": aid, "filename": orig, "downloadUrl": f"/api/tickets/{ticket_id}/attachments/{aid}"}, "ticket": fetch_full_ticket(conn, ticket_id)}


@app.get("/api/tickets/{ticket_id}/attachments/{aid}")
def download_attachment(ticket_id: str, aid: str):
    with get_db() as conn:
        att = conn.execute("SELECT * FROM attachments WHERE id=? AND ticket_id=?", (aid, ticket_id)).fetchone()
    if not att or not (UPLOAD_DIR / att["stored_filename"]).exists():
        raise HTTPException(status_code=404, detail="Attachment not found")
    return FileResponse(UPLOAD_DIR / att["stored_filename"], filename=att["original_filename"], media_type=att["content_type"])


@app.delete("/api/tickets/{ticket_id}")
def delete_ticket(ticket_id: str):
    with get_db() as conn:
        atts = conn.execute("SELECT stored_filename FROM attachments WHERE ticket_id=?", (ticket_id,)).fetchall()
        if conn.execute("DELETE FROM tickets WHERE id=?", (ticket_id,)).rowcount == 0:
            raise HTTPException(status_code=404, detail="Ticket not found")
    for a in atts:
        (UPLOAD_DIR / a["stored_filename"]).unlink(missing_ok=True)
    return {"deleted": True, "id": ticket_id}


# --- Schemes, Jobs & Global Search ---
@app.get("/api/schemes")
def list_schemes(level: Optional[str] = None, q: Optional[str] = None):
    with get_db() as conn:
        rows = conn.execute("SELECT * FROM schemes WHERE level=?" if level in ("central", "state") else "SELECT * FROM schemes", (level,) if level in ("central", "state") else ()).fetchall()
    items = [{"id": r["id"], "level": r["level"], "svcId": r["svc_id"], "title": r["title"], "ministry": r["ministry"], "benefit": r["benefit"], "group": r["target_group"], "status": r["status"], "desc": r["description"]} for r in rows]
    if q and q.strip():
        items = [it for it in items if q.strip().lower() in f"{it['title']} {it['ministry']} {it['group']} {it['desc']}".lower()]
    return {"total": len(items), "items": items}


@app.post("/api/schemes/eligibility")
def scheme_eligibility(body: EligibilityReq):
    with get_db() as conn:
        rows = conn.execute("SELECT * FROM schemes").fetchall()
    matched = []
    for r in rows:
        sid, reasons = r["id"], []
        if sid == "s1" and body.is_farmer:
            reasons.append("Matched farmer profile")
        elif sid == "s2" and (body.has_bpl_card or body.annual_income <= 500_000):
            reasons.append("Eligible for PM-JAY cover")
        elif sid == "s3":
            reasons.append("Open to residential households")
        elif sid == "s4" and body.is_student and body.annual_income <= 800_000:
            reasons.append("Matched student scholarship income criteria")
        elif sid == "s5" and body.is_woman_head:
            reasons.append(f"Matched women DBT ({body.state})")
        elif sid == "s6" and body.is_student:
            reasons.append("Eligible post-graduation")
        elif sid == "s7" and body.has_bpl_card:
            reasons.append("BPL/AAY ration card eligible")
        elif sid == "s8" and body.annual_income <= 600_000:
            reasons.append("EWS/LIG income bracket eligible")
        if reasons:
            matched.append({"id": sid, "title": r["title"], "benefit": r["benefit"], "svcId": r["svc_id"], "eligibilityReasons": reasons})
    return {"state": body.state, "totalMatched": len(matched), "schemes": matched}


@app.get("/api/jobs")
def list_jobs(level: Optional[str] = None, board: Optional[str] = None, q: Optional[str] = None):
    clauses, params = [], []
    if level in ("central", "state"):
        clauses.append("level = ?"); params.append(level)
    if board:
        clauses.append("upper(board) = upper(?)"); params.append(board.strip())
    sql = "SELECT * FROM jobs" + (" WHERE " + " AND ".join(clauses) if clauses else "") + " ORDER BY id"
    with get_db() as conn:
        rows = conn.execute(sql, params).fetchall()
    items = [{"id": r["id"], "level": r["level"], "board": r["board"], "title": r["title"], "posts": r["posts"], "deadline": r["deadline"], "qual": r["qualification"], "status": r["status"]} for r in rows]
    if q and q.strip():
        items = [it for it in items if q.strip().lower() in f"{it['board']} {it['title']} {it['qual']}".lower()]
    return {"total": len(items), "items": items}


@app.get("/api/search")
def global_search(q: str = Query(..., min_length=1), lang: str = "en"):
    needle = q.strip().lower()
    with get_db() as conn:
        svcs = [serialize_service(r, lang) for r in conn.execute("SELECT * FROM services").fetchall() if needle in f"{' '.join(json.loads(r['i18n_titles_json']).values())} {r['ministry']} {r['summary']} {' '.join(json.loads(r['keywords_json']))}".lower()][:6]
        tks = [serialize_ticket(r) for r in conn.execute("SELECT * FROM tickets ORDER BY created_at DESC").fetchall() if needle in f"{r['id']} {r['title']} {r['badge']} {r['dept']}".lower()][:4]
        schemes = [{"id": r["id"], "title": r["title"], "level": r["level"], "svcId": r["svc_id"], "benefit": r["benefit"]} for r in conn.execute("SELECT * FROM schemes").fetchall() if needle in f"{r['title']} {r['ministry']} {r['description']}".lower()][:4]
        jobs = [{"id": r["id"], "board": r["board"], "title": r["title"], "level": r["level"], "deadline": r["deadline"]} for r in conn.execute("SELECT * FROM jobs").fetchall() if needle in f"{r['board']} {r['title']} {r['qualification']}".lower()][:4]
    return {"query": q, "services": svcs, "tickets": tks, "schemes": schemes, "jobs": jobs}


# --- AI Civic Assistant & Notifications ---
@app.get("/api/agent/history")
def agent_history(session_id: str = "default"):
    with get_db() as conn:
        rows = conn.execute("SELECT * FROM agent_messages WHERE session_id=? ORDER BY id ASC", (session_id,)).fetchall()
    return {"sessionId": session_id, "messages": [{"id": r["id"], "role": r["role"], "time": r["time_label"], "text": r["text"], "matched": bool(r["matched"]) if r["matched"] is not None else None, "svcId": r["svc_id"], "relatedIds": json.loads(r["related_ids_json"]) if r["related_ids_json"] else [], "ticketId": r["ticket_id"] or ""} for r in rows]}


@app.post("/api/agent/query")
def agent_query(body: AgentReq):
    q, q_low, now_s, t_hm = body.query.strip(), body.query.strip().lower(), int(time.time()), hm_now()
    words = [w for w in re.split(r"[\s,?.!।/\\-]+", q_low) if len(w) > 1]
    with get_db() as conn:
        conn.execute("INSERT INTO agent_messages (session_id, role, time_label, text, query, created_at) VALUES (?,?,?,?,?,?)", (body.session_id, "user", t_hm, q, q, now_s))
        scored = []
        for r in conn.execute("SELECT * FROM services").fetchall():
            score = sum(8 if " " in kw else 5 for kw in json.loads(r["keywords_json"]) if kw in q_low)
            hay = f"{' '.join(json.loads(r['i18n_titles_json']).values())} {r['ministry']} {r['summary']} {' '.join(a['title'] for a in json.loads(r['actions_json']))}".lower()
            score += sum(2 for w in words if w in hay)
            if score > 0:
                scored.append((score, r))
        scored.sort(key=lambda x: x[0], reverse=True)
        if scored:
            best = scored[0][1]
            title = json.loads(best["i18n_titles_json"]).get(body.lang, best["title"])
            portal = PORTAL_LABELS.get(body.lang, PORTAL_LABELS["en"])[best["portal"]]
            act = json.loads(best["actions_json"])[0]["title"]
            tk = conn.execute("SELECT id FROM tickets WHERE svc_id=? ORDER BY created_at DESC LIMIT 1", (best["id"],)).fetchone()
            reply_text = f"{title} ({portal}) · {best['ministry']}. Recommended step: \"{act}\" ({best['sla']} · Helpline {best['helpline']}). {best['ai_tip']}"
            matched, svc_id, related, tk_id = 1, best["id"], [m[1]["id"] for m in scored[1:3]], (tk["id"] if tk else "")
        else:
            reply_text = AGENT_I18N.get(body.lang, AGENT_I18N.get("en", {})).get("noMatch", "No exact department match found. Try describing your issue (e.g., IRCTC refund, UPI failed, land dispute).")
            matched, svc_id, related, tk_id = 0, None, ["railways", "land", "banking"], ""
        cur = conn.execute("INSERT INTO agent_messages (session_id, role, time_label, text, matched, svc_id, related_ids_json, ticket_id, query, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)", (body.session_id, "ai", t_hm, reply_text, matched, svc_id, json.dumps(related), tk_id, q, now_s + 1))
    return {"sessionId": body.session_id, "reply": {"id": cur.lastrowid, "role": "ai", "time": t_hm, "matched": bool(matched), "svcId": svc_id, "relatedIds": related, "ticketId": tk_id, "text": reply_text}}


@app.delete("/api/agent/history")
def clear_agent_history(session_id: str = "default"):
    with get_db() as conn:
        n = conn.execute("DELETE FROM agent_messages WHERE session_id=?", (session_id,)).rowcount
    return {"cleared": True, "deletedCount": n}


@app.get("/api/notifications")
def list_notifications():
    with get_db() as conn:
        rows = conn.execute("SELECT * FROM notifications ORDER BY created_at DESC").fetchall()
    items = [{"id": r["id"], "text": r["text"], "time": r["time_label"], "unread": bool(r["unread"]), "ticketId": r["ticket_id"]} for r in rows]
    return {"unreadCount": sum(1 for x in items if x["unread"]), "items": items}


@app.post("/api/notifications/mark-all-read")
def mark_all_read():
    with get_db() as conn:
        conn.execute("UPDATE notifications SET unread=0")
    return {"unreadCount": 0, "ok": True}


@app.patch("/api/notifications/{notif_id}/read")
def mark_one_read(notif_id: str):
    with get_db() as conn:
        if conn.execute("UPDATE notifications SET unread=0 WHERE id=?", (notif_id,)).rowcount == 0:
            raise HTTPException(status_code=404, detail="Notification not found")
        unread = conn.execute("SELECT COUNT(*) AS c FROM notifications WHERE unread=1").fetchone()["c"]
    return {"id": notif_id, "unread": False, "unreadCount": unread}


if __name__ == "__main__":
    uvicorn.run(app, host=os.getenv("HOST", "0.0.0.0"), port=int(os.getenv("PORT", "8000")))