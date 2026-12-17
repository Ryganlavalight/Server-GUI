#!/usr/bin/env python3
"""Server GUI - bare-bones web dashboard for an Ubuntu/Debian server.

- Home screen: iPhone-style grid of services (systemd) and Docker containers
- Tap an app: overview, logs, its config files (editable), start/stop/restart
- Files tab: browse the whole server, open/edit text files

Uses only the Python standard library.

Easiest (one time):  sudo python3 app.py --install
    asks for your name, username and password, then runs the dashboard in the
    background and starts it at every boot. Open http://SERVER-IP:8080

Other commands:
    sudo python3 app.py --setup       change name / username / password
    sudo python3 app.py --uninstall   remove the background service
    sudo python3 app.py               run it by hand (Ctrl+C to stop)
"""
import argparse
import getpass
from html import escape as html_esc
import hashlib
import hmac
import json
import mimetypes
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

ROOT = "/"
TOKEN = secrets.token_urlsafe(24)          # required on every change (POST)
ALLOWED_HOSTS = {"localhost", "127.0.0.1", "[::1]"}
CHECK_HOST = True
BACKUP_DIR = os.path.expanduser("~/.server-gui-backups")
MAX_EDIT = 2 * 1024 * 1024                 # don't open files bigger than 2 MB in the editor
NAME_RE = re.compile(r"[A-Za-z0-9@._:\-]+")
CONFIG_PATH = ("/etc/server-gui/config.json" if os.geteuid() == 0
               else os.path.expanduser("~/.config/server-gui/config.json"))
CONFIG = {}
SESSIONS = {}                              # session id -> expiry time
SESSION_HOURS = 12
FAILS = {}                                 # ip -> (count, locked_until)
INSTALL_DIR = "/opt/server-gui"
SERVICE_FILE = "/etc/systemd/system/server-gui.service"


class ApiError(Exception):
    def __init__(self, code, msg):
        super().__init__(msg)
        self.code = code


# ---------------------------------------------------------------- helpers

def run_full(cmd, timeout=15):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except FileNotFoundError:
        return 127, "", f"{cmd[0]} is not installed"
    except subprocess.TimeoutExpired:
        return 124, "", "timed out"


def run(cmd):
    code, out, _ = run_full(cmd)
    return out if code == 0 else ""


def check_name(kind, name):
    if kind not in ("service", "docker"):
        raise ApiError(400, "unknown app type")
    if not name or not NAME_RE.fullmatch(name) or name.startswith("-"):
        raise ApiError(400, "bad app name")


def safe_path(p):
    """Resolve p and make sure it stays inside ROOT."""
    full = os.path.realpath(os.path.join(ROOT, (p or "/").lstrip("/")))
    root = os.path.realpath(ROOT)
    if full != root and not full.startswith(root.rstrip("/") + "/"):
        raise ApiError(403, "outside allowed folder")
    return full


def rel(full):
    r = os.path.relpath(full, os.path.realpath(ROOT))
    return "/" if r == "." else "/" + r


def human_bytes(n):
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024:
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024
    return f"{n:.1f} PB"


# ---------------------------------------------------------------- apps

def list_apps():
    apps = {}
    enabled = set()
    for line in run(["systemctl", "list-unit-files", "--type=service", "--state=enabled",
                     "--no-legend", "--plain"]).splitlines():
        unit = line.split()[0] if line.split() else ""
        if unit.endswith(".service") and not unit.endswith("@.service"):
            enabled.add(unit[:-8])
    for line in run(["systemctl", "list-units", "--type=service", "--all",
                     "--no-legend", "--plain"]).splitlines():
        parts = line.split(None, 4)
        if len(parts) < 4 or not parts[0].endswith(".service"):
            continue
        name, active = parts[0][:-8], parts[2]
        if active in ("active", "activating", "failed", "reloading") or name in enabled:
            apps[("service", name)] = {"name": name, "kind": "service", "status": active,
                                       "desc": parts[4] if len(parts) > 4 else ""}
    for name in enabled:
        apps.setdefault(("service", name), {"name": name, "kind": "service",
                                            "status": "inactive", "desc": ""})
    if shutil.which("docker"):
        for line in run(["docker", "ps", "-a", "--format",
                         "{{.Names}}\t{{.State}}\t{{.Image}}"]).splitlines():
            n, state, image = (line.split("\t") + ["", ""])[:3]
            apps[("docker", n)] = {"name": n, "kind": "docker",
                                   "status": "active" if state == "running" else
                                   ("failed" if state in ("dead", "restarting") else "inactive"),
                                   "desc": "Docker: " + image}
    return sorted(apps.values(), key=lambda a: (a["kind"] != "docker", a["name"].lower()))


def guess_folders(name):
    base = name.split("@")[0]
    cands = {base, base.rstrip("d"), base.split("-")[0], base.replace("-server", "")}
    out = []
    for c in sorted(cands):
        if not c:
            continue
        for top in ("/etc", "/var/log", "/var/lib", "/opt", "/srv"):
            p = os.path.join(top, c)
            if os.path.isdir(p) and p not in out:
                out.append(p)
    return out


def app_details(kind, name):
    check_name(kind, name)
    info, paths = [], []
    if kind == "service":
        props = {}
        for line in run(["systemctl", "show", name + ".service", "--no-pager", "-p",
                         "Description,ActiveState,SubState,MainPID,MemoryCurrent,"
                         "ActiveEnterTimestamp,UnitFileState,FragmentPath,ExecStart"]).splitlines():
            k, _, v = line.partition("=")
            props[k] = v
        if not props.get("ActiveState"):
            raise ApiError(404, "service not found")
        status = props["ActiveState"]
        desc = props.get("Description", "")
        info.append(["Status", f"{status} ({props.get('SubState', '')})"])
        info.append(["Starts at boot", props.get("UnitFileState") or "-"])
        if props.get("ActiveEnterTimestamp"):
            info.append(["Running since", props["ActiveEnterTimestamp"]])
        if props.get("MainPID", "0") != "0":
            info.append(["Process ID", props["MainPID"]])
        mem = props.get("MemoryCurrent", "")
        if mem.isdigit():
            info.append(["Memory", human_bytes(int(mem))])
        m = re.search(r"path=([^ ;]+)", props.get("ExecStart", ""))
        if m:
            info.append(["Program", m.group(1)])
        if props.get("FragmentPath"):
            info.append(["Service file", props["FragmentPath"]])
            paths.append({"path": props["FragmentPath"], "dir": False, "label": "Service file"})
        paths += [{"path": p, "dir": True, "label": p} for p in guess_folders(name)]
    else:
        out = run(["docker", "inspect", name])
        if not out:
            raise ApiError(404, "container not found")
        d = json.loads(out)[0]
        st = d.get("State", {})
        status = "active" if st.get("Running") else "inactive"
        desc = "Docker: " + d.get("Config", {}).get("Image", "")
        info.append(["Status", st.get("Status", "?")])
        info.append(["Image", d.get("Config", {}).get("Image", "")])
        info.append(["Started", st.get("StartedAt", "")[:19].replace("T", " ")])
        info.append(["Restart policy", d.get("HostConfig", {}).get("RestartPolicy", {}).get("Name") or "no"])
        ports = d.get("NetworkSettings", {}).get("Ports") or {}
        pl = [f"{(b or [{}])[0].get('HostPort', '-')} → {k}" for k, b in ports.items() if b]
        if pl:
            info.append(["Ports", ", ".join(pl)])
        for m in d.get("Mounts", []):
            src = m.get("Source", "")
            if src:
                paths.append({"path": src, "dir": os.path.isdir(src),
                              "label": f"{src} → {m.get('Destination', '')}"})
    return {"name": name, "kind": kind, "status": status, "desc": desc,
            "info": info, "paths": paths}


def app_logs(kind, name, lines):
    check_name(kind, name)
    lines = max(10, min(int(lines or 200), 5000))
    if kind == "service":
        code, out, err = run_full(["journalctl", "-u", name + ".service", "-n", str(lines),
                                   "--no-pager", "-o", "short-iso"])
    else:
        code, out, err = run_full(["docker", "logs", "--tail", str(lines), "--timestamps", name])
        out = out + err          # docker writes app stderr to our stderr
        err = "" if code == 0 else err
    if code != 0:
        raise ApiError(500, (err or "could not read logs").strip())
    return {"text": out or "(no log lines)"}


def app_action(kind, name, action):
    check_name(kind, name)
    if action not in ("start", "stop", "restart"):
        raise ApiError(400, "bad action")
    cmd = (["systemctl", action, name + ".service"] if kind == "service"
           else ["docker", action, name])
    code, out, err = run_full(cmd, timeout=60)
    if code != 0:
        msg = (err or out or "failed").strip()
        if "access denied" in msg.lower() or "authentication" in msg.lower() or "permission" in msg.lower():
            msg += "\n\nTip: start the dashboard with  sudo python3 app.py"
        raise ApiError(500, msg)
    return {"ok": True}


# ---------------------------------------------------------------- files

def list_dir(p):
    full = safe_path(p)
    if not os.path.isdir(full):
        raise ApiError(404, "folder not found")
    try:
        names = os.listdir(full)
    except PermissionError:
        raise ApiError(403, "permission denied (try running with sudo)")
    entries = []
    for name in names:
        fp = os.path.join(full, name)
        try:
            st = os.stat(fp)
            entries.append({"name": name, "dir": os.path.isdir(fp), "size": st.st_size})
        except OSError:
            continue
    entries.sort(key=lambda e: (not e["dir"], e["name"].lower()))
    return {"path": rel(full), "entries": entries}


def read_text(p):
    full = safe_path(p)
    if not os.path.isfile(full):
        raise ApiError(404, "file not found")
    if os.path.getsize(full) > MAX_EDIT:
        raise ApiError(415, "too big to edit")
    try:
        with open(full, "rb") as f:
            data = f.read()
    except PermissionError:
        raise ApiError(403, "permission denied (try running with sudo)")
    if b"\0" in data:
        raise ApiError(415, "not a text file")
    try:
        return {"path": rel(full), "text": data.decode("utf-8")}
    except UnicodeDecodeError:
        raise ApiError(415, "not a text file")


def write_text(p, text, create):
    full = safe_path(p)
    exists = os.path.exists(full)
    if create and exists:
        raise ApiError(409, "a file with that name already exists")
    if not create and not os.path.isfile(full):
        raise ApiError(404, "file not found")
    if not os.path.isdir(os.path.dirname(full)):
        raise ApiError(404, "folder not found")
    if exists:   # keep a copy of the old version, just in case
        dest = os.path.join(BACKUP_DIR, time.strftime("%Y%m%d-%H%M%S"), full.lstrip("/"))
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        shutil.copy2(full, dest)
    try:
        with open(full, "w", encoding="utf-8") as f:
            f.write(text)
    except PermissionError:
        raise ApiError(403, "permission denied (try running with sudo)")
    return {"ok": True, "path": rel(full)}


# ---------------------------------------------------------------- login & install

def hash_pw(pw, salt=None):
    salt = salt or secrets.token_hex(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), 200_000).hex()
    return salt, h


def check_login(user, pw):
    if not CONFIG.get("hash"):
        return False
    _, h = hash_pw(pw, CONFIG["salt"])
    return hmac.compare_digest(user, CONFIG["username"]) & hmac.compare_digest(h, CONFIG["hash"])


def load_config():
    global CONFIG
    try:
        with open(CONFIG_PATH) as f:
            CONFIG = json.load(f)
    except (OSError, ValueError):
        CONFIG = {}


def setup():
    print("Set up the dashboard login.\n")
    name = input(f"Your name for the welcome screen [{CONFIG.get('name', '')}]: ").strip() or CONFIG.get("name", "")
    user = input(f"Login username [{CONFIG.get('username', 'admin')}]: ").strip() or CONFIG.get("username", "admin")
    while True:
        pw = getpass.getpass("Password (typing is hidden): ")
        if len(pw) < 8:
            print("  Use at least 8 characters.")
            continue
        if pw != getpass.getpass("Type it again: "):
            print("  They didn't match, try again.")
            continue
        break
    salt, h = hash_pw(pw)
    CONFIG.update({"name": name, "username": user, "salt": salt, "hash": h})
    os.makedirs(os.path.dirname(CONFIG_PATH), exist_ok=True)
    fd = os.open(CONFIG_PATH, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(CONFIG, f)
    print(f"\nSaved to {CONFIG_PATH}")


def server_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))     # sends nothing, just picks the LAN address
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return "SERVER-IP"


def need_root(what):
    if os.geteuid() != 0:
        sys.exit(f"Please run with sudo:  sudo python3 app.py {what}")


def install(port):
    need_root("--install")
    if not CONFIG.get("hash"):
        setup()
    os.makedirs(INSTALL_DIR, exist_ok=True)
    dest = os.path.join(INSTALL_DIR, "app.py")
    if os.path.realpath(__file__) != os.path.realpath(dest):
        shutil.copy2(os.path.realpath(__file__), dest)
    with open(SERVICE_FILE, "w") as f:
        f.write(f"""[Unit]
Description=Server GUI dashboard
After=network.target

[Service]
ExecStart={sys.executable} {dest} --host 0.0.0.0 --port {port}
Restart=always

[Install]
WantedBy=multi-user.target
""")
    for cmd in (["systemctl", "daemon-reload"], ["systemctl", "enable", "server-gui"],
                ["systemctl", "restart", "server-gui"]):
        subprocess.run(cmd, check=True)
    print(f"""
All set! The dashboard now runs in the background and starts automatically at boot.

  Open this in your browser:   http://{server_ip()}:{port}

You can close this terminal. If the page doesn't load and you use the ufw firewall:
  sudo ufw allow {port}/tcp
""")


def uninstall():
    need_root("--uninstall")
    subprocess.run(["systemctl", "disable", "--now", "server-gui"])
    for p in (SERVICE_FILE,):
        if os.path.exists(p):
            os.remove(p)
    subprocess.run(["systemctl", "daemon-reload"])
    print(f"Removed the service. (Your login settings are still in {CONFIG_PATH})")


LOGIN_PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><title>Sign in</title>
<style>
  *{box-sizing:border-box}
  body{margin:0;min-height:100vh;display:flex;align-items:center;justify-content:center;
       font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;
       background:linear-gradient(160deg,#1e2a4a,#3b2a5c);color:#fff}
  .box{width:100%;max-width:340px;padding:24px;text-align:center}
  .logo{width:76px;height:76px;border-radius:20px;margin:0 auto 18px;background:#4b7bec;display:flex;
       align-items:center;justify-content:center;font-size:36px;box-shadow:0 6px 18px rgba(0,0,0,.35)}
  h1{margin:0 0 6px;font-size:26px;font-weight:600}
  p{margin:0 0 26px;color:#c8cbe0;font-size:14px}
  input{width:100%;padding:13px 16px;margin:0 0 12px;border:0;border-radius:12px;font-size:15px;
        background:rgba(255,255,255,.15);color:#fff;outline:none}
  input::placeholder{color:#c8cbe0}
  input:focus{background:rgba(255,255,255,.22)}
  button{width:100%;padding:13px;border:0;border-radius:12px;font-size:15px;font-weight:600;
         background:#fff;color:#222;cursor:pointer;margin-top:6px}
  .err{background:rgba(235,59,90,.25);color:#ffd5dc;padding:10px;border-radius:10px;font-size:13px;margin:0 0 14px}
</style></head><body>
<form class="box" method="post" action="login">
  <div class="logo">🖥️</div>
  <h1>Welcome__NAME__</h1>
  <p>__HOST__ · sign in to continue</p>
  __ERR__
  <input name="username" placeholder="Username" autocomplete="username" autofocus required>
  <input name="password" type="password" placeholder="Password" autocomplete="current-password" required>
  <button>Sign in</button>
</form></body></html>"""


# ---------------------------------------------------------------- web page

PAGE = r"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Server</title>
<style>
  *{box-sizing:border-box}
  body{margin:0;font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;
       background:linear-gradient(160deg,#1e2a4a,#3b2a5c) fixed;color:#fff;min-height:100vh}
  header{display:flex;justify-content:space-between;align-items:center;padding:16px 24px;gap:12px}
  header h1{font-size:18px;margin:0;font-weight:600}
  .pill{background:rgba(255,255,255,.15);border:0;color:#fff;padding:8px 16px;border-radius:999px;
       margin-left:8px;cursor:pointer;font-size:14px}
  .pill.on{background:#fff;color:#222}
  main{padding:8px 24px 40px;max-width:1100px;margin:0 auto}
  .search{width:100%;max-width:320px;padding:10px 14px;border-radius:12px;border:0;margin:0 0 20px;
       background:rgba(255,255,255,.15);color:#fff;font-size:14px;outline:none}
  .search::placeholder{color:#ccc}
  .grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(96px,1fr));gap:24px 12px}
  .app{text-align:center;font-size:12px;cursor:pointer;border-radius:14px;padding:6px 2px}
  .app:hover{background:rgba(255,255,255,.08)}
  .icon{width:64px;height:64px;border-radius:16px;margin:0 auto 6px;display:flex;
       align-items:center;justify-content:center;font-size:28px;font-weight:700;position:relative;
       box-shadow:0 4px 12px rgba(0,0,0,.3);flex-shrink:0}
  .dot{position:absolute;right:-3px;top:-3px;width:14px;height:14px;border-radius:50%;border:2px solid #2a2a4a}
  .app span{display:block;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
  .card{background:rgba(255,255,255,.96);color:#222;border-radius:14px;overflow:hidden}
  .bar{display:flex;align-items:center;gap:8px;padding:10px 16px;border-bottom:1px solid #eee;font-size:14px;flex-wrap:wrap}
  .crumbs{flex:1}
  .crumbs a{color:#3366cc;cursor:pointer}
  .btn{border:0;border-radius:8px;padding:7px 14px;font-size:13px;cursor:pointer;background:#eef1f7;color:#222}
  .btn:hover{filter:brightness(.95)}
  .btn.blue{background:#3b6ef5;color:#fff}.btn.green{background:#20bf6b;color:#fff}
  .btn.red{background:#eb3b5a;color:#fff}.btn.orange{background:#fd9644;color:#fff}
  .btn:disabled{opacity:.5;cursor:wait}
  .row{display:flex;padding:10px 16px;border-bottom:1px solid #f2f2f2;font-size:14px;cursor:pointer}
  .row:hover{background:#f5f7ff}
  .row .n{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
  .row .s{width:90px;text-align:right;color:#888}
  .empty{padding:24px;text-align:center;color:#888}
  .apphead{display:flex;align-items:center;gap:18px;margin:0 0 20px}
  .apphead h2{margin:0;font-size:24px}.apphead p{margin:4px 0 0;color:#ccd;font-size:14px}
  .apphead .acts{margin-left:auto;display:flex;gap:8px;flex-wrap:wrap}
  .status{display:inline-block;font-size:12px;padding:2px 10px;border-radius:999px;margin-left:8px;vertical-align:middle}
  .subtabs{margin:0 0 14px}.subtabs .pill{margin:0 8px 0 0}
  table{width:100%;border-collapse:collapse;font-size:14px}
  td{padding:10px 16px;border-bottom:1px solid #f2f2f2;vertical-align:top;word-break:break-all}
  td:first-child{width:180px;color:#777;word-break:normal}
  pre{margin:0;padding:14px 16px;font:12px/1.5 ui-monospace,Menlo,Consolas,monospace;white-space:pre-wrap;
      word-break:break-all;max-height:65vh;overflow:auto;background:#1b1d28;color:#d6deeb}
  .chips{display:flex;gap:8px;flex-wrap:wrap;margin:0 0 14px}
  .chip{background:rgba(255,255,255,.15);border:0;color:#fff;padding:7px 12px;border-radius:10px;font-size:13px;cursor:pointer}
  .chip.on{background:#fff;color:#222}
  .modal{position:fixed;inset:0;background:rgba(0,0,0,.55);display:flex;align-items:center;justify-content:center;padding:20px;z-index:5}
  .modal .card{width:100%;max-width:1000px;height:90vh;display:flex;flex-direction:column}
  .modal .path{flex:1;font-family:ui-monospace,Menlo,monospace;font-size:13px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
  textarea{flex:1;border:0;padding:14px 16px;font:13px/1.5 ui-monospace,Menlo,Consolas,monospace;resize:none;outline:none;tab-size:4}
  #toast{position:fixed;bottom:24px;left:50%;transform:translateX(-50%);background:#222;color:#fff;padding:10px 18px;
      border-radius:10px;font-size:14px;white-space:pre-wrap;max-width:90vw;z-index:9;display:none}
  #toast.err{background:#c0392b}
</style></head><body>
<header><h1 id="host">Server</h1>
  <nav id="nav"><button class="pill on" data-t="apps">Apps</button><button class="pill" data-t="files">Files</button><a class="pill" href="logout" style="text-decoration:none">Log out</a></nav></header>
<main>
  <section id="vApps"><input class="search" id="search" placeholder="Search apps…"><div class="grid" id="grid"></div></section>
  <section id="vFiles" hidden><div class="card" id="mainBrowser"></div></section>
  <section id="vApp" hidden></section>
</main>
<div id="toast"></div>
<script>
const TOKEN = "__TOKEN__";
const $ = s => document.querySelector(s);
const enc = encodeURIComponent;
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const colors = ['#ff6b6b','#f7b731','#20bf6b','#0fb9b1','#4b7bec','#a55eea','#fd9644','#eb3b5a','#3867d6','#8854d0'];
const color = s => colors[[...s].reduce((a,c)=>a+c.charCodeAt(0),0) % colors.length];
const dotColor = st => st==='active' ? '#2ecc71' : st==='failed' ? '#e74c3c' : '#95a5a6';
const statusText = st => st==='active' ? 'running' : st==='failed' ? 'failed' : 'stopped';
const size = b => b<1024?b+' B':b<1048576?(b/1024).toFixed(1)+' KB':b<1073741824?(b/1048576).toFixed(1)+' MB':(b/1073741824).toFixed(1)+' GB';
async function call(url, body){
  const opt = body===undefined ? {} : {method:'POST', headers:{'Content-Type':'application/json','X-Token':TOKEN}, body:JSON.stringify(body)};
  const r = await fetch(url, opt);
  if(r.status===401){ location.href = 'login'; throw new Error('Signed out'); }
  const j = await r.json().catch(()=>({}));
  if(!r.ok){ const e = new Error(j.error || ('Error '+r.status)); e.status = r.status; throw e; }
  return j;
}
let toastTimer;
function toast(msg, err){ const t=$('#toast'); t.textContent=msg; t.className=err?'err':''; t.style.display='block';
  clearTimeout(toastTimer); toastTimer=setTimeout(()=>t.style.display='none', err?6000:2500); }

/* ---------- views ---------- */
function show(view){
  $('#vApps').hidden = view!=='apps'; $('#vFiles').hidden = view!=='files'; $('#vApp').hidden = view!=='app';
  $('#nav').querySelectorAll('button.pill').forEach(b => b.classList.toggle('on', b.dataset.t===view));
}
$('#nav').querySelectorAll('button.pill').forEach(b => b.onclick = () => {
  show(b.dataset.t);
  if(b.dataset.t==='apps') loadApps();
  if(b.dataset.t==='files' && !$('#mainBrowser').innerHTML) browse($('#mainBrowser'), '/');
});

/* ---------- home grid ---------- */
let APPS = [];
async function loadApps(){
  try { const r = await call('api/apps'); $('#host').textContent = r.host; APPS = r.apps; drawGrid(); }
  catch(e){ toast(e.message, true); }
}
function drawGrid(){
  const q = $('#search').value.toLowerCase();
  const list = APPS.filter(a => (a.name+' '+a.desc).toLowerCase().includes(q));
  $('#grid').innerHTML = list.length ? list.map((a,i) => `
    <div class="app" data-i="${APPS.indexOf(a)}" title="${esc(a.name)}\n${esc(a.desc)}">
      <div class="icon" style="background:${color(a.name)}">${esc(a.name[0].toUpperCase())}
        <div class="dot" style="background:${dotColor(a.status)}"></div></div>
      <span>${esc(a.name)}</span></div>`).join('')
    : '<div class="empty" style="color:#ccc">No apps found</div>';
  $('#grid').querySelectorAll('.app').forEach(el => el.onclick = () => openApp(APPS[el.dataset.i]));
}
$('#search').oninput = drawGrid;

/* ---------- app screen ---------- */
let CUR = null;
async function openApp(a){
  CUR = a; show('app');
  $('#vApp').innerHTML = `
    <button class="pill" id="back" style="margin:0 0 18px">‹ All apps</button>
    <div class="apphead">
      <div class="icon" style="background:${color(a.name)};margin:0">${esc(a.name[0].toUpperCase())}</div>
      <div><h2>${esc(a.name)} <span class="status" id="stPill"></span></h2><p id="desc">${esc(a.desc)}</p></div>
      <div class="acts">
        <button class="btn green" data-act="start">▶ Start</button>
        <button class="btn orange" data-act="restart">↻ Restart</button>
        <button class="btn red" data-act="stop">■ Stop</button>
      </div>
    </div>
    <div class="subtabs"><button class="pill on" data-s="overview">Overview</button><button class="pill" data-s="logs">Logs</button><button class="pill" data-s="files">Files</button></div>
    <div id="sub"></div>`;
  $('#back').onclick = () => { show('apps'); loadApps(); };
  $('#vApp').querySelectorAll('[data-act]').forEach(b => b.onclick = () => doAction(b.dataset.act));
  $('#vApp').querySelectorAll('[data-s]').forEach(b => b.onclick = () => subTab(b.dataset.s));
  await refreshApp(); subTab('overview');
}
let DETAIL = null;
async function refreshApp(){
  try { DETAIL = await call(`api/app?kind=${CUR.kind}&name=${enc(CUR.name)}`); }
  catch(e){ DETAIL = {info:[['Error', e.message]], paths:[], status:CUR.status}; }
  const p = $('#stPill'); p.textContent = statusText(DETAIL.status); p.style.background = dotColor(DETAIL.status);
  if(DETAIL.desc) $('#desc').textContent = DETAIL.desc;
}
function subTab(s){
  $('#vApp').querySelectorAll('[data-s]').forEach(b => b.classList.toggle('on', b.dataset.s===s));
  const sub = $('#sub');
  if(s==='overview'){
    sub.innerHTML = `<div class="card"><table>${DETAIL.info.map(([k,v]) => `<tr><td>${esc(k)}</td><td>${esc(v)}</td></tr>`).join('')}</table></div>`;
  } else if(s==='logs'){
    sub.innerHTML = `<div class="card"><div class="bar"><span style="flex:1">Latest log lines (newest at the bottom)</span>
      <select id="nLines" class="btn"><option>100</option><option selected>200</option><option>1000</option></select>
      <button class="btn blue" id="refLogs">↻ Refresh</button></div><pre id="logs">Loading…</pre></div>`;
    const load = async () => { const pre=$('#logs'); pre.textContent='Loading…';
      try { const r = await call(`api/logs?kind=${CUR.kind}&name=${enc(CUR.name)}&lines=${$('#nLines').value}`);
            pre.textContent = r.text; pre.scrollTop = pre.scrollHeight; }
      catch(e){ pre.textContent = e.message + '\n\nTip: start the dashboard with  sudo python3 app.py  to see all logs.'; } };
    $('#refLogs').onclick = load; $('#nLines').onchange = load; load();
  } else {
    if(!DETAIL.paths.length){ sub.innerHTML = `<div class="card"><div class="empty">No config folders found for this app. Use the Files tab at the top to browse the whole server.</div></div>`; return; }
    sub.innerHTML = `<div class="chips">${DETAIL.paths.map((p,i)=>`<button class="chip" data-i="${i}">${p.dir?'📁':'📄'} ${esc(p.label)}</button>`).join('')}</div><div class="card" id="appBrowser"></div>`;
    const chips = sub.querySelectorAll('.chip');
    chips.forEach(c => c.onclick = () => { const p = DETAIL.paths[c.dataset.i];
      if(p.dir){ chips.forEach(x=>x.classList.toggle('on', x===c)); browse($('#appBrowser'), p.path); } else openFile(p.path); });
    const firstDir = [...chips].find(c => DETAIL.paths[c.dataset.i].dir);
    if(firstDir) firstDir.click(); else $('#appBrowser').innerHTML = '<div class="empty">Click the file above to open it.</div>';
  }
}
async function doAction(act){
  if(act==='stop' && !confirm(`Stop ${CUR.name}?`)) return;
  const btns = $('#vApp').querySelectorAll('[data-act]'); btns.forEach(b=>b.disabled=true);
  try { await call('api/action', {kind:CUR.kind, name:CUR.name, action:act}); toast(`${CUR.name}: ${act} done`); }
  catch(e){ toast(e.message, true); }
  btns.forEach(b=>b.disabled=false);
  await refreshApp(); const on = $('#vApp').querySelector('[data-s].on'); if(on && on.dataset.s==='overview') subTab('overview');
}

/* ---------- file browser + editor ---------- */
async function browse(el, p){
  let d;
  try { d = await call('api/files?path='+enc(p)); }
  catch(e){ el.innerHTML = `<div class="empty">${esc(e.message)}</div>`; return; }
  const parts = d.path.split('/').filter(Boolean); let acc = '';
  const crumbs = '<a data-p="/">/</a> ' + parts.map(x => { acc += '/'+x; return `<a data-p="${esc(acc)}">${esc(x)}</a>`; }).join(' / ');
  const base = d.path==='/' ? '' : d.path;
  el.innerHTML = `<div class="bar"><div class="crumbs">${crumbs}</div><button class="btn" data-new>＋ New file</button></div>` +
    (d.entries.length ? d.entries.map(e => `<div class="row" data-p="${esc(base+'/'+e.name)}" data-dir="${e.dir}">
      <div class="n">${e.dir?'📁':'📄'} ${esc(e.name)}</div><div class="s">${e.dir?'':size(e.size)}</div></div>`).join('')
     : '<div class="empty">Empty folder</div>');
  el.querySelectorAll('.crumbs a').forEach(a => a.onclick = () => browse(el, a.dataset.p));
  el.querySelectorAll('.row').forEach(r => r.onclick = () => r.dataset.dir==='true' ? browse(el, r.dataset.p) : openFile(r.dataset.p, () => browse(el, d.path)));
  el.querySelector('[data-new]').onclick = async () => {
    const name = prompt('New file name:'); if(!name) return;
    if(name.includes('/')) return toast('Name only, no slashes', true);
    try { await call('api/write', {path: base+'/'+name, text:'', create:true}); await browse(el, d.path); openFile(base+'/'+name, () => browse(el, d.path)); }
    catch(e){ toast(e.message, true); }
  };
}
async function openFile(path, onSaved){
  let f;
  try { f = await call('api/read?path='+enc(path)); }
  catch(e){
    if(e.status===415){ window.open('api/download?path='+enc(path)); return; }
    return toast(e.message, true);
  }
  const m = document.createElement('div'); m.className='modal';
  m.innerHTML = `<div class="card"><div class="bar"><div class="path">${esc(f.path)}</div>
    <a class="btn" href="api/download?path=${enc(f.path)}" target="_blank">Download</a>
    <button class="btn blue" data-save>Save</button><button class="btn" data-close>Close</button></div><textarea spellcheck="false"></textarea></div>`;
  const ta = m.querySelector('textarea'); ta.value = f.text; let original = f.text;
  const close = () => { if(ta.value!==original && !confirm('Close without saving your changes?')) return; m.remove(); };
  const save = async () => {
    try { await call('api/write', {path:f.path, text:ta.value}); original = ta.value; toast('Saved ✓ (old copy kept in backups)'); onSaved && onSaved(); }
    catch(e){ toast(e.message, true); }
  };
  m.querySelector('[data-save]').onclick = save; m.querySelector('[data-close]').onclick = close;
  m.onclick = e => { if(e.target===m) close(); };
  ta.onkeydown = e => {
    if((e.ctrlKey||e.metaKey) && e.key==='s'){ e.preventDefault(); save(); }
    if(e.key==='Tab'){ e.preventDefault(); ta.setRangeText('\t', ta.selectionStart, ta.selectionEnd, 'end'); }
  };
  document.body.appendChild(m); ta.focus();
}
loadApps();
</script></body></html>"""


# ---------------------------------------------------------------- server

class Handler(BaseHTTPRequestHandler):
    def send(self, code, body, ctype="application/json"):
        data = body if isinstance(body, bytes) else body.encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def send_json(self, obj, code=200):
        self.send(code, json.dumps(obj))

    def host_ok(self):
        if not CHECK_HOST:
            return True
        h = self.headers.get("Host", "")
        h = h[:h.index("]") + 1] if h.startswith("[") and "]" in h else h.split(":")[0]
        return h in ALLOWED_HOSTS

    def session_id(self):
        for part in self.headers.get("Cookie", "").split(";"):
            k, _, v = part.strip().partition("=")
            if k == "sgui":
                return v
        return ""

    def logged_in(self):
        sid = self.session_id()
        exp = SESSIONS.get(sid)
        if exp and exp > time.time():
            SESSIONS[sid] = time.time() + SESSION_HOURS * 3600   # stay signed in while active
            return True
        SESSIONS.pop(sid, None)
        return False

    def redirect(self, where, cookie=None):
        self.send_response(303)
        self.send_header("Location", where)
        if cookie is not None:
            self.send_header("Set-Cookie", cookie)
        self.send_header("Content-Length", "0")
        self.end_headers()

    def login_page(self, err=""):
        name = CONFIG.get("name", "")
        page = (LOGIN_PAGE.replace("__NAME__", (", " + html_esc(name)) if name else "")
                .replace("__HOST__", html_esc(os.uname().nodename))
                .replace("__ERR__", f'<div class="err">{html_esc(err)}</div>' if err else ""))
        self.send(401 if err else 200, page, "text/html; charset=utf-8")

    def do_login(self):
        ip = self.client_address[0]
        count, until = FAILS.get(ip, (0, 0))
        if until > time.time():
            return self.login_page(f"Too many tries. Wait {int(until - time.time()) + 1} seconds.")
        length = min(int(self.headers.get("Content-Length") or 0), 4096)
        form = {k: v[0] for k, v in parse_qs(self.rfile.read(length).decode(errors="replace")).items()}
        if check_login(form.get("username", ""), form.get("password", "")):
            FAILS.pop(ip, None)
            sid = secrets.token_urlsafe(32)
            SESSIONS[sid] = time.time() + SESSION_HOURS * 3600
            return self.redirect("./", f"sgui={sid}; HttpOnly; SameSite=Strict; Path=/")
        count += 1
        FAILS[ip] = (count, time.time() + 60 if count >= 5 else 0)
        if count >= 5:
            FAILS[ip] = (0, time.time() + 60)
        self.login_page("Wrong username or password.")

    def handle_api(self, fn):
        if not self.host_ok():
            return self.send_json({"error": "bad host"}, 403)
        url = urlparse(self.path).path
        try:
            if url == "/login":
                if not CONFIG.get("hash"):
                    return self.send(500, "No login set up yet. On the server run:  sudo python3 app.py --setup",
                                     "text/plain; charset=utf-8")
                return self.do_login() if self.command == "POST" else self.login_page()
            if url == "/logout":
                SESSIONS.pop(self.session_id(), None)
                return self.redirect("login", "sgui=; Max-Age=0; Path=/")
            if CONFIG.get("hash") and not self.logged_in():
                if url == "/":
                    return self.redirect("login")
                raise ApiError(401, "please sign in")
            fn()
        except ApiError as e:
            self.send_json({"error": str(e)}, e.code)
        except Exception as e:  # keep the server alive on unexpected errors
            self.send_json({"error": f"{type(e).__name__}: {e}"}, 500)

    def do_GET(self):
        self.handle_api(self._get)

    def do_POST(self):
        self.handle_api(self._post)

    def _get(self):
        url = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(url.query).items()}
        if url.path == "/":
            self.send(200, PAGE.replace("__TOKEN__", TOKEN), "text/html; charset=utf-8")
        elif url.path == "/api/apps":
            self.send_json({"host": os.uname().nodename, "apps": list_apps()})
        elif url.path == "/api/app":
            self.send_json(app_details(q.get("kind"), q.get("name")))
        elif url.path == "/api/logs":
            self.send_json(app_logs(q.get("kind"), q.get("name"), q.get("lines")))
        elif url.path == "/api/files":
            self.send_json(list_dir(q.get("path", "/")))
        elif url.path == "/api/read":
            self.send_json(read_text(q.get("path", "")))
        elif url.path == "/api/download":
            full = safe_path(q.get("path", ""))
            if not os.path.isfile(full):
                raise ApiError(404, "file not found")
            try:
                with open(full, "rb") as f:
                    data = f.read()
            except PermissionError:
                raise ApiError(403, "permission denied")
            ctype = mimetypes.guess_type(full)[0] or "application/octet-stream"
            if ctype.startswith("text/") or ctype in ("application/json", "application/xml"):
                ctype += "; charset=utf-8"
            self.send(200, data, ctype)
        else:
            raise ApiError(404, "not found")

    def _post(self):
        if not secrets.compare_digest(self.headers.get("X-Token", ""), TOKEN):
            raise ApiError(403, "bad token - reload the page")
        try:
            body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or b"{}")
        except ValueError:
            raise ApiError(400, "bad request")
        path = urlparse(self.path).path
        if path == "/api/action":
            self.send_json(app_action(body.get("kind"), body.get("name"), body.get("action")))
        elif path == "/api/write":
            text = body.get("text")
            if not isinstance(text, str):
                raise ApiError(400, "bad request")
            self.send_json(write_text(body.get("path", ""), text, bool(body.get("create"))))
        else:
            raise ApiError(404, "not found")

    def log_message(self, fmt, *args):
        pass


def main():
    global ROOT, CHECK_HOST
    ap = argparse.ArgumentParser(description="Bare-bones server dashboard")
    ap.add_argument("--install", action="store_true", help="set up login and run in the background at every boot")
    ap.add_argument("--uninstall", action="store_true", help="remove the background service")
    ap.add_argument("--setup", action="store_true", help="set or change your name, username and password")
    ap.add_argument("--host", default=None,
                    help="address to listen on (default: whole network if a login is set up, else localhost only)")
    ap.add_argument("--port", type=int, default=8080)
    ap.add_argument("--root", default="/", help="top folder the file browser can see")
    a = ap.parse_args()
    load_config()
    if a.setup:
        return setup()
    if a.install:
        return install(a.port)
    if a.uninstall:
        return uninstall()

    ROOT = a.root
    has_login = bool(CONFIG.get("hash"))
    host = a.host or ("0.0.0.0" if has_login else "127.0.0.1")
    if host not in ("127.0.0.1", "localhost", "::1") and not has_login:
        sys.exit("Refusing to open this to the network without a login. Run:  sudo python3 app.py --setup")
    if host in ("0.0.0.0", "::"):
        CHECK_HOST = False
    else:
        ALLOWED_HOSTS.add(host)
    if os.geteuid() != 0:
        print("Note: not running as root. Start/stop and editing system files will need sudo.")
    shown = server_ip() if host in ("0.0.0.0", "::") else host
    print(f"Server GUI running at http://{shown}:{a.port}  (Ctrl+C to stop)")
    if not has_login:
        print("No login set up yet, so it only works on this machine. Run:  sudo python3 app.py --setup")
    ThreadingHTTPServer((host, a.port), Handler).serve_forever()


if __name__ == "__main__":
    main()
