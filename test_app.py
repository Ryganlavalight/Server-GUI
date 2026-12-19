"""Quick checks for the app-specific commands. Run: python3 -m unittest"""
import os
import re
import shutil
import tempfile
import unittest

import app


def groups(target):
    return [g for pattern, g, _ in app.APP_COMMANDS if re.search(pattern, target)]


class AppCommands(unittest.TestCase):
    def test_patterns(self):
        cases = {
            "docker:ghcr.io/immich-app/immich-server:release": ["Immich"],
            "docker:ghcr.io/immich-app/immich-machine-learning:release": [],
            "docker:ghcr.io/immich-app/postgres:14-vectorchord0.4.3-pgvectors0.2.0": ["Database"],
            "docker:docker.io/valkey/valkey:8-bookworm": ["Database"],
            "docker:pihole/pihole:latest": ["Pi-hole"], "service:pihole-FTL": ["Pi-hole"],
            "service:tailscaled": ["Tailscale"], "docker:tailscale/tailscale:stable": ["Tailscale"],
            "docker:nextcloud:latest": ["Nextcloud"], "docker:lscr.io/linuxserver/nextcloud:latest": [],
            "docker:lscr.io/linuxserver/plex:latest": ["Plex"], "docker:prom/postgres-exporter": [],
            "service:ssh": ["SSH"], "service:sshd": ["SSH"], "service:wg-quick@wg0": ["WireGuard"],
            "docker:ghcr.io/home-assistant/home-assistant:stable": ["Home Assistant"],
        }
        for target, want in cases.items():
            self.assertEqual(groups(target), want, target)

    def test_table_is_well_formed(self):
        ids = [c[0] for _, _, cmds in app.APP_COMMANDS for c in cmds]
        self.assertEqual(len(ids), len(set(ids)))
        for _, _, cmds in app.APP_COMMANDS:
            for id, title, desc, cmd, *more in cmds:
                self.assertTrue(all(isinstance(x, str) for x in cmd), id)
                self.assertLessEqual(set(more[0] if more else {}), {"confirm", "param", "user"}, id)

    def test_docker_runs_inside_the_container(self):
        steps = app.app_commands("docker", "nc", "nextcloud:latest")[0]["steps"]
        self.assertEqual(steps, [["docker", "exec", "-u", "www-data", "nc", "php", "occ", "status"]])

    def test_typed_value_is_checked(self):
        step = app.param_cmd(["echo", "HOST"], ["HOST"])   # a container named HOST keeps its name
        self.assertEqual(step("example.com"), ("HOST example.com\n", 0))
        for bad in ("", "-rf", "a;b", "a b", "$(id)", "x" * 254):
            self.assertEqual(step(bad)[1], 1, bad)

    def test_downloads_never_open_as_web_pages(self):
        headers = lambda name: app.download_headers("/srv/" + name)
        self.assertEqual(headers("a.html")[0], "text/plain; charset=utf-8")   # its source, not a page
        for risky in ("a.svg", "a.xhtml", "a"):
            self.assertTrue(headers(risky)[1].startswith("attachment"), risky)
        for fine in ("a.png", "a.mp4", "a.pdf", "a.txt"):
            self.assertTrue(headers(fine)[1].startswith("inline"), fine)
        self.assertEqual(headers("my\r\nfile.txt")[1], "inline; filename*=UTF-8''my%0D%0Afile.txt")   # no header tricks

    def test_server_section(self):
        ids = [a["id"] for a in app.cp_actions("server")]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertLessEqual({"about", "boot", "timers", "bigfiles"}, set(ids))
        self.assertEqual(app.cp_info("server"), {})


class ReviewFixes(unittest.TestCase):
    def test_compose_keeps_every_file(self):
        s = {"name": "p", "dir": "/w", "files": ["/w/compose.yml", "/w/compose.override.yml"]}
        cmd = app.compose_base(["docker", "compose"], s)
        self.assertEqual(cmd.count("-f"), 2)
        self.assertIn("/w/compose.override.yml", cmd)

    def test_system_folders_refused(self):
        for bad in ("/", "//etc", "/etc/"):
            with self.assertRaises(app.ApiError, msg=bad):
                app.store_render("filebrowser", {"files": bad}, check=False)

    def test_delete_in_trash_frees_space(self):
        tmp = tempfile.mkdtemp()
        old, app.TRASH_DIR = app.TRASH_DIR, os.path.join(tmp, "trash")
        try:
            f = os.path.join(tmp, "x.txt")
            open(f, "w").close()
            app.delete_path(f)
            inside = [os.path.join(r, n) for r, _, ns in os.walk(app.TRASH_DIR) for n in ns]
            self.assertEqual(len(inside), 1)
            app.delete_path(inside[0])
            self.assertFalse(os.path.exists(inside[0]))
        finally:
            app.TRASH_DIR = old


class FilePaths(unittest.TestCase):
    """The file manager must never reach outside the folder it was started on."""
    def setUp(self):
        self.tmp = os.path.realpath(tempfile.mkdtemp())
        self.root = os.path.join(self.tmp, "root")
        os.makedirs(os.path.join(self.root, "docs"))
        os.makedirs(os.path.join(self.tmp, "root2"))                 # a sibling that shares the name's start
        os.symlink(self.tmp, os.path.join(self.root, "out"))         # a link that points outside
        os.symlink(os.path.join(self.tmp, "root2"), os.path.join(self.root, "sib"))
        self.old = app.ROOT, app.TRASH_DIR
        app.ROOT, app.TRASH_DIR = self.root, os.path.join(self.tmp, "trash")

    def tearDown(self):
        app.ROOT, app.TRASH_DIR = self.old
        shutil.rmtree(self.tmp)

    def test_inside_is_allowed(self):
        self.assertEqual(app.safe_path("/docs"), os.path.join(self.root, "docs"))
        self.assertEqual(app.safe_path(""), self.root)
        self.assertEqual(app.rel(app.safe_path("/docs")), "/docs")

    def test_links_out_are_refused(self):
        for bad in ("/out", "/out/root2", "/sib", "docs/../out", "/docs/../../..", "../root2"):
            with self.assertRaises(app.ApiError, msg=bad) as e:
                app.safe_path(bad)
            self.assertEqual(e.exception.code, 403)

    def test_top_folder_cannot_be_deleted(self):   # started with --root, "/" is that folder
        for bad in ("/", "", "/..", "//", "/docs/.."):
            with self.assertRaises(app.ApiError, msg=bad):
                app.delete_path(bad)
        self.assertTrue(os.path.isdir(self.root))

    def test_rename_takes_a_name_only(self):
        for bad in ("", ".", "..", "a/b", "../x"):
            with self.assertRaises(app.ApiError, msg=bad):
                app.rename_path("/docs", bad)
        self.assertTrue(os.path.isdir(os.path.join(self.root, "docs")))


class Login(unittest.TestCase):
    """Sign in through the real web server, and lock out after 5 wrong tries."""
    def setUp(self):
        import http.server, threading
        salt, h = app.hash_pw("correct horse")
        self.saved = app.CONFIG, app.CHECK_HOST
        app.CONFIG, app.CHECK_HOST = {"username": "admin", "salt": salt, "hash": h}, False
        app.FAILS.clear()
        self.srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), app.Handler)
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()

    def tearDown(self):
        self.srv.shutdown()
        self.srv.server_close()
        app.CONFIG, app.CHECK_HOST = self.saved
        app.FAILS.clear()

    def login(self, user, pw):
        import http.client, urllib.parse
        c = http.client.HTTPConnection("127.0.0.1", self.srv.server_address[1], timeout=10)
        c.request("POST", "/login", urllib.parse.urlencode({"username": user, "password": pw}),
                  {"Content-Type": "application/x-www-form-urlencoded"})
        r = c.getresponse()
        body = r.read().decode()
        c.close()
        return r.status, r.getheader("Set-Cookie") or "", body

    def test_check_login(self):
        self.assertTrue(app.check_login("admin", "correct horse"))
        for user, pw in (("admin", "wrong"), ("Admin", "correct horse"), ("", ""), ("admin", "")):
            self.assertFalse(app.check_login(user, pw), (user, pw))
        app.CONFIG = {}
        self.assertFalse(app.check_login("admin", "correct horse"))      # no login set up: nobody gets in

    def test_right_password_signs_in(self):
        status, cookie, _ = self.login("admin", "correct horse")
        self.assertEqual(status, 303)
        sid = cookie.split(";")[0].split("=", 1)[1]
        self.assertIn(sid, app.SESSIONS)
        self.assertIn("HttpOnly", cookie)
        app.SESSIONS.pop(sid)

    def test_wrong_password_is_refused(self):
        status, cookie, body = self.login("admin", "nope")
        self.assertEqual((status, cookie), (401, ""))
        self.assertIn("Wrong username or password", body)

    def test_lockout_after_five_wrong_tries(self):
        for _ in range(5):
            self.assertEqual(self.login("admin", "nope")[0], 401)
        status, cookie, body = self.login("admin", "correct horse")    # even the right password waits
        self.assertEqual((status, cookie), (401, ""))
        self.assertIn("Too many tries", body)
        count, until = app.FAILS["127.0.0.1"]
        app.FAILS["127.0.0.1"] = (count, until - 61)                    # the minute is up
        self.assertEqual(self.login("admin", "correct horse")[0], 303)
        self.assertNotIn("127.0.0.1", app.FAILS)                       # and the count starts over

    def test_success_resets_the_count(self):
        for _ in range(4):
            self.login("admin", "nope")
        self.assertEqual(self.login("admin", "correct horse")[0], 303)
        for _ in range(4):
            self.login("admin", "nope")
        self.assertEqual(self.login("admin", "correct horse")[0], 303)   # 8 wrong in all, never 5 in a row


class ControlPanelInput(unittest.TestCase):
    """Bad input to Control Panel actions is refused before any command runs."""
    def setUp(self):
        from unittest import mock
        self.ran = []
        for p in (mock.patch.object(app, "need_admin", lambda: None),
                  mock.patch.object(app, "run_ok", lambda cmd, stdin=None, timeout=30: self.ran.append(cmd)),
                  mock.patch.object(app, "run", lambda cmd: "UTC\nEurope/London\n")):
            p.start()
            self.addCleanup(p.stop)

    def refused(self, fn, body):
        with self.assertRaises(app.ApiError, msg=body) as e:
            fn(body)
        self.assertIn(e.exception.code, (400, 404), body)
        self.assertEqual(self.ran, [], body)

    def test_unknown_actions(self):
        for fn in app.CP_OPS.values():
            self.refused(fn, {"op": "rm -rf /", "name": "ok"})

    def test_user_names(self):
        for bad in ("", "Root", "-x", "1abc", "a;b", "a b", "a/b", "$(id)", "a" * 33):
            self.refused(app.cp_users, {"op": "add", "name": bad, "password": "goodpassword"})

    def test_passwords(self):
        for bad in (None, 12345678, "short", "a" * 201, "pass:word1", "password\\nroot:x"):
            self.assertRaises(app.ApiError, app.check_password, bad)
        self.assertEqual(app.check_password("good pass 123!"), "good pass 123!")

    def test_hostname(self):
        for bad in ("", "-bad", "bad-", "a_b", "a.b", "a;reboot", "a b", "a" * 64):
            self.refused(app.cp_network, {"op": "hostname", "name": bad})
        app.cp_network({"op": "hostname", "name": "my-server"})
        self.assertEqual(self.ran, [["hostnamectl", "set-hostname", "my-server"]])

    def test_firewall_port(self):
        for bad in ("", "ssh", "22;reboot", "22 23", "22/icmp", "-22", "123456"):
            for op in ("allow", "deny", "delete"):
                self.refused(app.cp_security, {"op": op, "port": bad})
        app.cp_security({"op": "allow", "port": "8080/tcp"})
        app.cp_security({"op": "delete", "port": "6000:6010/udp"})
        self.assertEqual(self.ran, [["ufw", "allow", "8080/tcp"], ["ufw", "delete", "allow", "6000:6010/udp"]])

    def test_time_zone(self):
        for bad in ("", "Mars/Base", "../../etc/passwd", "UTC; reboot"):
            self.refused(app.cp_time, {"op": "timezone", "tz": bad})
        app.cp_time({"op": "timezone", "tz": "Europe/London"})
        self.assertEqual(self.ran, [["timedatectl", "set-timezone", "Europe/London"]])

    def test_share_name(self):
        from unittest import mock
        with mock.patch("os.path.isfile", return_value=True), mock.patch.object(app, "read", return_value=""):
            for bad in ("", "a b", "a]b", "[global]", "a/b", "x" * 41):
                self.refused(app.cp_shares, {"op": "add", "name": bad, "path": "/srv/x"})
            for bad in ("srv/x", "/srv/../etc", "/etc", "/home", "/srv/x;y", "/srv/x\\n[evil]"):
                self.refused(app.cp_shares, {"op": "add", "name": "ok", "path": bad})


if __name__ == "__main__":
    unittest.main()
