"""Quick checks for the app-specific commands. Run: python3 -m unittest"""
import os
import re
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


if __name__ == "__main__":
    unittest.main()


class Sessions(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.saved = app.CONFIG_PATH, app.CONFIG, app.TOKEN
        app.CONFIG_PATH = os.path.join(self.dir.name, "config.json")
        app.CONFIG = {"hash": "h1"}
        app.SESSIONS.clear()

    def tearDown(self):
        app.CONFIG_PATH, app.CONFIG, app.TOKEN = self.saved
        app.SESSIONS.clear()
        self.dir.cleanup()

    def test_sign_ins_survive_a_restart(self):
        app.SESSIONS[app.sid_key("cookie")] = app.time.time() + 3600
        app.SESSIONS[app.sid_key("old")] = app.time.time() - 1
        token = app.TOKEN
        app.save_sessions()
        self.assertEqual(os.stat(app.sessions_path()).st_mode & 0o777, 0o600)
        with open(app.sessions_path()) as f:
            self.assertNotIn("cookie", f.read())            # only hashes on disk
        app.SESSIONS.clear()
        app.TOKEN = "new"
        app.load_sessions()
        self.assertEqual(list(app.SESSIONS), [app.sid_key("cookie")])
        self.assertEqual(app.TOKEN, token)

    def test_new_password_signs_everyone_out(self):
        app.SESSIONS[app.sid_key("cookie")] = app.time.time() + 3600
        app.save_sessions()
        app.SESSIONS.clear()
        app.CONFIG = {"hash": "h2"}
        app.load_sessions()
        self.assertEqual(app.SESSIONS, {})
