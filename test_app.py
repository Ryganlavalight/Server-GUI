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


class DiscordBot(unittest.TestCase):
    def test_frames(self):
        import io
        # what we send Discord is masked; the dashboard's own reader (made for masked browser frames) decodes it
        body = b'{"op":1}' * 40
        self.assertEqual(app.ws_read_frame(io.BytesIO(app.ws_frame(1, body, mask=True))), (1, body))
        buf = bytearray(app.ws_frame(1, b"hi") + app.ws_frame(1, b"x" * 300))
        self.assertEqual(app.ws_take(buf), (0x80, 1, b"hi"))
        self.assertIsNone(app.ws_take(bytearray(buf[:50])))         # half a frame: wait for the rest
        self.assertEqual(app.ws_take(buf), (0x80, 1, b"x" * 300))
        self.assertEqual(buf, bytearray())

    def test_alerts(self):
        watched = set()
        jelly = {"kind": "docker", "name": "jellyfin", "status": "active"}
        old = {"kind": "docker", "name": "old_thing", "status": "inactive"}
        ssh = {"kind": "service", "name": "ssh", "status": "failed"}
        disk = {"key": "disk:/", "icon": "💾", "title": "Disk / is 95% full", "detail": "5 GB free"}
        failed = {"key": "failed", "icon": "⛔", "title": "1 app failed", "detail": "ssh"}
        now = app.discord_alerts([disk, failed], [jelly, old, ssh], watched)
        self.assertEqual(set(now), {"disk:/", "app:service:ssh"})    # a container already stopped is no news
        now = app.discord_alerts([], [dict(jelly, status="inactive"), old], watched)
        self.assertEqual(set(now), {"app:docker:jellyfin"})         # it was running and then stopped: a crash
        self.assertEqual(now["app:docker:jellyfin"][0], "🛑 jellyfin stopped")
        app.discord_alerts([], [], watched)
        self.assertEqual(watched, set())                            # removed apps are forgotten

    def test_only_owner(self):
        sent, acted = [], []
        orig = app.discord_api, app.app_action
        app.discord_api = lambda method, path, body=None, token=None: sent.append(body) or {}
        app.app_action = lambda *a: acted.append(a)
        app.DISCORD["owner"] = "111"
        try:
            tap = {"id": "1", "token": "t", "application_id": "9", "type": 3,
                   "data": {"custom_id": "restart:docker:jellyfin"}, "message": {"content": "**🛑 jellyfin stopped**"}}
            app.discord_interaction(dict(tap, member={"user": {"id": "222"}}))
            self.assertEqual(acted, [])                             # a stranger's tap does nothing
            self.assertIn("only take orders", sent[-1]["data"]["content"])
            app.discord_interaction(dict(tap, member={"user": {"id": "111"}}))
            self.assertEqual(acted, [("docker", "jellyfin", "restart")])
            self.assertIn("Restarted", sent[-1]["content"])
        finally:
            app.discord_api, app.app_action = orig
            app.DISCORD["owner"] = ""

    def test_settings_refuse_bad_input(self):
        orig = app.CONFIG_PATH
        with tempfile.TemporaryDirectory() as d:
            app.CONFIG_PATH = os.path.join(d, "config.json")
            try:
                for body in ({"token": "my password"}, {"channel": "123"}):
                    with self.assertRaises(app.ApiError):
                        app.set_discord(body)                       # refused before anything is sent to Discord
            finally:
                app.CONFIG_PATH = orig

    def test_newer(self):
        self.assertTrue(app.newer("0.10.0", "0.9.9"))
        self.assertFalse(app.newer("0.8.4", "0.9.0"))               # main is older than this test version: no alert
