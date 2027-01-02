# Server-GUI

A simple web dashboard for an Ubuntu/Debian server, so you don't have to live in the terminal.

- **Home screen:** iPhone-style grid of your services and Docker containers (green = running),
  live CPU / memory / disk / temperature, search, filters (Running / Stopped / Failed) and ★ favorites
- **🗂 Categories:** apps sorted into sections (Media, Files & backups, Network & security, Websites,
  Smart home, Health & logs, Games…); system services are tucked away in a collapsed section.
  **All** shows every app in your own order. Change any app's category on its Overview tab
- **App screen:** overview, live logs with search, config files you can edit, Start / Restart / Stop
- **Home screen like a phone:** clock & weather, real app logos, drag to rearrange, drop one app on
  another to make a folder (on a phone: press and hold), ↗ Open button to each app's own web page
- **Quick search:** press Ctrl+K (or /) and type: "restart plex", "logs nginx", "/etc", "settings"…
- **Phone layout:** bottom tab bar; add it to your home screen to use it like an app
- **⚡ Actions (on each app):** one-click Check for update / Update, Test config, Reload, Start at
  boot, Full status, Recent errors, Network ports, Disk space used, plus commands made for that app:
  Tailscale (devices, ping a device, exit nodes), Pi-hole (pause blocking, is a website blocked?),
  Immich (accounts, database check), Nextcloud (rescan files, maintenance mode off), Jellyfin / Plex
  (health, graphics card), Home Assistant (check config), Minecraft (who's playing, save), and more
  for Vaultwarden, Ollama, Gitea, databases, Docker, SSH, file sharing, fail2ban and WireGuard
- **🎛️ Control Panel:** Users (add, password, admin, lock, delete), File sharing (Samba shares),
  Devices & drives, Hardware & power, Network (server name, addresses, Tailscale), Security
  (firewall rules, SSH, failed sign-ins), Logs, Date & time, **🤖 AI** (see below), Docker, **🔧 Server commands** (processor,
  memory sticks, graphics card, cable speed, slow startup, scheduled tasks, big files, RAID / ZFS health).
  **✎ Arrange** moves its sections, hides one (⊖) or puts it back; Ctrl+K still finds a hidden one
- **🧰 All tools (in the Control Panel):** everyday server commands: health check, failed services, kernel warnings, disk health,
  biggest folders, cleanup, IP addresses, open ports, ping, firewall, who's logged in, restart/shut down.
  Every button shows the real Linux command it runs, so you learn them as you go.
- **Monitor:** a Task Manager: CPU (per core), memory, network, disks, storage with live graphs,
  temperatures (tap the box for every sensor) and every fan (**✎ Name** a fan, or mute its alert). **✎ Arrange** moves
  the boxes where you want them, hides one (⊖) or puts it back;
  **🧲 Close gaps** lets the others move up, **📌 Free** leaves every box where you put it. Docker's networks go by the app's name; a Processes tab where you can end tasks (hold Shift to force kill)
- **📅 History (on Monitor):** the last day or week of CPU, memory, temperatures, water and fans, with the lowest and highest of each.
  Saved every 5 minutes and kept for 7 days. The AI sees the last day too, so ask it "did anything run hot last night?"
- **💻 Terminal:** a real shell in the browser (like SSH), with extra keys on the phone (Esc, Tab, Ctrl, arrows).
  Off until you turn it on in Settings with your password; logs in as your normal account
- **🛍️ App Store:** 25 popular self-hosted apps (Jellyfin, Plex, Pi-hole, Nextcloud, Immich, Syncthing,
  Duplicati, Vaultwarden, Home Assistant, code-server, Minecraft…) installed with Docker in one click.
  You pick the port and folders, see the compose file before it runs, and get warned about port clashes
- **🐳 Docker apps** (tap 🐳 Docker on the home screen, or the Docker app itself): edit any compose file,
  deploy, update (pull newest), start/stop, remove, update all; or make a new container from a simple form
- **Live info:** Pi-hole / AdGuard ads blocked, Jellyfin / Plex who's watching, on the home screen
- **Updates:** see available system updates (security ones flagged) and install them with one click,
  or schedule automatic OS + Docker app updates on the days and time you choose
- **Updating Server GUI itself:** the Updates page has a button for the newest version and one to go back to the version
  you had before. You stay signed in while it restarts. It won't start while updates or a command are running
- **Remote access:** Tailscale status and one-click HTTPS (`tailscale serve`), so it installs as a phone app
- **🔔 Notifications:** updates waiting, restart required, failed apps, disk almost full, running hot, a drive that's failing or getting worse
- **💬 Discord bot:** the same alerts on your phone, plus a stopped Docker app asks "Restart it?" with a
  button. Look things up in your channel with **/status**, **/apps**, **/temps**, **/fans**, **/top**, **/storage**,
  **/network**, **/logins** (SSH), **/live** (Jellyfin, Plex, Pi-hole, AdGuard), **/logs** and **/notes** (what the AI remembers).
  Do things with **/start**, **/stop**, **/restart**, **/updates**, **/reboot**, **/shutdown** or **/run** (any command,
  once you turn it on). **/tool** presses any one-click button from the Control Panel and All tools, **/manage** any button from
  an app's Actions tab, and **/gui** updates the dashboard or goes back a version. **/help** lists them all. You also get a report at 8 am and 5 pm. After the server was down, it tells you for how long.
  With Wazuh, **/security** and the 8 am report sum up the last day's security alerts.
  Nothing is changed or run until you tap the button
- **🤖 Local AI (optional):** with Ollama on the server, chat with it on the dashboard's **🤖 AI chat** page, ask with
  **/ask** in Discord, or tap **🤖 Explain** under an alert, log or security summary for a plain-English answer.
  It runs on your own server, so there's no AI bill. **It looks things up by itself:** ask "are my drives healthy?" or "why did
  Sonarr stop?" and it presses the dashboard's look-only buttons and reads app logs until it knows, then says what it looked at.
  It can't press a button that changes something.
  **It can talk:** the AI chat page reads its answers out loud with a voice from your own phone or computer (pick one, or **🔇 Voice off**).
  Tap **🎤** to talk to it: in Chrome on a computer, over https. It turns your voice into text on that computer (it downloads your language once),
  and a browser that can't promise that isn't used. On an iPhone or in Safari you use the device's own dictation, like the 🎤 on the keyboard.
  **It remembers:** tell it something about your server ("6 fans pull
  air in and 4 push it out") and it notes it by itself, for every new chat, on the page and in Discord.
  **Control Panel → 🤖 AI** shows all of it: whether it's awake, its notes (fix one, forget one, add one), the files it
  lives in, and everything it reads before an answer. Edit its instructions there to change how it talks or what it does;
  **Put the original back** undoes that. **🎮 Games** above the chat has tic-tac-toe, Connect Four, Battleship, Blackjack, Twenty
  Questions and hangman against it.
  The AI picks its moves and words, and the dashboard keeps the board and the cards and points out the good moves, because it
  overlooks those by itself. It never sees your ships or your face-down card. Your scores stay in that browser
- **🗓️ Calendar** (under **More**): a copy of your calendar page from Claude, with its ticks. A scheduled Claude task saves it twice a day in
  `my-calendar`, a private repository on your GitHub, and the dashboard checks there every 30 minutes with a key that can only read it.
  It's for looking: tick things off in Claude. If GitHub can't be reached, the last copy stays up
- **Files:** browse, edit, upload (button or drag & drop), new file/folder, rename, delete to trash. **🗑 Trash** shows where each
  thing was, and **↩ Restore** puts it back (never over something newer). In the editor, **🕘 Old versions** brings back an earlier save
- **⚙ Settings:** choose what the home screen shows (clock, date, weather, CPU, memory, disk, temperature,
  up time, live info, search), clock style and size, 12/24-hour, seconds, icon size, which apps appear,
  plus wallpapers, your own picture, accent color, font and icon shape
- **👤 Profile:** your name, a dashboard name (e.g. "Reigen's Server"), a tagline, a profile picture
  (top bar and sign-in page) and a "Good evening, Reigen 👋" greeting. Effects: glass see-through cards,
  an animated glowing wallpaper and smooth animations (skipped if your device is set to reduce motion)
- **Login page** with a welcome screen
- **Startup animations:** after you sign in, one of fourteen full HD films plays, with sound, in a random
  order where each plays once, across all your devices, before any repeats: Starlight,
  Hacker, Ocean, Fire, Storm, Aurora, Liquid metal, Ink, Frozen, Black hole, Tank,
  Supernova, Bullet or F-22. The dashboard downloads them once (232 MB) into a `boot` folder next to its `app.py`
  ([credits](boot/CREDITS.txt); 5 to 8 seconds; tap **Skip** at the bottom to go straight in; off if your device is set to reduce motion)

One file, plain Python 3. Nothing to install.

## Install (one time)

On the server:

```bash
curl -L -o app.py https://raw.githubusercontent.com/Ryganlavalight/Server-GUI/main/app.py
sudo python3 app.py --install
```

It asks for your name, a username and a password, then prints the address to open.

If the page won't load: `sudo ufw allow 8080/tcp`

## Discord bot (optional)

1. Make a private Discord server (or use yours) with a channel for the bot.
2. At discord.com/developers/applications: **New Application** → **Bot** → **Reset Token** → **Copy**.
3. In the dashboard: **Settings → 💬 Discord**, paste the token, **Save**.
4. Press **Add … to your Discord server** and pick your server.
5. In Discord turn on Developer Mode (Settings → Advanced), then right-click the channel → **Copy Channel ID**.
   Paste it in the dashboard and **Save**. The bot says hi in the channel; try **/status**.

## Local AI (optional)

For an NVIDIA graphics card with 16 GB of memory. On the server:

1. Graphics driver: `sudo apt install -y ubuntu-drivers-common && sudo ubuntu-drivers install`, then `sudo reboot`.
   Afterwards `nvidia-smi` should show your card.
2. Ollama: `curl -fsSL https://ollama.com/install.sh | sh`
3. A model (about 14 GB): `ollama pull gpt-oss:20b`
4. Open **🤖 AI chat** on the dashboard (under **More** on a phone), or in Discord type **/ask** how is my server doing?
   **Settings → 💬 Discord** shows which model it uses.

## Other commands

| Command | What it does |
|---|---|
| `sudo python3 /opt/server-gui/app.py --update` | Download the newest version from GitHub and restart |
| `sudo python3 /opt/server-gui/app.py --go-back` | Put back the version you had before the last update |
| `sudo python3 app.py --setup` | Change name / username / password (then `sudo systemctl restart server-gui`) |
| `sudo python3 app.py --uninstall` | Remove the background service |
| `sudo python3 app.py` | Run it by hand (Ctrl+C to stop) |

Deleted files go to `/root/.server-gui-trash/` and every edited file keeps its old version in
`/root/.server-gui-backups/`, so mistakes can be undone.
Files on another drive can't go to the trash: deleting or replacing one there is for good, and it asks you first.
Whole drives and the folders the system needs can't be deleted or renamed. New files get the owner of the folder they're in, so your apps can use them.

Case fans don't show up? On most ASUS boards this turns the motherboard's sensors on, now and at every start:
`sudo modprobe nct6775` and `echo nct6775 | sudo tee /etc/modules-load.d/nct6775.conf`.

## Heat and fan alerts

With the Discord bot on, it looks once a minute and posts when:

- a fan it has seen spinning stops (a graphics card's fan only while the card is hot);
- a part stays within 15°C of its limit, or climbs 15°C or more within 10 minutes and gets close to that.

Corsair cooling: if a cron job saves liquidctl's JSON in `/var/lib/cooling/status.json`, the pump, "Corsair fan" and water
readings are in the Monitor page's **Corsair cooling** box, **/status**, the daily reports and what the AI sees. The bot
posts when the pump (urgent: it pings you) or a Corsair fan it has seen spinning reads 0 RPM twice in a row. If the file is missing or over 15 minutes old, it says the
readings are unavailable. It only reads that file, and never runs liquidctl or changes a fan's speed.

The alert says what's hot, how fast the fans spin, what's working the server hardest and what to do. The local AI adds
its own advice if it's running. **Restart** and **Shut down** only happen when you tap them, and Shut down asks again first.

## Drive health

Every hour it asks each drive how it's doing. The answer is in the drive's box on the Monitor page and in the daily reports, and
the bell and the Discord bot warn you when a drive says it's failing, has damaged spots, or has used 90% of its expected life.
It needs smartmontools: **Control Panel → Devices & drives → Install disk health tool**. Sleeping hard disks aren't woken up.

## Safety

Use it on your home network only. The connection isn't encrypted and the dashboard has full
control of the server, so don't open port 8080 to the internet.

App Store apps live in `/srv/apps/<name>/compose.yaml` (readable by root only, since they can hold
passwords). Your profile picture is the one thing shown before you sign in (on the sign-in page).
Control Panel changes use fixed commands with checked input, never a typed shell line, and it won't
let you remove, lock or demote the last working admin account. Live-info API keys are kept in `/etc/server-gui/widgets.json`, also root only.
With Tailscale, you can reach the dashboard from your phone anywhere without opening any ports.
A sign-in only works from the device address it was made from, since the other web apps on the server see the
dashboard's cookie too. This also works through Tailscale's HTTPS. If your device's address changes, it asks you to sign in again.
Sign-ins are kept in `/etc/server-gui/sessions.json` (root only, scrambled) so a restart doesn't sign you out.
The terminal downloads xterm.js once from registry.npmjs.org and checks it against a fixed checksum before using it.
The calendar page and its GitHub key are in `/etc/server-gui/calendar.json`, root only. The page runs walled off from the dashboard,
so nothing in it can press a button or see your sign-in. It loads its two fonts from Google.
The Discord bot only obeys the person who made it (anyone else gets a polite no), restarts nothing without
your tap, and keeps its token in `/etc/server-gui/discord.json`, root only. It connects out to Discord, so no port is opened.
**/run** is off until you turn it on with your dashboard password. It runs as the Terminal's account (not root
unless you chose root there), shows the command and waits for your tap, and stops anything still running after 10 minutes.
Since your Discord account can then run commands on the server, turn on two-factor login in Discord.
The AI looks and answers: by itself it can only press buttons that show something (the ones **/tool** presses without asking) and
read app logs, up to 6 for each question. It can't change anything, or type commands of its own. A look that contacts an address, like Ping test, only
takes one you typed yourself. **🤖 Explain** and heat alerts look nothing up. It runs in Ollama on this server, so your questions,
the server's status, app logs and what it looks up go to it and not to an AI company. Answers to **/ask** and **🤖 Explain** show up
in your Discord channel like the bot's other messages; the AI chat page keeps your chat in that browser only.
If you edit one of the texts it reads, your version is kept in `/etc/server-gui` (`ai-instructions.txt`, `ai-page.txt`,
`ai-discord.txt` or `ai-learn.txt`), and dashboard updates leave it alone. Its notes are in `/etc/server-gui/ai-notes.txt` on the server, one fact a line. It writes them after an answer, from your own
messages only: not from logs, alerts or longer text you paste on the page. In Discord it can't tell what you pasted. Ask it
"what do you remember?", or tell it to correct or forget something. **Control Panel → 🤖 AI** lists them too, with buttons to fix or
forget each one and **What changed in the AI's notes**, which shows the last 100 changes. It can be wrong, so check a command it suggests before you run it.
**/security** only reads Wazuh's alert file.
