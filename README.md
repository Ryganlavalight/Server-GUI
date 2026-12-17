# Server-GUI

A simple web dashboard for an Ubuntu/Debian server, so you don't have to live in the terminal.

- **Home screen:** iPhone-style grid of your services and Docker containers (green = running)
- **App screen:** overview, logs, config files you can edit, and Start / Restart / Stop buttons
- **Files:** browse the whole server and edit text files (old versions are backed up automatically)
- **Login page** with a welcome screen

One file, plain Python 3. Nothing to install.

## Install (one time)

On the server:

```bash
curl -L -o app.py https://raw.githubusercontent.com/Ryganlavalight/Server-GUI/main/app.py
sudo python3 app.py --install
```

It asks for your name, a username and a password, then prints the address to open,
e.g. `http://192.168.1.50:8080`. It runs in the background and starts at every boot.

If the page won't load: `sudo ufw allow 8080/tcp`

## Other commands

| Command | What it does |
|---|---|
| `sudo python3 app.py --setup` | Change name / username / password (then `sudo systemctl restart server-gui`) |
| `sudo python3 app.py --uninstall` | Remove the background service |
| `sudo python3 app.py` | Run it by hand (Ctrl+C to stop) |

To update: download `app.py` again and re-run `sudo python3 app.py --install`.

## Safety

Use it on your home network only. The connection isn't encrypted and the dashboard has full
control of the server, so don't open port 8080 to the internet. Your login is stored hashed in
`/etc/server-gui/config.json` on the server, never in this repo.
