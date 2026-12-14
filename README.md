# InternetTimeMachine (itm)

Kleines Python-Programm (GPLv3), das Web-Anfragen über einen lokalen Proxy auf
Snapshots der archive.org Wayback Machine umleitet.

## Voraussetzungen

- Python 3 (nur Standardbibliothek)
- Optional: `openssl` (für HTTPS-MITM)
- Optional: Chromium/Chrome (für `--open` / GUI "Öffnen")

## Nutzung

GUI:

```bash
python3 itm.py
```

CLI:

```bash
python3 itm.py --year 2001
python3 itm.py 2001 --open http://example.com
python3 itm.py 2001 --system-proxy
```

Dann Browser-Proxy auf `http://127.0.0.1:18080` setzen (oder `--open` nutzen).
Mit `--system-proxy` wird der GNOME-System-Proxy temporär gesetzt und beim
Beenden wiederhergestellt.

## Verhalten

- Ziel: gewähltes Jahr (Snapshot wird innerhalb von ±3 Monaten gesucht).
- Kein Snapshot im Fenster: `TimeMachineError 404 Not Found`.
- Keine zukünftigen Daten (Datum nach dem aktuellen Datum wird abgelehnt).
- Beim Beenden wird der System-Proxy (falls gesetzt) wiederhergestellt.

## Lizenz

GPL-3.0-or-later. Siehe Header in `itm.py`.
