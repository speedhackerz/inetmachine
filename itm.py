#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
InternetTimeMachine (itm) - Browse the web as it was in a chosen year.

Copyright (C) 2026  InternetTimeMachine contributors

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or
(at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program.  If not, see <https://www.gnu.org/licenses/>.

SPDX-License-Identifier: GPL-3.0-or-later
"""

from __future__ import annotations

import argparse
import datetime as _dt
import email.utils
import hashlib
import html
import io
import json
import os
import queue
import re
import select
import shutil
import socket
import socketserver
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from http.server import BaseHTTPRequestHandler

VERSION = "1.0.0"
NAME = "InternetTimeMachine"
SHORT = "itm"
WAYBACK_AVAIL = "https://archive.org/wayback/available"
WAYBACK_WEB = "https://web.archive.org/web"
USER_AGENT = f"{SHORT}/{VERSION} (+https://archive.org/web/)"
MAX_WINDOW_DAYS = 90  # 3 months
DEFAULT_PORT = 18080
CONNECT_TIMEOUT = 15
READ_TIMEOUT = 30
MAX_CACHE = 4096
HOP_BY_HOP = {
    "connection", "keep-alive", "proxy-authenticate", "proxy-authorization",
    "te", "trailers", "transfer-encoding", "upgrade", "proxy-connection",
}


class TimeMachineError(Exception):
    """Raised when no archived snapshot is available for the requested time."""


def _now_utc() -> _dt.datetime:
    return _dt.datetime.now(_dt.timezone.utc)


def _year_to_target(year: int) -> _dt.datetime:
    """Target timestamp for a year (mid-year, noon UTC) for best snapshot coverage."""
    target = _dt.datetime(year, 6, 15, 12, 0, 0, tzinfo=_dt.timezone.utc)
    now = _now_utc()
    if target > now:
        # Never use a future target date (e.g. current year but mid-year is ahead).
        target = now - _dt.timedelta(hours=1)
    return target


def _parse_ts(ts: str) -> _dt.datetime:
    # Wayback timestamps: YYYYMMDDhhmmss (may be shorter)
    ts = (ts or "").strip()
    pad = "19700101000000"
    ts = (ts + pad[len(ts):])[:14]
    return _dt.datetime.strptime(ts, "%Y%m%d%H%M%S").replace(tzinfo=_dt.timezone.utc)


def _ts_str(dt: _dt.datetime) -> str:
    return dt.astimezone(_dt.timezone.utc).strftime("%Y%m%d%H%M%S")


def _within_window(target: _dt.datetime, snapshot: _dt.datetime, days: int = MAX_WINDOW_DAYS) -> bool:
    delta = abs((snapshot - target).total_seconds())
    return delta <= days * 24 * 3600


def validate_year(year: int) -> int:
    current = _now_utc().year
    if year < 1991:
        raise ValueError(f"Jahr {year} ist zu früh (Wayback Machine beginnt ca. 1996).")
    if year > current:
        raise ValueError(
            f"Jahr {year} liegt in der Zukunft. Das aktuelle Datum ist {_now_utc().date().isoformat()} "
            f"- es darf kein Datum nach dem aktuellen Datum gesetzt werden."
        )
    return year


def _http_error_page(status: int, title: str, message: str, detail: str = "") -> bytes:
    body = f"""<!doctype html>
<html lang="de">
<head>
<meta charset="utf-8">
<title>{html.escape(title)}</title>
<style>
body{{font-family:system-ui,-apple-system,sans-serif;background:#111;color:#eee;margin:0;padding:40px;}}
.card{{max-width:860px;margin:0 auto;background:#1b1b1b;border:1px solid #333;border-radius:12px;padding:28px;}}
h1{{margin-top:0;color:#ff7a7a;font-size:28px;}}
p{{line-height:1.6;}}
code,pre{{background:#0d0d0d;color:#ddd;padding:2px 6px;border-radius:6px;}}
pre{{padding:14px;overflow:auto;white-space:pre-wrap;}}
.small{{color:#aaa;font-size:14px;}}
</style>
</head>
<body>
<div class="card">
  <h1>{html.escape(title)}</h1>
  <p>{html.escape(message)}</p>
  {f'<pre>{html.escape(detail)}</pre>' if detail else ''}
  <p class="small">{html.escape(NAME)} ({html.escape(SHORT)}) &middot; GPLv3 &middot; Quelle: archive.org Wayback Machine</p>
</div>
</body>
</html>"""
    return body.encode("utf-8")


class WaybackResolver:
    """Resolve original URLs to archived Wayback snapshot URLs."""

    def __init__(self, year: int, window_days: int = MAX_WINDOW_DAYS):
        self.year = validate_year(year)
        self.target = _year_to_target(self.year)
        self.window_days = window_days
        self._cache: dict[str, tuple[float, str | None, str]] = {}
        self._lock = threading.Lock()
        self._cache_ttl = 300.0

    def _cache_get(self, key: str) -> tuple[str | None, str] | None:
        now = time.time()
        with self._lock:
            item = self._cache.get(key)
            if not item:
                return None
            ts, url, reason = item
            if now - ts > self._cache_ttl:
                del self._cache[key]
                return None
            return url, reason

    def _cache_set(self, key: str, url: str | None, reason: str) -> None:
        with self._lock:
            if len(self._cache) >= MAX_CACHE:
                # drop oldest-ish entries (simple)
                for k in list(self._cache.keys())[: MAX_CACHE // 4]:
                    self._cache.pop(k, None)
            self._cache[key] = (time.time(), url, reason)

    def _normalize_url(self, url: str) -> str:
        # keep original URL as-is except strip fragment
        p = urllib.parse.urlsplit(url)
        p = p._replace(fragment="")
        return urllib.parse.urlunsplit(p)

    def resolve(self, original_url: str) -> tuple[str | None, str]:
        """Return (wayback_url_or_none, reason)."""
        original_url = self._normalize_url(original_url)
        key = original_url
        cached = self._cache_get(key)
        if cached is not None:
            return cached

        # Try CDX API first (precise window control)
        result = self._resolve_cdx(original_url)
        if result[0] is None:
            # Fallback to availability API
            result2 = self._resolve_availability(original_url)
            if result2[0] is not None:
                result = result2
        self._cache_set(key, result[0], result[1])
        return result

    def _build_wayback_url(self, timestamp: str, original_url: str) -> str:
        # id_ = identity/raw content, no Wayback toolbar/script injection
        return f"{WAYBACK_WEB}/{timestamp}id_/{original_url}"

    def _resolve_cdx(self, original_url: str) -> tuple[str | None, str]:
        target_ts = _ts_str(self.target)
        from_ts = _ts_str(self.target - _dt.timedelta(days=self.window_days))
        to_ts_dt = self.target + _dt.timedelta(days=self.window_days)
        now = _now_utc()
        if to_ts_dt > now:
            to_ts_dt = now
        to_ts = _ts_str(to_ts_dt)

        # If target is in the future (shouldn't happen due to validation), block.
        if from_ts > _ts_str(now):
            return None, "Ziel-Datum liegt nach dem aktuellen Datum."

        query = urllib.parse.urlencode({
            "url": original_url,
            "from": from_ts,
            "to": to_ts,
            "limit": "5",
            "fl": "timestamp,statuscode,original",
            "filter": "statuscode:200",
            "sort": "closest",
            "closest": target_ts,
            "output": "json",
        })
        api = f"https://web.archive.org/cdx/search/cdx?{query}"
        try:
            req = urllib.request.Request(api, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=CONNECT_TIMEOUT) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
        except Exception as e:
            return None, f"CDX-Lookup fehlgeschlagen: {e}"

        if not isinstance(data, list) or len(data) <= 1:
            return None, "Kein Snapshot im erlaubten Zeitfenster gefunden."

        # rows: [header, ...entries]
        best = None
        best_delta = None
        now = _now_utc()
        for row in data[1:]:
            if not isinstance(row, list) or len(row) < 2:
                continue
            ts = str(row[0])
            try:
                snap_dt = _parse_ts(ts)
            except Exception:
                continue
            if snap_dt > now:
                continue
            if not _within_window(self.target, snap_dt, self.window_days):
                continue
            delta = abs((snap_dt - self.target).total_seconds())
            if best is None or delta < best_delta:
                best = ts
                best_delta = delta

        if not best:
            return None, "Kein Snapshot innerhalb von 3 Monaten zum Zielzeitpunkt gefunden."

        return self._build_wayback_url(best, original_url), f"Snapshot {best}"

    def _resolve_availability(self, original_url: str) -> tuple[str | None, str]:
        target_ts = _ts_str(self.target)
        query = urllib.parse.urlencode({"url": original_url, "timestamp": target_ts})
        api = f"{WAYBACK_AVAIL}?{query}"
        try:
            req = urllib.request.Request(api, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(req, timeout=CONNECT_TIMEOUT) as resp:
                data = json.loads(resp.read().decode("utf-8", errors="replace"))
        except Exception as e:
            return None, f"Availability-Lookup fehlgeschlagen: {e}"

        closest = (((data or {}).get("archived_snapshots") or {}).get("closest") or {})
        if not closest.get("available"):
            return None, "Kein archivierter Snapshot verfügbar."

        ts = str(closest.get("timestamp") or "")
        try:
            snap_dt = _parse_ts(ts)
        except Exception:
            return None, "Snapshot-Zeitstempel ungültig."

        if snap_dt > _now_utc():
            return None, "Snapshot liegt nach dem aktuellen Datum und ist nicht erlaubt."

        if not _within_window(self.target, snap_dt, self.window_days):
            return None, (
                f"Nächster Snapshot ({ts}) liegt außerhalb des 3-Monats-Fensters "
                f"um {self.target.date().isoformat()}."
            )

        # Use our own URL format (id_) for raw proxying
        return self._build_wayback_url(ts, original_url), f"Snapshot {ts}"


class CertManager:
    """Generates a temporary local CA and per-host certificates using openssl."""

    def __init__(self, workdir: str):
        self.workdir = workdir
        self.ca_key = os.path.join(workdir, "ca.key.pem")
        self.ca_cert = os.path.join(workdir, "ca.cert.pem")
        self.host_dir = os.path.join(workdir, "hosts")
        os.makedirs(self.host_dir, exist_ok=True)
        self._lock = threading.Lock()
        self._cache: dict[str, tuple[str, str]] = {}
        self.available = shutil.which("openssl") is not None
        self._ready = False

    def ensure_ca(self) -> bool:
        if not self.available:
            return False
        if self._ready and os.path.exists(self.ca_cert):
            return True
        with self._lock:
            if self._ready and os.path.exists(self.ca_cert):
                return True
            try:
                subprocess.run(
                    ["openssl", "req", "-x509", "-newkey", "rsa:2048", "-sha256", "-days", "1",
                     "-nodes", "-subj", "/CN=InternetTimeMachine Local CA/O=InternetTimeMachine",
                     "-keyout", self.ca_key, "-out", self.ca_cert],
                    check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                )
                self._ready = True
                return True
            except Exception:
                self.available = False
                return False

    def cert_for_host(self, host: str) -> tuple[str, str] | None:
        if not self.ensure_ca():
            return None
        host = host.strip().lower() or "localhost"
        safe = re.sub(r"[^a-zA-Z0-9._-]", "_", host)
        with self._lock:
            if host in self._cache:
                cert, key = self._cache[host]
                if os.path.exists(cert) and os.path.exists(key):
                    return cert, key
            key_path = os.path.join(self.host_dir, f"{safe}.key.pem")
            csr_path = os.path.join(self.host_dir, f"{safe}.csr.pem")
            cert_path = os.path.join(self.host_dir, f"{safe}.cert.pem")
            ext_path = os.path.join(self.host_dir, f"{safe}.ext")
            try:
                san = f"DNS:{host},DNS:*.{host},IP:127.0.0.1"
                with open(ext_path, "w", encoding="utf-8") as f:
                    f.write(
                        "subjectAltName=" + san + "\n"
                        "basicConstraints=CA:FALSE\n"
                        "keyUsage=digitalSignature,keyEncipherment\n"
                        "extendedKeyUsage=serverAuth\n"
                    )
                subprocess.run(
                    ["openssl", "req", "-newkey", "rsa:2048", "-sha256", "-nodes",
                     "-subj", f"/CN={host}/O=InternetTimeMachine",
                     "-keyout", key_path, "-out", csr_path],
                    check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                )
                subprocess.run(
                    ["openssl", "x509", "-req", "-in", csr_path, "-CA", self.ca_cert,
                     "-CAkey", self.ca_key, "-CAcreateserial", "-out", cert_path,
                     "-days", "1", "-sha256", "-extfile", ext_path],
                    check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                )
                self._cache[host] = (cert_path, key_path)
                return cert_path, key_path
            except Exception:
                return None


class ThreadedProxyServer(socketserver.ThreadingMixIn, socketserver.TCPServer):
    allow_reuse_address = True
    daemon_threads = True

    def __init__(self, server_address, handler_cls, resolver: WaybackResolver, certs: CertManager | None = None):
        super().__init__(server_address, handler_cls)
        self.resolver = resolver
        self.certs = certs
        self.shutdown_event = threading.Event()
        self.request_count = 0
        self._count_lock = threading.Lock()

    def bump(self) -> int:
        with self._count_lock:
            self.request_count += 1
            return self.request_count


class ProxyHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = f"{SHORT}/{VERSION}"

    # Silence default logging to stderr; we do our own.
    def log_message(self, fmt, *args):
        msg = fmt % args
        sys.stderr.write(f"[{SHORT}] {self.address_string()} {msg}\n")

    def _send_error_page(self, status: int, title: str, message: str, detail: str = "") -> None:
        body = _http_error_page(status, title, message, detail)
        try:
            self.send_response(status)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)
        except Exception:
            pass

    def _read_body(self) -> bytes:
        length = self.headers.get("Content-Length")
        if length:
            try:
                n = int(length)
            except ValueError:
                n = 0
            return self.rfile.read(max(0, n)) if n > 0 else b""
        # No chunked support for request bodies (rare for proxy use); best effort.
        if self.headers.get("Transfer-Encoding", "").lower() == "chunked":
            return self._read_chunked(self.rfile)
        return b""

    def _read_chunked(self, stream) -> bytes:
        out = io.BytesIO()
        while True:
            line = stream.readline()
            if not line:
                break
            size_str = line.split(b";", 1)[0].strip()
            try:
                size = int(size_str, 16)
            except ValueError:
                break
            if size == 0:
                # consume trailing headers
                while True:
                    tail = stream.readline()
                    if not tail or tail in (b"\r\n", b"\n"):
                        break
                break
            data = stream.read(size)
            out.write(data)
            stream.readline()  # CRLF
        return out.getvalue()

    def _target_url(self) -> str | None:
        path = self.path
        if re.match(r"^https?://", path, re.I):
            return path
        # Origin-form request; try Host header
        host = self.headers.get("Host")
        if not host:
            return None
        # Assume http; HTTPS origin-form happens inside CONNECT-MITM where we know scheme
        scheme = getattr(self, "_itm_scheme", "http")
        return f"{scheme}://{host}{path}"

    def _is_wayback_url(self, url: str) -> bool:
        try:
            p = urllib.parse.urlsplit(url)
        except Exception:
            return False
        host = (p.hostname or "").lower()
        return host.endswith("archive.org") or host.endswith("web.archive.org")

    def _fetch_and_forward(self, original_url: str, body: bytes) -> None:
        self.close_connection = True
        server: ThreadedProxyServer = self.server  # type: ignore
        resolver: WaybackResolver = server.resolver
        server.bump()

        # Don't recurse into wayback itself
        if self._is_wayback_url(original_url):
            self._proxy_passthrough(original_url, body)
            return

        # Block requests to localhost/proxy itself
        try:
            p = urllib.parse.urlsplit(original_url)
            host = (p.hostname or "").lower()
        except Exception:
            host = ""
        if host in ("localhost", "127.0.0.1", "::1"):
            self._proxy_passthrough(original_url, body)
            return

        try:
            wayback_url, reason = resolver.resolve(original_url)
        except Exception as e:
            self._send_error_page(502, "TimeMachineError 502 Bad Gateway", "Fehler bei der Snapshot-Auflösung.", str(e))
            return

        if not wayback_url:
            self._send_error_page(
                404,
                "TimeMachineError 404 Not Found",
                "Für diese URL wurde kein archivierter Inhalt im erlaubten Zeitfenster gefunden.",
                f"URL: {original_url}\nJahr: {resolver.year}\nZielzeit: {_ts_str(resolver.target)} (UTC)\nFenster: ±{resolver.window_days} Tage\nGrund: {reason}",
            )
            return

        self._proxy_passthrough(wayback_url, body, original_url=original_url, extra_note=reason)

    def _filtered_headers(self, extra: dict[str, str] | None = None) -> dict[str, str]:
        out: dict[str, str] = {}
        for k, v in self.headers.items():
            lk = k.lower()
            if lk in HOP_BY_HOP or lk in ("host", "content-length", "accept-encoding"):
                continue
            out[k] = v
        out["User-Agent"] = USER_AGENT
        out["Accept-Encoding"] = "identity"
        out["Connection"] = "close"
        if extra:
            out.update(extra)
        return out

    def _rewrite_wayback_location(self, value: str) -> str:
        # Convert https://web.archive.org/web/20010615000000id_/http://example.com/
        # back to http://example.com/ so the browser stays in proxy space.
        m = re.match(r"^https?://web\.archive\.org/web/\d+[a-z_]*?/(https?://.+)$", value, re.I)
        if m:
            return m.group(1)
        # Protocol-relative or path-only wayback forms
        m2 = re.match(r"^/web/\d+[a-z_]*?/(https?://.+)$", value, re.I)
        if m2:
            return m2.group(1)
        return value

    def _proxy_passthrough(self, url: str, body: bytes, original_url: str | None = None, extra_note: str = "") -> None:
        method = self.command.upper()
        data = body if body and method not in ("GET", "HEAD") else None
        headers = self._filtered_headers()
        req = urllib.request.Request(url, data=data, headers=headers, method=method)

        try:
            resp = urllib.request.urlopen(req, timeout=READ_TIMEOUT)
        except urllib.error.HTTPError as e:
            resp = e
        except urllib.error.URLError as e:
            reason = getattr(e, "reason", e)
            msg = str(reason)
            if "404" in msg or "Not Found" in msg:
                self._send_error_page(
                    404,
                    "TimeMachineError 404 Not Found",
                    "Der archivierte Inhalt konnte nicht geladen werden.",
                    f"URL: {original_url or url}\nFehler: {msg}",
                )
            else:
                self._send_error_page(
                    502,
                    "TimeMachineError 502 Bad Gateway",
                    "Fehler beim Abruf des archivierten Inhalts.",
                    f"URL: {original_url or url}\nWayback: {url}\nFehler: {msg}",
                )
            return
        except Exception as e:
            self._send_error_page(
                502,
                "TimeMachineError 502 Bad Gateway",
                "Unerwarteter Fehler beim Abruf.",
                f"URL: {original_url or url}\nFehler: {e}",
            )
            return

        try:
            status = getattr(resp, "status", None) or resp.getcode() or 200
            resp_headers = list(resp.headers.items()) if resp.headers else []
            body_bytes = resp.read()

            # If wayback itself reports not found, normalize to our error.
            if status == 404:
                self._send_error_page(
                    404,
                    "TimeMachineError 404 Not Found",
                    "Der angeforderte Inhalt wurde in der Wayback Machine nicht gefunden.",
                    f"URL: {original_url or url}\nWayback: {url}",
                )
                return

            self.send_response(status)
            for k, v in resp_headers:
                lk = k.lower()
                if lk in HOP_BY_HOP or lk in ("content-length", "transfer-encoding", "content-encoding", "connection"):
                    continue
                if lk in ("content-security-policy", "content-security-policy-report-only", "x-frame-options", "strict-transport-security"):
                    continue
                if lk == "location":
                    v = self._rewrite_wayback_location(v)
                self.send_header(k, v)
            self.send_header("Connection", "close")
            self.send_header("X-InternetTimeMachine", f"year={self.server.resolver.year}; {extra_note}".strip("; "))
            self.send_header("Content-Length", str(len(body_bytes)))
            self.end_headers()
            if method != "HEAD":
                self.wfile.write(body_bytes)
        except Exception:
            pass
        finally:
            try:
                resp.close()
            except Exception:
                pass

    def do_GET(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, b"")

    def do_HEAD(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, b"")

    def do_POST(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, self._read_body())

    def do_PUT(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, self._read_body())

    def do_DELETE(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, self._read_body())

    def do_OPTIONS(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, b"")

    def do_PATCH(self):
        url = self._target_url()
        if not url:
            self._send_error_page(400, "TimeMachineError 400 Bad Request", "Ungültige Proxy-Anfrage.")
            return
        self._fetch_and_forward(url, self._read_body())

    def do_CONNECT(self):
        """Handle HTTPS via MITM so we can rewrite URLs to Wayback snapshots."""
        server: ThreadedProxyServer = self.server  # type: ignore
        certs: CertManager | None = server.certs
        host_port = self.path
        host = host_port.split(":", 1)[0].strip().lower()
        self.close_connection = True

        # Don't MITM wayback/archive itself; just tunnel through.
        if host.endswith("archive.org") or host.endswith("web.archive.org"):
            self._tunnel_raw(host_port)
            return

        if not certs or not certs.ensure_ca():
            self._send_error_page(
                501,
                "TimeMachineError 501 HTTPS Not Supported",
                "HTTPS-Interception ist nicht verfügbar, weil 'openssl' nicht gefunden wurde.",
                "Installiere openssl oder nutze HTTP-URLs. "
                "Ohne MITM kann der Proxy HTTPS-Anfragen nicht auf die Wayback Machine umleiten.",
            )
            return

        cert_pair = certs.cert_for_host(host)
        if not cert_pair:
            self._send_error_page(
                502,
                "TimeMachineError 502 Certificate Error",
                "Konnte kein lokales Zertifikat für den Host erzeugen.",
                f"Host: {host}",
            )
            return

        try:
            self.send_response(200, "Connection Established")
            self.send_header("Proxy-Agent", self.server_version)
            self.end_headers()
        except Exception:
            return

        try:
            context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            context.load_cert_chain(cert_pair[0], cert_pair[1])
            context.minimum_version = ssl.TLSVersion.TLSv1_2
            client_ssl = context.wrap_socket(self.connection, server_side=True, suppress_ragged_eofs=True)
        except Exception:
            try:
                self.connection.close()
            except Exception:
                pass
            return

        try:
            self._serve_tunneled_https(client_ssl, host_port)
        finally:
            try:
                client_ssl.shutdown(socket.SHUT_RDWR)
            except Exception:
                pass
            try:
                client_ssl.close()
            except Exception:
                pass

    def _serve_tunneled_https(self, client_ssl: ssl.SSLSocket, host_port: str) -> None:
        """Serve HTTP requests over an established TLS connection to the client."""
        # Handle one request at a time; browsers will reconnect as needed.
        # A simple loop allows keep-alive for a few requests.
        for _ in range(50):
            try:
                client_ssl.settimeout(READ_TIMEOUT)
                req_line = client_ssl.recv(65536)
            except Exception:
                return
            if not req_line:
                return
            # We may have received more than the request line; buffer it.
            # Parse minimally.
            try:
                # Read until headers end
                buf = bytearray(req_line)
                while b"\r\n\r\n" not in buf and b"\n\n" not in buf:
                    chunk = client_ssl.recv(65536)
                    if not chunk:
                        break
                    buf.extend(chunk)
                header_end = buf.find(b"\r\n\r\n")
                sep = 4
                if header_end == -1:
                    header_end = buf.find(b"\n\n")
                    sep = 2
                if header_end == -1:
                    return
                head = bytes(buf[:header_end]).decode("iso-8859-1", errors="replace")
                rest = bytes(buf[header_end + sep:])
                lines = head.split("\r\n") if "\r\n" in head else head.split("\n")
                request_line = lines[0].strip()
                parts = request_line.split(" ")
                if len(parts) < 2:
                    return
                method = parts[0].upper()
                path = parts[1]
                hdrs = {}
                for line in lines[1:]:
                    if ":" in line:
                        k, v = line.split(":", 1)
                        hdrs[k.strip().lower()] = v.strip()
                content_length = int(hdrs.get("content-length", "0") or "0")
                body = rest
                while len(body) < content_length:
                    chunk = client_ssl.recv(min(65536, content_length - len(body)))
                    if not chunk:
                        break
                    body += chunk
                body = body[:content_length]

                # Build full URL
                host = hdrs.get("host") or host_port.split(":", 1)[0]
                if path.startswith("http://") or path.startswith("https://"):
                    full_url = path
                else:
                    full_url = f"https://{host}{path}"

                status, resp_headers, resp_body = self._resolve_and_fetch(full_url, method, hdrs, body)

                reason = {
                    200: "OK", 301: "Moved Permanently", 302: "Found", 304: "Not Modified",
                    400: "Bad Request", 404: "Not Found", 502: "Bad Gateway", 501: "Not Implemented",
                }.get(status, "OK")
                out = io.BytesIO()
                out.write(f"HTTP/1.1 {status} {reason}\r\n".encode("iso-8859-1"))
                # ensure content-length
                has_cl = False
                for k, v in resp_headers:
                    if k.lower() == "content-length":
                        has_cl = True
                    out.write(f"{k}: {v}\r\n".encode("iso-8859-1", errors="replace"))
                if not has_cl:
                    out.write(f"Content-Length: {len(resp_body)}\r\n".encode("ascii"))
                out.write(b"Connection: close\r\n")
                out.write(b"\r\n")
                if method != "HEAD":
                    out.write(resp_body)
                client_ssl.sendall(out.getvalue())
                # close after response for simplicity
                return
            except Exception:
                return

    def _resolve_and_fetch(self, original_url: str, method: str, hdrs: dict, body: bytes) -> tuple[int, list[tuple[str, str]], bytes]:
        server: ThreadedProxyServer = self.server  # type: ignore
        resolver: WaybackResolver = server.resolver
        server.bump()

        # passthrough for wayback/archive
        try:
            p = urllib.parse.urlsplit(original_url)
            host = (p.hostname or "").lower()
        except Exception:
            host = ""
        if host.endswith("archive.org") or host.endswith("web.archive.org") or host in ("localhost", "127.0.0.1", "::1"):
            return self._fetch_direct(original_url, method, hdrs, body, original_url)

        try:
            wayback_url, reason = resolver.resolve(original_url)
        except Exception as e:
            b = _http_error_page(502, "TimeMachineError 502 Bad Gateway", "Fehler bei der Snapshot-Auflösung.", str(e))
            return 502, [("Content-Type", "text/html; charset=utf-8")], b

        if not wayback_url:
            b = _http_error_page(
                404,
                "TimeMachineError 404 Not Found",
                "Für diese URL wurde kein archivierter Inhalt im erlaubten Zeitfenster gefunden.",
                f"URL: {original_url}\nJahr: {resolver.year}\nZielzeit: {_ts_str(resolver.target)} (UTC)\nFenster: ±{resolver.window_days} Tage\nGrund: {reason}",
            )
            return 404, [("Content-Type", "text/html; charset=utf-8"), ("X-InternetTimeMachine", f"year={resolver.year}")], b

        status, rh, rb = self._fetch_direct(wayback_url, method, hdrs, body, original_url)
        rh.append(("X-InternetTimeMachine", f"year={resolver.year}; {reason}"))
        return status, rh, rb

    def _fetch_direct(self, url: str, method: str, hdrs: dict, body: bytes, original_url: str | None) -> tuple[int, list[tuple[str, str]], bytes]:
        out_headers = {}
        for k, v in hdrs.items():
            lk = k.lower()
            if lk in HOP_BY_HOP or lk in ("host", "content-length", "accept-encoding", "connection"):
                continue
            # preserve original header name casing best-effort not needed
            out_headers[k] = v
        out_headers["User-Agent"] = USER_AGENT
        out_headers["Accept-Encoding"] = "identity"
        out_headers["Connection"] = "close"
        data = body if body and method not in ("GET", "HEAD") else None
        req = urllib.request.Request(url, data=data, headers=out_headers, method=method)
        try:
            resp = urllib.request.urlopen(req, timeout=READ_TIMEOUT)
        except urllib.error.HTTPError as e:
            resp = e
        except urllib.error.URLError as e:
            reason = getattr(e, "reason", e)
            msg = str(reason)
            status = 404 if ("404" in msg or "Not Found" in msg) else 502
            title = "TimeMachineError 404 Not Found" if status == 404 else "TimeMachineError 502 Bad Gateway"
            b = _http_error_page(status, title, "Fehler beim Abruf des archivierten Inhalts.", f"URL: {original_url or url}\nFehler: {msg}")
            return status, [("Content-Type", "text/html; charset=utf-8")], b
        except Exception as e:
            b = _http_error_page(502, "TimeMachineError 502 Bad Gateway", "Unerwarteter Fehler.", f"URL: {original_url or url}\nFehler: {e}")
            return 502, [("Content-Type", "text/html; charset=utf-8")], b

        try:
            status = getattr(resp, "status", None) or resp.getcode() or 200
            body_bytes = resp.read()
            if status == 404:
                b = _http_error_page(404, "TimeMachineError 404 Not Found", "Der angeforderte Inhalt wurde in der Wayback Machine nicht gefunden.", f"URL: {original_url or url}\nWayback: {url}")
                return 404, [("Content-Type", "text/html; charset=utf-8")], b
            resp_headers = []
            for k, v in (list(resp.headers.items()) if resp.headers else []):
                lk = k.lower()
                if lk in HOP_BY_HOP or lk in ("content-length", "transfer-encoding", "content-encoding", "connection", "content-security-policy", "content-security-policy-report-only", "x-frame-options", "strict-transport-security"):
                    continue
                if lk == "location":
                    v = self._rewrite_wayback_location(v)
                resp_headers.append((k, v))
            resp_headers.append(("Content-Length", str(len(body_bytes))))
            return status, resp_headers, body_bytes
        finally:
            try:
                resp.close()
            except Exception:
                pass

    def _tunnel_raw(self, host_port: str) -> None:
        """Plain TCP tunnel (used for archive.org itself to avoid MITM loops)."""
        host, _, port_str = host_port.partition(":")
        port = int(port_str or "443")
        try:
            remote = socket.create_connection((host, port), timeout=CONNECT_TIMEOUT)
        except Exception as e:
            self._send_error_page(502, "TimeMachineError 502 Bad Gateway", "Tunnel konnte nicht aufgebaut werden.", str(e))
            return
        try:
            self.send_response(200, "Connection Established")
            self.end_headers()
        except Exception:
            remote.close()
            return
        self._relay(self.connection, remote)

    def _relay(self, client: socket.socket, remote: socket.socket) -> None:
        sockets = [client, remote]
        try:
            client.setblocking(False)
            remote.setblocking(False)
        except Exception:
            pass
        try:
            while True:
                r, _, x = select.select(sockets, [], sockets, 30)
                if x:
                    break
                if not r:
                    break
                for s in r:
                    try:
                        data = s.recv(65536)
                    except BlockingIOError:
                        continue
                    except Exception:
                        return
                    if not data:
                        return
                    other = remote if s is client else client
                    try:
                        other.sendall(data)
                    except Exception:
                        return
        finally:
            for s in (client, remote):
                try:
                    s.close()
                except Exception:
                    pass


class SystemProxyManager:
    """Temporarily set system proxy settings. Restores on restore()."""

    def __init__(self, host: str, port: int):
        self.host = host
        self.port = port
        self.url = f"http://{host}:{port}"
        self._saved: dict[str, tuple[list[str], str]] = {}
        self._active = False

    def _gsettings(self, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(["gsettings", *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def _gsettings_get(self, schema: str, key: str) -> str | None:
        if not shutil.which("gsettings"):
            return None
        r = self._gsettings("get", schema, key)
        if r.returncode != 0:
            return None
        return r.stdout.strip()

    def _gsettings_set(self, schema: str, key: str, value: str) -> bool:
        if not shutil.which("gsettings"):
            return False
        r = self._gsettings("set", schema, key, value)
        return r.returncode == 0

    def apply(self) -> list[str]:
        notes: list[str] = []
        if not shutil.which("gsettings"):
            notes.append("gsettings nicht gefunden - System-Proxy wurde nicht automatisch gesetzt.")
            notes.append(f"Setze manuell: HTTP/HTTPS-Proxy auf {self.host}:{self.port}")
            return notes

        # Save and set GNOME proxy
        schema = "org.gnome.system.proxy"
        keys = [
            (schema, "mode", "'manual'"),
            (f"{schema}.http", "host", f"'{self.host}'"),
            (f"{schema}.http", "port", str(self.port)),
            (f"{schema}.https", "host", f"'{self.host}'"),
            (f"{schema}.https", "port", str(self.port)),
            (f"{schema}.ftp", "host", f"'{self.host}'"),
            (f"{schema}.ftp", "port", str(self.port)),
            (f"{schema}.socks", "host", f"'{self.host}'"),
            (f"{schema}.socks", "port", str(self.port)),
            # same proxy for all protocols is convenient
        ]
        # also ignore-hosts left alone
        for sch, key, new_value in keys:
            old = self._gsettings_get(sch, key)
            if old is None:
                continue
            self._saved[(sch, key)] = old
            ok = self._gsettings_set(sch, key, new_value)
            if not ok:
                notes.append(f"Konnte {sch} {key} nicht setzen.")

        # try to enable same-proxy mode isn't standard; we set mode manual
        if (schema, "mode") in self._saved:
            notes.append(f"System-Proxy (GNOME/gsettings) auf {self.host}:{self.port} gesetzt.")
            self._active = True
        else:
            notes.append("GNOME Proxy-Schema nicht verfügbar; System-Proxy evtl. nicht gesetzt.")
            notes.append(f"Setze manuell: HTTP/HTTPS-Proxy auf {self.host}:{self.port}")

        # Also set KDE config if available (best-effort)
        self._apply_kde(notes)
        return notes

    def _apply_kde(self, notes: list[str]) -> None:
        # KDE uses kioslaverc; editing is fiddly, so do best-effort only when kwriteconfig5/6 exists.
        for tool in ("kwriteconfig6", "kwriteconfig5"):
            if shutil.which(tool):
                # We won't try to fully manage KDE proxy to avoid messing up configs.
                notes.append(f"KDE erkannt ({tool}): bitte ggf. KDE-Proxy manuell auf {self.host}:{self.port} setzen.")
                return

    def restore(self) -> list[str]:
        notes: list[str] = []
        if not self._saved:
            return notes
        for (schema, key), old in self._saved.items():
            ok = self._gsettings_set(schema, key, old)
            if not ok:
                notes.append(f"Konnte {schema} {key} nicht wiederherstellen.")
        self._saved.clear()
        self._active = False
        notes.append("System-Proxy wurde wiederhergestellt.")
        return notes

    @property
    def active(self) -> bool:
        return self._active


def _pick_free_port(preferred: int) -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            s.bind(("127.0.0.1", preferred))
            return preferred
        except OSError:
            s.bind(("127.0.0.1", 0))
            return s.getsockname()[1]


def _open_browser(url: str, proxy_host: str, proxy_port: int, ca_cert: str | None = None) -> tuple[bool, str]:
    """Try to open a browser configured to use the proxy. Returns (ok, message)."""
    proxy = f"http://{proxy_host}:{proxy_port}"
    # Prefer chromium/chrome with proxy + ignore cert errors for our MITM CA.
    candidates: list[list[str]] = []
    chromium_names = [
        "chromium-browser", "chromium", "google-chrome", "google-chrome-stable",
        "brave-browser", "microsoft-edge",
    ]
    for name in chromium_names:
        if shutil.which(name):
            cmd = [
                name,
                f"--proxy-server={proxy}",
                "--ignore-certificate-errors",
                "--ignore-ssl-errors",
                "--no-first-run",
                "--no-default-browser-check",
                f"--user-data-dir={os.path.join(tempfile.gettempdir(), 'itm-browser-profile')}",
                url,
            ]
            candidates.append(cmd)
            break

    firefox = shutil.which("firefox")
    if firefox and not candidates:
        # Firefox doesn't have a simple one-shot proxy+ignore-cert CLI; fall back to plain open.
        # User can still use system proxy mode.
        pass

    for cmd in candidates:
        try:
            subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return True, f"Browser gestartet: {' '.join(cmd[:2])} ..."
        except Exception:
            continue

    # Fallback: xdg-open (will only work if system proxy is set)
    xdg = shutil.which("xdg-open")
    if xdg:
        try:
            subprocess.Popen([xdg, url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return True, f"URL mit xdg-open geöffnet (benötigt System-Proxy): {url}"
        except Exception:
            pass
    return False, "Kein geeigneter Browser gefunden. Öffne manuell einen Browser mit Proxy."


class ITMApp:
    def __init__(self, year: int, host: str = "127.0.0.1", port: int = DEFAULT_PORT, set_system_proxy: bool = False):
        self.year = validate_year(year)
        self.host = host
        self.port = _pick_free_port(port)
        self.set_system_proxy = set_system_proxy
        self.resolver = WaybackResolver(self.year)
        self.tmpdir = tempfile.mkdtemp(prefix="itm-")
        self.certs = CertManager(self.tmpdir)
        self.server: ThreadedProxyServer | None = None
        self.thread: threading.Thread | None = None
        self.proxy_manager = SystemProxyManager(self.host, self.port)
        self._started = False

    @property
    def proxy_url(self) -> str:
        return f"http://{self.host}:{self.port}"

    def start(self) -> list[str]:
        notes: list[str] = []
        if self._started:
            return ["Proxy läuft bereits."]
        self.server = ThreadedProxyServer((self.host, self.port), ProxyHandler, self.resolver, self.certs)
        self.thread = threading.Thread(target=self.server.serve_forever, kwargs={"poll_interval": 0.5}, daemon=True)
        self.thread.start()
        self._started = True
        notes.append(f"Proxy läuft auf {self.proxy_url} (Jahr {self.year}).")
        if self.certs.available:
            ok = self.certs.ensure_ca()
            if ok:
                notes.append(f"Lokale MITM-CA erzeugt (temporär): {self.certs.ca_cert}")
                notes.append("Für HTTPS-MITM muss der Browser Zertifikatsfehler ignorieren oder die CA vertrauen.")
            else:
                notes.append("OpenSSL vorhanden, aber CA-Erzeugung fehlgeschlagen; HTTPS-MITM evtl. nicht verfügbar.")
        else:
            notes.append("OpenSSL nicht gefunden: HTTPS-MITM deaktiviert (HTTP funktioniert).")
        if self.set_system_proxy:
            notes.extend(self.proxy_manager.apply())
        return notes

    def stop(self) -> list[str]:
        notes: list[str] = []
        if self.server:
            try:
                self.server.shutdown()
                self.server.server_close()
            except Exception:
                pass
            self.server = None
        if self.thread:
            self.thread.join(timeout=2)
            self.thread = None
        if self.set_system_proxy or self.proxy_manager.active:
            notes.extend(self.proxy_manager.restore())
        try:
            shutil.rmtree(self.tmpdir, ignore_errors=True)
        except Exception:
            pass
        self._started = False
        notes.append("InternetTimeMachine gestoppt. Alles wieder normal.")
        return notes


def run_cli(args: argparse.Namespace) -> int:
    if args.year is None:
        print("Fehler: Bitte ein Jahr angeben, z.B. --year 2001 (oder --gui).", file=sys.stderr)
        return 2
    try:
        year = validate_year(int(args.year))
    except ValueError as e:
        print(f"Fehler: {e}", file=sys.stderr)
        return 2

    app = ITMApp(year=year, host=args.host, port=args.port, set_system_proxy=args.system_proxy)
    import atexit
    import signal

    stopped = {"done": False}

    def cleanup():
        if stopped["done"]:
            return
        stopped["done"] = True
        for line in app.stop():
            print(line)

    atexit.register(cleanup)

    def _sig(_signum, _frame):
        print("\nBeende ...")
        cleanup()
        raise SystemExit(0)

    signal.signal(signal.SIGINT, _sig)
    signal.signal(signal.SIGTERM, _sig)

    for line in app.start():
        print(line)

    print()
    print(f"Zieljahr: {year}")
    print(f"Proxy:    {app.proxy_url}")
    print("Hinweis:  Alle Anfragen über diesen Proxy werden auf Wayback-Snapshots")
    print(f"          um {year} (±3 Monate) umgeleitet.")
    print("          Inhalte ohne Snapshot: TimeMachineError 404 Not Found")
    print("Beenden mit Ctrl+C (stellt System-Proxy wieder her).")
    print()

    if args.open:
        url = args.open
        if not re.match(r"^https?://", url, re.I):
            url = "http://" + url
        ok, msg = _open_browser(url, app.host, app.port, app.certs.ca_cert)
        print(msg)

    # Keep running
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        cleanup()
    return 0


def run_gui(initial_year: int | None = None, host: str = "127.0.0.1", port: int = DEFAULT_PORT) -> int:
    try:
        import tkinter as tk
        from tkinter import ttk, messagebox
    except Exception as e:
        print(f"Fehler: tkinter ist nicht verfügbar: {e}", file=sys.stderr)
        print("Starte stattdessen per CLI: python3 itm.py --year 2001", file=sys.stderr)
        return 2

    app: ITMApp | None = None

    root = tk.Tk()
    root.title(f"{NAME} ({SHORT})")
    root.geometry("760x520")
    root.minsize(640, 420)

    main = ttk.Frame(root, padding=12)
    main.pack(fill=tk.BOTH, expand=True)

    title = ttk.Label(main, text=f"{NAME} ({SHORT})", font=("TkDefaultFont", 16, "bold"))
    title.pack(anchor="w")
    subtitle = ttk.Label(main, text="Browse the web like it's another year (Wayback Machine Proxy) — GPLv3")
    subtitle.pack(anchor="w", pady=(0, 10))

    form = ttk.Frame(main)
    form.pack(fill=tk.X)

    ttk.Label(form, text="Jahr:").pack(side=tk.LEFT)
    year_var = tk.StringVar(value=str(initial_year or 2001))
    year_entry = ttk.Entry(form, textvariable=year_var, width=10)
    year_entry.pack(side=tk.LEFT, padx=(6, 12))

    sys_proxy_var = tk.BooleanVar(value=False)
    sys_proxy_cb = ttk.Checkbutton(form, text="System-Proxy setzen (alle Anfragen)", variable=sys_proxy_var)
    sys_proxy_cb.pack(side=tk.LEFT, padx=(0, 12))

    status_var = tk.StringVar(value="Bereit. Jahr eingeben und Start drücken.")
    status_label = ttk.Label(main, textvariable=status_var, foreground="#0a6")
    status_label.pack(anchor="w", pady=(10, 6))

    # URL open row
    url_row = ttk.Frame(main)
    url_row.pack(fill=tk.X, pady=(0, 8))
    ttk.Label(url_row, text="URL öffnen:").pack(side=tk.LEFT)
    url_var = tk.StringVar(value="http://example.com")
    url_entry = ttk.Entry(url_row, textvariable=url_var)
    url_entry.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=6)

    def log(msg: str) -> None:
        log_text.configure(state="normal")
        log_text.insert(tk.END, msg + "\n")
        log_text.see(tk.END)
        log_text.configure(state="disabled")

    def current_app() -> ITMApp | None:
        return app

    def do_open_url():
        a = current_app()
        if not a or not a._started:
            messagebox.showwarning(SHORT, "Bitte zuerst Start drücken.")
            return
        url = url_var.get().strip()
        if not url:
            return
        if not re.match(r"^https?://", url, re.I):
            url = "http://" + url
        ok, msg = _open_browser(url, a.host, a.port, a.certs.ca_cert)
        log(msg)
        if not ok:
            messagebox.showinfo(SHORT, msg + f"\n\nProxy: {a.proxy_url}")

    open_btn = ttk.Button(url_row, text="Öffnen", command=do_open_url)
    open_btn.pack(side=tk.LEFT)

    # Log area
    log_frame = ttk.Frame(main)
    log_frame.pack(fill=tk.BOTH, expand=True)
    log_text = tk.Text(log_frame, height=16, wrap="word", state="disabled")
    scroll = ttk.Scrollbar(log_frame, orient="vertical", command=log_text.yview)
    log_text.configure(yscrollcommand=scroll.set)
    log_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
    scroll.pack(side=tk.RIGHT, fill=tk.Y)

    btn_row = ttk.Frame(main)
    btn_row.pack(fill=tk.X, pady=(10, 0))

    def do_start():
        nonlocal app
        if app and app._started:
            log("Proxy läuft bereits.")
            return
        raw = year_var.get().strip()
        try:
            year = validate_year(int(raw))
        except Exception as e:
            messagebox.showerror("Ungültiges Jahr", str(e))
            return
        try:
            app = ITMApp(year=year, host=host, port=port, set_system_proxy=bool(sys_proxy_var.get()))
            notes = app.start()
        except Exception as e:
            app = None
            messagebox.showerror("Start fehlgeschlagen", str(e))
            log(f"Fehler: {e}")
            return
        for n in notes:
            log(n)
        status_var.set(f"Läuft: Jahr {year} | Proxy {app.proxy_url}")
        start_btn.configure(state="disabled")
        stop_btn.configure(state="normal")
        year_entry.configure(state="disabled")
        sys_proxy_cb.configure(state="disabled")
        log(f"Bereit. Browser-Proxy auf {app.proxy_url} setzen oder 'Öffnen' nutzen.")

    def do_stop():
        nonlocal app
        if not app:
            return
        try:
            notes = app.stop()
        except Exception as e:
            notes = [f"Fehler beim Stoppen: {e}"]
        for n in notes:
            log(n)
        app = None
        status_var.set("Gestoppt. Alles wieder normal.")
        start_btn.configure(state="normal")
        stop_btn.configure(state="disabled")
        year_entry.configure(state="normal")
        sys_proxy_cb.configure(state="normal")

    start_btn = ttk.Button(btn_row, text="Start", command=do_start)
    start_btn.pack(side=tk.LEFT)
    stop_btn = ttk.Button(btn_row, text="Stop", command=do_stop, state="disabled")
    stop_btn.pack(side=tk.LEFT, padx=8)

    def do_copy_proxy():
        a = current_app()
        if not a:
            messagebox.showinfo(SHORT, "Proxy läuft noch nicht.")
            return
        root.clipboard_clear()
        root.clipboard_append(a.proxy_url)
        log(f"Proxy-URL kopiert: {a.proxy_url}")

    ttk.Button(btn_row, text="Proxy kopieren", command=do_copy_proxy).pack(side=tk.LEFT)
    ttk.Button(btn_row, text="Beenden", command=lambda: (do_stop(), root.destroy())).pack(side=tk.RIGHT)

    hint = ttk.Label(
        main,
        text=(
            "Hinweis: Für HTTPS wird eine temporäre lokale CA verwendet. Am einfachsten 'Öffnen' nutzen "
            "(startet Chromium/Chrome mit Proxy+Zertifikats-Ignore). "
            "Nach Stop wird der System-Proxy wiederhergestellt."
        ),
        wraplength=720,
        justify="left",
    )
    hint.pack(anchor="w", pady=(10, 0))

    def on_close():
        try:
            do_stop()
        finally:
            root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_close)

    if initial_year is not None:
        # autostart convenience
        # do_start()  # don't auto-start; let user press Start
        pass

    root.mainloop()
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="itm",
        description=(
            "InternetTimeMachine (itm) - leitet Web-Anfragen über die archive.org Wayback Machine "
            "auf einen gewählten Zeitpunkt um."
        ),
    )
    p.add_argument("year_pos", nargs="?", type=int, help="Zieljahr (z.B. 2001). Alternative zu --year.")
    p.add_argument("--year", "-y", type=int, help="Zieljahr (z.B. 2001)")
    p.add_argument("--gui", action="store_true", help="GUI starten (Tkinter). Standard wenn kein Jahr angegeben.")
    p.add_argument("--port", "-p", type=int, default=DEFAULT_PORT, help=f"Lokaler Proxy-Port (Standard: {DEFAULT_PORT})")
    p.add_argument("--host", default="127.0.0.1", help="Bind-Adresse (Standard: 127.0.0.1)")
    p.add_argument("--system-proxy", action="store_true", help="System-Proxy (GNOME/gsettings) temporär setzen und beim Beenden wiederherstellen")
    p.add_argument("--open", "-o", metavar="URL", help="Nach Start diese URL in einem Browser öffnen (mit Proxy)")
    p.add_argument("--version", action="version", version=f"{SHORT} {VERSION} (GPLv3)")
    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    year = args.year if args.year is not None else args.year_pos
    args.year = year

    # Default: GUI when no year given, or when --gui explicitly requested.
    if args.gui or (year is None and not args.open):
        return run_gui(initial_year=year, host=args.host, port=args.port)

    # If year given but also --gui requested, handled above. If year given without --gui: CLI.
    if year is None:
        return run_gui(initial_year=None, host=args.host, port=args.port)

    return run_cli(args)


if __name__ == "__main__":
    raise SystemExit(main())
