"""Shared helpers for the spec-acquisition tools (stdlib only)."""
import hashlib
import json
import re
import time
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SCOPE = ROOT / "specs" / "scope.toml"
LOCK = ROOT / "specs" / "specs.lock"
CACHE_ZIP = ROOT / ".cache" / "specs" / "zip"
RAW = ROOT / "raw"
ASN1 = ROOT / "asn1"
BUILD = ROOT / "build"
ARCHIVE = "https://www.3gpp.org/ftp/Specs/archive"
UA = {"User-Agent": "Mozilla/5.0 (5g-lean spec tooling)"}


def http_get(url, retries=4, timeout=120):
    """GET a URL (default SSL context, honours SSL_CERT_FILE) with retries."""
    last = None
    for i in range(retries):
        try:
            req = urllib.request.Request(url, headers=UA)
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read()
        except Exception as e:  # noqa: BLE001
            last = e
            time.sleep(1.5 * (i + 1))
    raise RuntimeError(f"GET {url} failed: {last}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def download(url, dest):
    dest = Path(dest)
    dest.parent.mkdir(parents=True, exist_ok=True)
    data = http_get(url)
    tmp = dest.with_suffix(dest.suffix + ".part")
    tmp.write_bytes(data)
    tmp.replace(dest)


def load_scope():
    with open(SCOPE, "rb") as f:
        return tomllib.load(f)


def load_lock():
    if not LOCK.exists():
        return []
    return json.loads(LOCK.read_text(encoding="utf-8"))


def nodot(ts):
    return ts.replace(".", "")


def ts_key(ts):
    """Sort key: '38.101-1' -> (38, 101, 1)."""
    m = re.fullmatch(r"(\d\d)\.(\d{3})(?:-(\d+))?", ts)
    return (int(m[1]), int(m[2]), int(m[3] or 0))
