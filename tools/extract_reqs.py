#!/usr/bin/env python3
"""Extract normative requirements from raw/ into build/requirements.json.

Output: list of {id, ts, clause, n, strength, sha256}. The sentence text itself
is deliberately NOT stored (copyright; the repository is public).

Extraction rules
* Scanned: every clause file of raw/{series}/{tsnodot}/ except the preamble
  (0.md) and clauses that are not normative requirements text:
  - Foreword, Scope, References, Definitions/Symbols/Abbreviations clauses and
    all their sub-clauses (matched on the clause title, at any level);
  - informative annexes (kind recorded in index.json), "Change history",
    "Bibliography".
* A "unit" is one line of the clause file: a paragraph, a list item, or one
  cell/paragraph of a table (HTML tables are cut at cell and paragraph tags,
  pipe tables at `|`, and `<br />` starts a new unit). Each unit is cleaned of
  Markdown/HTML markup and whitespace-normalised, then split into sentences at
  ". ", "? " or "! " followed by an upper-case letter or digit, except after
  common abbreviations (e.g., i.e., etc., cf., vs., no., fig.).
* Skipped units: NOTE paragraphs ("NOTE", "NOTE 1:"), Editor's notes, and
  ASN.1 blocks (between `-- ASN1START` and `-- ASN1STOP`) and headings.
* One requirement per sentence that contains at least one of the lower-case,
  word-bounded keywords "shall not", "shall", "should not", "should", "may".
  The strength is that of the FIRST keyword in the sentence. A list
  introduction such as "The UE shall:" and each list item that has its own
  keyword are separate requirements.
* Action lists: after a sentence with a keyword that ends with ":" (for example
  "The UE shall perform the following actions:"), every following list item
  (markdown bullets, "a)" items, and the RRC-style "1>", "2>" ... items) that
  has no keyword of its own is a requirement too, with the strength of that
  introduction, unless it is a condition (it starts with if, else, otherwise,
  for, when, upon, while, unless, in case) or itself ends with ":". Conditions
  are formalized as part of the actions they guard. The list ends at the first
  unit that is not a list item.
* n restarts at 1 in every clause, in document order. id =
  REQ-{tsnodot}-{clause}-{n:03d}. sha256 = SHA-256 of the normalised sentence
  (NFKC, markup removed, whitespace collapsed, case kept), UTF-8.

Usage: python3 -I tools/extract_reqs.py [--ts 24.501]
"""
import argparse
import hashlib
import html
import json
import re
import sys
import unicodedata
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402

KEYWORD = re.compile(r"\b(shall not|shall|should not|should|may)\b")
SKIP_TITLE = re.compile(
    r"(?i)^(foreword|scope|references|normative references|informative references|"
    r"change history|bibliography|(?:(?:terms|definitions?|symbols?|abbreviations?|and|of|,)\s*)+)$")
NOTE = re.compile(r"(?i)^(note\b|editor['’`]?s?\s+notes?\b)")
ABBREV = ("e.g", "i.e", "etc", "cf", "vs", "no", "fig", "approx", "resp", "incl")
SENT_END = re.compile(r"([.?!])\s+(?=[A-Z0-9(\"])")
ASN_START = re.compile(r"^--\s*(?:/\w+/\s*)?ASN1START\s*$")
ASN_STOP = re.compile(r"^--\s*(?:/\w+/\s*)?ASN1STOP?\s*$")
CELL_TAGS = re.compile(r"(?i)</?(?:td|th|tr|p|table|thead|tbody|tfoot|colgroup|caption|ul|ol|li|div)\b[^>]*>|<br\s*/?>")
ANY_TAG = re.compile(r"<[^>]+>")
LIST_MARK = re.compile(r"^(?:[-+*]|\d+[.)>]|\(?[a-z]{1,2}\))\s+")
CONDITION = re.compile(r"(?i)^(?:if|else|otherwise|for|when|upon|while|unless|in case)\b")


def normalise(s):
    s = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", s)  # md links
    s = re.sub(r"\\(.)", r"\1", s)  # md escapes
    s = ANY_TAG.sub("", s)
    s = html.unescape(s)
    s = re.sub(r"[*`]|(?<!\w)_|_(?!\w)", "", s)
    s = unicodedata.normalize("NFKC", s)
    return re.sub(r"\s+", " ", s).strip()


def units(text):
    """Yield raw text units (strings) in document order."""
    in_asn = False
    for line in text.split("\n"):
        t = line.strip()
        if in_asn:
            if ASN_STOP.match(t):
                in_asn = False
            continue
        if ASN_START.match(t):
            in_asn = True
            continue
        if not t or t.startswith("#"):
            continue
        if t.startswith("|"):
            if re.fullmatch(r"\|[\s:|-]+\|?", t):
                continue
            cells = re.split(r"(?<!\\)\|", t.strip("|"))
            for cell in cells:
                for part in re.split(r"(?i)<br\s*/?>", cell):
                    yield part
            continue
        for part in CELL_TAGS.split(t):
            yield part


def sentences(unit):
    t = normalise(unit)
    t = LIST_MARK.sub("", t)  # list marker
    if not t or NOTE.match(t):
        return
    out, start = [], 0
    for m in SENT_END.finditer(t):
        head = t[start:m.start()].rsplit(" ", 1)[-1].lower().lstrip("(\"[")
        if m[1] == "." and head in ABBREV:
            continue
        out.append(t[start:m.end() - 1].strip())
        start = m.end()
    out.append(t[start:].strip())
    for s in out:
        if s:
            yield s


def process_ts(tsdir):
    meta = json.loads((tsdir / "index.json").read_text(encoding="utf-8"))
    ts = meta["ts"]
    tsn = c.nodot(ts)
    titles = {cl["clause"]: cl["title"] for cl in meta["clauses"]}
    reqs = []
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if cid == "0" or cl["kind"] == "informative":
            continue
        parts = cid.split(".")
        chain = [".".join(parts[:i]) for i in range(1, len(parts) + 1)]
        if any(SKIP_TITLE.match(normalise(titles.get(a, ""))) for a in chain):
            continue
        text = (tsdir / cl["file"]).read_text(encoding="utf-8")
        n = 0
        inherit = None
        for u in units(text):
            is_item = bool(LIST_MARK.match(normalise(u)))
            if not is_item:
                inherit = None
            for s in sentences(u):
                m = KEYWORD.search(s)
                if m:
                    strength = m[1]
                    if s.endswith(":"):
                        inherit = strength
                elif inherit and is_item and not CONDITION.match(s) and not s.endswith(":"):
                    strength = inherit
                else:
                    continue
                n += 1
                reqs.append({
                    "id": f"REQ-{tsn}-{cid}-{n:03d}",
                    "ts": ts,
                    "clause": cid,
                    "n": n,
                    "strength": strength,
                    "sha256": hashlib.sha256(s.encode("utf-8")).hexdigest(),
                })
    return ts, reqs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ts", action="append")
    args = ap.parse_args()
    dirs = sorted(p.parent for p in c.RAW.glob("*/*/index.json"))
    allreqs = []
    counts = []
    for d in dirs:
        ts, reqs = process_ts(d)
        if args.ts and ts not in args.ts:
            continue
        allreqs += reqs
        by = {}
        for r in reqs:
            by[r["strength"]] = by.get(r["strength"], 0) + 1
        counts.append((ts, len(reqs), by))
    allreqs.sort(key=lambda r: (c.ts_key(r["ts"]), r["id"]))
    c.BUILD.mkdir(parents=True, exist_ok=True)
    (c.BUILD / "requirements.json").write_text(
        json.dumps(allreqs, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    for ts, n, by in sorted(counts, key=lambda x: c.ts_key(x[0])):
        print(f"{ts}: {n} requirements  " + ", ".join(f"{k}={v}" for k, v in sorted(by.items())))
    print(f"total: {len(allreqs)} requirements in {len(counts)} TS")


if __name__ == "__main__":
    main()
