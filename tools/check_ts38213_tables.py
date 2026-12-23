#!/usr/bin/env python3
"""Comparison script for the table cells of TS 38.213 (docs/VALIDATION.md).

Judges the links of Table 11.1.1-1 and Table 14-2 (slot formats), Tables 13-0 to 13-10A
(CORESET 0), 13-11 to 13-12A (monitoring occasions), 13-13 to 13-15A (multiplexing patterns 2
and 3) and 13-16/13-17 (GSCN offset). Each linked sentence is one cell or one row. The cell or
row of the official document (read here from the docx, not by the code generator) is compared
with the value that the Lean declaration holds. A link it cannot judge gets no line.

    python3 -I tools/check_ts38213_tables.py --out FILE
"""
import argparse
import difflib
import hashlib
import io
import json
import re
import sys
import zipfile
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import common as c  # noqa: E402
import extract_reqs as ex  # noqa: E402  (requirement ids and their sentences)

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
CAPTION = re.compile(r"\s*Table\s*([0-9]+(?:\.[0-9]+)*[A-Z]?(?:-[0-9]+[A-Z]?))\s*:")
TABLES = ("11.1.1-1", "14-2") + tuple(f"13-{n}" for n in (
    "0 1 1A 2 3 4 4A 5 6 7 8 9 10 10A 11 12 12A 13 14 15 15A 16 17".split()))


def norm(s):
    s = re.sub(r"\\?(?:text|mathrm|mathit|textrm)(?=\{)", "", s)
    s = s.replace("\u2026", "...").replace("\u2013", "-").replace("\u2212", "-")
    return re.sub(r"[\\${}_^\s*]", "", s)


# ------------------------------------------------------------------ the document

def docx_tables():
    """{table number: [[cell: [paragraph, ...]], ...]} of the locked docx."""
    lock = json.loads((ROOT / "specs" / "specs.lock").read_text(encoding="utf-8"))
    name = next(e["file"] for e in _entries(lock) if e.get("ts") == "38.213")
    with zipfile.ZipFile(ROOT / ".cache" / "specs" / "zip" / name) as z:
        doc = z.read(next(n for n in z.namelist() if n.endswith(".docx")))
    with zipfile.ZipFile(io.BytesIO(doc)) as z:
        body = ET.fromstring(z.read("word/document.xml")).find(W + "body")

    def text(e):
        return "".join(x.text or "" for x in e.iter() if x.tag in (W + "t", M + "t"))

    tables, cap = {}, None
    for el in body:
        if el.tag == W + "p":
            m = CAPTION.match(text(el))
            if m:
                cap = m[1]
        elif el.tag == W + "tbl" and cap in TABLES and cap not in tables:
            tables[cap] = [[[text(p) for p in cell.findall(W + "p")] for cell in row.findall(W + "tc")]
                           for row in el.findall(W + "tr")]
    missing = [t for t in TABLES if t not in tables]
    if missing:
        sys.exit(f"tables not found in the docx: {missing}")
    return tables


def _entries(node):
    if isinstance(node, dict):
        if "ts" in node and "file" in node:
            yield node
        for v in node.values():
            yield from _entries(v)
    elif isinstance(node, list):
        for v in node:
            yield from _entries(v)


def data_rows(table):
    """(row index, cells) of the rows that start with an index number."""
    for row in table:
        head = " ".join(row[0]).strip() if row else ""
        m = re.match(r"(\d+)", head)
        if m:
            yield int(m[1]), [[p for p in cell] for cell in row]


# ------------------------------------------------------------------ the requirements

def requirement_tables():
    """{table number: [(requirement id, sentence)]} in document order."""
    tsdir = next(p.parent for p in c.RAW.glob("*/*/index.json")
                 if json.loads(p.read_text(encoding="utf-8"))["ts"] == "38.213")
    texts = {}
    ex.process_ts(tsdir, texts=texts)
    built = {r["id"]: r["sha256"] for r in json.loads(
        (c.BUILD / "requirements.json").read_text(encoding="utf-8")) if r["ts"] == "38.213"}
    meta = json.loads((tsdir / "index.json").read_text(encoding="utf-8"))
    out, sentences = {}, {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if cid not in ("11.1.1", "13", "14"):
            continue
        src = (tsdir / cl["file"]).read_text(encoding="utf-8")
        cap, where = None, {}
        for i, unit in enumerate(ex.units(src, rows=True, boundaries=True)):
            if unit is ex.BOUNDARY:
                continue
            m = CAPTION.match(re.sub(r"<[^>]+>|\*", "", unit))
            if m:
                cap = m[1]
            where[i] = cap
        found = list(ex.scan(src, True, recover=False))
        base = {x[0] for x in found}
        found += [x for x in ex.scan(src, True, recover=True) if x[0] not in base]
        for n, (pos, _, s, content) in enumerate(found, 1):
            rid = f"REQ-38213-{cid}-{n:03d}"
            if not content:
                continue
            if rid not in texts or texts[rid] != s:
                sys.exit(f"{rid}: the numbering differs from the extractor")
            if built.get(rid) != hashlib.sha256(s.encode("utf-8")).hexdigest():
                sys.exit(f"{rid}: build/requirements.json does not match raw/")
            sentences[rid] = s
            if where.get(pos[0]):
                out.setdefault(where[pos[0]], []).append((pos, rid, s))
    return {t: [(rid, s) for _, rid, s in sorted(v)] for t, v in out.items()}, sentences


def locate():
    """{requirement id: (table, row index, column, paragraph, docx text)}; column and paragraph
    are None for a whole row."""
    tables = docx_tables()
    reqs, sentences = requirement_tables()
    place = {}
    for t, table in tables.items():
        items = reqs.get(t, [])
        by_row = any(s.startswith("ROW ") for _, s in items)
        entries = []
        for r, cells in data_rows(table):
            if by_row:
                text = "ROW " + " ; ".join(" ".join(p.strip() for p in cell).strip() for cell in cells)
                entries.append(((t, r, None, None), text))
            else:
                for col, cell in enumerate(cells):
                    if col == 0:
                        continue
                    for k, p in enumerate(cell):
                        if re.search(r"[A-Za-z]", p):
                            entries.append(((t, r, col, k), p))
        a = [norm(text) for _, text in entries]
        b = [norm(s) for _, s in items]
        matched = 0
        for block in difflib.SequenceMatcher(None, a, b, autojunk=False).get_matching_blocks():
            for k in range(block.size):
                key, text = entries[block.a + k]
                place[items[block.b + k][0]] = (*key, text)
                matched += 1
        print(f"Table {t}: {matched} of {len(entries)} {'rows' if by_row else 'cells'} "
              f"have their requirement", file=sys.stderr)
    return place, tables


# ------------------------------------------------------------------ the Lean side

def lean_block(path, name):
    """The source of one declaration (attribute excluded), comments removed."""
    src = re.sub(r"/-.*?-/|--[^\n]*", "", (ROOT / path).read_text(encoding="utf-8"), flags=re.S)
    m = re.search(rf"^(?:def|theorem) {re.escape(name)}(?![\w'.])", src, re.M)
    if not m:
        return None
    end = re.search(r"\n\s*\n|\n(?=@\[|def |theorem |end )", src[m.start():])
    return " ".join(src[m.start():m.start() + end.start() if end else len(src)].split())


def arms(code):
    """{row: right-hand side} of a `match i with` table declaration."""
    out = {}
    body = code.split(" with ", 1)[1]
    for m in re.finditer(r"\| (\d+) => (.*?)(?= \| (?:\d+|_) =>|$)", body):
        out[int(m[1])] = m[2].strip()
    return out


def angle(rhs):
    m = re.fullmatch(r"some \u27e8(.*)\u27e9", rhs)
    return [x.strip() for x in m[1].split(",")] if m else None


def dispatch_ok(path, table, group, prefix, func):
    src = " ".join((ROOT / path).read_text(encoding="utf-8").split())
    m = re.search(rf"\| \.{func}{table} => \(([^)]*)\)", src)
    return bool(m) and f"{prefix}{table}_{group} i" in m[1]


# ------------------------------------------------------------------ the checkers

def check_slot(path, name, at, src_tables):
    """sfi<format><group> / isf<format><group>: four symbols of a row."""
    m = re.fullmatch(r"(sfi|isf)(\d\d)([abcd])", name)
    table, row, col, _, text = at
    if table != ("11.1.1-1" if m[1] == "sfi" else "14-2"):
        return None
    fmt, group = int(m[2]), "abcd".index(m[3])
    value = re.search(rf'^def {name} : String := "([DUF]+)"', (ROOT / path).read_text(encoding="utf-8"), re.M)
    rows = " ".join((ROOT / path).read_text(encoding="utf-8").split())
    joined = " ++ ".join(f"{m[1]}{m[2]}{g}" for g in "abcd")
    if not value or joined not in rows:
        return None
    symbol = col - 1
    good = (row == fmt and symbol // 4 == group and symbol % 4 < len(value[1])
            and value[1][symbol % 4] == text.strip())
    return good, f"Table {table} format {row} symbol {symbol}: docx '{text.strip()}', code \"{value[1]}\""


def check_coreset(path, name, at, src_tables):
    m = re.fullmatch(r"coreset0T(\d+A?)_(\d)", name)
    table, row, col, _, text = at
    if table != f"13-{m[1]}" or not dispatch_ok(path, m[1], m[2], "coreset0T", "t"):
        return None
    code = lean_block(path, name)
    rhs = arms(code).get(row) if code else None
    if rhs is None:
        return None
    fields = angle(rhs)
    if col is None:
        cells = [c.strip() for c in text[4:].split(" ; ")]
        if cells[1] == "Reserved":
            return rhs == "none", f"Table {table} row {row}: Reserved, code {rhs}"
        want = [cells[1], cells[2], cells[3], cells[4], cells[4]]
        return fields == want, f"Table {table} row {row}: docx {cells[1:]}, code {rhs}"
    value = text.strip()
    if value == "Reserved":
        return rhs == "none", f"Table {table} row {row}: Reserved, code {rhs}"
    if fields is None:
        return False, f"Table {table} row {row}: docx '{value}', code {rhs}"
    offset = re.fullmatch(r"(-?\d+) if kSSB(=0|>0)", value.replace("\u2212", "-"))
    if col == 4 and offset:
        got = fields[3] if offset[2] == "=0" else fields[4]
        return got == offset[1], f"Table {table} row {row} offset {offset[2]}: docx {offset[1]}, code {got}"
    if col == 4:
        good = fields[3] == fields[4] == value
    else:
        good = fields[col - 1] == value
    return good, f"Table {table} row {row} column {col}: docx '{value}', code {rhs}"


def monitoring_value(col, value):
    """The MonRow fields that one cell of Tables 13-11 to 13-12A stands for."""
    v = re.sub(r"[\s{}]", "", value.replace("\u2212", "-"))
    if col == 1:
        m = re.fullmatch(r"(?:(\d+(?:\.\d+)?)\+?)?(X)?", v)
        if not m or not v:
            return None
        o2 = float(m[1] or 0) * 2
        return {0: str(int(o2)), 1: "true" if m[2] else "false"}
    if col == 2:
        return {2: v}
    if col == 3:
        return {3: {"1/2": "1", "1": "2", "2": "4"}[v]} if v in ("1/2", "1", "2") else None
    if col == 4:
        if v == "0,ifiiseven,7,ifiisodd":
            return {4: ".evenOdd7"}
        if v == "0,ifiiseven,NsymbCORESET,ifiisodd":
            return {4: ".evenOddCoreset"}
        if v.isdigit():
            return {4: f".fixed {v}"}
    return None


def check_monitoring(path, name, at, src_tables):
    m = re.fullmatch(r"monT(\d+A?)_(\d)", name)
    table, row, col, _, text = at
    if table != f"13-{m[1]}" or not dispatch_ok(path, m[1], m[2], "monT", "m"):
        return None
    code = lean_block(path, name)
    rhs = arms(code).get(row) if code else None
    if rhs is None:
        return None
    fields = angle(rhs)
    if col is None:
        cells = [c.strip() for c in text[4:].split(" ; ")]
        if cells[1] == "Reserved":
            return rhs == "none", f"Table {table} row {row}: Reserved, code {rhs}"
        want = {}
        for k in (1, 2, 3, 4):
            part = monitoring_value(k, cells[k])
            if part is None:
                return None
            want.update(part)
    else:
        if text.strip() == "Reserved":
            return rhs == "none", f"Table {table} row {row}: Reserved, code {rhs}"
        want = monitoring_value(col, text)
        if want is None:
            return None
    good = fields is not None and len(fields) == 5 and all(fields[k] == v for k, v in want.items())
    return good, f"Table {table} row {row}: docx '{text.strip()}', code {rhs}"


def check_row11(path, name, at, src_tables):
    table, row, col, _, text = at
    code = lean_block(path, name)
    m = code and re.search(r"monRow \.m12A 11 = some \u27e8(.*?)\u27e9", code)
    if table != "13-12A" or row != 11 or not m:
        return None
    fields = [x.strip() for x in m[1].split(",")]
    want = monitoring_value(col, text)
    if want is None:
        return None
    return (all(fields[k] == v for k, v in want.items()),
            f"Table {table} row 11 column {col}: docx '{text.strip()}', theorem {fields}")


def first_symbol_pairs(paragraphs):
    """[(residue, modulus, value)] of the first symbol column: '0, 1, 6, 7 for' then 'i=4k, ...'."""
    text = re.sub(r"\s+", "", "".join(paragraphs))
    out = []
    for m in re.finditer(r"((?:\d+,)*\d+)(?:for|in)((?:i=\d+k(?:\+\d+)?,?)+)", text):
        values = [int(x) for x in m[1].split(",")]
        ids = [(int(a or 0), int(n)) for n, a in re.findall(r"i=(\d+)k(?:\+(\d+))?", m[2])]
        if len(values) != len(ids):
            return None
        out += [(r, n, v) for (r, n), v in zip(ids, values)]
    return out


def lean_first_symbol(code):
    """i -> value of a pat23FirstSymbol declaration."""
    m = re.search(r"match i % (\d+) with (.*)$", code)
    if m:
        cases = dict((k, int(v)) for k, v in re.findall(r"\| (\d+|_) => (\d+)", m[2]))
        n = int(m[1])
        return n, {r: cases.get(str(r), cases.get("_")) for r in range(n)}
    m = re.search(r"if i % 2 == 0 then (\d+) else (\d+)", code)
    return (2, {0: int(m[1]), 1: int(m[2])}) if m else None


def check_first_symbol(path, name, at, src_tables):
    table, row, col, para, text = at
    want_table = "13-" + name[len("pat23FirstSymbol"):]
    code = lean_block(path, name)
    lean = code and lean_first_symbol(code)
    if table != want_table or row != 0 or col != 2 or not lean:
        return None
    cell = next(cells[2] for r, cells in data_rows(src_tables[table]) if r == 0)
    pairs = first_symbol_pairs(cell)
    if not pairs:
        return None
    n, values = lean
    modulus = pairs[0][1]
    good = (all(m == modulus == n and values.get(r) == v for r, m, v in pairs)
            and sorted(r for r, _, _ in pairs) == list(range(n)))
    return good, f"Table {table} index 0 first symbols: docx {[(r, v) for r, _, v in pairs]}, code {values}"


def check_slot23(path, name, at, src_tables):
    table, row, col, _, text = at
    if table not in ("13-13", "13-14") or row != 0 or col != 1:
        return None
    code = lean_block(path, "pat23Slot")
    m = code and re.search(
        r"if t == \.t14 && \(i % 8 == (\d) \|\| i % 8 == (\d)\) then \(sfnSsb, nSsb - 1\) "
        r"else \(sfnSsb, nSsb\)", code)
    if not m:
        return None
    previous = set()
    for _, cells in data_rows(src_tables["13-14"]):
        for p in cells[2] if len(cells) > 2 else []:
            compact = re.sub(r"\s+", "", p)
            if "nSSB,i-1" in compact:
                previous = {int(x) for x in re.findall(r"i=8k\+(\d)", compact)}
    value = re.sub(r"\s+", "", text)
    good = {int(m[1]), int(m[2])} == previous and value in (
        "SFNc=SFNSSB,i", "nc=nSSB,i", "nc=nSSB,iornc=nSSB,i-1")
    return good, f"Table {table} index 0: docx '{text.strip()}', pat23Slot (i-1 for i mod 8 in {sorted(previous)})"


def check_reserved(path, name, at, src_tables):
    m = re.fullmatch(r"pat23_(\d+A?)_reserved\d", name)
    table, row, col, _, text = at
    code = lean_block(path, name)
    defined = lean_block(path, "pat23Defined")
    r = code and re.search(r"\(List\.range' (\d+) (\d+)\)\.all \(fun i => !pat23Defined \.t(\d+A?) i\)", code)
    if table != f"13-{m[1]}" or not r or r[3] != m[1] or not defined or not defined.endswith(":= idx == 0"):
        return None
    start, length = int(r[1]), int(r[2])
    value = text.strip() if col is not None else text.split(" ; ")[1].strip()
    good = value == "Reserved" and start <= row < start + length
    return good, f"Table {table} index {row}: {value}, theorem rows {start} to {start + length - 1}"


def check_gscn(path, name, at, src_tables):
    table, row, col, _, text = at
    want_table = "13-17" if name == "gscnOffsetFr2" else "13-16"
    code = lean_block(path, name)
    if table != want_table or col is not None or not code or "if x \u2264 255" not in code:
        return None
    cells = [c.strip() for c in text[4:].split(" ; ")]
    if re.sub(r"\s", "", cells[1]).replace("\u2026", "...") != "0,1,...,255":
        return None
    rhs = arms(code).get(row) if " with " in code else None
    offsets = cells[2].replace("\u2026", "...").replace("\u2212", "-")
    if offsets.startswith("Reserved"):
        return rhs is None and "| _ => none" in code, f"Table {table} k_SSB {row}: Reserved, no arm"
    nums = [int(x) for x in re.findall(r"-?\d+", offsets)]
    if len(nums) != 3 or rhs is None:
        return None
    first, second, last = nums
    pos = re.fullmatch(r"some \(x \+ (\d+)\)", rhs.split(" else")[0].split(" |")[0].strip())
    neg = re.fullmatch(r"some \(-\(x \+ (\d+) : Int\)\)", rhs.split(" else")[0].split(" |")[0].strip())
    hit = pos or neg
    if not hit:
        return None
    base = int(hit[1]) * (-1 if neg else 1)
    step = -1 if neg else 1
    good = (first, second, last) == (base, base + step, base + 255 * step)
    return good, f"Table {table} k_SSB {row}: docx {first}, {second}, ..., {last}, code {rhs.strip()}"


CHECKS = [
    (r"(sfi|isf)\d\d[abcd]", check_slot),
    (r"coreset0T\d+A?_\d", check_coreset),
    (r"monT\d+A?_\d", check_monitoring),
    (r"monRow_m12A_11", check_row11),
    (r"pat23FirstSymbol(13|14|15|15A)", check_first_symbol),
    (r"pat23Slot", check_slot23),
    (r"pat23_\d+A?_reserved\d", check_reserved),
    (r"gscnOffsetFr(1Pos|1Neg|2)", check_gscn),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    place, tables = locate()
    links = json.loads((c.BUILD / "links.json").read_text(encoding="utf-8"))["links"]
    lines = []
    for link in links:
        if not link["file"].startswith("FiveGLean/TS38213/"):
            continue
        name = link["decl"].rsplit(".", 1)[1]
        check = next((f for pattern, f in CHECKS if re.fullmatch(pattern, name)), None)
        if check is None:
            continue
        for req in link["reqs"]:
            if req not in place:
                continue
            result = check(link["file"], name, place[req], tables)
            if result is None:
                continue
            good, what = result
            lines.append("\t".join(["ok" if good else "wrong", req, link["decl"], what]))
    Path(args.out).write_text("".join(x + "\n" for x in sorted(set(lines))), encoding="utf-8")


if __name__ == "__main__":
    main()
