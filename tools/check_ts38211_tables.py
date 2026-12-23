#!/usr/bin/env python3
"""Compare the encoded tables of TS 38.211 with the official document.

Judges the requirement links of `CodebookLinks` (precoder codebooks written with
Office Math, Tables 6.3.1.5-9 to 6.3.1.5-28, -37, -38 and -48 to -50) and of
`PrachConfigLinks` (Tables 6.3.3.2-2 to 6.3.3.2-4), of `PrachTable1`
(Table 6.3.3.2-1) and of `LpssOok` (Tables 7.4.5.1.1-1 to -3). It also compares
the low-PAPR, root sequence, cyclic shift, SRS bandwidth, DM-RS port and CSI-RS
aggregation tables, which carry no link, and fails on any difference. It does not import the code
generators: the values are read from the Office Math and table cells of the
.docx of the specification, the Lean values from the Lean sources. The converted
text is only used to find which cell a requirement sentence comes from, and that
cell is checked against the .docx too.

Tables 6.3.1.5-1 to -7 use embedded equation objects and are not judged here.

    python3 -I tools/check_ts38211_tables.py --out verdicts.tsv
"""

import argparse
import hashlib
import html
import io
import json
import re
import sys
import zipfile
import xml.etree.ElementTree as ET
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402
import extract_reqs as ex  # noqa: E402

W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
TSDIR = c.RAW / "38" / "38211"
LEAN = c.ROOT / "FiveGLean" / "TS38211"
NS = "FiveGLean.TS38211."
SKIP_TABLES = {str(n) for n in range(1, 8)}  # equation objects, read by hand
ENTRY = {"0": (0, 0), "1": (1, 0), "-1": (-1, 0), "j": (0, 1), "-j": (0, -1)}
TOKEN = {"z0": (0, 0), "p1": (1, 0), "m1": (-1, 0), "pj": (0, 1), "mj": (0, -1)}


DIFFERENCES = []


def die(msg):
    sys.exit(f"check_ts38211_tables: {msg}")


# ---------------------------------------------------------------- the .docx

def spec_docx():
    archives = sorted((c.ROOT / ".cache" / "specs" / "zip").glob("38211-*.zip"))
    if not archives:
        die("no archive of TS 38.211 in .cache/specs/zip (run tools/fetch_specs.py --ts 38.211)")
    with zipfile.ZipFile(archives[-1]) as outer:
        names = [n for n in outer.namelist() if n.lower().endswith(".docx")]
        if len(names) != 1:
            die(f"expected one .docx in {archives[-1].name}, found {names}")
        with zipfile.ZipFile(io.BytesIO(outer.read(names[0]))) as inner:
            return ET.fromstring(inner.read("word/document.xml")).find(W + "body")


def plain(e):
    return "".join(t.text or "" for t in e.iter() if t.tag in (W + "t", M + "t"))


def tables_of(body):
    """{"6.3.1.5-9": w:tbl element}, by the caption paragraph before each table."""
    out, caption = {}, None
    for el in body:
        if el.tag == W + "p":
            m = re.match(r"Table\s+([0-9A-Z.]+-[0-9]+[A-Z]?)\s*:", plain(el).strip())
            if m:
                caption = m[1]
        elif el.tag == W + "tbl" and caption:
            out.setdefault(caption, el)
            caption = None
    return out


def scale_of(frac):
    """s2 of a factor 1/(a*sqrt(b)): the squared reciprocal, a*a*b."""
    num, den = frac.find(M + "num"), frac.find(M + "den")
    if plain(num).strip() != "1":
        die(f"unexpected numerator {plain(num)!r}")
    coeff, radicand = "", 1
    for part in den:
        if part.tag == M + "r":
            coeff += plain(part).strip()
        elif part.tag == M + "rad":
            radicand *= int(plain(part.find(M + "e")))
        elif part.tag != M + "ctrlPr":
            die(f"unexpected denominator element {part.tag}")
    return int(coeff or "1") ** 2 * radicand


def matrices_of_table(tbl):
    """[(s2, rows)] for every matrix of the table, in reading order."""
    out = []
    for cell in tbl.iter(W + "tc"):
        for math in cell.iter(M + "oMath"):
            delim = math.find(M + "d")
            if delim is None or delim.find(f"{M}e/{M}m") is None:
                continue
            frac = math.find(M + "f")
            rows = []
            # Block matrices [A B] are written as several matrices side by side.
            for block in delim.findall(f"{M}e/{M}m"):
                for r, mr in enumerate(block.findall(M + "mr")):
                    row = []
                    for e in mr.findall(M + "e"):
                        token = plain(e).strip().replace("\u2212", "-").replace(" ", "")
                        if token not in ENTRY:
                            die(f"unexpected matrix entry {token!r}")
                        row.append(ENTRY[token])
                    if r < len(rows):
                        rows[r] += row
                    else:
                        rows.append(row)
            out.append((scale_of(frac) if frac is not None else 1, rows))
    return out


def prach_rows(tbl):
    """[(index, fmt, x, y, occasions, startSym, slots, nOcc, dur)] of a configuration table."""
    def number(text):
        return None if text in ("-", "") else int(text)

    def numbers(text):
        """"1,3,5,…,37,39" is the arithmetic progression written with an ellipsis."""
        parts = [t.strip() for t in text.split("\u2026")]
        lists = [[int(t) for t in re.split(r"\s*,\s*", p) if t] for p in parts]
        if len(lists) == 1:
            return lists[0]
        head, tail = lists
        step = head[1] - head[0]
        full = list(range(head[0], tail[-1] + step, step))
        if full[:len(head)] != head or full[-len(tail):] != tail:
            die(f"not an arithmetic progression: {text!r}")
        return full

    out = []
    for tr in tbl.findall(W + "tr"):
        cells = [plain(tc).strip().replace("\u2013", "-").replace("\u2212", "-")
                 for tc in tr.findall(W + "tc")]
        if len(cells) != 9 or not cells[0].isdigit():
            continue
        out.append((int(cells[0]), cells[1], int(cells[2]), numbers(cells[3]), numbers(cells[4]),
                    number(cells[5]), number(cells[6]), number(cells[7]), number(cells[8])))
    if [r[0] for r in out] != list(range(len(out))):
        die("configuration indexes are not consecutive from 0")
    return out


# ---------------------------------------------------------------- the Lean sources

def lean_block(text, name):
    m = re.search(rf"^def {name} : List \w+ := \[(.*?)\]\s*$\n(?=\n|\Z|/|@|def |theorem |private |end )",
                  text, re.S | re.M)
    return m[1] if m else None


def lean_codebooks():
    """{table number: [(tpmi, s2, rows)]} of every `def tblN : List Cw`."""
    out = {}
    for path in sorted(LEAN.glob("Codebook*.lean")):
        text = path.read_text(encoding="utf-8")
        for m in re.finditer(r"^def tbl(\d+) : List Cw := \[", text, re.M):
            body = lean_block(text, f"tbl{m[1]}")
            if body is None:
                die(f"cannot read tbl{m[1]} in {path.name}")
            words = []
            for w in re.finditer(r"⟨(\d+), (\d+), \[(.*?)\]⟩", body):
                rows = [[TOKEN[t] for t in re.findall(r"\w+", r)]
                        for r in re.findall(r"\[([^\[\]]*)\]", w[3])]
                words.append((int(w[1]), int(w[2]), rows))
            if len(words) != body.count("⟨"):
                die(f"tbl{m[1]}: {body.count('⟨')} codewords, {len(words)} read")
            out[m[1]] = words
    return out


def lean_configs():
    text = (LEAN / "PrachConfig.lean").read_text(encoding="utf-8")
    out = {}
    for name in ("fr1Paired", "fr1Unpaired", "fr2Unpaired"):
        body = lean_block(text, name)
        if body is None:
            die(f"cannot read {name}")
        rows = []
        for w in re.finditer(r"⟨\"([^\"]*)\",\s+(\d+),\s+\[([^\]]*)\],\s+\[([^\]]*)\],\s+"
                             r"(none|some \d+),\s+(none|some \d+),\s+(none|some \d+),\s+"
                             r"(none|some \d+)⟩", body):
            def lst(s):
                return [int(t) for t in s.split(",") if t.strip()]

            def opt(s):
                return None if s == "none" else int(s.split()[1])

            rows.append((len(rows), w[1], int(w[2]), lst(w[3]), lst(w[4]),
                         opt(w[5]), opt(w[6]), opt(w[7]), opt(w[8])))
        if len(rows) != body.count("⟨"):
            die(f"{name}: {body.count('⟨')} rows, {len(rows)} read")
        out[name] = rows
    return out


def lean_parts():
    """{declaration: (table number, codeword, rows)} of CodebookLinks."""
    text = (LEAN / "CodebookLinks.lean").read_text(encoding="utf-8")
    return {NS + "CodebookLinks." + m[1]: (m[2], int(m[3]), [int(t) for t in re.findall(r"\d+", m[4])])
            for m in re.finditer(r"^def (\w+) := part (?:[\w.]*\.)?tbl(\d+) (\d+) \[([^\]]*)\]", text, re.M)}


def lean_fmts():
    """{declaration: (table name, rows)} of PrachConfigLinks."""
    text = (LEAN / "PrachConfigLinks.lean").read_text(encoding="utf-8")
    return {NS + "PrachConfigLinks." + m[1]: (m[2], [int(t) for t in re.findall(r"\d+", m[3])])
            for m in re.finditer(r"^def (\w+) := fmts (\w+) \[([^\]]*)\]", text, re.M)}


# ---------------------------------------------------------------- where a sentence comes from

DESCRIPTIVE = "38.211" in ex.DESCRIPTIVE


def units_with_lines(text):
    """[(line number, unit)] as the extractor numbers them."""
    lines = text.split("\n")
    out = []
    for n, line in enumerate(lines):
        out += [(n, u) for u in ex.units(line, rows=DESCRIPTIVE, boundaries=True)]
    if [u for _, u in out] != list(ex.units(text, rows=DESCRIPTIVE, boundaries=True)):
        die("cannot number the units of the converted text line by line")
    return out


def positions(clause, meta):
    """{requirement id: (line number, sentence)} of one clause."""
    info = next(cl for cl in meta["clauses"] if cl["clause"] == clause)
    text = (TSDIR / info["file"]).read_text(encoding="utf-8")
    base = list(ex.scan(text, DESCRIPTIVE, recover=False))
    seen = {x[0] for x in base}
    found = base + [x for x in ex.scan(text, DESCRIPTIVE, recover=True) if x[0] not in seen]
    units = units_with_lines(text)
    out = {}
    for n, (pos, _, sentence, content) in enumerate(found, 1):
        if content:
            out[f"REQ-38211-{clause}-{n:03d}"] = (units[pos[0]][0], sentence)
    return text.split("\n"), out


def md_matrices(lines):
    """{line: (table, matrix, row or None)} of the matrices inside the tables of 6.3.1.5."""
    where, table, count, row, inside = {}, None, {}, None, False
    for n, line in enumerate(lines):
        m = re.match(r"Table (6\.3\.1\.5-\d+):", line)
        if m:
            table = m[1]
        if "<table" in line:
            inside = True
        if "</table>" in line:
            inside = False
        if not inside or table is None:
            continue
        if "\\begin{bmatrix}" in line:
            count[table] = count.get(table, -1) + 1
            where[n] = (table, count[table], None)
            row = 0
        elif row is not None:
            if "\\end{bmatrix}" in line:
                if line.split("\\end{bmatrix}")[0].strip():
                    where[n] = (table, count[table], row)
                row = None
            else:
                where[n] = (table, count[table], row)
                row += 1
    return where


def md_row(line):
    cells = html.unescape(line).split("\\end{bmatrix}")[0].rstrip().removesuffix("\\\\").split("&")
    return [ENTRY.get(re.sub(r"\\text\{-\}|\{-\}", "-", cell).replace(" ", "")) for cell in cells]


# ---------------------------------------------------------------- judging

def judge_codebooks(links, reqs, docx, meta, out):
    lean = lean_codebooks()
    decls = lean_parts()
    official = {}
    for num in lean:
        if num in SKIP_TABLES:
            continue
        name = f"6.3.1.5-{num}"
        if name not in docx:
            die(f"Table {name} not found in the .docx")
        official[num] = matrices_of_table(docx[name])
    equal = {}
    for num, matrices in official.items():
        words = [(s2, rows) for _, s2, rows in lean[num]]
        if [w[0] for w in lean[num]] != list(range(len(words))):
            die(f"tbl{num}: TPMI indexes are not consecutive")
        equal[num] = words == matrices
        if not equal[num]:
            bad = [i for i, (a, b) in enumerate(zip(words, matrices)) if a != b]
            print(f"Table 6.3.1.5-{num} differs from tbl{num}: {len(words)} against "
                  f"{len(matrices)} codewords, first differences at {bad[:8]}", file=sys.stderr)
            DIFFERENCES.append(f"tbl{num}")
    lines, where = positions("6.3.1.5", meta)
    cells = md_matrices(lines)
    judged = 0
    for (req, decl) in links:
        if decl not in decls or decls[decl][0] in SKIP_TABLES:
            continue
        num, word, rows = decls[decl]
        if req not in where or where[req][0] not in cells:
            continue
        line, sentence = where[req]
        if hashlib.sha256(sentence.encode("utf-8")).hexdigest() != reqs[req]["sha256"]:
            die(f"{req}: the converted text differs from CI")
        table, matrix, row = cells[line]
        s2, matrix_rows = official[num][word] if word < len(official[num]) else (None, [])
        lean_s2, lean_rows = lean[num][word][1:] if word < len(lean[num]) else (None, [])
        if (table, matrix) != (f"6.3.1.5-{num}", word):
            verdict, note = "wrong", f"sentence is in matrix {matrix} of Table {table}, declaration reads matrix {word} of tbl{num}"
        elif row is None:
            ok = lean_s2 == s2 and official[num][word][0] == s2
            verdict = "ok" if ok else "wrong"
            note = f"scale of TPMI {word} of Table {table}: 1/sqrt({s2}) in the docx, {lean_s2} in tbl{num}"
        elif row not in rows:
            verdict, note = "hollow", f"row {row} of TPMI {word} of Table {table} is not returned"
        elif md_row(lines[line]) != matrix_rows[row]:
            verdict, note = "wrong", f"converted row {row} of TPMI {word} differs from the docx"
        else:
            ok = lean_rows[row] == matrix_rows[row] and lean_s2 == s2
            verdict = "ok" if ok else "wrong"
            note = f"row {row} of TPMI {word} of Table {table}: entries and scale equal to the docx"
        out.append((verdict, req, decl, note))
        judged += 1
    print(f"codebooks: {len(official)} tables, {sum(equal.values())} equal to the docx, "
          f"{judged} links judged", file=sys.stderr)


def judge_configs(links, reqs, docx, meta, out):
    lean = lean_configs()
    decls = lean_fmts()
    tables = {"fr1Paired": "6.3.3.2-2", "fr1Unpaired": "6.3.3.2-3", "fr2Unpaired": "6.3.3.2-4"}
    official = {name: prach_rows(docx[t]) for name, t in tables.items()}
    for name, rows in official.items():
        bad = [a[0] for a, b in zip(rows, lean[name]) if a != b]
        if bad or len(rows) != len(lean[name]):
            print(f"Table {tables[name]} differs from {name}: {len(rows)} against {len(lean[name])} "
                  f"rows, at indexes {bad[:8]}", file=sys.stderr)
            DIFFERENCES.append(name)
    lines, where = positions("6.3.3.2", meta)
    # Which configuration index each format cell of the converted tables belongs to.
    cells, table, index, column = {}, None, None, None
    for n, line in enumerate(lines):
        m = re.match(r"Table (6\.3\.3\.2-\d+):", line)
        if m:
            table = m[1]
        if "<tr" in line:
            index, column = None, 0
        for cell in re.findall(r"<td[^>]*>(.*?)</td>", line):
            text = ex.normalise(cell)
            if column == 0:
                index = int(text) if text.isdigit() else None
            elif column == 1 and index is not None:
                cells[n] = (table, index, text)
            column = column + 1 if column is not None else None
    judged = 0
    for (req, decl) in links:
        if decl not in decls or req not in where or where[req][0] not in cells:
            continue
        line, sentence = where[req]
        if hashlib.sha256(sentence.encode("utf-8")).hexdigest() != reqs[req]["sha256"]:
            die(f"{req}: the converted text differs from CI")
        table, index, text = cells[line]
        name, rows = decls[decl]
        row = official[name][index] if index < len(official[name]) else None
        if table != tables[name]:
            verdict, note = "wrong", f"sentence is in Table {table}, declaration reads {name}"
        elif index not in rows:
            verdict, note = "hollow", f"configuration {index} of Table {table} is not returned"
        else:
            ok = row is not None and sentence == text == row[1] == lean[name][index][1]
            verdict = "ok" if ok else "wrong"
            note = f"preamble format of configuration {index} of Table {table}: {row and row[1]} in the docx"
        out.append((verdict, req, decl, note))
        judged += 1
    print(f"PRACH configurations: {judged} links judged", file=sys.stderr)


def judge_table1(links, reqs, docx, meta, out):
    """Table 6.3.3.2-1: each row (LRA, delta f RA, delta f, NRB, k) against PrachTable1."""
    text = (LEAN / "PrachTable1.lean").read_text(encoding="utf-8")
    chunks = {}
    for m in re.finditer(r"^def (chunk\d+) : List Row := \[(.*?)\]\s*$", text, re.S | re.M):
        chunks[NS + "PrachTable1." + m[1]] = [tuple(int(t) for t in r.split(","))
                                              for r in re.findall(r"⟨([\d, ]+)⟩", m[2])]
    official = []
    for tr in docx["6.3.3.2-1"].findall(W + "tr"):
        cells = [plain(tc).strip() for tc in tr.findall(W + "tc")]
        if len(cells) == 5 and cells[0].isdigit():
            lra, dfra, df, nrb, k = cells
            official.append((int(lra), round(float(dfra) * 100), int(df), int(nrb), int(k)))
    encoded = [row for name in sorted(chunks, key=lambda n: int(n.rsplit("chunk")[1])) for row in chunks[name]]
    if encoded != official:
        print(f"Table 6.3.3.2-1 differs from PrachTable1: {len(official)} rows against {len(encoded)}",
              file=sys.stderr)
        DIFFERENCES.append("PrachTable1")
    _, where = positions("6.3.3.2", meta)
    judged = 0
    for (req, decl) in links:
        if decl not in chunks or req not in where:
            continue
        sentence = where[req][1]
        if not sentence.startswith("ROW "):
            continue
        if hashlib.sha256(sentence.encode("utf-8")).hexdigest() != reqs[req]["sha256"]:
            die(f"{req}: the converted text differs from CI")
        cells = [t.strip() for t in sentence[4:].split(";")]
        row = (int(cells[0]), round(float(cells[1]) * 100), int(cells[2]), int(cells[3]), int(cells[4]))
        ok = row in official and row in chunks[decl]
        note = f"row {', '.join(cells)} of Table 6.3.3.2-1 in the docx and in the declaration"
        out.append(("ok" if ok else "wrong", req, decl, note))
        judged += 1
    print(f"PRACH frequency table: {judged} links judged", file=sys.stderr)


# ---------------------------------------------------------------- numeric tables without links

def lean_defs(file):
    """{name: body} of the `def name : type := ...` of a Lean file."""
    text = (LEAN / file).read_text(encoding="utf-8")
    return {m[1]: m[2] for m in re.finditer(
        r"^def (\w+) : [^\n]*?:=[ \t]*\n?(.*?)(?=\n\n|\Z)", text, re.S | re.M)}


def lean_concat(defs, name, item):
    """The list `name`, following `a ++ b ++ c`, each part read with `item`."""
    body = defs[name].strip()
    if body.startswith("["):
        return item(body)
    return [x for part in body.split("++") for x in lean_concat(defs, part.strip(), item)]


def int_rows(body):
    return [[int(t) for t in re.findall(r"-?\d+", r)] for r in re.findall(r"\[([^\[\]]*)\]", body)]


def cells_of(tbl):
    return [[plain(tc).strip().replace("\u2212", "-").replace("\u2013", "-") for tc in tr.findall(W + "tc")]
            for tr in tbl.findall(W + "tr")]


def compare(name, official, encoded):
    if official != encoded or not official:
        first = next((i for i, (a, b) in enumerate(zip(official, encoded)) if a != b), None)
        print(f"{name} differs: {len(official)} against {len(encoded)} entries, first at {first}",
              file=sys.stderr)
        DIFFERENCES.append(name)


def check_numeric_tables(docx):
    compared = 0
    low = lean_defs("LowPaprTables.lean")
    for kind, clause in (("type1", "5.2.2.2"), ("type2", "5.2.3.2")):
        for k, m in enumerate((6, 12, 18, 24), 1):
            official = [[int(t) for t in row[1:]] for row in cells_of(docx[f"{clause}-{k}"])
                        if row[0].isdigit()]
            compare(f"Table {clause}-{k}", official, lean_concat(low, f"{kind}M{m}", int_rows))
            compared += 1
    roots = lean_defs("PrachRoots.lean")
    for table, name in (("6.3.3.1-3", "roots3"), ("6.3.3.1-4", "roots4"),
                        ("6.3.3.1-4A", "roots4A"), ("6.3.3.1-4B", "roots4B")):
        official = [int(t) for row in cells_of(docx[table])
                    if re.fullmatch(r"\d+\s*-\s*\d+", row[0]) for t in row[1:] if t.isdigit()]
        compare(f"Table {table}", official,
                lean_concat(roots, name, lambda b: [int(t) for t in re.findall(r"\d+", b)]))
        compared += 1
    prach = lean_defs("Prach.lean")
    for table, name in (("6.3.3.1-5", "nCsTable5"), ("6.3.3.1-6", "nCsTable6")):
        official = [tuple(int(t) if t.isdigit() else None for t in row[1:])
                    for row in cells_of(docx[table]) if row[0].isdigit()]
        encoded = [tuple(None if t == "none" else int(t.split()[-1]) for t in m)
                   for m in re.findall(r"\((\d+), (none|some \d+), (none|some \d+)\)", prach[name])]
        compare(f"Table {table}", official, encoded)
        compared += 1
    official = [tuple(int(t) for t in row[1:]) for row in cells_of(docx["6.3.3.1-7"]) if row[0].isdigit()]
    encoded = [tuple(int(t) for t in m) for m in re.findall(r"\((\d+), (\d+), (\d+)\)", prach["nCsTable7"])]
    compare("Table 6.3.3.1-7", official, encoded)
    srs = lean_defs("SrsBandwidth.lean")
    official = [[int(t) for t in row[1:]] for row in cells_of(docx["6.4.1.4.3-1"]) if row[0].isdigit()]
    compare("Table 6.4.1.4.3-1", official, int_rows(srs["table"]))
    ports = lean_defs("DmrsTables.lean")

    def weights(text):
        return [(int(sign + "1") if unit == "1" else 0, 0 if unit == "1" else int(sign + "1"))
                for sign, unit in re.findall(r"([+-])(1|j)", text)]

    for table, name in (("7.4.1.1.2-1", "pdschType1"), ("7.4.1.1.2-2", "pdschType2"),
                        ("6.4.1.1.3-1", "puschType1"), ("6.4.1.1.3-2", "puschType2")):
        official = [(int(r[0]), int(r[1]), int(r[2]), weights(r[3]), weights(r[4]))
                    for r in cells_of(docx[table]) if len(r) == 5 and r[0].isdigit()]
        encoded = [(int(m[1]), int(m[2]), int(m[3]),
                    [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+), (-?\d+)\)", m[4])],
                    [(int(a), int(b)) for a, b in re.findall(r"\((-?\d+), (-?\d+)\)", m[5])])
                   for m in re.finditer(r"⟨(\d+), (\d+), (\d+), \[(.*?)\], \[(.*?)\]⟩", ports[name])]
        compare(f"Table {table}", official, encoded)
        compared += 1
    csi = lean_defs("CsiRsWeights.lean")
    official = [tuple(int(t) for t in row) for row in cells_of(docx["7.4.1.5.3-6"])
                if row and row[0].isdigit()]
    compare("Table 7.4.1.5.3-6", official,
            [tuple(int(t) for t in m) for m in re.findall(r"\((\d+), (\d+), (\d+)\)", csi["aggregation"])])
    print(f"numeric tables compared: {compared + 3}", file=sys.stderr)


def judge_ook(links, reqs, docx, meta, out):
    """Tables 7.4.5.1.1-1 to -3: every configuration row against LpssOok."""
    defs = lean_defs("LpssOok.lean")

    def bits(text):
        return [int(t) for t in re.findall(r"[01]", text)]

    rows = {}
    for k in (1, 2, 3):
        official = [(int(r[0]), bits(r[1]), bits(r[2])) for r in cells_of(docx[f"7.4.5.1.1-{k}"])
                    if r[0].isdigit()]
        encoded = [(n, bits(a), bits(b)) for n, (a, b) in enumerate(
            re.findall(r"⟨\[([01, ]*)\], \[([01, ]*)\]⟩", defs[f"t{k}"]))]
        compare(f"Table 7.4.5.1.1-{k}", official, encoded)
        rows[NS + "LpssOok." + f"t{k}"] = encoded
    _, where = positions("7.4.5.1.1", meta)
    judged = 0
    for (req, decl) in links:
        if decl not in rows or req not in where or not where[req][1].startswith("ROW "):
            continue
        sentence = where[req][1]
        if hashlib.sha256(sentence.encode("utf-8")).hexdigest() != reqs[req]["sha256"]:
            die(f"{req}: the converted text differs from CI")
        cfg, a, b = [t.strip() for t in sentence[4:].split(";")]
        ok = (int(cfg), bits(a), bits(b)) in rows[decl]
        out.append(("ok" if ok else "wrong", req, decl,
                    f"configuration {cfg} of the OOK table of {decl.rsplit('.', 1)[1]}, both lengths"))
        judged += 1
    print(f"OOK sequences: {judged} links judged", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    links_file = c.BUILD / "links.json"
    reqs_file = c.BUILD / "requirements.json"
    if not links_file.is_file() or not reqs_file.is_file():
        die("build/links.json and build/requirements.json are needed (tools/validation.py fetch)")
    reqs = {r["id"]: r for r in json.loads(reqs_file.read_text(encoding="utf-8")) if r["ts"] == "38.211"}
    data = json.loads(links_file.read_text(encoding="utf-8"))
    rows = data["links"] if isinstance(data, dict) else data
    links = []
    for rec in rows:
        for req in rec.get("reqs", [rec.get("req")]):
            if req in reqs:
                links.append((req, re.sub(r"^_private\..*?\.0\.", "", rec.get("decl", ""))))
    meta = json.loads((TSDIR / "index.json").read_text(encoding="utf-8"))
    docx = tables_of(spec_docx())
    out = []
    judge_codebooks(links, reqs, docx, meta, out)
    judge_configs(links, reqs, docx, meta, out)
    judge_table1(links, reqs, docx, meta, out)
    judge_ook(links, reqs, docx, meta, out)
    check_numeric_tables(docx)
    Path(args.out).write_text("".join("\t".join(r) + "\n" for r in out), encoding="utf-8")
    bad = [r for r in out if r[0] != "ok"]
    print(f"{len(out)} links judged, {len(bad)} not ok", file=sys.stderr)
    if DIFFERENCES:
        die(f"encoded tables differ from the .docx: {', '.join(DIFFERENCES)}")


if __name__ == "__main__":
    main()
