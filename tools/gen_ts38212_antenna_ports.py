#!/usr/bin/env python3
"""Generate the antenna port tables of TS 38.212 clause 7.3.1 as Lean data.

Reads raw/38/38212/7.3.1.1.2.md (pipe tables, uplink) and 7.3.1.2.2.md (HTML tables,
downlink), produced by tools/convert_specs.py, and build/requirements.json, which should be
the file of the CI `requirements` artifact: the local conversion can differ from the CI one,
so requirement ids are matched by the SHA-256 of the sentence, never derived locally.

Writes FiveGLean/TS38212/UlAntennaPorts.lean and DlAntennaPorts.lean. Each declaration
carries at most four requirement ids, those of exactly the rows it holds.

    python3 -I tools/gen_ts38212_antenna_ports.py
"""
import difflib
import hashlib
import json
import re
import sys
from html.parser import HTMLParser
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as ex  # noqa: E402

RAW = Path("raw/38/38212")
OUT = Path("FiveGLean/TS38212")
CHUNK = 4


def ci_reqs(clause):
    return sorted((r for r in json.load(open("build/requirements.json"))
                   if r["ts"] == "38.212" and r["clause"] == clause), key=lambda r: r["n"])


def sentences(line, rows):
    for u in ex.units(line, rows=rows):
        for s in ex.sentences(u):
            if ex.KEYWORD.search(s) or u.startswith("ROW ") or re.search(r"[A-Za-z$]", s):
                yield s, hashlib.sha256(s.encode("utf-8")).hexdigest()


def stream(clause):
    """The sentences of a clause, as the extractor sees them: (line, text, sha256).

    The CI conversion renders some pipe tables as HTML, where each cell is a unit instead of
    each row; a line whose row sentence is unknown to CI is therefore split into cells."""
    known = {r["sha256"] for r in ci_reqs(clause)}
    out = []
    lines = (RAW / f"{clause}.md").read_text(encoding="utf-8").split("\n")
    for no, line in enumerate(lines):
        found = list(sentences(line, True))
        if line.lstrip().startswith("|") and not any(h in known for _, h in found):
            found = list(sentences(line, False))
        out += [(no, s, h) for s, h in found]
    return lines, out


# Sentences that the extractor takes from the markup alone: the fence of a formula block and a
# table row without any value. Generators do not link them.
MARKUP_ONLY = re.compile("math|ROW[\\s;.\u2026]*")


def ids_by_line(clause, sentences):
    """Map line number -> list of (sentence, CI requirement id)."""
    reqs = ci_reqs(clause)
    sm = difflib.SequenceMatcher(a=[h for _, _, h in sentences],
                                 b=[r["sha256"] for r in reqs], autojunk=False)
    out = {}
    for i, j, n in sm.get_matching_blocks():
        for k in range(n):
            line, text, _ = sentences[i + k]
            if MARKUP_ONLY.fullmatch(text):
                continue
            out.setdefault(line, []).append((text, reqs[j + k]["id"]))
    return out


class Rows(HTMLParser):
    """Rows of an HTML table as lists of (line offset, text)."""

    def __init__(self):
        super().__init__()
        self.rows, self.cell = [], None

    def handle_starttag(self, tag, attrs):
        if tag == "tr":
            self.rows.append([])
        if tag in ("td", "th"):
            self.cell = [self.getpos()[0] - 1, ""]

    def handle_endtag(self, tag):
        if tag in ("td", "th"):
            self.rows[-1].append((self.cell[0], re.sub(r"\s+", " ", self.cell[1]).strip()))
            self.cell = None

    def handle_data(self, data):
        if self.cell is not None:
            self.cell[1] += data + " "


def tables(lines):
    """Yield (table id, title, title lines, rows); rows are lists of (line, text)."""
    ident, title, at = None, "", []
    i = 0
    while i < len(lines):
        t = lines[i].strip()
        m = re.match(r"Table (\d[\d.]*-\d+[A-Z]*(?:-\d+)?)(?:\s*:|\s+(?=Antenna))(.*)", t)
        if m:
            ident, title, at = m[1], m[2], [i]
        elif t.startswith("|"):
            rows = []
            while i < len(lines) and lines[i].strip().startswith("|"):
                s = lines[i].strip()
                if not re.fullmatch(r"\|[\s:|-]+\|?", s):
                    rows.append([(i, c.strip()) for c in re.split(r"(?<!\\)\|", s.strip("|"))])
                i += 1
            if ident:
                yield ident, title, at, rows
                ident = None
            continue
        elif t.startswith("<table"):
            j = i
            while "</table>" not in lines[j]:
                j += 1
            p = Rows()
            p.feed("\n".join(lines[i:j + 1]))
            if ident:
                yield ident, title, at, [[(i + o, c) for o, c in r] for r in p.rows if r]
                ident = None
            i = j
        elif t and ident:
            title += " " + t
            at.append(i)
        i += 1


def clean(s):
    return ex.normalise(s).replace(" ", "")


def is_value(s):
    return re.fullmatch(r"\d+([-~]\d+)?", s) is not None


def ports_of(s):
    """'0,1,4' / '0-3,12' / '2,n_SCID=1' -> (ports, nscid)."""
    nscid = None
    m = re.search(r",?n_?SCID=(\d)", s)
    if m:
        nscid, s = int(m[1]), s[:m.start()]
    ports = []
    for part in s.split(","):
        a, _, b = part.partition("-")
        ports += range(int(a), int(b or a) + 1)
    return ports, nscid


def title_params(title):
    t = ex.normalise(title)
    type_ = int(re.search(r"dmrs-Type ?= ?(\d)", t)[1])
    ml = int(re.search(r"maxLength ?= ?(\d)", t)[1])
    enh = bool(re.search(r"dmrs-TypeEnh(-r18)? is configured", t))
    tp = "transform precoder is enabled" in t
    rank = re.search(r"rank ?= ?(\d)", t)
    return type_, ml, enh, tp, int(rank[1]) if rank else None


def parse_row(cells, has_front):
    """cells: texts of (value, cdm, ports[, front]). None if not a data row."""
    value = clean(cells[0])
    if not is_value(value):
        return None
    lo, _, hi = value.replace("~", "-").partition("-")
    rng = (int(lo), int(hi or lo))
    if clean(cells[1]).lower() == "reserved":
        return ("reserved", rng)
    assert rng[0] == rng[1], cells
    ports, nscid = ports_of(clean(cells[2]))
    front = int(clean(cells[3])) if has_front else 1
    return ("row", (rng[0], int(clean(cells[1])), ports, front, nscid))


def lean_row(r):
    v, c, ports, front, nscid = r[:5]
    occ = r[5] if len(r) > 5 else None
    ns = "none" if nscid is None else f"some {nscid}"
    oc = "none" if occ is None else f"some ({occ[0]}, {occ[1]})"
    return f"⟨{v}, {c}, [{', '.join(map(str, ports))}], {front}, {ns}, {oc}⟩"


def req_attr(ids):
    return "@[req " + " ".join(f'"{i}"' for i in ids) + "]\n" if ids else ""


def chunks(rows):
    """Group (row, ids) so that no group has more than CHUNK rows or CHUNK ids."""
    out, cur, ids = [], [], []
    for row, rid in rows:
        if cur and (len(cur) >= CHUNK or len(ids) + len(rid) > CHUNK):
            out.append((cur, ids))
            cur, ids = [], []
        cur.append(row)
        ids = ids + rid
    if cur:
        out.append((cur, ids))
    return out


def emit_table(out, name, doc, params, layers, data, reserved):
    """data: list of (row, ids). Captions and column headings are headings, not requirements:
    they are not linked."""
    type_, ml, enh, tp = params
    parts = []
    for k, (rows, ids) in enumerate(chunks(data)):
        part = f"{name}_{k}"
        parts.append(part)
        # A row with more ids than a declaration may carry keeps its first ones.
        out.append(f"/-- {doc}, rows {rows[0][0]} to {rows[-1][0]}. -/\n{req_attr(ids[:CHUNK])}"
                   f"def {part} : List ApRow := [\n  "
                   + ",\n  ".join(lean_row(r) for r in rows) + "]\n")
    res = ", ".join(f"({a}, {b})" for a, b in reserved)
    body = " ++ ".join(parts) if parts else "[]"
    out.append(f"/-- {doc}. -/\ndef {name} : ApTable :=\n"
               f"  {{ dmrsType := {type_}, maxLength := {ml}, enhanced := {str(enh).lower()},\n"
               f"    layers := ({layers[0]}, {layers[1]}), transformPrecoding := {str(tp).lower()},\n"
               f"    rows := {body},\n"
               f"    reserved := [{res}] }}\n")


def lean_name(prefix, ident, seen):
    base = prefix + ident.split("-", 1)[1]
    name, k = base, 0
    while name in seen:
        k += 1
        name = f"{base}dup{'' if k == 1 else k}"
    seen.add(name)
    return name


def line_ids(ids, line):
    return [i for _, i in ids.get(line, [])]


def plain_tex(text):
    """Undo the formula markup of pandoc 3 ($`...`$ and \text{=}), so that generators read the
    same formulas as in $...$. Requirement ids are matched on the raw lines, not on this."""
    text = text.replace("$`", "$").replace("`$", "$")
    return re.sub(r"\\text\{([<>=+\-/])\}", r"\1", text)


def row_ids(ids, cells):
    """Requirement ids of the lines on which the (line, text) cells of a row start. In an HTML
    table every cell has its own line, in a pipe table the row is one line."""
    out = []
    for line, _ in cells:
        out += [i for i in line_ids(ids, line) if i not in out]
    return out


def cell_ids(ids, cells):
    """Requirement ids of the given (line, text) cells, matched by sentence text."""
    out = []
    for line, text in cells:
        for sent, rid in ids.get(line, []):
            if rid not in out and sent == ex.normalise(text):
                out.append(rid)
                break
    return out


def header(title, clause, imports="FiveGLean.TS38212.AntennaPortTypes"):
    return ["/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
            f"import {imports}\n\n/-!\n# TS 38.212 clause {clause}: {title} (generated)\n\n"
            "Generated by `tools/gen_ts38212_antenna_ports.py` from the converted specification.\n"
            "Do not edit.\n-/\n\nnamespace FiveGLean.TS38212\n"]


def uplink():
    lines, sents = stream("7.3.1.1.2")
    ids = ids_by_line("7.3.1.1.2", sents)
    out = header("uplink antenna port tables", "7.3.1.1.2")
    names, seen = [], set()
    for ident, title, at, rows in tables(lines):
        head = [ex.normalise(c) for _, c in rows[0]]
        if len(head) < 3 or head[0] != "Value" or "CDM" not in head[1]:
            continue
        type_, ml, enh, tp, rank = title_params(title)
        assert rank or tp, (ident, title)
        rank = rank or 1
        has_front = any("front-load" in h for h in head)
        data, reserved = [], []
        for r in rows[1:]:
            got = parse_row([c for _, c in r], has_front)
            if got is None:
                continue
            if got[0] == "reserved":
                reserved.append(got[1])
            else:
                occ = [k for k, h in enumerate(head) if "Orthogonal sequence index" in h]
                row = got[1]
                if occ:
                    assert len(occ) == 2 and "=2" in head[occ[0]].replace(" ", "")                         and "=4" in head[occ[1]].replace(" ", ""), (ident, head)
                    row = (*row, tuple(int(re.sub(r"\D", "", r[k][1])) for k in occ))
                data.append((row, row_ids(ids, r)))
        name = lean_name("ulAp", ident, seen)
        names.append(name)
        doc = f"Table {ident} (rank {rank})"
        emit_table(out, name, doc, (type_, ml, enh, tp), (rank, rank), data, reserved)
    out.append("/-- All uplink antenna port tables, in the order of clause 7.3.1.1.2. -/\n"
               "def ulApTables : List ApTable :=\n  [" + ",\n   ".join(names) + "]\n")
    out.append("end FiveGLean.TS38212\n")
    (OUT / "UlAntennaPorts.lean").write_text("\n".join(out), encoding="utf-8")
    print(f"uplink: {len(names)} tables")


def downlink():
    lines, sents = stream("7.3.1.2.2")
    ids = ids_by_line("7.3.1.2.2", sents)
    out = header("downlink antenna port tables", "7.3.1.2.2")
    names, seen = [], set()
    for ident, title, at, rows in tables(lines):
        texts = [[ex.normalise(c) for _, c in r] for r in rows]
        k = next((i for i, r in enumerate(texts) if r and r[0] == "Value" and "CDM" in r[1]), None)
        if k is None:
            continue
        type_, ml, enh, _, _ = title_params(title)
        head = texts[k]
        width = head.index("Value", 1) if "Value" in head[1:] else len(head)
        sides = len(head) // width
        name0 = lean_name("dlAp", ident, seen)
        for side in range(sides):
            lo, hi = side * width, (side + 1) * width
            data, reserved = [], []
            for r in rows[k + 1:]:
                part = r[lo:hi]
                if len(part) < width:
                    continue
                got = parse_row([c for _, c in part], width == 4)
                if got is None:
                    continue
                if got[0] == "reserved":
                    reserved.append(got[1])
                else:
                    data.append((got[1], cell_ids(ids, part)))
            if not data:
                continue
            name = name0 + ("" if side == 0 else "cw2")
            names.append(name)
            doc = f"Table {ident}, {'one codeword' if side == 0 else 'two codewords'}"
            layers = (1, 4) if side == 0 else (5, 8)
            emit_table(out, name, doc, (type_, ml, enh, False), layers, data, reserved)
    out.append("/-- All downlink antenna port tables of clause 7.3.1.2.2. -/\n"
               "def dlApTables : List ApTable :=\n  [" + ",\n   ".join(names) + "]\n")
    out.append("end FiveGLean.TS38212\n")
    (OUT / "DlAntennaPorts.lean").write_text("\n".join(out), encoding="utf-8")
    print(f"downlink: {len(names)} tables")


if __name__ == "__main__":
    uplink()
    downlink()
