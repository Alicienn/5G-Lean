#!/usr/bin/env python3
"""Generate FiveGLean/TS38104/Data/Performance.lean (clauses 8 and 11).

The demodulation performance tables are read from the Word file of the specification, not from
the converted Markdown: many vertically merged cells are only expressed by hidden cell borders,
which the Markdown conversion loses.

Run from the repository root after tools/fetch_specs.py --ts 38.104:

    python3 -I tools/gen_ts38104_perf.py

Only numbers and identifiers are written; no specification text.
"""
import io
import re
import sys
import zipfile
from collections import defaultdict
from pathlib import Path
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parent.parent
ARCHIVE = ROOT / ".cache" / "specs" / "zip" / "38104-j60.zip"
OUT = ROOT / "FiveGLean" / "TS38104" / "Data" / "Performance.lean"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"

# Header of a table column -> name used for its values. None: the column has a dedicated field.
COLUMNS = [
    (r"Interferer", "interferer"),
    (r"[Pp]ropagation", None),
    (r"^FRC", None),
    (r"Fraction of maximum|BLER", None),
    (r"Channel Bandwidth", None),
    (r"^SCS", None),
    (r"Cyclic[ -][Pp]refix", "cp"),
    (r"Additional DM-?RS", "dmrs"),
    (r"Frequency offset", "offset"),
    (r"PT-RS", "ptrs"),
    (r"Test [Nn]umber", "test"),
    (r"UCI bits", "uciBits"),
    (r"INR", "inr"),
    (r"OFDM symbols", "symbols"),
    (r"Number of P?RBs", "rbs"),
    (r"Duplex", "duplex"),
    (r"Mapping Type", "mapping"),
    (r"TO cycling", "toCycling"),
    (r"repetitions", "repetitions"),
]


def text(element):
    parts = []
    for x in element.iter():
        if x.tag in (W + "t", M + "t"):
            parts.append(x.text or "")
        elif x.tag in (W + "br", W + "tab", W + "p"):
            parts.append(" ")
    return " ".join("".join(parts).split())


def border(cell, side):
    b = cell.find(f"{W}tcPr/{W}tcBorders/{W}{side}")
    return None if b is None else b.get(W + "val")


def grid(table):
    """Rows of (text, continues a vertical merge, top border, bottom border) cells."""
    rows = []
    for tr in table.findall(W + "tr"):
        row = []
        before = tr.find(f"{W}trPr/{W}gridBefore")
        if before is not None:
            row += [None] * int(before.get(W + "val"))
        for tc in tr.findall(W + "tc"):
            span = tc.find(f"{W}tcPr/{W}gridSpan")
            span = 1 if span is None else int(span.get(W + "val"))
            merge = tc.find(f"{W}tcPr/{W}vMerge")
            continued = merge is not None and merge.get(W + "val") != "restart"
            row += [(text(tc), continued, border(tc, "top"), border(tc, "bottom"))] * span
        rows.append(row)
    width = max(len(r) for r in rows)
    return [r + [None] * (width - len(r)) for r in rows]


def read_tables():
    """(clause, number, caption, grid) of every captioned table of clauses 8 and 11."""
    outer = zipfile.ZipFile(ARCHIVE)
    name = next(n for n in outer.namelist() if n.lower().endswith(".docx"))
    xml = zipfile.ZipFile(io.BytesIO(outer.read(name))).read("word/document.xml")
    caption, tables = "", []
    for element in ET.fromstring(xml).find(W + "body"):
        tag = element.tag.split("}")[1]
        if tag == "p":
            caption = text(element) or caption
        elif tag == "tbl":
            m = re.match(r"^Table\s*((?:8|11)\.[\d.]+)\s*-\s*(\d+)\b\s*:?", caption)
            if m:
                clause, number = m[1], int(m[2])
                # two misnumbered captions of the specification (see ambiguities.md)
                if clause == "11.4.2.2.22":
                    clause = "11.4.2.2.2"
                if any(t[0] == clause and t[1] == number for t in tables):
                    number += 1
                tables.append((clause, number, caption, grid(element)))
            caption = ""
    return tables


def snr_value(s):
    """SNR in tenths of a dB, or None when the cell is not a number."""
    s = s.replace("\u2212", "-").replace("\u2013", "-").replace(". ", ".")
    m = re.match(r"^\[?\s*([+-]?\s*\d+(?:\.\d+)?)\s*\]?\s*(?:\(Note.*\)|\*+|\^\d)?$", s)
    return None if m is None else round(float(m[1].replace(" ", "")) * 10)


HEADER = re.compile(
    r"SNR|TX|Tx|RX|Rx|Burst format|Number|MHz|demodulation|antennas|Prefix|Cyclic|Propagation|"
    r"conditions|Test|matrix|offset|DM-?RS|FRC|Fraction|Channel|Annex|INR")


def analyse(table):
    """Split a grid into header texts, data rows and the SNR, TX and RX columns."""
    count = 0
    for row in table:
        cells = [c[0] for c in row if c]
        if any(HEADER.search(x) for x in cells) and not any(
                re.match(r"^(TDL|AWGN|G-FR)", x) for x in cells):
            count += 1
        else:
            break
    head, data = table[:count], table[count:]
    width = len(table[0])
    titles = [" ".join(dict.fromkeys(h[i][0] for h in head if h[i])) for i in range(width)]
    labels = []
    for i in range(width):
        stack = [h[i][0] for h in head if h[i]]
        labels.append(stack[-1] if stack else "")
    snr = [i for i in range(width) if re.search(r"SNR|Burst format", titles[i])]
    tx = [i for i in range(width) if re.search(r"\bT[Xx]\b", titles[i]) and i not in snr]
    rx = [i for i in range(width)
          if re.search(r"\bR[Xx]\b|emodulation", titles[i]) and i not in snr]
    return titles, labels, data, snr, tx, rx


def merged_runs(data, c):
    """Runs of rows whose column `c` belongs to one visually merged cell."""
    runs = [[0]]
    for i in range(1, len(data)):
        a, b = data[i - 1][c], data[i][c]
        if a is not None and b is not None and (b[1] or (a[3] == "nil" and b[2] == "nil")):
            runs[-1].append(i)
        else:
            runs.append([i])
    return runs


def fill(data, c):
    """The value of column `c` for every data row."""
    out = [""] * len(data)
    for run in merged_runs(data, c):
        values = list(dict.fromkeys(data[i][c][0] for i in run if data[i][c] and data[i][c][0]))
        if len(values) == 1:
            for i in run:
                out[i] = values[0]
        elif not values:
            # an empty cell without a visible border continues the previous one
            for i in run:
                out[i] = out[run[0] - 1] if run[0] else ""
        else:
            current = values[0]
            for i in run:
                if data[i][c] and data[i][c][0]:
                    current = data[i][c][0]
                out[i] = current
    return out


def clean(s):
    s = re.sub(r"\(Note[^)]*\)", "", s).replace("`", "").strip().rstrip("*").strip()
    return " ".join(s.split())


def channel(s):
    s = clean(s).replace("TDLC-300", "TDLC300")
    return re.sub(r"\b(?:LOW|low)$", "Low", s)


def ppm(s):
    m = re.search(r"(\d+(?:\.\d+)?)\s*%", s)
    return round(float(m[1]) * 10000) if m else None


def caption_fields(caption):
    """Bandwidth (MHz), subcarrier spacing (Hz) and qualifiers named in a caption."""
    bw = re.search(r"(\d+)\s*MHz\s+[Cc]hannel [Bb]andwidth", caption)
    scs = re.search(r"(\d+(?:\.\d+)?)\s*kHz\s+SCS", caption)
    other = []
    for pattern, key in [
            (r"[Tt]ype\s*([AB])\b(?!.*restricted)", "mapping=Type {}"),
            (r"\b(FDD|TDD)\b", "duplex={}"),
            (r"CSI part\s*(\d)", "csiPart={}"),
            (r"restricted set type ([AB])", "restrictedSet={}"),
            (r"burst format (\w+)", "format={}"),
            (r"(\d+)\s*km/h", "speedKmh={}"),
            (r"(\d+) symbols", "symbols={}"),
            (r"LRA=(\d+)", "lra={}"),
            (r"\b(with|without|Without) PT-?RS", "ptrs={}"),
            (r"in (FR2-\d)", "range={}")]:
        if key.startswith("mapping") and "restricted set" in caption:
            continue
        m = re.search(pattern, caption)
        if m:
            value = m[1]
            if key.startswith("ptrs"):
                value = "Yes" if value == "with" else "No"
            other.append(key.format(value))
    return (int(bw[1]) if bw else 0, round(float(scs[1]) * 1000) if scs else 0, other)


def column_name(title):
    for pattern, name in COLUMNS:
        if re.search(pattern, title.strip()):
            return name
    sys.exit(f"unknown column {title!r}")


def table_rows(clause, number, caption, table):
    titles, labels, data, snr, tx, rx = analyse(table)
    if not snr:
        return []
    if not tx or not rx:
        sys.exit(f"{clause}-{number}: no TX or RX column")
    data = [r for r in data if any(r[i] and snr_value(r[i][0]) is not None for i in snr)]
    cols = {c: fill(data, c) for c in range(len(titles)) if c not in snr and titles[c]}
    frc_cols = [c for c in cols if titles[c].strip().startswith("FRC")]
    if clause == "8.2.9.2":
        # one SNR row covers two FRCs printed on three lines: "A, / or / B"
        full = table[1:]
        for k, row in enumerate(data):
            at = full.index(row)
            names = [row[frc_cols[0]][0]]
            for extra in full[at + 1:at + 3]:
                names.append(extra[frc_cols[0]][0])
            cols[frc_cols[0]][k] = " ".join(n for n in names if n)
    bw, scs, qualifiers = caption_fields(caption)
    rows = []
    for k, row in enumerate(data):
        antennas = [int(re.sub(r"\D", "", cols[c][k])) for c in (tx[0], rx[0])]
        chan, frc, target, row_bw, row_scs, other = "", "", None, bw, scs, list(qualifiers)
        for c in sorted(cols):
            if c in (tx[0], rx[0]):
                continue
            title, value = titles[c].strip(), clean(cols[c][k])
            name = column_name(title)
            if name is None and "ropagation" in title:
                chan = channel(cols[c][k])
            elif title.startswith("FRC"):
                value = re.sub(r"\s*-\s*", "-", value)
                frc = re.sub(r"\s*,\s*", ", ", value).replace(", or ", " or ")
            elif name is None and re.search(r"Fraction|BLER", title):
                target = ppm(value)
                if target is None:
                    sys.exit(f"{clause}-{number}: no percentage in {value!r}")
            elif title.startswith("Channel Bandwidth"):
                row_bw = int(value)
            elif title.startswith("SCS"):
                row_scs = int(value) * 1000
            elif name == "cp":
                if value != "Normal":
                    sys.exit(f"{clause}-{number}: cyclic prefix {value!r}")
            elif name == "interferer":
                other.append("interferer=" + channel(cols[c][k]))
            elif value:
                if name == "dmrs":
                    value = value.replace("Pos", "pos")
                elif name == "offset":
                    value = value.removesuffix(" Hz")
                other.append(f"{name}={value}")
        for i in snr:
            value = snr_value(row[i][0]) if row[i] else None
            if value is None:
                if row[i] and row[i][0] not in ("", "-", "N/A", "N.A.", "NA"):
                    sys.exit(f"{clause}-{number}: SNR {row[i][0]!r}")
                continue
            column_bw, column_other = row_bw, list(other)
            if len(snr) > 1:
                m = re.match(r"(\d+)\s*MHz", labels[i])
                if m:
                    column_bw = int(m[1])
                else:
                    m = re.search(r"Burst format (\w+)", labels[i])
                    if m:
                        column_other.append(f"format={m[1]}")
                    elif not re.search(r"SNR", labels[i]):
                        sys.exit(f"{clause}-{number}: SNR column {labels[i]!r}")
            rows.append((antennas[0], antennas[1], column_bw, row_scs, chan, frc,
                         list(dict.fromkeys(column_other)), target, value))
    return rows


def lean_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def lean_row(row):
    tx, rx, bw, scs, chan, frc, other, target, snr = row
    items = ", ".join(lean_string(o) for o in other)
    target = "none" if target is None else f"(some {target})"
    value = str(snr) if snr >= 0 else f"({snr})"
    return (f"⟨{tx}, {rx}, {bw}, {scs}, {lean_string(chan)}, {lean_string(frc)}, "
            f"[{items}], {target}, {value}⟩")


def main():
    clauses = defaultdict(list)
    for clause, number, caption, table in read_tables():
        rows = table_rows(clause, number, caption, table)
        if rows:
            clauses[clause].append((number, rows))
    out = ["""/-
Generated by `tools/gen_ts38104_perf.py` from the specification Word file. Do not edit.
-/
import FiveGLean.TS38104.PerfTypes

/-! # Demodulation performance tables of TS 38.104, clauses 8 and 11

One `PerfTable` per printed table, grouped by the clause that states the requirement. All rows use
the normal cyclic prefix. -/

namespace FiveGLean.TS38104.Perf
"""]
    total = 0
    for clause, tables in clauses.items():
        name = "tables" + clause.replace(".", "_")
        parts = []
        for index, (number, rows) in enumerate(tables):
            part = f"{name}_{index + 1}"
            parts.append(part)
            total += len(rows)
            out.append(f"/-- Table {clause}-{number}. -/")
            out.append(f"def {part} : PerfTable :=")
            out.append(f"  ⟨{number},")
            body = [lean_row(r) for r in rows]
            out.append("  [" + ",\n   ".join(body) + "]⟩\n")
        out.append(f"/-- The tables of clause {clause}. -/")
        lines = [f"def {name} : List PerfTable :=", "  ["]
        line = "  "
        for part in parts:
            if len(line) + len(part) + 2 > 98:
                lines.append(line.rstrip())
                line = "   "
            line += part + ", "
        lines.append(line.rstrip(", "))
        lines[-1] += "]"
        out.append("\n".join(lines) + "\n")
    out.append("end FiveGLean.TS38104.Perf\n")
    OUT.write_text("\n".join(out), encoding="utf-8")
    print(f"{len(clauses)} clauses, {sum(map(len, clauses.values()))} tables, {total} rows")


if __name__ == "__main__":
    main()
