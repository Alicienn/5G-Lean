#!/usr/bin/env python3
"""Generate the TS 38.104 data tables of FiveGLean/TS38104/Data from raw/38/38104.

Run from the repository root after tools/convert_specs.py --ts 38.104:

    python3 -I tools/gen_ts38104.py

Only numbers and identifiers are written; no specification text.
"""
import html
import json
import re
from html.parser import HTMLParser
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "38" / "38104"
OUT = ROOT / "FiveGLean" / "TS38104" / "Data"


class _Table(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.rows, self.cur, self.cell = [], None, None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "tr":
            self.cur = []
        elif tag in ("td", "th"):
            self.cell = [[], int(a.get("rowspan", 1)), int(a.get("colspan", 1))]
        elif tag in ("br", "p") and self.cell:
            self.cell[0].append(" ")
        elif tag == "sup" and self.cell:
            self.cell[0].append("^")

    def handle_endtag(self, tag):
        if tag in ("td", "th") and self.cell is not None:
            self.cur.append(self.cell)
            self.cell = None
        elif tag == "tr" and self.cur is not None:
            self.rows.append(self.cur)
            self.cur = None

    def handle_data(self, data):
        if self.cell is not None:
            self.cell[0].append(data)


def _grid(rows):
    """Expand rowspan and colspan into a rectangular list of rows."""
    grid, pending = [], {}
    for row in rows:
        out, col, k = [], 0, 0
        while True:
            if col in pending:
                text, left = pending[col]
                out.append(text)
                if left > 1:
                    pending[col] = (text, left - 1)
                else:
                    del pending[col]
                col += 1
                continue
            if k >= len(row):
                if any(j > col for j in pending):
                    out.append("")
                    col += 1
                    continue
                break
            text, rowspan, colspan = row[k]
            k += 1
            value = " ".join("".join(text).split())
            for _ in range(colspan):
                out.append(value)
                if rowspan > 1:
                    pending[col] = (value, rowspan - 1)
                col += 1
        grid.append(out)
    return grid


def clean(cell):
    cell = cell.replace("<br />", " ").replace("<sub>", "").replace("</sub>", "")
    cell = cell.replace("<sup>", "^").replace("</sup>", "")
    cell = cell.replace("\\<", "<").replace("\\>", ">").replace("\\[", "[").replace("\\]", "]")
    cell = cell.replace("*", "").replace("\\", "")
    return " ".join(html.unescape(cell).split())


def tables(clause):
    """[(caption, grid)] of one clause file, in document order."""
    lines = (RAW / f"{clause}.md").read_text(encoding="utf-8").split("\n")
    result, i, caption = [], 0, ""
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^\s*\**(Table [^:]+:.*?)\**\s*$", line)
        if m:
            caption = clean(m[1])
        if line.startswith("<table"):
            j = i
            while "</table>" not in lines[j]:
                j += 1
            parser = _Table()
            parser.feed("\n".join(lines[i:j + 1]))
            result.append((caption, _grid(parser.rows)))
            caption, i = "", j + 1
            continue
        if line.startswith("|"):
            j = i
            while j < len(lines) and lines[j].startswith("|"):
                j += 1
            grid = []
            for x in lines[i:j]:
                cells = [clean(c) for c in x.strip().strip("|").split("|")]
                if not all(re.fullmatch(r":?-{2,}:?", c) for c in cells):
                    grid.append(cells)
            result.append((caption, grid))
            caption, i = "", j
            continue
        i += 1
    return result


def table(clause, number):
    for caption, grid in tables(clause):
        if caption.startswith(f"Table {number}:"):
            return grid
    raise SystemExit(f"table {number} not found in clause {clause}")


def band_number(cell):
    m = re.fullmatch(r"n(\d+)(\^\d+)?", cell)
    return int(m[1]) if m else None


def khz(mhz):
    value = round(float(mhz) * 1000)
    return value


def freq_range(cell):
    """'1920 – 1980' (MHz) as a Lean `Option (Nat × Nat)` in kHz."""
    if cell == "N/A":
        return "none"
    m = re.fullmatch(r"([\d.]+)\s*[–-]+\s*([\d.]+)", cell)
    if not m:
        raise SystemExit(f"bad frequency range {cell!r}")
    return f"some ({khz(m[1])}, {khz(m[2])})"


def nrange(cell):
    """'First – <Step> – Last' as a Lean `NRange`."""
    m = re.fullmatch(r"(\d+)\s*[–-]+\s*<(\d+)>\s*[–-]+\s*(\d+)(\^\d+)?", cell)
    if not m:
        raise SystemExit(f"bad range {cell!r}")
    return f"⟨{m[1]}, {m[2]}, {m[3]}⟩"


def opt_nrange(cell):
    return "none" if cell == "N/A" else f"some {nrange(cell)}"


HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Types

/-!
# TS 38.104 {title}

Generated by `tools/gen_ts38104.py` from the converted specification. Do not edit.
-/

namespace FiveGLean.TS38104
"""


def write(name, title, body):
    text = HEADER.replace("{title}", title) + "\n" + body + "\nend FiveGLean.TS38104\n"
    (OUT / f"{name}.lean").write_text(text, encoding="utf-8")


def defn(name, type_, rows, doc):
    """A list definition, split so that no literal is larger than the elaborator likes."""
    out = [f"/-- {doc} -/", f"def {name} : List {type_} :=", "  ["]
    out += [f"    {r}," for r in rows[:-1]] + [f"    {rows[-1]}"]
    out += ["  ]", ""]
    return "\n".join(out)


def gen_bands():
    rows1 = []
    for r in table("5.2", "5.2-1")[1:]:
        n = band_number(r[0])
        if n is None:
            continue
        rows1.append(f"⟨{n}, {freq_range(r[1])}, {freq_range(r[2])}, .{r[3].lower()}⟩")
    rows2 = []
    for r in table("5.2", "5.2-2")[1:]:
        n = band_number(r[0])
        if n is None:
            continue
        rows2.append(f"⟨{n}, {freq_range(r[1])}, {freq_range(r[1])}, .{r[2].lower()}⟩")
    body = defn("fr1Bands", "OpBand", rows1, "Table 5.2-1: operating bands in FR1 (frequencies in kHz).")
    body += "\n" + defn("fr2Bands", "OpBand", rows2, "Table 5.2-2: operating bands in FR2 (frequencies in kHz).")
    write("Bands", "operating bands (clause 5.2)", body)


def _other_band(group, row, get):
    """The row names a band and the group already has another one."""
    new = band_number(row[0])
    names = {band_number(get(g)[0]) for g in group} - {None}
    return new is not None and bool(names) and new not in names


def raster_rows(grid, columns):
    """Rows of a per-band NR-ARFCN table. The band cell is empty on the other rows of a band."""
    data = [r for r in grid[1:] if not r[0].startswith("NOTE") and r[1].isdigit()]
    groups = []
    for r in data:
        delta = int(r[1])
        if groups and delta > groups[-1][-1][1] and not _other_band(groups[-1], r, lambda g: g[0]):
            groups[-1].append((r, delta))
        else:
            groups.append([(r, delta)])
    out = []
    for group in groups:
        band = next(band_number(r[0]) for r, _ in group if band_number(r[0]) is not None)
        for r, delta in group:
            if r[2].startswith("See") or r[2] == "":
                continue
            if columns == 4:
                out.append(f"⟨{band}, {delta}, {opt_nrange(r[2])}, {opt_nrange(r[3])}⟩")
            else:
                out.append(f"⟨{band}, {delta}, some {nrange(r[2])}, some {nrange(r[2])}⟩")
    return out


def gen_raster():
    body = defn("rasterFr1", "RasterEntry", raster_rows(table("5.4.2.3", "5.4.2.3-1"), 4),
                "Table 5.4.2.3-1: applicable NR-ARFCN per operating band in FR1.")
    body += "\n" + defn("rasterFr2", "RasterEntry", raster_rows(table("5.4.2.3", "5.4.2.3-2"), 3),
                        "Table 5.4.2.3-2: applicable NR-ARFCN per operating band in FR2 (n263 apart).")
    body += "\n" + defn("rasterEnhanced", "RasterEntry", raster_rows(table("5.4.2.3", "5.4.2.3-4"), 4),
                        "Table 5.4.2.3-4: applicable NR-ARFCN for the enhanced channel raster.")
    write("Raster", "applicable NR-ARFCN (clause 5.4.2.3)", body)


def gscn_ranges(cell):
    """'31240 – <1> – 31242, 31244 – <1> – 31253, 41637^2' as a list of `NRange`."""
    parts = []
    for part in cell.split(","):
        part = part.strip()
        single = re.fullmatch(r"(\d+)(\^\d+)?", part)
        parts.append(f"⟨{single[1]}, 1, {single[1]}⟩" if single else nrange(part))
    return parts


def note_list(clause, number, note):
    """The numbers of `NOTE <note>: ... = {a, b, ...}` under a table."""
    text = " ".join(table(clause, number)[-1])
    m = re.search(rf"NOTE {note}:[^{{]*\{{([\d, ]+)\}}", text)
    if not m:
        raise SystemExit(f"note {note} of table {number} has no list")
    return [int(x) for x in m[1].split(",")]


def note_gscn():
    """Explicit GSCN allowed for bands n46, n96 and n102 (notes of table 5.4.3.3-1)."""
    rows = []
    for band, note in ((46, 5), (96, 6), (102, 9)):
        values = note_list("5.4.3.3", "5.4.3.3-1", note)
        rows.append(f"({band}, [{', '.join(map(str, values))}])")
    return rows


def gen_sync():
    out = {}
    for name, clause, number in (("syncFr1", "5.4.3.3", "5.4.3.3-1"), ("syncFr2", "5.4.3.3", "5.4.3.3-2"),
                                 ("syncFr1Narrow", "5.4.3.3", "5.4.3.3-4")):
        rows, band = [], None
        grid = [r for r in table(clause, number)[1:] if not r[0].startswith("NOTE")]
        for i, r in enumerate(grid):
            n = band_number(r[0])
            if n is None:
                # A second row of a band: the band name is on the previous or on this row.
                n = band
            band = n
            scs = re.match(r"(\d+) kHz", r[1]) if r[1] else re.match(r"(\d+) kHz", grid[i - 1][1])
            if r[3].startswith("Table") or r[3] == "":
                continue
            note = re.fullmatch(r"NOTE (\d+)", r[3])
            if note:
                for g in note_list(clause, number, int(note[1])):
                    rows.append(f"⟨{n}, {scs[1]}, ⟨{g}, 1, {g}⟩⟩")
                continue
            if r[3].startswith("8475"):
                n = 79
            for rng in gscn_ranges(r[3]):
                rows.append(f"⟨{n}, {scs[1]}, {rng}⟩")
        out[name] = rows
    body = defn("syncFr1", "SyncEntry", out["syncFr1"],
                "Table 5.4.3.3-1: applicable SS raster entries in FR1 (channel bandwidth above 3 MHz).")
    body += "\n" + defn("syncFr2", "SyncEntry", out["syncFr2"],
                        "Table 5.4.3.3-2: applicable SS raster entries in FR2 (formula rows of n263 apart).")
    body += "\n" + defn("syncFr1Narrow", "SyncEntry", out["syncFr1Narrow"],
                        "Table 5.4.3.3-4: applicable SS raster entries in FR1 (3 MHz channel bandwidth).")
    body += "\n" + defn("syncListed", "(Nat × List Nat)", note_gscn(),
                        "Notes of table 5.4.3.3-1: the GSCN allowed in bands n46, n96 and n102.")
    write("Sync", "synchronization raster (clause 5.4.3.3)", body)


def channel_bandwidth_rows(number, header_rows):
    grid = table("5.3.5", number) if number else tables("5.3.5")[-1][1]
    head = grid[header_rows - 1]
    data = [r for r in grid[header_rows:] if not r[0].startswith("NOTE") and r[1].isdigit()]
    groups = []
    for r in data:
        if groups and int(r[1]) > int(groups[-1][-1][1]) and not _other_band(groups[-1], r, lambda g: g):
            groups[-1].append(r)
        else:
            groups.append([r])
    out = []
    for group in groups:
        band = next(band_number(r[0]) for r in group if band_number(r[0]) is not None)
        for r in group:
            values = []
            for h, cell in zip(head[2:], r[2:]):
                value = re.sub(r"\^\d+", "", cell).strip()
                if value:
                    if value != h:
                        raise SystemExit(f"bandwidth cell {cell!r} under column {h!r}")
                    values.append(value)
            out.append(f"⟨{band}, {r[1]}, [{', '.join(values)}]⟩")
    return out


def gen_bandwidth():
    body = defn("bsBandwidthsFr1", "BwEntry", channel_bandwidth_rows("5.3.5-1", 2),
                "Table 5.3.5-1: BS channel bandwidths (MHz) per FR1 band and SCS (kHz).")
    body += "\n" + defn("bsBandwidthsFr2", "BwEntry", channel_bandwidth_rows("5.3.5-2", 2),
                        "Table 5.3.5-2: BS channel bandwidths (MHz) per FR2-1 band and SCS (kHz).")
    body += "\n" + defn("bsBandwidthsN263", "BwEntry", channel_bandwidth_rows(None, 2),
                        "Table 5.3.5-3: BS channel bandwidths (MHz) of band n263.")
    write("Bandwidth", "BS channel bandwidths per operating band (clause 5.3.5)", body)


def bw_table(clause, number, scale=1):
    """[(scs, bandwidth MHz, value * scale)] of a table with one column per channel bandwidth."""
    grid = table(clause, number)
    head = next(r for r in grid if r[0].startswith("SCS"))
    out = []
    for r in grid:
        if not r[0].isdigit():
            continue
        for h, cell in zip(head[1:], r[1:]):
            if cell in ("N/A", ""):
                continue
            mhz = re.fullmatch(r"(\d+) MHz", h)
            value = round(float(cell.strip("[]")) * scale)
            out.append((int(r[0]), int(mhz[1]), value))
    return out


def triples(rows):
    return [f"⟨{s}, {b}, {v}⟩" for s, b, v in rows]


def gen_nrb():
    body = ""
    for name, number, doc in (
            ("nrbFr1", "5.3.2-1", "Table 5.3.2-1: transmission bandwidth configuration N_RB, FR1."),
            ("nrbFr21", "5.3.2-2", "Table 5.3.2-2: N_RB, FR2-1."),
            ("nrbFr22", "5.3.2-3", "Table 5.3.2-3: N_RB, FR2-2."),
            ("nrbLpWusFr1", "5.3.2-4", "Table 5.3.2-4: N_RB of LP-WUS, FR1."),
            ("nrbLpWusFr21", "5.3.2-5", "Table 5.3.2-5: N_RB of LP-WUS, FR2-1.")):
        body += defn(name, "BwValue", triples(bw_table("5.3.2", number)), doc) + "\n"
    for name, number, doc in (
            ("guardFr1", "5.3.3-1", "Table 5.3.3-1: minimum guardband in Hz, FR1."),
            ("guardFr21", "5.3.3-2", "Table 5.3.3-2: minimum guardband in Hz, FR2-1."),
            ("guardFr22", "5.3.3-2a", "Table 5.3.3-2a: minimum guardband in Hz, FR2-2."),
            ("guardSsb240", "5.3.3-3", "Table 5.3.3-3: minimum guardband in Hz of a 240 kHz SS/PBCH block.")):
        body += defn(name, "BwValue", triples(bw_table("5.3.3", number, 1000)), doc) + "\n"
    write("Nrb", "transmission bandwidth configurations and guardbands (clauses 5.3.2, 5.3.3)", body.rstrip("\n") + "\n")


def ddb(cell):
    """A level such as '-103.6 (Note 2)' in tenths of dB."""
    m = re.match(r"^([+-]?\d+(?:\.\d+)?)", cell.replace("\u2212", "-"))
    if not m:
        raise SystemExit(f"bad level {cell!r}")
    return round(float(m[1]) * 10)


def rx_rows(clause, number, variant, cls, columns):
    """Rows of a receiver table: one per bandwidth of the first column. A blank bandwidth, SCS or
    interferer cell repeats the value above it."""
    out, last = [], {}
    for r in table(clause, number):
        if r[0].startswith(("BS channel", "NOTE", "Note")):
            continue
        if len(set(r)) == 1:
            continue
        if r[0]:
            if r[0] != last.get("bw"):
                last = {"bw": r[0]}
        for key, k in (("scs", 1),) + columns:
            if r[k]:
                last[key] = r[k]
        frc = re.match(r"G-FR1-A\d-(\d+)", r[2])
        if not frc:
            raise SystemExit(f"bad reference channel {r[2]!r} in {number}")
        levels = [ddb(r[3])] + [ddb(last[key]) for key, _ in columns]
        for bw in last["bw"].split(","):
            values = ", ".join(str(v) if v >= 0 else f"({v})" for v in levels)
            out.append(f"⟨.{cls}, .{variant}, {int(bw)}, {int(last['scs'])}, {int(frc[1])}, {values}⟩")
    return out


RX_HEADER = """/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.RxTypes

/-!
# TS 38.104 reference sensitivity, dynamic range and in-channel selectivity (clauses 7.2, 7.3, 7.8)

Generated by `tools/gen_ts38104.py` from the converted specification. Do not edit.
Levels in tenths of dBm.
-/

namespace FiveGLean.TS38104
"""


def gen_receiver():
    body = []
    sens = {"wideArea": ("1", None, None, "1a"), "mediumRange": ("2", "2a", "2b", "2c"),
            "localArea": ("3", "3a", "3b", "3c")}
    other = {"wideArea": ("1", None, None, "1b"), "mediumRange": ("2", "2b", "2c", "2d"),
             "localArea": ("3", "3b", "3c", "3d")}
    for name, type_, clause, base, numbers, columns, doc in (
            ("Sens", "SensRow", "7.2.2", "7.2.2", sens, (), "Reference sensitivity levels"),
            ("Dyn", "WantedRow", "7.3.2", "7.3.2", other, (("interferer", 4),), "Dynamic range levels"),
            ("Ics", "WantedRow", "7.8.2", "7.8.2", other, (("interferer", 4),),
             "In-channel selectivity levels")):
        for cls, tables_ in numbers.items():
            for variant, number in zip(("general", "n46", "n96n102", "n104"), tables_):
                if number is None:
                    continue
                short = {"wideArea": "Wa", "mediumRange": "Mr", "localArea": "La"}[cls]
                rows = rx_rows(clause, f"{base}-{number}", variant, cls, columns)
                label = f"rx{name}{short}{variant[0].upper()}{variant[1:]}"
                body.append(defn(label, type_, rows, f"Table {base}-{number}: {doc}."))
    text = RX_HEADER + "\n" + "\n".join(body) + "\nend FiveGLean.TS38104\n"
    (OUT / "Receiver.lean").write_text(text, encoding="utf-8")


def scaled(value, scale):
    """A decimal quantity such as '2.5025' as an integer number of 1/scale units."""
    return round(float(value) * scale)


def ota_offset_tables():
    """Interferer offset tables of clauses 10.5, 10.7 and 10.8."""
    body = []
    rows = []
    for r in table("10.5.1.2", "10.5.1.2-2"):
        m = re.match(r"^±([\d.]+)$", r[1])
        if m:
            rows.append(f"⟨{int(r[0])}, {scaled(m[1], 10000)}⟩")
    body.append(defn("otaAcsOffsets1O", "BwOffset", rows,
                     "Table 10.5.1.2-2: ACS interferer centre offset in units of 100 Hz."))
    rows = []
    for r in table("10.5.1.3", "10.5.1.3-2"):
        m = re.match(r"^±([\d.]+)$", r[2])
        if m:
            rows.append(f"⟨{int(r[1])}, {scaled(m[1], 100)}⟩")
    half = len([r for r in rows])
    fr21 = rows[:4]
    fr22 = rows[4:half]
    body.append(defn("otaAcsOffsetsFr21", "BwOffset", fr21,
                     "Table 10.5.1.3-2, FR2-1: ACS interferer centre offset in units of 10 kHz."))
    body.append(defn("otaAcsOffsetsFr22", "BwOffset", fr22,
                     "Table 10.5.1.3-2, FR2-2: ACS interferer centre offset in units of 10 kHz."))
    rows, last = [], None
    for r in table("10.5.2.2", "10.5.2.2-3"):
        m = re.match(r"^±\((\d+)\s*\+\s*m\*180\),\s*m=([\d, ]+)$", r[1])
        if not m:
            continue
        ms = ", ".join(x.strip() for x in m[2].split(","))
        for bw in r[0].split(","):
            rows.append(f"⟨{int(bw)}, {int(m[1])}, [{ms}]⟩")
    body.append(defn("otaNbBlockingOffsets", "NbOffset", rows,
                     "Table 10.5.2.2-3: the interfering resource block is offset by the base value "
                     "plus m times 180 kHz."))
    for name, number, scale, doc in (
            ("otaImdOffsets", "10.8.2-2", 1000, "Table 10.8.2-2: general intermodulation offsets."),
            ("otaNbImdOffsets", "10.8.2-4", 1, "Table 10.8.2-4: narrowband intermodulation offsets.")):
        pairs = {}
        last = None
        for r in table("10.8.2", number):
            m = re.match(r"^±([\d.]+)$", r[1])
            if not m:
                continue
            first = re.match(r"^(\d+)", r[0])
            if first:
                last = int(first[1])
            kind = 0 if r[2].startswith("CW") else 1
            pairs.setdefault(last, [None, None])[kind] = scaled(m[1], scale)
        rows = [f"⟨{bw}, {cw}, {mod}⟩" for bw, (cw, mod) in pairs.items()]
        body.append(defn(name, "ImdPair", rows, doc))
    pairs, fr, last = {"FR2-1": {}, "FR2-2": {}}, None, None
    for r in table("10.8.3", "10.8.3-2"):
        m = re.match(r"^\[?±([\d.]+)\]?$", r[2])
        if not m:
            continue
        fr = r[0] or fr
        last = int(r[1]) if r[1] else last
        kind = 0 if r[3].startswith("CW") else 1
        pairs[fr].setdefault(last, [None, None])[kind] = scaled(m[1], 1000)
    for fr, name in (("FR2-1", "otaImdOffsetsFr21"), ("FR2-2", "otaImdOffsetsFr22")):
        rows = [f"⟨{bw}, {cw}, {mod}⟩" for bw, (cw, mod) in pairs[fr].items()]
        body.append(defn(name, "ImdPair", rows, f"Table 10.8.3-2, {fr}: intermodulation offsets."))
    rows = []
    for r in table("10.7.3", "10.7.3-2"):
        n = band_number(r[0])
        if n is not None:
            steps = ", ".join(str(scaled(v, 1000)) for v in r[1:7])
            rows.append(f"⟨{n}, {steps}⟩")
    body.append(defn("rxFSteps", "FStep", rows, "Table 10.7.3-2: step frequencies in MHz."))
    return body


def gen_ota_receiver():
    body = []
    sens = {"wideArea": ("1", "1a"), "mediumRange": ("2", "2a"), "localArea": ("3", "3a")}
    for name, type_, clause, columns, doc in (
            ("Sens", "SensRow", "10.3.2", (), "OTA reference sensitivity, without the offset"),
            ("Dyn", "WantedRow", "10.4.2", (("interferer", 4),), "OTA dynamic range, without the offset"),
            ("Ics", "WantedRow", "10.9.2", (("interferer", 4),),
             "OTA in-channel selectivity, without the offset")):
        for cls, numbers in sens.items():
            for variant, number in zip(("general", "n104"), numbers):
                short = {"wideArea": "Wa", "mediumRange": "Mr", "localArea": "La"}[cls]
                rows = rx_rows(clause, f"{clause}-{number}", variant, cls, columns)
                label = f"ota{name}{short}{variant[0].upper()}{variant[1:]}"
                body.append(defn(label, type_, rows, f"Table {clause}-{number}: {doc}."))
    body += ota_offset_tables()
    header = RX_HEADER.replace("reference sensitivity, dynamic range and in-channel selectivity (clauses 7.2, 7.3, 7.8)",
                               "OTA sensitivity, dynamic range and in-channel selectivity (clauses 10.3, 10.4, 10.9)")
    header = header.replace("Levels in tenths of dBm.", "Levels in tenths of dBm, before subtracting Δ_OTAREFSENS.")
    (OUT / "OtaReceiver.lean").write_text(header + "\n" + "\n".join(body) + "\nend FiveGLean.TS38104\n",
                                          encoding="utf-8")


def gen_evm():
    """EVM window length tables of annexes B (FR1) and C (FR2), clause x.5.2."""
    rows = []
    for annex, numbers in (("B", ["1", "2", "3", "4"]), ("C", ["1", "2", "2a", "2b", "3"])):
        for number in numbers:
            caption = next(c for c, _ in tables(f"{annex}.5.2")
                           if c.startswith(f"Table {annex}.5.2-{number}:"))
            scs = int(re.search(r"(\d+) kHz SCS", caption)[1])
            extended = "extended CP" in caption
            for r in table(f"{annex}.5.2", f"{annex}.5.2-{number}"):
                if not r[0].isdigit():
                    continue
                cells = [c.strip("[]") for c in r[:5]]
                bracketed = any(c.startswith("[") for c in r[:5])
                bw, fft, cp, w = (int(c) for c in cells[:4])
                fr = 1 if annex == "B" else 2
                rows.append(f"⟨{fr}, {scs}, {str(extended).lower()}, {bw}, {fft}, {cp}, {w}, "
                            f"{round(float(cells[4]) * 10)}, {str(bracketed).lower()}⟩")
    body = defn("evmWindows", "EvmWindow", rows,
                "Tables B.5.2-1 to B.5.2-4 (FR1) and C.5.2-1 to C.5.2-3 (FR2).")
    write("EvmWindow", "EVM window lengths (annexes B and C)", body)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    gen_bands()
    gen_raster()
    gen_sync()
    gen_bandwidth()
    gen_nrb()
    gen_receiver()
    gen_ota_receiver()
    gen_evm()


if __name__ == "__main__":
    main()
