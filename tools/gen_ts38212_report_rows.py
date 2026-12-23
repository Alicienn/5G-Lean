#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiReportRows.lean: the rows of the measurement bitwidth and mapping
order tables of TS 38.212 clause 6.3.1.1.2 (-6 to -8H) as checks of `CsiReportFields.lean`.

    python3 -I tools/gen_ts38212_report_rows.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
A cell of an unexpected form stops the generation. Column headings, notes and ellipsis rows are
not checked and not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402
from gen_ts38212_type1_cells import Table, norm  # noqa: E402

CLAUSE = "6.3.1.1.2"
OUT = Path("FiveGLean/TS38212/CsiReportRows.lean")
NAMES = ["6", "6A", "6B", "6C", "6D", "7", "7A", "7B", "8", "8A", "8B", "8C", "8D", "8E", "8F",
         "8G", "8H"]
QUANTITY = {"CRI": "cri", "SSBRI": "ssbri", "CRIorSSBRI": "criOrSsbri", "RSRP": "rsrp",
            "SINR": "sinr", "CapabilityIndex": "capabilityIndex", "MRI": "mri",
            "CLI-RSSI": "cliRssi", "PredictedCRI": "predictedCri",
            "PredictedSSBRI": "predictedSsbri", "PredictedCRIorSSBRI": "predictedCriOrSsbri",
            "PredictedRSRP": "predictedRsrp", "predictedRSRP": "predictedRsrp",
            "Timeinstanceindicator": "timeInstance", "RS-PAI": "rsPai"}
WIDTH = [(r"⌈log2\(K_?s?\^?\{?(?:CSI-RS|CSI−RS|SSB|CLI-RSSI|CLI−RSSI)\}?\)⌉", "ceilLog2 K"),
         (r"⌈log2\(Ks(?:CSI-RS|CSI−RS|SSB|CLI-RSSI|CLI−RSSI)\)⌉", "ceilLog2 K"),
         (r"⌈log2\(N\)⌉", "ceilLog2 N"), (r"⌈log2\(N_?\{?Mon\}?\+1\)⌉", "ceilLog2 (N + 1)"),
         (r"7", "7"), (r"4", "4"), (r"2", "2")]


def field(q, index="0", group="0", diff=False):
    return f"⟨.{q}, {index}, {group}, {'true' if diff else 'false'}⟩"


def width_table(t, name, rows):
    for row in rows:
        cells = [norm(c) for _, c in row]
        if len(cells) != 2 or cells[0] in ("Field", ""):
            continue
        label, width = cells
        diff = label.startswith("Differential")
        label = label[len("Differential"):] if diff else label
        out = next((o for p, o in WIDTH if re.fullmatch(p, width)), None)
        assert out, (name, width)
        statement = f"measWidth {field(QUANTITY[label], diff=diff)} K N = {out}"
        t.emit([(statement, "rfl", t.cell_ids(row[0]) + t.cell_ids(row[1]))],
               f"row {'Differential ' if diff else ''}{label}", "(K N : Nat)")


def field_rows(rows):
    """(cells of the row, normalised text of the field) for the rows below the column names."""
    out = []
    for row in rows:
        text = norm(row[-1][1])
        if text in ("CSIfields", "…", "...", "") or text.startswith("NOTE"):
            continue
        out.append((row, text))
    return out


def report_field(text):
    """The `CsiField` of a row of tables -7, -7A, -7B."""
    group = None
    if "forthefirstreportedCRI" in text or text.startswith("ThefirstreportedCRI"):
        group = "1"
    if "M-threportedCRI" in text:
        group = "M"
    patterns = [("CRIasin|ThefirstreportedCRI|TheM-threportedCRI", "cri"),
                ("RankCombinationIndicator", "rankCombination"), ("RankIndicator", "ri"),
                ("TwoLayerIndicators", "layerIndicators"), ("LayerIndicator", "li"),
                ("ZeropaddingbitsO", "zeroPadding"), ("PMIwidebandinformationfieldsX_?1", "pmiX1"),
                ("PMIwidebandinformationfieldsX_?2", "pmiX2"),
                ("WidebandCQIforthefirstTB", "cqiTb1"), ("WidebandCQIforthesecondTB", "cqiTb2")]
    q = next(q for p, q in patterns if re.match(p, text))
    index = group or "0"
    if group is None and q.startswith("pmi"):
        if re.search("associatedwiththefirst", text):
            index = "1"
        if re.search("associatedwiththesecond", text):
            index = "2"
    return field(q, index)


def numbered(text, table):
    """(differential, quantity, number) of `DifferentialRSRP#2asinTable...`."""
    m = re.fullmatch(r"(Differential)?((?:[Pp]redicted)?(?:CRIorSSBRI|RSRP|SINR|CapabilityIndex|MRI|"
                     r"CLI-RSSI))#(\d|K|M|L×M)asinTable6\.3\.1\.1\.2-" + table + r"(?:,ifreported)?",
                     text)
    assert m, text
    return bool(m[1]), QUANTITY[m[2]], m[3]


def mapping_table(t, name, rows):
    data = field_rows(rows)
    items = []

    def add(statement, proof, row):
        # The label `CSI report #n` of the first column is a heading, not a requirement.
        ids = [i for c in row if norm(c[1]) != "CSIreport#n" for i in t.cell_ids(c)]
        items.append((statement, proof, ids))

    def in_row(model, pos, f, row, proof="rfl"):
        add(f"InRow {model} {pos} {f}", f"inRow ({proof})" if proof != "rfl" else "inRow rfl",
            row)

    binders = ""
    if name in ("7", "7A"):
        model = "widebandReport" if name == "7" else "pairReport"
        k = 0
        for row, text in data:
            if text.startswith("TwoLayerIndicators"):
                assert "firstLayerIndicator" in text and "secondresource" in text, text
                ids = [i for c in row if norm(c[1]) != "CSIreport#n" for i in t.cell_ids(c)]
                items.append((f"(InRow {model} {k} {field('li', '1')} ∧\n      "
                              f"InRow {model} {k + 1} {field('li', '2')})",
                              "⟨inRow rfl, inRow rfl⟩", ids))
                k += 2
                continue
            in_row(model, k, report_field(text), row)
            k += 1
        assert k == (8 if name == "7" else 10), k
    elif name == "7B":
        binders = "(M : Nat)"
        model = "(multiCriReport (M + 1))"
        assert len(data) == 16, len(data)
        for k, (row, text) in enumerate(data):
            block, i = ("0", k) if k < 8 else ("M", k - 8)
            f = report_field(text)
            if block == "M":
                f = f.replace(", M, 0,", ", (M + 1), 0,")
            pos = str(i) if block == "0" else f"(M * 8 + {i})"
            proof = (f"(multiCri_get (M + 1) {block} {i} (by omega) (by omega)).trans rfl")
            in_row(model, pos, f, row, proof)
    elif name in ("8", "8A"):
        value = "rsrp" if name == "8" else "sinr"
        assert len(data) == 12, len(data)
        for k, (row, text) in enumerate(data):
            # Table -8A names Table -6 for the capability indices.
            diff, q, n = numbered(text, "6" if name == "8" else "6A?")
            in_row(f"(beamReport .{value} 4 true)", k, field(q, n, diff=diff), row)
    elif name == "8B":
        assert len(data) == 17, len(data)
        for k, (row, text) in enumerate(data):
            if text == "Resourcesetindicator":
                f = field("resourceSet")
            else:
                m = re.fullmatch(r"(Differential)?(RSRPof)?CRIorSSBRI#(\d)of(\d)(?:st|nd|rd|th)"
                                 r"resourcegroupasinTable6\.3\.1\.1\.2-6(?:,ifreported)?", text)
                assert m, text
                f = field("rsrp" if m[2] else "criOrSsbri", m[3], m[4], bool(m[1]))
            in_row("(groupReport 4)", k, f, row)
    elif name == "8D":
        assert len(data) == 8, len(data)
        for k, (row, text) in enumerate(data):
            diff, q, n = numbered(text, "6B")
            in_row("(pairedReport .mri .cliRssi 4)", k, field(q, n, diff=diff), row)
    elif name in ("8C", "8E", "8G"):
        indicator, value, table, last = {
            "8C": ("criOrSsbri", "rsrp", "6", "L×M"), "8E": ("predictedCriOrSsbri", "predictedRsrp", "6C", "K"),
            "8G": ("criOrSsbri", "rsrp", "6", "M")}[name]
        binders = "(n : Nat)"
        assert len(data) == 6, len(data)
        for row, text in data:
            diff, q, x = numbered(text, table)
            assert x in ("1", "2", last), (text, last)
            # The smallest size that has the field: a differential value needs a second one.
            size, k, number = {"1": ("(n + 1)", "0", "1"), "2": ("(n + 2)", "1", "2"),
                               last: ("(n + 1)", "n", "(n + 1)")}[x]
            if x == last and diff:
                size, k, number = "(n + 2)", "(n + 1)", "(n + 2)"
            model = f"(pairedReport .{indicator} .{value} {size})"
            inner = f"(get_map_range _ (k := {k}) (by omega))"
            if q == indicator:
                pos, proof = k, f"get_append_left {inner}"
            else:
                assert q == value, text
                pos = f"({size[1:-1]} + {k})"
                proof = f"get_append_right (by simp [indicators]) {inner}"
            in_row(model, pos, field(q, number, diff=diff), row, proof)
    elif name == "8F":
        binders = "(N K : Nat)"
        for row, text in data:
            if text == "Timeinstanceindicator,ifreported":
                in_row("(predictionReport N K)", 0, field("timeInstance"), row)
                continue
            m = re.fullmatch(r"(Differential)?(PredictedCRIorSSBRI|[Pp]redictedRSRP)#(1|2|K)asinTable"
                             r"6\.3\.1\.1\.2-6Coftimeinstance#(1|2|N)(?:,ifreported)?", text)
            assert m, text
            diff, q = bool(m[1]), QUANTITY[m[2]]
            r, tt = m[3], m[4]
            ksize, k, number = {"1": ("(K + 1)", "0", "1"), "2": ("(K + 2)", "1", "2"),
                                "K": ("(K + 1)", "K", "(K + 1)")}[r]
            nsize, inst, group = {"1": ("(N + 1)", "0", "1"), "2": ("(N + 2)", "1", "2"),
                                  "N": ("(N + 1)", "N", "(N + 1)")}[tt]
            if diff and tt in ("1", "N") and r == "K":
                ksize, k, number = "(K + 2)", "(K + 1)", "(K + 2)"
            if diff and tt == "N" and r == "1":
                nsize, inst, group = "(N + 2)", "(N + 1)", "(N + 2)"
            kk = ksize
            offset = f"{inst} * {kk} + {k}"
            if q == "predictedCriOrSsbri":
                pos, lemma = f"(1 + ({offset}))", "prediction_indicator"
            else:
                pos, lemma = f"(1 + {nsize} * {kk} + ({offset}))", "prediction_value"
            proof = f"{lemma} {nsize} {kk} {inst} {k} (by omega) (by omega)"
            if diff:
                proof = f"({proof}).trans (by simp)"
            in_row(f"(predictionReport {nsize} {ksize})", pos, field(q, number, group, diff), row,
                   proof)
        assert len(items) == 19, len(items)
    else:
        assert name == "8H" and len(data) == 1, (name, data)
        row, text = data[0]
        assert text == "RS-PAIasinTable6.3.1.1.2-6D", text
        in_row("paiReport", 0, field("rsPai"), row)
    t.emit(items, "field rows", binders)


def main():
    lines, sents = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, sents)
    out = ["/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
           "import FiveGLean.TS38212.CsiReportFields\n\n"
           "/-!\n# TS 38.212 CSI report fields, row by row (generated)\n\n"
           "Generated by `tools/gen_ts38212_report_rows.py` from Tables 6.3.1.1.2-6 to -8H. Each\n"
           "theorem states that printed rows are the entries of the lists of `CsiReportFields.lean`\n"
           "at their position, for every choice of reported fields (`InRow`). Do not edit.\n-/\n\n"
           "namespace FiveGLean.TS38212.Csi\n\nopen FiveGLean.TS38214.Csi\n"]
    totals, seen = [0, 0], []
    for ident, _title, _at, rows in g.tables(lines):
        name = ident.split("-", 1)[1]
        if ident.split("-")[0] != CLAUSE or name not in NAMES:
            continue
        starts = sorted(line for row in rows for line, _ in row)
        end = max(starts)
        if "<" in lines[starts[0]]:
            while "</tr>" not in lines[end]:
                end += 1
        ends = {a: max(b, a + 1) for a, b in zip(starts, starts[1:] + [end + 1])}
        t = Table(name, out, ids, ends, totals)
        t.prefix = "report"
        (width_table if name.startswith("6") else mapping_table)(t, name, rows)
        seen.append(name)
    assert seen == NAMES, seen
    out.append("\nend FiveGLean.TS38212.Csi\n")
    OUT.write_text("".join(out), encoding="utf-8")
    print("rows", totals[0], "requirements", totals[1])


if __name__ == "__main__":
    main()
