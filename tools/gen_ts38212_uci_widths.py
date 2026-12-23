#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/UciWidthCells.lean: the printed cells of the RI, LI, CQI, CRI and
measurement bitwidth tables of TS 38.212 clauses 6.3.1.1.2 and 6.3.2.1.2 as checks of
`UciWidths.lean`.

    python3 -I tools/gen_ts38212_uci_widths.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
A row label or a cell of an unexpected form stops the generation. Cells that the conversion
leaves empty, column headings and notes are not checked and not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

OUT = Path("FiveGLean/TS38212/UciWidthCells.lean")
FIVE = ["p1", "p2", "p4", "low", "high"]
A, B = "6.3.1.1.2", "6.3.2.1.2"
# (clause, table suffix, function, columns); a column `None` for a function without columns
TABLES = [(A, "3", "t3", FIVE), (A, "3A", "t3A", ["p1", "all"]), (A, "3B", "t3B", FIVE),
          (A, "3C", "t3C", ["low", "high"]), (A, "4", "t4", None), (A, "5", "t5", None),
          (A, "6D", "t6D", None), (B, "2E", "t2E", None), (B, "8", "t8", None),
          (B, "8A", "t8A", None), (B, "8C", "t8C", FIVE[1:]), (B, "8D", "t8D", None),
          (B, "9", "t8", None), (B, "9A", "t8A", None), (B, "14", "t14", None),
          (B, "15", "t15", None)]
# row label without spaces -> field
LABELS = {
    "RankIndicatorwhencodebookType=typeI-SinglePanel": "ri",
    "RankIndicatorwhenreportQuantitysetto'cri-RI-CQI'": "riCriRiCqi",
    "RankIndicator": "ri", "RankCombinationIndicator": "rankCombination", "LayerIndicator": "li",
    "ThefirstLayerIndicator": "li1", "ThesecondLayerIndicator": "li2",
    "Wide-bandCQIforthefirstTB": "cqiTb1", "WidebandCQIforthesecondTB": "cqiTb2",
    "Wide-bandCQI": "cqi", "SubbanddifferentialCQIforthefirstTB": "sbCqiTb1",
    "SubbanddifferentialCQIforthesecondTB": "sbCqiTb2", "SubbanddifferentialCQI": "sbCqi",
    "CRI": "cri", "CRIifcodebookType=typeI-MultiPanel": "criMultiPanel",
    "CRIifcodebookType=typeI-MultiPanel-r19": "criMultiPanelR19",
    "CRIifcsi-ReportMode=Mode1": "criMode1", "CRIifcsi-ReportMode=Mode2": "criMode2",
    "CRIifcsi-ReportMode=Mode1andnumberOfSingleTRP-CSI-Mode1=1": "criOneTrp",
    "CRIifcsi-ReportMode=Mode1andnumberOfSingleTRP-CSI-Mode1=2": "criTwoTrp",
    "Indicatorofthenumberofnon-zerowidebandamplitudecoefficientsMlforlayerl": "nonZeroCount",
    "RS-PAI": "rsPai", "MRI": "mri", "SSBRI": "ssbri", "RSRP": "rsrp",
    "DifferentialRSRP": "diffRsrp", "SRS-RSRP": "srsRsrp",
    "CSIreportconfigurationindicator": "configIndicator", "Conditionmetindicator": "conditionMet",
    "SGCSl1": "sgcs1", "SGCSl2": "sgcs2", "TotalNonZero": "totalNonZero",
}
# cell without spaces -> Lean width
CLOG = {"nRI": "x.nRI", "nRI,sTRP": "x.nRI", "nRI,NCJT": "x.nRI", "(v)": "x.v", "υ": "x.v",
        "(v1)": "x.v1", "(v2)": "x.v2", "N": "x.n", "(M1+M2+N)": "(x.m1 + x.m2 + x.n)",
        "(M1+M2)": "(x.m1 + x.m2)", "(KsCSI−RS)": "x.k", "(KsSRS-RSRP)": "x.k",
        "(KSCSI-RS-MR)": "(x.k - x.mR)", "(KsCSI-RS)": "x.k", "(KsSSB)": "x.k", "(KsCSI_config)": "x.k",
        "(NMon+1)": "(x.mon + 1)"}
NONZERO = {
    "⌈log2(K0)⌉ifmaxallowedrankis1;⌈log2(2K0)⌉otherwise": "x.k0",
    "⌈log2⌈2βM1Lmax⌉⌉ifmaxallowedrankis1;⌈log22⌈2βM1Lmax⌉⌉otherwise":
        "(typeIINonZeroBound betaNum betaDen M1 Lmax)",
    "⌈log2⌈βMK1,max⌉⌉ifmaxallowedrankis1;⌈log22⌈βMK1,max⌉⌉otherwise":
        "(portSelectionNonZeroBound betaNum betaDen M K1max)",
}
# the variables of a bound, bound by the theorem that states it
BOUNDS = {"typeIINonZeroBound": "betaNum betaDen M1 Lmax",
          "portSelectionNonZeroBound": "betaNum betaDen M K1max"}
# cells that the conversion leaves empty, read from the docx
LOST = {("3", "li", "p2"): "⌈log2υ⌉", ("3", "li", "p4"): "min(2,⌈log2υ⌉)",
        ("3", "li", "low"): "min(2,⌈log2υ⌉)", ("3", "li", "high"): "min(2,⌈log2υ⌉)"}


def width(cell):
    if re.fullmatch(r"\d", cell):
        return cell
    if cell == "⌈log2(2L−1)⌉":
        return "typeIIAmplitudeCountBits x.beams"
    m = re.fullmatch(r"(?:min\((\d),)?⌈log2([^⌉]+)⌉\)?", cell)
    assert m and m[2] in CLOG, cell
    out = f"ceilLog2 {CLOG[m[2]]}"
    return f"min {m[1]} ({out})" if m[1] else out


def facts(function, field, column, cell):
    """The Lean facts that a cell states."""
    name = f"{function} .{field}" + (f" .{column}" if column else "")
    if function == "t15":
        return [f"{name} = some {width(cell)}"]
    if cell in NONZERO:
        k = NONZERO[cell]
        # a bound written out in the cell is stated, not left as the parameter `nzMax`
        given = f"nzMax := {k[1:-1]}, " if k.startswith("(") else ""
        return [f"{name} {{ x with {given}maxRankOne := true }} = some (ceilLog2 {k})",
                f"{name} {{ x with {given}maxRankOne := false }} = some (ceilLog2 (2 * {k}))"]
    if field == "criTwoTrp":
        assert cell == "⌈log2(M1)⌉forthefirstCRI;⌈log2(M2)⌉forthesecondCRI", cell
        return [f"{function} .criFirst .{column} x = some (ceilLog2 x.m1)",
                f"{function} .criSecond .{column} x = some (ceilLog2 x.m2)"]
    return [f"{name} x = some ({width(cell)})"]


def flat(text):
    return re.sub(r"\s+", "", g.plain_tex(text))


def main():
    out, linked, total, cache = [], set(), 0, {}
    for clause, suffix, function, columns in TABLES:
        tid = f"{clause}-{suffix}"
        if clause not in cache:
            lines, st = g.stream(clause)
            cache[clause] = (lines, g.ids_by_line(clause, st))
        lines, ids = cache[clause]
        start = next(i for i, t in enumerate(lines) if t.strip().startswith(f"Table {tid}:"))
        i = next(i for i in range(start, len(lines)) if lines[i].strip().startswith("<table"))
        j = next(j for j in range(i, len(lines)) if lines[j].strip().endswith("</table>"))
        parser = g.Rows()
        parser.feed("\n".join(lines[i:j + 1]))
        starts = sorted({i + no for row in parser.rows for no, _ in row} | {j + 1})

        def cell_ids(no):
            end = next(s for s in starts if s > i + no)
            return [rid for n in range(i + no, end) for _, rid in ids.get(n, [])]

        checks = []  # (facts, ids, description)
        for row in parser.rows:
            cells = [(no, flat(c)) for no, c in row]
            if not cells or cells[0][1] in ("Field", "1antennaport", "1antennaportperResource",
                                            "Rank1~4", "2antennaports") or cells[0][1].startswith("NOTE"):
                continue
            label = cells[0][1]
            if label.startswith("Indicatorofthetotalnumberofnon-zerocoefficients"):
                label = "TotalNonZero"
            assert label in LABELS, (tid, label)
            field = LABELS[label]
            values = cells[1:]
            cols = columns or [None]
            assert len(values) == len(cols), (tid, label, values)
            label_ids = cell_ids(cells[0][0])
            for column, (no, cell) in zip(cols, values):
                if not cell:
                    # no sentence to link; the fact still completes the row of the label
                    cell = LOST.get((suffix, field, column), "")
                    if not cell:
                        continue
                checks.append((facts(function, field, column, cell), label_ids + cell_ids(no),
                               field))
                label_ids = []
        assert checks, tid
        total += sum(len(f) for f, _, _ in checks)
        number, group, gids = 0, [], []

        def flush():
            nonlocal number, group, gids
            if gids:
                stated = [s for f, _ in group for s in f]
                statement = " ∧\n      ".join(stated)
                proof = "rfl" if len(stated) == 1 else "⟨" + ", ".join(["rfl"] * len(stated)) + "⟩"
                binder = " (x : Params)" if "x." in statement or " x " in statement else ""
                for bound, variables in BOUNDS.items():
                    if bound in statement:
                        binder = f" ({variables} : Nat)" + binder
                names = ", ".join(dict.fromkeys(d for _, d in group))
                names = ("rows " if ", " in names else "row ") + names
                out.append(f"\n/-- Table {tid}, {names}. -/\n{g.req_attr(gids)}"
                           f"theorem t{suffix}_{'u' if clause == B else ''}{number}{binder} :\n"
                           f"    {statement} :=\n  {proof}\n")
                number += 1
                linked.update(gids)
            group, gids = [], []

        for stated, rid, doc in checks:
            rid = list(dict.fromkeys(rid))
            if len(gids) + len(rid) > 4:
                flush()
            group.append((stated, doc))
            gids += rid
        flush()
    header = ("import FiveGLean.TS38212.UciWidths\n\n"
              "/-!\n# TS 38.212: the cells of the UCI bitwidth tables\n\n"
              "Generated by `tools/gen_ts38212_uci_widths.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Csi.Widths\n\n"
              "open FiveGLean.TS38214.Csi FiveGLean.TS38212.Csi\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Csi.Widths\n",
                   encoding="utf-8")
    print(f"{total} facts, {len(linked)} requirements")


if __name__ == "__main__":
    main()
