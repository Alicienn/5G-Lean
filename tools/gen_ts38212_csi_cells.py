#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiCells.lean: the cells of the Type II PMI width tables of
TS 38.212 clause 6.3.2.1.2 (-1 to -1C and -2 to -2D) as checks of the column model of
`CsiWidthColumns.lean`.

    python3 -I tools/gen_ts38212_csi_cells.py

Needs raw/38/38212 and the CI build/requirements.json. Each theorem checks the cells of one row,
with the rank and the range of `N3` of the row; a number or a subscript of a cell that does not
fit the row makes the proof fail. A column name or a cell of an unexpected form stops the
generation. Requirement ids are those of the lines that a cell spans in the converted table; the
column name rows and the notes are not checked and not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

CLAUSE = "6.3.2.1.2"
OUT = Path("FiveGLean/TS38212/CsiCells.lean")


def norm(cell):
    """A cell without markup, TeX sizing commands and spaces."""
    s = re.sub(r"<[^>]+>", "", cell)
    for old in ("\\left\\lceil", "\\right\\rceil", "\\left(", "\\right)", "\\left", "\\right",
                "\\text", "$"):
        s = s.replace(old, {"\\left\\lceil": "\\lceil", "\\right\\rceil": "\\rceil",
                            "\\left(": "(", "\\right)": ")"}.get(old, ""))
    s = s.replace("{log}", "\\log").replace("\\log_{2}", "LOG").replace("{log}_{2}", "LOG")
    s = s.replace("log_{2}", "LOG").replace("\\\\LOG", "LOG").replace("\\LOG", "LOG")
    s = re.sub(r"\s+", "", s).replace("\u2212", "-")
    # pandoc 3.7 braces operators.
    return s.replace("{-}", "-").replace("{+}", "+").replace("{=}", "=").replace("{/}", "/")


def expressions(rank, layer):
    """(pattern, Lean expression) for a cell of a row of rank `rank`, in a column of layer
    `layer` for the tables whose `M_l` depends on the layer."""
    v = str(rank)

    def own(n):
        assert n == layer, f"layer {n} in a column of layer {layer}"
        return f"M{n}"


    def sub(n):
        assert n == v, f"subscript {n} in a row of rank {v}"
        return "M"

    def times(n, per):
        assert int(n) % per == 0, n
        return int(n) // per

    N1N2 = r"\\lceilLOG\\begin\{pmatrix\}N_\{1\}N_\{2\}\\\\"
    return [
        (r"3\(2L-1\)", lambda m: "3 * (2 * L - 1)"),
        (r"\(M(\d)-1\)⋅log2NPSK", lambda m: f"({own(m[1])} - 1) * ceilLog2 nPsk"),
        (r"\\begin\{array\}\{r\}\{?min\}?\(M_\{(\d)\},K\^\{\(2\)\}\)\\cdotLOGN_\{\{?PSK\}?\}\\\\-"
         r"LOGN_\{\{?PSK\}?\}\\\\\+2\\cdot\(M_\{(\d)\}-\{?min\}?\(M_\{(\d)\},K\^\{\(2\)\}\)\)\\end\{array\}",
         lambda m: (f"min {own(m[1])} K2 * ceilLog2 nPsk - ceilLog2 nPsk + 2 * ({own(m[2])} - "
                    f"min {own(m[3])} K2)")),
        (r"min\(M(\d),K\(2\)\)-1", lambda m: f"min {own(m[1])} K2 - 1"),
        (r"N/A|NA", lambda m: "0"),
        (r"4", lambda m: "4"),
        (r"⌈log2\(O1O2\)⌉", lambda m: "ceilLog2 (p.o1 * p.o2)"),
        (r"N0⌈log2\(O1O2\)⌉", lambda m: "Ls.length * ceilLog2 (p.o1 * p.o2)"),
        (N1N2 + r"L\\end\{pmatrix\}\\rceil", lambda m: "ceilLog2 (comb (p.n1 * p.n2) L)"),
        (r"\\sum_\{n=1\}\^\{N_\{0\}\}\{" + N1N2 + r"L_\{\\sigma\(n\)\}\\end\{pmatrix\}\\rceil\}",
         lambda m: "(Ls.map fun L => ceilLog2 (comb (p.n1 * p.n2) L)).sum"),
        (r"\\lceilLOG\\lceil\\frac\{P_\{(?:CSI-RS|\{CSI\}-\{RS\})\}\}\{2d\}\\rceil\\rceil",
         lambda m: "ceilLog2 (ceilDiv ports (2 * d))"),
        (r"⌈log2KNZ⌉", lambda m: "ceilLog2 Knz"),
        (r"⌈log2\(2L\)⌉", lambda m: "ceilLog2 (2 * L)"),
        (r"⌈log2\(2LQ\)⌉", lambda m: "ceilLog2 (2 * L * Q)"),
        (r"\\lceilLOG\(\\sum_\{n=1\}\^\{N_\{0\}\}\{2L\}_\{\\sigma\(n\)\}\)\\rceil",
         lambda m: "ceilLog2 (2 * Ls.sum)"),
        (r"⌈log2\(2M(\d)\)⌉", lambda m: f"ceilLog2 (2 * {sub(m[1])})"),
        (r"\\lceilLOG\\begin\{pmatrix\}N_\{3\}-1\\\\M_\{(\d)\}-1\\end\{pmatrix\}\\rceil",
         lambda m: f"ceilLog2 (comb (N3 - 1) ({sub(m[1])} - 1))"),
        (r"\\lceilLOG\\begin\{pmatrix\}2M_\{(\d)\}-1\\\\M_\{(\d)\}-1\\end\{pmatrix\}\\rceil",
         lambda m: f"ceilLog2 (comb (2 * {sub(m[1])} - 1) ({sub(m[2])} - 1))"),
        (r"([34])\(KNZ-(\d)\)", lambda m: f"{m[1]} * (Knz - {m[2]})"),
        (r"(\d)LM(\d)", lambda m: f"{times(m[1], 2)} * (2 * L * {sub(m[2])})"),
        (r"(\d)LM(\d)Q", lambda m: f"{times(m[1], 2)} * (2 * L * {sub(m[2])} * Q)"),
        (r"(\d)\\bullet\\sum_\{n=1\}\^\{N_\{0\}\}L_\{\\sigma\(n\)\}M_\{(\d)\}",
         lambda m: f"{times(m[1], 2)} * (2 * Ls.sum * {sub(m[2])})"),
        (r"\(N0-1\)⌈log2O3N3⌉ifMode1isconfigured,NAotherwise",
         lambda m: "(if mode1 then (Ls.length - 1) * ceilLog2 (O3 * N3) else 0)"),
        (r"⌈log2\(N4-1\)⌉ifN4>2andQ=2,NAotherwise",
         lambda m: "(if 2 < N4 ∧ Q = 2 then ceilLog2 (N4 - 1) else 0)"),
        (r"\\lceilLOG\\begin\{pmatrix\}(?:\\frac\{P_\{CSI-RS\}\}\{2\}|P_\{CSI-RS\}/2)\\\\(?:\\frac\{K_\{1\}\}\{2\}|K_\{1\}/2)"
         r"\\end\{pmatrix\}\\rceil", lambda m: "ceilLog2 (comb (ports / 2) (K1 / 2))"),
        (r"\\sum_\{n=1\}\^\{N_\{0\}\}\{\\lceilLOG\\begin\{pmatrix\}(?:\\frac\{P_\{CSI-RS\}\}\{2\}|P_\{CSI-RS\}/2)"
         r"\\\\(?:\\frac\{K_\{1,\\sigma\(n\)\}\}\{2\}|K_\{1,\\sigma\(n\)\}/2)\\end\{pmatrix\}\\rceil\}",
         lambda m: "(K1s.map fun K1 => ceilLog2 (comb (ports / 2) (K1 / 2))).sum"),
        (r"⌈log2\(N-1\)⌉ifN>M=2,N/Aotherwise",
         lambda m: "(if M < N ∧ M = 2 then ceilLog2 (N - 1) else 0)"),
        (r"⌈log2\(K1M\)⌉", lambda m: "ceilLog2 (K1 * M)"),
        (r"\\lceilLOG\(?\\sum_\{n=1\}\^\{N_\{0\}\}K_\{1,\\sigma\(n\)\}M\)?\\rceil",
         lambda m: "ceilLog2 (K1s.sum * M)"),
        (r"N/AifKNZ=(\d?)K1M;(\d?)K1Motherwise",
         lambda m: (f"(if Knz = {m[1] or 1} * K1 * M then 0 else {m[2] or 1} * K1 * M)")),
        (r"(\d)K1M", lambda m: f"{m[1]} * K1 * M"),
        (r"N/AifK\^\{NZ\}=(\d?)\\sum_\{n=1\}\^\{N_\{0\}\}K_\{1,\\sigma\(n\)\}M;(\d?)\\sum_\{n=1\}"
         r"\^\{N_\{0\}\}K_\{1,\\sigma\(n\)\}Motherwise",
         lambda m: (f"(if Knz = {m[1] or 1} * K1s.sum * M then 0 else {m[2] or 1} * K1s.sum * M)")),
        (r"(\d)\\bullet\\sum_\{n=1\}\^\{N_\{0\}\}K_\{1,\\sigma\(n\)\}M",
         lambda m: f"{m[1]} * K1s.sum * M"),
    ]


def translate(cell, rank, layer):
    s = norm(cell)
    for pattern, out in expressions(rank, layer):
        m = re.fullmatch(pattern, s)
        if m:
            return out(m)
    raise AssertionError(f"unknown cell {s!r}")


def columns(layers, tail):
    return [f"{layers}{k}" for k in range(1, 5)] + tail


X1_R16 = ["i1,1", "i1,2"] + columns("i1,8,", [])
X2_R16 = (columns("i2,3,", ["i1,5"]) + columns("i1,6,", [])
          + ["{i2,4,l}", "{i2,5,l}", "{i1,7,l}"])
PSX2 = columns("i2,3,", ["{i2,4,l}", "{i2,5,l}", "{i1,7,l}"])

# table -> (parameters, X1 term, X1 column names, X2 term, X2 column names, has N3 cases)
R15 = ["i1,3,1", "i1,4,1", "i1,3,2", "i1,4,2"]
R15X2 = ["i2,1,1", "i2,1,2", "i2,2,1", "i2,2,2"]

# A third table component `"amp"` marks rows split by `subbandAmplitude`.
TABLES = {
    "1": ("(p : Panel) (L nPsk K2 M1 M2 : Nat)", "r15X1 p L {v}", ["i1,1", "i1,2"] + R15,
          "r15X2 {amp} nPsk K2 M1 M2 {v}", R15X2, "amp"),
    "2": ("(ports d L nPsk K2 M1 M2 : Nat)", "r15PsX1 ports d L {v}", ["i1,1"] + R15,
          "r15X2 {amp} nPsk K2 M1 M2 {v}", R15X2, "amp"),
    "1A": ("(p : Panel) (L N3 M Knz : Nat)", "r16X1 p L {v} Knz", X1_R16,
           "r16X2 L N3 M {v} Knz", X2_R16, True),
    "1B": ("(p : Panel) (Ls : List Nat) (N3 M Knz O3 : Nat) (mode1 : Bool)",
           "cjtX1 p Ls {v} Knz", X1_R16, "cjtX2 Ls N3 M {v} Knz O3 mode1",
           columns("i2,3,", ["i1,5"]) + columns("i1,6,", ["i1,9", "{i2,4,l}", "{i2,5,l}",
                                                          "{i1,7,l}"]), True),
    "1C": ("(p : Panel) (L N3 M Knz N4 Q : Nat)", "dopX1 p L {v} Knz Q", X1_R16,
           "dopX2 L N3 M {v} Knz N4 Q",
           columns("i2,3,", ["i1,5"]) + columns("i1,6,", []) + columns("i1,10,", [])
           + ["{i2,4,l}", "{i2,5,l}", "{i1,7,l}"], True),
    "2A": ("(ports d L N3 M Knz : Nat)", "r16PsX1 ports d L {v} Knz",
           ["i1,1"] + columns("i1,8,", []), "r16X2 L N3 M {v} Knz", X2_R16, True),
    "2B": ("(ports K1 N M Knz : Nat)", "psr17X1 ports K1 N M {v}",
           ["i1,2", "i1,6"] + columns("i1,8,", []), "psr17X2 K1 M {v} Knz", PSX2, False),
    "2C": ("(ports : Nat) (K1s : List Nat) (N N3 M Knz O3 : Nat) (mode1 : Bool)",
           "cjtPsX1 ports K1s N M {v}", ["i1,2", "i1,6"] + columns("i1,8,", []),
           "cjtPsX2 K1s N3 M {v} Knz O3 mode1",
           columns("i2,3,", ["{i2,4,l}", "{i2,5,l}", "i1,9", "{i1,7,l}"]), False),
    "2D": ("(ports K1 N M Knz : Nat)", "psr17X1 ports K1 N M {v}",
           ["i1,2", "i1,6"] + columns("i1,8,", []), "psr17X2 K1 M {v} Knz", PSX2, False),
}


def column_name(cell):
    s = norm(cell)
    m = re.fullmatch(r"(\{i[\d,]+l\})l=1,.*", s)
    return m[1] if m else s


def table_cells(lines, rows):
    """Map each cell start line to the last line of the cell."""
    starts = sorted(line for row in rows for line, _ in row)
    assert len(starts) == len(set(starts)), "two cells on one line"
    end = starts[-1]
    while "</tr>" not in lines[end]:
        end += 1
    return {a: b for a, b in zip(starts, starts[1:] + [end + 1])}


def proof(expr_term, n3, checks):
    """Tactic block for the conjunction of the cell checks of one row."""
    model = expr_term.split()[0]
    head = ""
    if model in ("r16X2", "dopX2", "cjtX2"):
        side = "short" if n3 == "short" else "long"
        head = f"  unfold {model}\n  rw [t1ai15_{side} _ _ h, t1ai16_{side} _ _ h]\n"

    def one(check):
        # The bitmap cells of ranks 1 and 2 need the rank condition evaluated.
        if "if Knz = " in check:
            return f"unfold {model}\n    rw [psBitmapBits_low _ _ _ _ (by omega)]\n    rfl"
        return "rfl"

    if len(checks) == 1:
        return head + "  " + one(checks[0]).replace("\n    ", "\n  ") + "\n"
    return (head + "  refine ⟨" + ", ".join("?_" for _ in checks) + "⟩\n"
            + "".join(f"  · {one(c)}\n" for c in checks))


def binders(params, text):
    """The parameters of the table that the statement `text` mentions."""
    out = []
    for names, kind in re.findall(r"\(([^:()]+) : ([^()]+)\)", params):
        used = [n for n in names.split() if re.search(rf"(?<![\w.]){n}(?!\w)", text)]
        if used:
            out.append(f"({' '.join(used)} : {kind})")
    return " ".join(out)


def main():
    lines, sents = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, sents)
    out = ["/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
           "import FiveGLean.TS38212.CsiWidthColumns\n\n"
           "/-!\n# TS 38.212 Type II PMI width tables, cell by cell (generated)\n\n"
           "Generated by `tools/gen_ts38212_csi_cells.py` from Tables 6.3.2.1.2-1 to -1C and\n"
           "-2 to -2D. Each theorem states that printed cells of one row are the columns of\n"
           "`CsiWidthColumns.lean` at the rank of the row. Do not edit.\n-/\n\n"
           "namespace FiveGLean.TS38212.Csi\n\nopen FiveGLean.TS38214.Csi\n"]
    seen, totals = [], [0, 0]
    for ident, _title, _at, rows in g.tables(lines):
        name = ident.split("-", 1)[1]
        if ident.split("-")[0] != CLAUSE or name not in TABLES:
            continue
        params, x1_term, x1_names, x2_term, x2_names, has_n3 = TABLES[name]
        ends = table_cells(lines, rows)

        def cell_ids(cell):
            return [i for no in range(cell[0], ends[cell[0]]) for i in g.line_ids(ids, no)]

        part, header, counters, covered = None, None, {}, set()
        for row in rows:
            first = norm(row[0][1])
            if len(row) <= 2 and any("InformationfieldsX" in norm(c) for _, c in row):
                part = 1 if any(re.search(r"InformationfieldsX_?\{?1", norm(c))
                                for _, c in row) else 2
                continue
            label = re.fullmatch(r"Rank=(\d)(?:N3(≤|>)19|SBAmp(off|on))?", first)
            if not label:
                names = [column_name(c) for _, c in row if norm(c)]
                if names and names[0].startswith(("i1", "i2", "{i")):
                    header = names
                else:
                    assert first.lower().startswith("note") or not first, (name, first[:40])
                continue
            v = int(label[1])
            n3 = {"≤": "short", ">": "long", None: None}[label[2]]
            amp = label[3]
            assert (n3 is not None) == (has_n3 is True), (name, first)
            assert (amp is not None) == (has_n3 == "amp"), (name, first)
            cells = row[1:]
            assert header and len(cells) == len(header), (name, first, header, len(cells))
            if has_n3 == "amp":
                assert header == x1_names + x2_names, (name, header)
                k1 = len(x1_names)
                segments = [(1, x1_names, header[:k1], cells[:k1]),
                            (2, x2_names, header[k1:], cells[k1:])]
            else:
                segments = [(part, x1_names if part == 1 else x2_names, header, cells)]
            for part_of, model, heads, segment in segments:
                term = (x1_term if part_of == 1 else x2_term).format(
                    v=v, amp="true" if amp == "on" else "false")
                items = []
                for head, cell in zip(heads, segment):
                    k = model.index(head)
                    covered.add((part_of, v, n3 or amp, k))
                    value = translate(cell[1], v, head.split(",")[-1])
                    if name == "2C":
                        value = value.replace("Ls.length", "K1s.length")
                    items.append((f"({term})[{k}]? = some ({value})",
                                  cell_ids(cell)))
                # The row label belongs to the first cell of the row. In the tables split by
                # `subbandAmplitude` it goes to the first cell of X2, whose statement depends on it.
                if heads[0] == (x2_names[0] if has_n3 == "amp" else header[0]):
                    items[0] = (items[0][0], cell_ids(row[0]) + items[0][1])
                cond = {"short": "N3 ≤ 19", "long": "19 < N3", None: ""}[n3]
                hyp = ""
                if n3:
                    hyp = f" (h : {cond})" if part_of == 2 else f" (_h : {cond})"
                groups, cur, cur_ids = [], [], []
                for check, check_ids in items:
                    pieces = [check_ids[i:i + 4] for i in range(0, len(check_ids), 4)] or [[]]
                    for piece in pieces:
                        if cur and (len(cur_ids) + len(piece) > 4 or len(cur) >= 4):
                            groups.append((cur, cur_ids))
                            cur, cur_ids = [], []
                        if check not in cur:
                            cur.append(check)
                        cur_ids += piece
                groups.append((cur, cur_ids))
                for checks, group_ids in groups:
                    key = f"t{name}_x{part_of}_r{v}{n3 or amp or ''}"
                    counters[key] = counters.get(key, -1) + 1
                    statement = " ∧\n      ".join(checks)
                    if part_of == 1:
                        body = proof(term, None, checks)
                    else:
                        body = proof(term, n3, checks)
                    out.append(f"\n/-- Table {CLAUSE}-{name}, rank {v}"
                               f"{'' if not n3 else ', N3 ' + ('<= 19' if n3 == 'short' else '> 19')}"
                               f"{'' if not amp else ', subbandAmplitude ' + amp}"
                               f", X{part_of}. -/\n{g.req_attr(group_ids)}theorem {key}_{counters[key]} "
                               f"{binders(params, statement + ' ' + cond)}{hyp} :\n    {statement} := by\n{body}")
                    totals[1] += len(group_ids)
                totals[0] += len(items)
        cases = {True: ("short", "long"), False: (None,), "amp": ("off", "on")}[has_n3]
        ranks = [(v, case) for v in range(1, 3 if has_n3 == "amp" else 5) for case in cases]
        for p, model in ((1, x1_names), (2, x2_names)):
            for v, n3 in ranks:
                for k in range(len(model)):
                    assert (p, v, n3, k) in covered, ("missing cell", name, p, v, n3, model[k])
        seen.append(name)
    assert sorted(seen) == sorted(TABLES), seen
    out.append("\nend FiveGLean.TS38212.Csi\n")
    OUT.write_text("".join(out), encoding="utf-8")
    print("cells", totals[0], "requirements", totals[1])


if __name__ == "__main__":
    main()
