#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiTypeICells.lean: the printed cells of the Type I PMI width
tables of TS 38.212 clause 6.3.1.1.2 (-1, -1A, -1B, -2, -2A) as checks of `CsiBits.lean` and
`CsiTypeIColumns.lean`.

    python3 -I tools/gen_ts38212_type1_cells.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
A column name or a cell of an unexpected form stops the generation. Cells whose formula the
conversion loses are not checked and not linked. The conditions of the row labels of Tables -1
and -2 (ports, `N2`, `N1 N2`) are partly lost as well: they are written here from the rendered
tables (V19.4.0, pages 46 to 49).
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

CLAUSE = "6.3.1.1.2"
OUT = Path("FiveGLean/TS38212/CsiTypeICells.lean")


def norm(cell):
    """A cell without markup, TeX sizing commands and spaces."""
    s = re.sub(r"<[^>]+>", "", g.plain_tex(cell))
    for old, new in (("\\left\\lceil", "\\lceil"), ("\\right\\rceil", "\\rceil"),
                     ("\\left(", "("), ("\\right)", ")"), ("\\text{log}", "\\log"),
                     ("{log}", "\\log"), ("\\log_{2}", "LOG"), ("$", ""), ("**", "")):
        s = s.replace(old, new)
    return re.sub(r"\s+", "", s.replace("\\left", "").replace("\\right", ""))


def name_of(cell):
    """A column name without the markup of its subscripts."""
    return re.sub(r"[_{}$\\*]", "", norm(cell))


def value(cell):
    """The Lean list of a cell of Tables -1A to -2A."""
    s = norm(cell)
    if s == "N/A":
        return "[]"
    if re.fullmatch(r"\d", s):
        return f"[{s}]"
    pair = "[ceilLog2 (p.n1 * p.o1), ceilLog2 (p.n2 * p.o2)]"
    if s == "(⌈log2N1O1⌉,⌈log2N2O2⌉)":
        return pair
    if s == "⌈log2(O1O2)⌉":
        return "[ceilLog2 (p.o1 * p.o2)]"
    if s == "⌈log2(N1N2)⌉":
        return "[ceilLog2 (p.n1 * p.n2)]"
    m = re.fullmatch(r"\\lceilLOG\(?\\begin\{(?:pmatrix|array\}\{r)\}N_\{1\}N_\{2\}\\\\(\d)"
                     r"\\end\{(?:pmatrix|array)\}\)?\\rceil", s)
    if m:
        return f"[ceilLog2 (comb (p.n1 * p.n2) {m[1]})]"
    if s == ("Ifi1,3=0,(⌈log2N1⌉,⌈log2N2O2⌉);Ifi1,3=1,(⌈log2N1O1⌉,⌈log2N2⌉)."):
        return "r19Extra p i13"
    raise AssertionError(f"unknown cell {s!r}")


def ranks_of(label):
    """The ranks of a row label `Rank=2,3or4with...`."""
    m = re.match(r"Rank=(\d(?:(?:,|or)\d)*)", label)
    assert m, label
    return [int(x) for x in re.findall(r"\d", m[1])]


def is_rank(row):
    return norm(row[0][1]).startswith("Rank=")


class Table:
    """Collect the theorems of one table."""

    prefix = "t"

    def __init__(self, name, out, ids, ends, totals):
        self.name, self.out, self.ids, self.ends, self.totals = name, out, ids, ends, totals
        self.counter = 0

    def cell_ids(self, cell):
        line = cell[0]
        return [i for no in range(line, self.ends[line]) for i in g.line_ids(self.ids, no)]

    def emit(self, items, doc, binders="", hyps="", proof=None):
        """`items`: (statement, proof term, ids) per check. Checks of the same cell (same ids)
        stay together, so that the declaration that carries a link states the cell for every
        rank and codebook mode of its row."""
        merged = {}
        for n, (statement, term, ids) in enumerate(items):
            key = tuple(dict.fromkeys(ids)) or n
            merged.setdefault(key, []).append((statement, term))
        groups, cur, cur_ids = [], [], []
        for key, pairs in merged.items():
            ids = list(key) if isinstance(key, tuple) else []
            for piece in [ids[i:i + 4] for i in range(0, len(ids), 4)] or [[]]:
                if cur and len(cur_ids) + len(piece) > 4:
                    groups.append((cur, cur_ids))
                    cur, cur_ids = [], []
                cur += [pair for pair in pairs if pair not in cur]
                cur_ids = cur_ids + piece
        if cur:
            groups.append((cur, cur_ids))
        for checks, ids in groups:
            if not ids:
                continue
            statement = " ∧\n      ".join(s for s, _ in checks)
            used = [b for b in re.findall(r"\(([^()]*(?:\([^()]*\))?[^()]*) : ([^()]+)\)", binders)]
            text = statement + " " + hyps
            shown = []
            for names, kind in used:
                keep = [n for n in names.split() if re.search(rf"(?<![\w.]){n}(?!\w)", text)]
                if keep:
                    shown.append(f"({' '.join(keep)} : {kind})")
            head = " ".join(shown + ([hyps] if hyps else []))
            terms = [t for _, t in checks]
            body = terms[0] if len(terms) == 1 else "⟨" + ", ".join(terms) + "⟩"
            self.out.append(f"\n/-- Table {CLAUSE}-{self.name}, {doc}. -/\n{g.req_attr(ids)}"
                            f"theorem {self.prefix}{self.name}_{self.counter}{' ' if head else ''}{head} :\n"
                            f"    {statement} :=\n  {body}\n")
            self.counter += 1
            self.totals[1] += len(set(ids))
        self.totals[0] += len(items)


def table1(t, rows):
    """Table -1, whose columns are fields of `spPmiBits`."""
    data = [r for r in rows if is_rank(r)]
    assert len(data) == 12, len(data)
    # (ports hypothesis, N2 = 1) of each row, from the rendered table
    conditions = [(None, False), (None, True), ("p.ports = 4", True), ("4 < p.ports", False),
                  ("4 < p.ports", True), ("p.ports = 4", False),
                  ("p.ports = 8 ∨ p.ports = 12", False), ("16 ≤ p.ports", False),
                  (None, False), (None, False), (None, False), (None, False)]
    # the whole condition of each row label, as hypotheses
    labels = ["(_hp : 2 < p.ports) (_hn : 1 < p.n2)", "(_hp : 2 < p.ports)", None,
              "(_hn : 1 < p.n2)", None, None, None, None, None,
              "(_hp : p.n1 = 4 ∧ p.n2 = 1)", "(_hp : 2 < p.n1 ∧ p.n2 = 2)",
              "(_hp : (4 < p.n1 ∧ p.n2 = 1) ∨ (p.n1 = 2 ∧ p.n2 = 2) ∨ (2 < p.n1 ∧ 2 < p.n2))"]
    for row, (ports, n2), extra in zip(data, conditions, labels):
        cells = [c for _, c in row]
        label, values = norm(cells[0]), [norm(c) for c in cells[1:]]
        ranks = ranks_of(label)
        items, hyps = [], []
        label_ids = t.cell_ids(row[0])
        for v in ranks:
            if v <= 2:
                assert len(values) == 5, (label, values)
                _pair1, pair2, i13, i2a, i2b = values
                if pair2.startswith("(\\lceil"):
                    assert n2 and "N_{1}O_{1}" in pair2 and pair2.endswith(",0)"), pair2
                    items.append((f"(spPmiBits p .mode2 {v}).i11 = ceilLog2 (p.n1 * p.o1 / 2)",
                                  "rfl", t.cell_ids(row[2])))
                    items.append((f"(spPmiBits p .mode2 {v}).i12 = 0",
                                  "by simp [spPmiBits, spBitsRank12, h2]", t.cell_ids(row[2])))
                    hyps.append("(h2 : p.n2 = 1)")
                if v == 1:
                    assert i13 == "N/A", (label, i13)
                    items.append(("(spPmiBits p m 1).i13 = 0", "sp_i13_rank1 p m",
                                  t.cell_ids(row[3])))
                else:
                    lemma = {"p.ports = 4": ("1", "sp_i13_rank2_four"),
                             "4 < p.ports": ("2", "sp_i13_rank2")}[ports]
                    assert i13 == lemma[0], (label, i13)
                    items.append((f"(spPmiBits p m 2).i13 = {i13}", f"{lemma[1]} p m h",
                                  t.cell_ids(row[3])))
                    hyps.append(f"(h : {ports})")
                for mode, k, x in (("mode1", 4, i2a), ("mode2", 5, i2b)):
                    items.append((f"(spPmiBits p .{mode} {v}).i2 = {x}", "rfl",
                                  t.cell_ids(row[k])))
                continue
            assert len(values) == 3, (label, values)
            _pair, i13, i2 = values
            i13 = "0" if i13 == "N/A" else i13
            if v <= 4:
                if ports == "p.ports = 4":
                    lemma, h = "sp_rank34_four", "h"
                else:
                    lemma = "sp_rank34"
                    h = {"p.ports = 8 ∨ p.ports = 12": "(by omega)",
                         "16 ≤ p.ports": "(by omega)"}[ports]
                hyps.append(f"(h : {ports})")
                call = f"{lemma} p m {v} (by decide) {h}"
            else:
                call = f"sp_rank58 p m {v} (by decide)"
            items.append((f"(spPmiBits p m {v}).i13 = {i13}", f"({call}).1", t.cell_ids(row[2])))
            items.append((f"(spPmiBits p m {v}).i2 = {i2}", f"({call}).2", t.cell_ids(row[3])))
        items = with_label(items, label_ids)
        if extra:
            hyps.insert(0, extra)
        hyp = " ".join(dict.fromkeys(hyps))
        t.emit(items, f"rank {' or '.join(map(str, ranks))}",
               "(p : Panel) (m : CodebookMode)", hyp)


def with_label(items, label_ids):
    """Attach the ids of the row label to every check of the first cell."""
    first = items[0][2]
    return [(s, t, label_ids + ids if ids == first else ids) for s, t, ids in items]


def header_of(rows, names, skip_blank):
    """The row of column names, checked against `names`."""
    for row in rows:
        found = [(c, name_of(c[1])) for c in row if name_of(c[1])]
        if found and found[0][1].startswith(("i1", "(i1")):
            want = [name_of(n) for n in names]
            if skip_blank:  # a name that the conversion loses (`i2` of Table -2)
                blank = [k for k, n in enumerate(want) if n == "i2"]
                want_found = [n for k, n in enumerate(want) if k not in blank]
            else:
                blank, want_found = [], want
            got = [n for _, n in found]
            if skip_blank:
                assert got[1:] == want_found, (got, want_found)
                found = found[1:]
            else:
                assert got == want_found, (got, want_found)
            index = [k for k in range(len(names)) if k not in blank]
            return list(zip(index, [c for c, _ in found]))
    raise AssertionError("no column names")


def column_table(t, rows, names, cases):
    """`cases(label)`: list of (model term, binders) per rank of the row."""
    for row in rows:
        if not is_rank(row):
            continue
        label = norm(row[0][1])
        cells = row[1:]
        items, binders = [], ""
        for term, binders in cases(label):
            assert len(cells) == len(names), (label, len(cells), len(names))
            for k, cell in enumerate(cells):
                items.append((f"({term})[{k}]? = some ({value(cell[1])})", "rfl",
                              t.cell_ids(cell)))
        items = with_label(items, t.cell_ids(row[0]))
        t.emit(items, f"rank {' or '.join(map(str, ranks_of(label)))}", binders)


def table2(t, rows):
    names = ["i1,3", "i1,4,1", "i1,4,2", "i1,4,3", "i2", "i2,0", "i2,1", "i2,2"]
    header_of(rows, names, skip_blank=True)
    seen = 0
    for row in rows:
        if not is_rank(row):
            continue
        label = norm(row[0][1])
        m = re.search(r"N_g=(\d)|Ng=(\d)", label.replace("{", "").replace("}", ""))
        ng = int(m[1] or m[2])
        mode = int(re.search(r"codebookMode=(\d)", label)[1])
        ranks = ranks_of(label)
        # `N1 N2 = 2` for the rows of rank 2 alone and of rank 3 or 4, `> 2` for ranks 2 to 4.
        # Rank 1 has no condition on `N1 N2`: both cases are stated.
        twos = ["true", "false"] if ranks == [1] else ["false" if ranks == [2, 3, 4] else "true"]
        cells = row[1:]
        assert len(cells) == 1 + len(names), (label, len(cells))
        items = [(f"(mpColumns {ng} {two} .mode{mode} {v})[{k}]? = some ({value(cell[1])})",
                  "rfl", t.cell_ids(cell))
                 for v in ranks for two in twos for k, cell in enumerate(cells[1:])]
        items = with_label(items, t.cell_ids(row[0]))
        t.emit(items, f"Ng = {ng}, codebookMode {mode}, rank {' or '.join(map(str, ranks))}")
        seen += 1
    assert seen == 12, seen


def main():
    lines, sents = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, sents)
    out = ["/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
           "import FiveGLean.TS38212.CsiTypeIColumns\n\n"
           "/-!\n# TS 38.212 Type I PMI width tables, cell by cell (generated)\n\n"
           "Generated by `tools/gen_ts38212_type1_cells.py` from Tables 6.3.1.1.2-1, -1A, -1B,\n"
           "-2 and -2A. Each theorem states that printed cells are the values of the model. Do\n"
           "not edit.\n-/\n\n"
           "namespace FiveGLean.TS38212.Csi\n\nopen FiveGLean.TS38214.Csi\n"]
    totals, seen = [0, 0], []
    for ident, _title, _at, rows in g.tables(lines):
        name = ident.split("-", 1)[1]
        if ident.split("-")[0] != CLAUSE or name not in ("1", "1A", "1B", "2", "2A"):
            continue
        starts = sorted(line for row in rows for line, _ in row)
        end = max(starts)
        while "</tr>" not in lines[end]:
            end += 1
        t = Table(name, out, ids, {a: b for a, b in zip(starts, starts[1:] + [end + 1])}, totals)
        if name == "1":
            header = [(c, name_of(c[1])) for row in rows for c in row
                      if name_of(c[1]) == "(i1,1,i1,2)"]
            assert len(header) == 1
            table1(t, rows)
        elif name == "1A":
            column_table(t, rows, range(6),
                         lambda label: [(f"r19ModeA p {v} i13", "(p : Panel) (i13 : Nat)")
                                        for v in ranks_of(label)])
        elif name == "1B":
            column_table(t, rows, range(10),
                         lambda label: [(f"r19ModeB p {v}", "(p : Panel)") for v in ranks_of(label)])
        elif name == "2":
            table2(t, rows)
        else:
            names = ["(i1,1,1,i1,2,1)", "i1,3,1", "(i1,1,2,i1,2,2)", "i1,3,2",
                     "(i1,1,3,i1,2,3)", "i1,3,3", "(i1,1,4,i1,2,4)", "i1,3,4", "i1,4,1", "i1,4,2",
                     "i1,4,3", "i2,1", "i2,2", "i2,3", "i2,4"]
            header_of(rows, names, skip_blank=False)

            def cases(label):
                ng = int(re.search(r"Ng=(\d)", re.sub(r"[_{}]", "", label))[1])
                return [(f"mpR19Bits p {ng} {v}", "(p : Panel)") for v in ranks_of(label)]
            column_table(t, rows, names, cases)
        seen.append(name)
    assert seen == ["1", "1A", "1B", "2", "2A"], seen
    out.append("\nend FiveGLean.TS38212.Csi\n")
    OUT.write_text("".join(out), encoding="utf-8")
    print("cells", totals[0], "requirements", totals[1])


if __name__ == "__main__":
    main()
