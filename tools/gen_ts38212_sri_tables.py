#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/SriTableRows.lean: the SRI indication tables of TS 38.212 clause
7.3.1.1.2 for non-codebook based PUSCH, as checks of `Sri.sriTable` and `Sri.combos` row by row.

    python3 -I tools/gen_ts38212_sri_tables.py

Needs raw/38/38212 and the CI build/requirements.json. An unknown cell stops the generation.
Ellipsis cells, header rows and notes are not checked; a row with no other cell is not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

CLAUSE = "7.3.1.1.2"
# (table, N_SRS) whose reserved range ends beyond the width of the field: finding F38212-7.
WIDE_RESERVED = {("30B", 7)}
OUT = Path("FiveGLean/TS38212/SriTableRows.lean")
TITLE = re.compile(r"Table 7\.3\.1\.1\.2-((?:28|29|30|31)[A-Z]?(?:-1)?):")


def split_row(line):
    return [c.strip() for c in re.split(r"(?<!\\)\|", line.strip().strip("|"))]


def combination_tables(lines):
    """Yield (name, title, rows) for the tables "SRI combinations", rows being (line numbers,
    cells). pandoc splits the first cell of a data row into a ```` ``` math ```` block, so that a
    row is the lines "|", "``` math", the formula and "``` | value | ... |"."""
    for i, line in enumerate(lines):
        m = TITLE.match(line.strip())
        if not m or not m[1].endswith("-1"):
            continue
        j = i + 1
        while not lines[j].startswith("|"):
            j += 1
        rows = [(range(j, j + 1), split_row(lines[j]))]
        j += 2
        while lines[j].startswith("|"):
            assert lines[j].strip() == "|" and lines[j + 1] == "``` math", (m[1], j)
            k = j + 2
            while not lines[k].startswith("```"):
                k += 1
            cell = "$$" + "".join(lines[j + 2:k]) + "$$"
            values = split_row(lines[k][3:].strip())
            rows.append((range(j, k + 1), [cell] + values))
            j = k + 1
        yield m[1], line.strip(), rows


def sri_tables(lines, ids):
    """Yield (name, title, header, [(cells, requirement ids)]) for each SRI table."""
    for ident, title, _at, rows in g.tables(lines):
        m = re.fullmatch(r"7\.3\.1\.1\.2-((?:28|29|30|31)[A-Z]?)", ident)
        if m:
            yield m[1], title, [c for _, c in rows[0]], [
                ([c for _, c in r], g.row_ids(ids, r)) for r in rows[1:]]
    for name, title, rows in combination_tables(lines):
        yield name, title, rows[0][1], [
            (cells, [i for no in span for i in g.line_ids(ids, no)]) for span, cells in rows[1:]]


def nat_list(value):
    return "[" + ", ".join(value.split(",")) + "]"


def placeholder(cell):
    """(number of layers, combination index) of a cell naming s^B_0, ..., s^B_{v-1}."""
    terms = (re.findall(r"s_\{(\d+)\}\^\{(\d+)\}", cell)
             or re.findall(r"s (\d+) (\d+)", cell))
    assert terms and [int(t[0]) for t in terms] == list(range(len(terms))), cell
    assert len({t[1] for t in terms}) == 1, cell
    return len(terms), int(terms[0][1])


def combination_checks(header, cells):
    """Checks of a row of a table "SRI combinations for v layers"."""
    layers, index = placeholder(cells[0])
    out = []
    for head, value in zip(header[1:], cells[1:]):
        n = int(re.search(r"=(\d+)", head.replace(" ", ""))[1])
        if value == "":
            out.append(f"(combos {n} {layers})[{index}]? == none")
        else:
            assert re.fullmatch(r"\d+(,\d+)*", value), value
            out.append(f"(combos {n} {layers})[{index}]? == some {nat_list(value)}")
    return out


def indication_checks(name, header, cells, lmax, second):
    """Checks of a row of an SRI indication table: (bit field index, value) per N_SRS."""
    out = []
    for k in range(0, len(cells), 2):
        index, value = cells[k], cells[k + 1]
        n = int(re.search(r"=(\d+)", header[k + 1].replace(" ", ""))[1])
        if value in ("", "...", "\u2026"):
            continue
        reserved = re.fullmatch(r"(?:(\d) layers?: )?reserved", value)
        if reserved:
            bounds = [int(x) for x in re.split("-", index)]
            lo, hi = bounds[0], bounds[-1]
            if second:
                out.append(f"(combos {n} {reserved[1]}).length == {lo} && "
                           f"{hi + 1} == 2 ^ sri2Bits {n} {lmax}")
            else:
                assert reserved[1] is None, value
                end = "<" if (name, n) in WIDE_RESERVED else "=="
                out.append(f"(sriTable {n} {lmax}).length == {lo} && "
                           f"decide (2 ^ sriBits {n} {lmax} {end} {hi + 1})")
        elif value.startswith(("$", "s ")):
            assert not second, value
            layers, b = placeholder(value)
            out.append(f"(sriTable {n} {lmax})[{int(index)}]? == (combos {n} {layers})[{b}]? && "
                       f"{b} < (combos {n} {layers}).length")
        else:
            assert re.fullmatch(r"\d+(,\d+)*", value), value
            table = f"(combos {n} {len(value.split(','))})" if second else f"(sriTable {n} {lmax})"
            out.append(f"{table}[{int(index)}]? == some {nat_list(value)}")
    return out


def main():
    lines, sents = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, sents)
    lines = [g.plain_tex(line) for line in lines]
    out = ["/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
           "import FiveGLean.TS38212.SriIndication\n\n"
           "/-!\n# TS 38.212 SRI indication tables, row by row (generated)\n\n"
           "Generated by `tools/gen_ts38212_sri_tables.py` from Tables 7.3.1.1.2-28 to -31F. Each\n"
           "theorem checks at most four rows against `Sri.sriTable` and `Sri.combos`: set entries,\n"
           "where the reserved values start and that they end at the width of the field (except the\n"
           "range of finding F38212-7, which ends beyond it), and the combinations of the tables for\n"
           "`N_SRS > 4`. Do not edit.\n-/\n\n"
           "namespace FiveGLean.TS38212.Sri\n"]
    stats = []
    for name, title, header, rows in sri_tables(lines, ids):
        items = []
        for cells, row_ids in rows:
            if cells == header or cells[0].startswith("where ") or not any(cells):
                continue
            if name.endswith("-1"):
                checks = combination_checks(header, cells)
            else:
                lmax = int(re.search(r"L_\{(?:\\text\{)?\\?max\}?\}\s*=\s*(\d)", title)[1])
                second = title.strip().startswith("Second SRI")
                checks = indication_checks(name, header, cells, lmax, second)
            if checks:
                items.append((checks, row_ids))
        base = "table" + name.replace("-1", "C")
        linked = 0
        for k, (group, group_ids) in enumerate(g.chunks(items)):
            body = ",\n     ".join(c for checks in group for c in checks)
            linked += len(set(group_ids))
            out.append(f"\n/-- Table 7.3.1.1.2-{name}, row group {k}. -/\n"
                       f"{g.req_attr(group_ids)}theorem {base}_rows_{k} :\n"
                       f"    ([{body}] : List Bool).all id = true := by\n  decide +kernel\n")
        stats.append((name, len(items), sum(len(c) for c, _ in items), linked))
    out.append("\nend FiveGLean.TS38212.Sri\n")
    OUT.write_text("".join(out), encoding="utf-8")
    for s in stats:
        print("table %s: %d rows, %d cells checked, %d requirements" % s)
    print("total", *(sum(s[i] for s in stats) for i in (1, 2, 3)))


if __name__ == "__main__":
    main()
