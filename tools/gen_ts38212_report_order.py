#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiReportOrderRows.lean: the rows of the tables that order the CSI
reports in the UCI bit sequences (TS 38.212 Tables 6.3.1.1.2-12 to -14 and 6.3.2.1.2-6 and -7)
as checks of `CsiReportOrder.lean`.

    python3 -I tools/gen_ts38212_report_order.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
A sentence of a row that has an unexpected form stops the generation. Column headings, the bit
names and the notes are not checked and not linked.
"""
import itertools
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

OUT = Path("FiveGLean/TS38212/CsiReportOrderRows.lean")
TABLES = [("6.3.1.1.2", "12", "t"), ("6.3.1.1.2", "13", "t"), ("6.3.1.1.2", "14", "t"),
          ("6.3.2.1.2", "6", "u"), ("6.3.2.1.2", "7", "u")]
N = r"(1|2|n)"
# (pattern of the first sentence of a row, kind of segment)
ROWS = [(rf"CSI report #{N}$", "whole"),
        (rf"CSI report #{N} if CSI report #\1 is not of two parts, or$", "whole13"),
        (rf"CSI report #{N}, CSI part 1, if CSI report #\1 is of two parts,$", "part1"),
        (rf"CSI part 1 of CSI report #{N} as in Table [\d./A-Z -]+ or Table [\d./A-Z -]+$",
         "either"),
        (rf"CSI report #{N}, CSI part 2 wideband, as in Table [\d./A-Z-]+,?$", "wideband"),
        (rf"CSI report #{N}, CSI part 2 subband, as in Table [\d./A-Z-]+,?$", "subband")]
# Sentences that continue a row: the kinds they may follow.
CONTINUE = [(r"as in Table [\d./A-Z-]+$", {"whole", "part1"}, None),
            (r"or CSI part 2 with group 0, as in Table [\d./A-Z-]+,$", {"wideband"}, None),
            (r"or CSI part 2 with group 1 and 2, as in Table [\d./A-Z-]+,$", {"subband"}, None),
            (rf"if CSI part 2 exists for CSI report #{N}$", {"wideband", "subband"}, 1)]
OTHER = re.compile(r"Table |with(out)? two-part|UCI bit sequence|CSI report number|\$\$|a\{|"
                   r"text\{|end\{|CSI part 2 wideband(s)? of all|CSI sub-report #1|where |"
                   r"If at least|The CSI fields|The most significant|If the length|"
                   r"The bitwidth for")


def statement(kind, k):
    """The statement and proof of the row of report `#k`."""
    if kind == "whole":
        if k == "n":
            return ("∀ (n : Nat), 0 < n → (onePartSequence n)[n - 1]? = some (.whole (n - 1 + 1))",
                    "fun n h => onePart_get n (n - 1) (by omega)")
        i = int(k) - 1
        return (f"∀ (n : Nat), {i} < n → (onePartSequence n)[{i}]? = some (.whole {k})",
                f"fun n h => onePart_get n {i} h")
    index = "r.length - 1" if k == "n" else str(int(k) - 1)
    number = "(r.length - 1 + 1)" if k == "n" else k
    if kind == "either":
        # The second alternative table is the one of a report that is not of two parts, whose
        # whole content is then its CSI part 1.
        bound = "0 < r.length" if k == "n" else f"{index} < r.length"
        proof = ("fun r h => first_get r _ (by omega)" if k == "n"
                 else "fun r h => first_get r _ h")
        return (f"∀ (r : List Bool), {bound} →\n"
                f"      (firstSequence r)[{index}]? =\n"
                f"        some (if r[{index}]? = some true\n"
                f"          then .part1 {number} else .whole {number})",
                proof)
    if kind in ("whole13", "part1"):
        flag, segment, lemma = (("false", "whole", "first_whole") if kind == "whole13"
                                else ("true", "part1", "first_part1"))
        return (f"∀ (r : List Bool), r[{index}]? = some {flag} →\n"
                f"      (firstSequence r)[{index}]? = some (.{segment} {number})",
                f"fun r h => {lemma} r _ h")
    # The position of a part 2 segment: the number of lower-numbered reports that have a part 2,
    # after the wideband segments of all reports for a subband segment.
    k_index = {"1": "0", "2": "1", "n": "(r.length - 1)"}[k]
    rank = f"(withPart2 (r.take {k_index})).length" if k != "1" else "0"
    if kind == "wideband":
        segment, at, lemma = "part2Wideband", rank, "wideband_position"
    else:
        segment, lemma = "part2Subband", "subband_position"
        at = "(withPart2 r).length" + (f" + {rank}" if k != "1" else "")
    return (f"∀ (r : List Bool), r[{index}]? = some true →\n"
            f"      (secondSequence r)[{at}]? =\n        some (.{segment} {number})",
            f"fun r h => {lemma} r _ h")


def group_statement(kind, k):
    """The statement and proof for the groups of CSI part 2 of report `#k`."""
    index = "r.length - 1" if k == "n" else str(int(k) - 1)
    number = "(r.length - 1 + 1)" if k == "n" else k
    k_index = {"1": "0", "2": "1", "n": "(r.length - 1)"}[k]
    rank = f"(withPart2 (r.take {k_index})).length" if k != "1" else "0"
    if kind == "wideband":
        content, at, lemma = "group0", rank, "group0_position"
    else:
        content, lemma = "groups1And2", "groups_position"
        at = "(withPart2 r).length" + (f" + {rank}" if k != "1" else "")
    return (f"∀ (grouped : Nat → Bool) (r : List Bool), r[{index}]? = some true →\n"
            f"      grouped {number} = true →\n"
            f"      (secondContents grouped r)[{at}]? =\n        some (.{content}, {number})",
            f"fun grouped r h hg => {lemma} grouped r _ h hg")


def main():
    out, linked = [], set()
    cache = {}
    for clause, suffix, prefix in TABLES:
        tid = f"{clause}-{suffix}"
        if clause not in cache:
            lines, st = g.stream(clause)
            title, t_of = None, {}
            for i, line in enumerate(lines):
                m = re.match(r"Table (\d[\d.]*-\d+[A-Z]*(?:-\d+)?)", line.strip())
                if m:
                    title = m[1]
                t_of[i] = title
            cache[clause] = (st, t_of, g.ids_by_line(clause, st))
        st, t_of, ids = cache[clause]
        rows = []  # (kind, report, ids)
        for no, text, _ in st:
            if t_of.get(no) != tid:
                continue
            entry = ids.get(no, [])
            found = next((i for i, (t, _) in enumerate(entry) if t == text), None)
            rid = [entry.pop(found)[1]] if found is not None else []
            first = next(((kind, m) for p, kind in ROWS if (m := re.match(p, text))), None)
            if first:
                rows.append((first[0], first[1][1], rid, []))
                continue
            for pattern, kinds, group in CONTINUE:
                m = re.match(pattern, text)
                if m:
                    kind, report, sofar, grouped = rows[-1]
                    assert {kind, kind.rstrip("13")} & kinds or kind == "whole13", (tid, text)
                    assert group is None or m[group] == report, (tid, text)
                    # A bare reference to a table is not a requirement.
                    # A sentence about groups states where the groups of CSI part 2 go.
                    if pattern.startswith("or CSI part 2 with group"):
                        grouped += rid
                    elif not pattern.startswith("as in"):
                        sofar += rid
                    break
            else:
                assert OTHER.match(text), (tid, text)
        reports = [k for k, _ in itertools.groupby(r[1] for r in rows)]
        assert reports == ["1", "2", "n"] * (len(reports) // 3), (tid, rows)
        for number, (kind, report, rid, grouped) in enumerate(rows):
            head, proof = statement(kind, report)
            name = {"whole": "a report", "whole13": "a one-part report", "part1": "CSI part 1",
                    "either": "CSI part 1, or the report that is not of two parts",
                    "wideband": "CSI part 2 wideband", "subband": "CSI part 2 subband"}[kind]
            out.append(f"\n/-- Table {tid}, {name}, CSI report #{report}. -/\n{g.req_attr(rid)}"
                       f"theorem {prefix}{suffix}_{number} :\n    {head} :=\n  {proof}\n")
            linked.update(rid)
            if grouped:
                head, proof = group_statement(kind, report)
                name = {"wideband": "group 0", "subband": "groups 1 and 2"}[kind]
                out.append(f"\n/-- Table {tid}, CSI part 2 {name}, CSI report #{report}. -/\n"
                           f"{g.req_attr(grouped)}"
                           f"theorem {prefix}{suffix}_{number}_group :\n    {head} :=\n"
                           f"  {proof}\n")
                linked.update(grouped)
    header = ("import FiveGLean.TS38212.CsiReportOrder\n\n"
              "/-!\n# TS 38.212: the rows of the CSI report order tables\n\n"
              "Generated by `tools/gen_ts38212_report_order.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Csi.Order\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Csi.Order\n", encoding="utf-8")
    print(f"{len(out)} rows, {len(linked)} requirements")


if __name__ == "__main__":
    main()
