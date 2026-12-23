#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/PriorityGroupRows.lean: the rows of the priority group tables of CSI
part 2 (TS 38.212 Tables 6.3.2.1.2-5A, -5B, -5E, -5F, -5G and -5J) as checks of
`PriorityGroups.lean`.

    python3 -I tools/gen_ts38212_priority_groups.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
Every row sentence must match the template of its table exactly, once the TeX sizing commands,
spaces and brackets are removed; a sentence that does not match stops the generation.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

CLAUSE = "6.3.2.1.2"
OUT = Path("FiveGLean/TS38212/PriorityGroupRows.lean")
# table suffix -> (variant, cited table, indices sent whole in group 1, extra after i2,5, bitmap)
TABLES = {
    "5A": ("r16", "Tables6.3.2.1.2-1A/2A", "i2,3L,i1,5,i1,6L", "", "ν2LMυ"),
    "5B": ("r17", "Table6.3.2.1.2-2B/2D", "i2,3L", "", "νK1M"),
    "5E": ("cjt", "Table6.3.2.1.2-1B", "i2,3L,i1,5,i1,6L,i1,9,and", "", "nu2sumn=1^N0LsigmanMυ"),
    "5F": ("doppler", "Table6.3.2.1.2-1C", "i2,3L,i1,5,i1,6L,i1,10L,and", "", "ν2LMυQ"),
    "5G": ("cjtPortSelection", "Table6.3.2.1.2-2C", "i2,3L", ",i1,9", "nusumn=1^N0K1,sigmanM"),
    "5J": ("r16", "Tables6.3.2.1.2-1A", "i2,3L,i1,5,i1,6L", "", "ν2LMυ"),
}
LEADING = {"r16": ["i23", "i15", "i16"], "r17": ["i23"], "cjt": ["i23", "i15", "i16", "i19"],
           "doppler": ["i23", "i15", "i16", "i110"], "cjtPortSelection": ["i23"]}
CRIS = {"thefirstCRIamongthenon-reportedM_RCRIs": (0, ".nonReported .first"),
        "theM_R-thCRIamongthenon-reportedM_RCRIs": (1, ".nonReported .last"),
        "thefirstreportedCRI": (2, ".reported .first"),
        "theM-M_R-threportedCRI": (3, ".reported .last")}
# The sentences in a table that are not rows of fields.
OTHER = re.compile(r"Table|codebookType|CSIreportnumber|CSIfields|CSIreport#n|…|NOTE")


def norm(text):
    s = g.plain_tex(text).replace("text{ }", "").replace("text{}", "").replace("nutext", "nu")
    s = re.sub(r"left|right|text|bullet|[\s(){}$]", "", s)
    s = s.replace("ldots", "...").replace("upsilon", "υ")
    s = s.replace("MR", "M_R").replace("lfloorK^NZ/2rfloor", "⌊KNZ/2⌋")
    return s.replace(",l:l=1,...,υ", "L")


def templates(suffix):
    """The three PMI sentences of a table, without the CRI phrase."""
    _, table, leading, extra, bitmap = TABLES[suffix]
    lead = f"ThefollowingPMIfieldsX2{{cri}},fromto,asin{table}:{leading}"
    count1 = "max0,lceilfracK^NZ2rceil-υtimes"
    count2 = "minK^NZ-v,lfloorfracK^NZ2rfloortimes"
    tail = ",indecreasingorderofpriority"
    pats = {
        "1a": re.escape(lead + ("" if leading.endswith("and") else
                                "and" if "i1,6L" in leading else "")
                        + count1 + "3highestprioritybitsof"),
        "1b": re.escape("i2,4L," + count1 + "4highestprioritybitsofi2,5L" + extra + "and"
                        + bitmap + "-⌊KNZ/2⌋highestprioritybitsofi1,7L" + tail),
        "2": re.escape(f"ThefollowingPMIfieldsX2{{cri}},fromto,asin{table}:" + count2
                       + "3lowestprioritybitsofi2,4L," + count2 + "4lowestprioritybitsofi2,5L"
                       + "and⌊KNZ/2⌋lowestprioritybitsofi1,7L" + tail),
    }
    # Some tables print the whole of group 1 as one sentence.
    pats["1"] = pats["1a"] + pats["1b"]
    # After "in decreasing order of priority" a sentence names the priority function and ends
    # with the conditions of the whole group, which are not modelled.
    return {k: p + ("" if k == "1a" else "(basedon.*)?") for k, p in pats.items()}


def in_row(layout, k, field):
    """The statement and proof of one row: `field` is at row `k` of `layout`."""
    return f"InRow {layout} {k} ({field})", "inRow rfl"


def main():
    lines, st = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, st)
    title, t_of = None, {}
    for i, line in enumerate(lines):
        m = re.match(r"Table (\d[\d.]*-\d+[A-Z]*)", line.strip())
        if m:
            title = m[1]
        t_of[i] = title
    out, linked = [], set()
    for suffix, (variant, *_) in TABLES.items():
        tid = f"{CLAUSE}-{suffix}"
        multi = suffix == "5J"
        pats = templates(suffix)
        rows, last_cri = [], None  # rows: (statement, proof, ids, description)
        for no, text, _ in st:
            if t_of.get(no) != tid:
                continue
            entry = ids.get(no, [])
            found = next((i for i, (t, _) in enumerate(entry) if t == text), None)
            rid = [entry.pop(found)[1]] if found is not None else []
            flat = norm(text)
            # The label of a group is a heading, not a requirement.
            if re.match(r"CSIpart2,group(\d)", flat):
                continue
            cri, key, parts = None, None, None
            if multi:
                for phrase, value in CRIS.items():
                    if "for" + phrase in flat:
                        cri, flat = value, flat.replace("for" + phrase, "{cri}")
                        break
            else:
                flat = flat.replace("ThefollowingPMIfieldsX2", "ThefollowingPMIfieldsX2{cri}")
            if re.match(r"PMIfieldsX1", flat):
                key, parts = 0, [in_row(f"(group0 .{variant})", 0, ".x1")]
            elif flat.startswith("Thesecondtime-domainwidebandCQI"):
                key, parts = 0, [in_row(f"(group0 .{variant})", 1, ".cqiSecondWideband")]
            elif flat.startswith("Thesecondtime-domainsubbanddifferentialCQI"):
                even = "alleven" in flat
                assert even or "allodd" in flat, text
                assert "withincreasingorderofsubbandnumber" in flat, text
                group, part, half, pos = (
                    (1, "cqiSecondSubbandEven", "even", len(LEADING[variant]) + 3) if even
                    else (2, "cqiSecondSubbandOdd", "odd", 3))
                key = group
                parts = [in_row(f"(group{group} .{variant} x)", pos, f".{part}"),
                         (f"TwoPart.InSubbandOrder .{half}", "TwoPart.inSubbandOrder _")]
            else:
                key = next((k for k, p in pats.items() if re.fullmatch(p, flat)), None)
                if key is None:
                    assert OTHER.match(flat), (tid, flat)
                    continue
                n = len(LEADING[variant])
                whole = [f".whole .{i}" for i in LEADING[variant]]
                first = whole + [".high .i24 (firstCount x) 3"]
                second = [".high .i25 (firstCount x) 4"]
                if variant == "cjtPortSelection":
                    second.append(".whole .i19")
                second.append(f".high .i17 (bitmapBits .{variant} x - x.knz / 2) 1")
                group = 2 if key == "2" else 1
                start, pieces = {
                    # A "1b" sentence starts with i2,4, the operand of the bits that "1a" counts.
                    "1a": (0, first), "1b": (n, first[-1:] + second), "1": (0, first + second),
                    "2": (0, [".low .i24 (secondCount x) 3", ".low .i25 (secondCount x) 4",
                              ".low .i17 (x.knz / 2) 1"])}[key]
                parts = []
                for offset, piece in enumerate(pieces):
                    parts.append(in_row(f"(group{group} .{variant} x)", start + offset, piece))
                    if piece.startswith((".high", ".low")):
                        parts.append((f"(Part{piece}).PriorityRule", "Part.priorityRule _"))
                key = group
            if multi:
                # The second sentence of a row does not repeat the CRI.
                cri = cri or last_cri
                last_cri = cri
                index = cri[0] if key == 0 else 4 + 2 * cri[0] + key - 1
                parts.insert(0, in_row("multiRows", index, f"({cri[1]}, {key})"))
            statement = " ∧\n      ".join(s for s, _ in parts)
            terms = ", ".join(t for _, t in parts)
            proof = f"⟨{terms}⟩" if len(parts) > 1 else terms
            rows.append((statement, proof, rid, f"group {key}"))
        assert {d for *_, d in rows} == {"group 0", "group 1", "group 2"}, (tid, rows)
        for number, (statement, proof, rid, doc) in enumerate(rows):
            binder = " (x : Sizes)" if " x" in statement else ""
            attr = g.req_attr(rid) if rid else ""
            out.append(f"\n/-- Table {tid}, {doc}. -/\n{attr}theorem t{suffix}_{number}{binder} :\n"
                       f"    {statement} :=\n  {proof}\n")
            linked.update(rid)
        print(suffix, len(rows), "rows")
    header = ("import FiveGLean.TS38212.PriorityGroups\n\n"
              "/-!\n# TS 38.212: the rows of the priority group tables\n\n"
              "Generated by `tools/gen_ts38212_priority_groups.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Csi.Groups\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Csi.Groups\n", encoding="utf-8")
    print(f"{len(linked)} requirements")


if __name__ == "__main__":
    main()
