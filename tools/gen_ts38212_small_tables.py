#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/SmallTableRows.lean: the printed cells of Tables 5.4.2.1-1,
6.3.2.1.3-1, 7.3.1.1.2-24, -36 and -37 of TS 38.212 as checks of `SmallTables.lean`.

    python3 -I tools/gen_ts38212_small_tables.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
Every sentence of a data cell must be of a form known here, otherwise the generation stops.
Column headings and notes are not checked and not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

OUT = Path("FiveGLean/TS38212/SmallTableRows.lean")


def flat(text):
    return re.sub(r"\s+", "", re.sub(r"<[^>]+>", "", g.plain_tex(text))).replace("$", "")


class Source:
    """The rows of one HTML table, with the sentences and requirement ids of each cell."""

    def __init__(self, clause, tid, cache):
        if clause not in cache:
            lines, st = g.stream(clause)
            cache[clause] = (lines, st, g.ids_by_line(clause, st))
        lines, st, ids = cache[clause]
        start = next(i for i, t in enumerate(lines) if t.strip().startswith(f"Table {tid}:"))
        i = next(i for i in range(start, len(lines)) if lines[i].strip().startswith("<table"))
        j = next(j for j in range(i, len(lines)) if lines[j].strip().endswith("</table>"))
        parser = g.Rows()
        parser.feed("\n".join(lines[i:j + 1]))
        starts = sorted({i + no for row in parser.rows for no, _ in row} | {j + 1})
        self.rows = []
        for row in parser.rows:
            cells = []
            for no, text in row:
                end = next(s for s in starts if s > i + no)
                sentences = []
                for n, sentence, _ in st:
                    if i + no <= n < end:
                        entry = ids.get(n, [])
                        k = next((k for k, (t, _) in enumerate(entry) if t == sentence), None)
                        rid = [entry.pop(k)[1]] if k is not None else []
                        sentences.append((sentence, rid))
                cells.append((flat(text), sentences))
            self.rows.append(cells)


def first_ids(sentences):
    return [r for _, rid in sentences for r in rid]


def lbrm(t):
    for label, value in (row for row in t.rows if len(row) == 2):
        m = re.fullmatch(r"Lessthan(\d+)|(\d+)to(\d+)|Largerthan(\d+)", label[0])
        if not m:
            continue
        v = value[0]
        hyps = (f"n < {m[1]} →" if m[1] else
                f"{m[2]} ≤ n → n ≤ {m[3]} →" if m[2] else f"{m[4]} < n →")
        yield (f"∀ n : Nat, {hyps} nPrbLbrm n = {v}",
               "by\n    intros\n    unfold nPrbLbrm\n    repeat' split\n    all_goals omega",
               first_ids(label[1]) + first_ids(value[1]), f"row {label[0]}")


COT = [
    (r"⌈log_?\{?2\}?C⌉ifbothhigherlayerparameterul-toDL-COT-SharingED-Thresholdandhigherlayer"
     r"parametercg-COT-SharingListareconfigured,.*infrequencyrange2-2,whereC.*",
     "∀ (c : CgUciConfig) (C : Nat), c.sharingList = some C →\n"
     "      (c.edThreshold || c.semiStatic || c.fr22) = true → cotBits c = ceilLog2 C",
     "by\n    intro c C h1 h2\n    simp [cotBits, h1, h2]"),
    (r"1ifhigherlayerparameterul-toDL-COT-SharingED-Thresholdisnotconfigured,andif.*"
     r"semiStaticChannelAccessConfigUEisnotconfigured,andif.*cg-COT-SharingOffsetis"
     r"configured;",
     "∀ c : CgUciConfig, c.edThreshold = false → c.semiStatic = false → c.sharingOffset = true →\n"
     "      (c.sharingList = none ∨ c.fr22 = false) → cotBits c = 1",
     "by\n    intro c h1 h2 h3 h4\n    unfold cotBits\n    split <;> rcases h4 with h4 | h4 <;> "
     "simp_all"),
    (r"0otherwise\.",
     "∀ c : CgUciConfig,\n"
     "      (c.sharingList = none ∨ (c.edThreshold || c.semiStatic || c.fr22) = false) →\n"
     "      ¬(c.edThreshold = false ∧ c.semiStatic = false ∧ c.sharingOffset = true) →\n"
     "      cotBits c = 0",
     "by\n    intro c h1 h2\n    cases hl : c.sharingList <;> cases he : c.edThreshold <;>\n"
     "      cases hs : c.semiStatic <;> cases hf : c.fr22 <;> cases ho : c.sharingOffset <;>\n"
     "      simp_all [cotBits]"),
]


def cg_uci(t):
    for row in t.rows:
        if len(row) != 2 or row[0][0] in ("Field", "Bitwidth"):
            continue
        (label, ls), (cell, cs) = row
        ids = first_ids(ls)
        if label == "HARQprocessnumber":
            assert re.fullmatch(r"5ifnrofHARQ-Processes-v1700inConfiguredGrantConfigis"
                                r"configured;4otherwise\.", cell), cell
            yield ("∀ c : CgUciConfig, harqBits c = if c.harq32 then 5 else 4", "fun _ => rfl",
                   ids + first_ids(cs), "row HARQ process number")
        elif label in ("Redundancyversion", "Newdataindicator"):
            name = "rvBits" if label.startswith("Red") else "ndiBits"
            yield (f"{name} = {int(cell)}", "rfl", ids + first_ids(cs), f"row {name}")
        else:
            assert label.startswith("ChannelOccupancyTime"), label
            for sentence, rid in cs:
                s = flat(sentence)
                if s.startswith("IfaUEindicatesCOTsharing"):
                    continue  # a rule for the UE, not a width
                found = next(((st, pf) for p, st, pf in COT if re.fullmatch(p, s)), None)
                assert found, s
                yield (*found, ids + rid, "row COT sharing information")
                ids = []


def srs_request(t):
    for row in t.rows:
        if len(row) != 3 or not re.fullmatch(r"[01]{2}", row[0][0]):
            continue
        v = int(row[0][0], 2)
        for column, (_, sentences) in enumerate(row[1:]):
            # column 0: every format but 2_3 typeA; column 1: DCI format 2_3 with typeA
            if column == 0:
                binders = "∀ (α : Type) (triggers : α → List Nat) (sets : List α),\n      "
                call = f"triggeredSets triggers sets {v}"
                selected = f"(triggers s).contains {v}"
                proof = "fun _ _ _ => rfl"
            else:
                binders = ("∀ (α : Type) (antennaSwitching aperiodic : α → Bool) "
                           "(cellSet : α → Nat)\n      (sets : List α), ")
                call = f"triggeredCellSet antennaSwitching aperiodic cellSet sets {v}"
                selected = f"antennaSwitching s && aperiodic s && cellSet s == {v}"
                proof = "fun _ _ _ _ _ => rfl"
            for sentence, rid in sentences:
                s = flat(sentence)
                if s == "NoaperiodicSRSresourcesettriggered":
                    assert v == 0
                    statement = f"{binders}{call} = []"
                else:
                    pattern = (r".*aperiodicSRS-ResourceTrigger(?:List)?setto(\d)"
                               r"(?:whentriggeredbyDCIformats.*)?" if column == 0 else
                               r".*'antennaSwitching'.*fora(\d)(?:st|nd|rd)setof"
                               r"servingcellsconfiguredbyhigherlayers")
                    m = re.fullmatch(pattern, s)
                    assert m and int(m[1]) == v, (v, s)
                    statement = f"{binders}{call} =\n      sets.filter fun s => {selected}"
                if column == 0 and "SRS-PosResourceSet" in s:
                    # Positioning sets: only for the DCI formats that the sentence lists.
                    assert s.replace("\\", "").endswith(
                        "whentriggeredbyDCIformats0_1,0_2,0_3,1_1,1_2and1_3"), s
                    yield (POS.format(v=v), POS_PROOF, rid, f"value {row[0][0]}, column 2")
                    continue
                yield (statement, proof, rid, f"value {row[0][0]}, column {column + 2}")


POS = ("∀ (α : Type) (triggers : α → List Nat) (sets : List α),\n"
       "      (∀ format, format ≠ SrsDciFormat.f2_3 →\n"
       "        triggeredPosSets format triggers sets {v} =\n"
       "          sets.filter fun s => (triggers s).contains {v}) ∧\n"
       "      triggeredPosSets .f2_3 triggers sets {v} = []")
POS_PROOF = ("fun _ _ _ => ⟨fun _ h => by unfold triggeredPosSets; rw [ite_eq_right h]; rfl, rfl⟩")


def set_indication(t):
    for row in t.rows:
        if len(row) != 2 or not re.fullmatch(r"\d", row[0][0]):
            continue
        v = int(row[0][0])
        for sentence, rid in row[1][1]:
            s = flat(sentence)
            # rows 0 to 2 hold with and without a multipanel scheme, row 3 only without one
            binder, m_arg, proof = (("∀ multipanel : Bool,\n      ", "multipanel", "fun _ => rfl")
                                    if v < 3 else ("", "false", "rfl"))
            get = f"{binder}(setIndication {m_arg} {v}).map"
            if m := re.fullmatch(r"SRSresourceindicatorfieldandPrecodinginformationandnumberof"
                                 r"layersfieldareassociatedwiththe(first|second)SRSresourceset;",
                                 s):
                out = f"{get} (·.first) = some {1 if m[1] == 'first' else 2}"
            elif s == ("SecondSRSresourceindicatorfieldandSecondPrecodinginformationfieldare"
                       "reserved;"):
                out = f"{get} (·.second) = some none"
            elif s == ("SecondSRSresourceindicatorfieldandSecondPrecodinginformationfieldare"
                       "associatedwiththesecondSRSresourceset;"):
                out = f"{get} (·.second) = some (some 2)"
            elif m := re.fullmatch(r"IftherearetwoindicatedjointULTCIstates,the(first|second)"
                                   r"indicatedjointULTCIstateisappliedtothecorrespondingPUSCH"
                                   r"transmissionoccasions\.", s.replace("joint/UL", "jointUL")):
                out = (f"{binder}appliedTci true {m_arg} {v} = "
                       f"some [{1 if m[1] == 'first' else 2}]")
            elif re.fullmatch(r"IftherearetwoindicatedjointULTCIstates,thefirst.*first"
                              r"SRSresourceset,andthesecond.*secondSRSresourceset\.",
                              s.replace("joint/UL", "jointUL")):
                out = f"{binder}occasionTci true {m_arg} {v} = some [(1, 1), (2, 2)]"
            elif re.fullmatch(r"IfmultipanelSchemeSDMormultipanelSchemeSFNisconfigured,thisrow"
                              r"isreserved\.", s):
                assert v == 3
                out, proof = f"setIndication true {v} = none", "rfl"
            else:
                raise AssertionError(s)
            yield (out, proof, rid, f"value {v}")


def slot_offset(t):
    for row in t.rows:
        if len(row) != 6 or not re.fullmatch(r"\d?", row[0][0]):
            continue
        for k, column in ((2, 0), (3, 2), (4, 4)):
            index, (cell, sentences) = row[column], row[column + 1]
            if not index[0]:
                assert not cell
                continue
            v = int(index[0])
            for sentence, rid in sentences:
                s = flat(sentence)
                if s == "Reserved":
                    out, proof = f"slotOffsetEntry {k} {v} = none", "rfl"
                elif s == "0,otherwise":
                    out, proof = f"slotOffset none {k} {v} = some 0", "rfl"
                else:
                    m = re.fullmatch(r"The(\d)(?:st|nd|rd|th)entryinavailableSlotOffsetList,if"
                                     r"configuredfortheaperiodicSRSresourceset;", s)
                    assert m and int(m[1]) == v + 1, (v, s)
                    out = (f"∀ (entries : List Nat) (x : Nat), entries[{v}]? = some x →\n"
                           f"      slotOffset (some entries) {k} {v} = some x")
                    proof = "by\n    intro entries x h\n    simp [slotOffset, slotOffsetEntry, h]"
                yield (out, proof, rid, f"K={k}, value {v}")


TABLES = [("5.4.2.1", "5.4.2.1-1", "lbrm", lbrm), ("6.3.2.1.3", "6.3.2.1.3-1", "cg", cg_uci),
          ("7.3.1.1.2", "7.3.1.1.2-24", "srs", srs_request),
          ("7.3.1.1.2", "7.3.1.1.2-36", "set", set_indication),
          ("7.3.1.1.2", "7.3.1.1.2-37", "off", slot_offset)]


def main():
    out, linked, cache = [], set(), {}
    for clause, tid, prefix, rows in TABLES:
        number = 0
        for statement, proof, rid, doc in rows(Source(clause, tid, cache)):
            if not rid:
                continue
            for k in range(0, len(rid), 4):
                out.append(f"\n/-- Table {tid}, {doc}. -/\n{g.req_attr(rid[k:k + 4])}"
                           f"theorem {prefix}_{number} :\n    {statement} :=\n  {proof}\n")
                number += 1
            linked.update(rid)
        assert number, tid
        print(tid, number)
    header = ("import FiveGLean.TS38212.SmallTables\n\n"
              "/-!\n# TS 38.212: the cells of some small tables\n\n"
              "Generated by `tools/gen_ts38212_small_tables.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Small\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Small\n", encoding="utf-8")
    print(f"{len(linked)} requirements")


if __name__ == "__main__":
    main()
