#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiSingleReportRows.lean: the rows of Tables 6.3.2.1.2-3G to -3K
and -11 to -13 of TS 38.212 as checks of `CsiSingleReports.lean`.

    python3 -I tools/gen_ts38212_single_reports.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
Every row must be of a form known here, otherwise the generation stops. A field row is checked
at its position in the list of a report that has all its optional fields. Titles and column
headings are not linked.
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

CLAUSE = "6.3.2.1.2"
OUT = Path("FiveGLean/TS38212/CsiSingleReportRows.lean")


def flat(text):
    return re.sub(r"\s+", "", g.plain_tex(text)).replace("$", "").replace("\\", "")


def tables():
    """The sentences of each table, each with its requirement ids."""
    lines, st = g.stream(CLAUSE)
    ids = g.ids_by_line(CLAUSE, st)
    title, t_of = None, {}
    for i, line in enumerate(lines):
        m = re.match(r"Table (\d[\d.]*-\d+[A-Z]*)", line.strip())
        if m:
            title = m[1][len(CLAUSE) + 1:]
        t_of[i] = title
    out = {}
    for no, sentence, _ in st:
        entry = ids.get(no, [])
        k = next((k for k, (t, _) in enumerate(entry) if t == sentence), None)
        if k is None:
            continue
        rid = entry.pop(k)[1]
        out.setdefault(t_of.get(no), []).append((sentence, rid))
    return out


def field_rows(sentences):
    """The field rows of a mapping table: what follows the heading `CSI report #n`."""
    texts = [s for s, _ in sentences]
    start = next(i for i, s in enumerate(texts) if flat(s) == "CSIreport#n")
    return [(flat(s), rid) for s, rid in sentences[start + 1:]]


def entry(kind, index=0, sub=0):
    return f"⟨.{kind}, {index}, {sub}⟩"


def at(report, pos, e):
    return f"({report})[{pos}]? = some {e}"


VARS = "∀ (sets : List Nat) (refD refF : Nat),\n      "
CJTC_DDF = "cjtcDdF sets refD refF"
DD = [
    (r"TheindexofreferenceCSI-RSresourcesetfortrackingfordelayoffsetasinTable.*-11\.",
     VARS + at(CJTC_DDF, 0, entry("delayRefSet")),
     "fun _ _ _ => rfl", "delayRefSet"),
    (r"TheindexofreferenceCSI-RSresourcesetfortrackingforfrequencyoffsetasinTable.*-12\.",
     VARS + at(CJTC_DDF, 1, entry("freqRefSet")),
     "fun _ _ _ => rfl", "freqRefSet"),
    (r"ThedelayoffsetforeachCSI-RSresourceset.*orderedfromthelowesttohighest.*ID\.",
     VARS + f"(({CJTC_DDF}).drop 2).take (others sets refD).length =\n"
     "        (others sets refD).map fun s => ⟨.delayOffset, s, 0⟩",
     "cjtcDdF_delay", "delayOffset"),
    (r"Theinside/outsideCPindicatorforeachCSI-RSresourceset.*orderedfromthelowest.*ID\.",
     VARS + f"(({CJTC_DDF}).drop (2 + (others sets refD).length)).take\n"
     "        (others sets refD).length = (others sets refD).map fun s => ⟨.cpIndicator, s, 0⟩",
     "cjtcDdF_cp", "cpIndicator"),
    (r"ThefrequencyoffsetforeachCSI-RSresourceset.*orderedfromthelowesttohighest.*ID\.",
     VARS + f"({CJTC_DDF}).drop (2 + 2 * (others sets refD).length) =\n"
     "        (others sets refF).map fun s => ⟨.freqOffset, s, 0⟩",
     "cjtcDdF_freq", "freqOffset"),
]


def block(j):
    """The block of phase offsets of the `j`-th resource other than the reference."""
    return ("((cjtcP resources ref subbands).drop\n"
            f"        (1 + {j} * subbands.getD 1)).take (subbands.getD 1) = phaseBlock subbands r")


def cjtc_p(row):
    head = "∀ (resources : List Nat) (ref : Nat) (subbands : Option Nat)"
    if re.fullmatch(r"ThereferenceCSI-RSresourceindexasinTable.*-13\.", row):
        return (f"{head},\n      " + at("cjtcP resources ref subbands", 0, entry("refResource")),
                "fun _ _ _ => rfl")
    m = re.fullmatch(r"SubbandphaseoffsetsforCSI-RSresource#(\d|\(NTRP-1\))asinTable.*-13if"
                     r"subbandreportingisconfigured,withincreasingorderofsubbandnumber;"
                     r"otherwise,widebandphaseoffsetforCSI-RSresource#(\d|\(NTRP-1\))asin.*", row)
    assert m and m[1] == m[2], row
    if m[1].isdigit():
        return (f"{head}\n      (r : Nat), (others resources ref)[{m[1]}]? = some r →\n      "
                + block(int(m[1])),
                f"fun a b c r h => cjtcP_block a b c {m[1]} r h")
    # `#(N_TRP-1)`: the last block (AMB-3901).
    return (f"{head}\n      (r : Nat), (others resources ref)[(others resources ref).length - 1]?"
            f" = some r →\n      " + block("((others resources ref).length - 1)"),
            "fun a b c r h => cjtcP_block a b c _ r h")


def absent(e, report):
    return f"{e} ∉ {report}"


W = "(if c.withConfig then 1 else 0)"
EVENTS = {"1": "event1", "2": "event2", "7": "event7"}


def uei(rows):
    """Table -3I: the positions follow the order of the rows, for every report content; the
    three values for the indicated TCI state are alternatives at the last position."""
    for row, rid in rows:
        if m := re.fullmatch(r"CSIreportconfigurationindicatorasinTable.*-14,ifreported", row):
            e = entry("configIndicator")
            statement = (f"∀ c : UeiCfg,\n      (c.withConfig = true → {at('ueiReport c', 0, e)}) ∧\n"
                         f"      (c.withConfig = false → {absent(e, 'ueiReport c')})")
            proof = "fun c => ⟨uei_config c, uei_no_config c⟩"
        elif m := re.fullmatch(r"CRIorSSBRI#(\d)asinTable.*-14(,ifreported)?", row):
            j = int(m[1])
            e = entry("indicator", j)
            pos = f"{W} + {j - 1}" if j > 1 else W
            statement = f"∀ c : UeiCfg,\n      ({j} ≤ c.count → {at('ueiReport c', pos, e)})"
            proof = f"fun c => uei_indicator c {j} (by omega)"
            if m[2]:
                statement += f" ∧\n      (c.count < {j} → {absent(e, 'ueiReport c')})"
                proof = f"fun c => ⟨uei_indicator c {j} (by omega), uei_no_indicator c {j}⟩"
        elif re.fullmatch(r"RSRP#1asinTable.*-14", row):
            statement = ("∀ c : UeiCfg,\n      "
                         + at("ueiReport c", f"{W} + c.count", entry("rsrp", 1)))
            proof = "uei_rsrp"
        elif m := re.fullmatch(r"DifferentialRSRP#(\d)asinTable.*-14,ifreported", row):
            j = int(m[1])
            e = entry("diffRsrp", j)
            statement = (f"∀ c : UeiCfg,\n      ({j} ≤ c.count → "
                         f"{at('ueiReport c', f'{W} + c.count + {j - 1}', e)}) ∧\n"
                         f"      (c.count < {j} → {absent(e, 'ueiReport c')})")
            proof = f"fun c => ⟨uei_diffRsrp c {j} (by omega), uei_no_diffRsrp c {j}⟩"
        elif m := re.fullmatch(r"Conditionmetindicator#(\d)inTable.*-14,ifreported", row):
            j = int(m[1])
            e = entry("conditionMet", j)
            pos = f"{W} + 2 * c.count" + (f" + {j - 1}" if j > 1 else "")
            statement = (f"∀ c : UeiCfg,\n      (c.conditionIndicator = true → {j} ≤ c.count →\n"
                         f"        {at('ueiReport c', pos, e)}) ∧\n"
                         f"      (c.conditionIndicator = false ∨ c.count < {j} → "
                         f"{absent(e, 'ueiReport c')})")
            proof = (f"fun c => ⟨fun h => uei_conditionMet c {j} h (by omega), "
                     f"uei_no_conditionMet c {j}⟩")
        elif m := re.fullmatch(r"(RSRP|Differentatial\??RSRP)asinTable.*-14forthereferencesignal"
                               r"(intheindicatedTCIstate|withthevalueOfQhighestL1-RSRP).*"
                               r"issetto.event([127]).andi?f?currentBeamReportisconfigured;", row):
            diff, best, event = m[1] != "RSRP", m[2].startswith("with"), m[3]
            assert (diff, best) == (event != "1", event == "7"), row
            e = entry("diffRsrp" if diff else "rsrp", 0, 2 if best else 1)
            ev = EVENTS[event]
            statement = (f"∀ c : UeiCfg, c.event = .{ev} →\n"
                         f"      (c.currentBeamReport = true → (ueiReport c).getLast? = some {e}) ∧\n"
                         f"      (c.currentBeamReport = false → {absent(e, 'ueiReport c')})")
            proof = (f"fun c he => ⟨fun h => by rw [uei_current c h, he]; rfl,\n"
                     f"    uei_no_current c .{ev}⟩")
            measured = ("the best activated TCI state" if best else "the indicated TCI state")
            yield statement, proof, rid, f"the value for {measured}, event {event}"
            continue
        elif row == "ZeropaddingbitsOP,ifneeded":
            continue
        else:
            break
        yield statement, proof, rid, row.split("asin")[0].split("inTable")[0]


def cli(rows):
    for row, rid in rows:
        m = re.fullmatch(r"(MRI|SRS-RSRP|DifferentialSRS-RSRP)#(\d)asinTable.*-2E(,ifreported)?",
                         row)
        assert m, row
        j = int(m[2])
        kind, lemma = {"MRI": ("mri", "cli_mri"), "SRS-RSRP": ("srsRsrp", "cli_srsRsrp"),
                       "DifferentialSRS-RSRP": ("diffSrsRsrp", "cli_diffSrsRsrp")}[m[1]]
        e = entry(kind, j)
        if kind == "srsRsrp":
            assert j == 1 and not m[3], row
            yield ("∀ n : Nat, " + at("cliReport n", "n", e)), lemma, rid, f"{m[1]} #{j}"
            continue
        pos = str(j - 1) if kind == "mri" else f"n + {j - 1}"
        statement = f"∀ n : Nat,\n      ({j} ≤ n → {at('cliReport n', pos, e)})"
        proof = f"fun n => {lemma} n {j} (by omega)"
        if m[3]:
            statement += f" ∧\n      (n < {j} → {absent(e, 'cliReport n')})"
            proof = f"fun n => ⟨{lemma} n {j} (by omega), cli_no_{kind} n {j}⟩"
        yield statement, proof, rid, f"{m[1]} #{j}"


def pai(rows):
    for row, rid in rows:
        m = re.fullmatch(r"SGCS(?:_\{)?(1|2|υMax)\}?(?:_\{)?([12])\}?asinTable.*-15"
                         r"(,ifreported)?", row)
        assert m, row
        n = int(m[2])
        offset = "" if n == 1 else "vMax + "
        if m[1] == "υMax":
            e = f"⟨.sgcs, vMax, {n}⟩"
            statement = (f"∀ vMax : Nat, 0 < vMax →\n      "
                         + at("paiFields vMax", offset + "(vMax - 1)", e))
            proof = f"fun v h => by simpa using pai_get v v {n} (by omega) h (Nat.le_refl v)"
        else:
            j = int(m[1])
            e = entry("sgcs", j, n)
            statement = (f"∀ vMax : Nat,\n      ({j} ≤ vMax → "
                         f"{at('paiFields vMax', offset + str(j - 1), e)})")
            proof = f"fun v h => by simpa using pai_get v {j} {n} (by omega) (by omega) h"
            if m[3]:
                statement += f" ∧\n      (vMax < {j} → {absent(e, 'paiFields vMax')})"
                proof = (f"fun v => ⟨fun h => by simpa using pai_get v {j} {n} (by omega) "
                         f"(by omega) h,\n    pai_no_layer v {j} {n}⟩")
        yield statement, proof, rid, f"SGCS {m[1]} {m[2]}"


def mapping(tid, rows):
    if tid == "3G":
        assert len(rows) == len(DD), rows
        for (row, rid), (pattern, statement, proof, name) in zip(rows, DD):
            assert re.fullmatch(pattern, row), row
            yield statement, proof, rid, f"row {name}"
    elif tid == "3H":
        for row, rid in rows:
            if row.startswith("NOTE:"):
                continue
            statement, proof = cjtc_p(row)
            yield statement, proof, rid, "row " + row.split("asin")[0]
    elif tid == "3I":
        yield from uei(rows)
    elif tid == "3J":
        yield from cli(rows)
    else:
        yield from pai([r for r in rows if not r[0].startswith(("NOTE", "…"))])


WIDTHS = {
    "IndexofreferenceCSI-RSresourcesetfortracking": ("delayRefSet", "nTrp"),
    "Delayoffset": ("delayOffset", "mD"),
    "Inside/outsideCPindicator": ("cpIndicator", None),
    "Frequencyoffset": ("freqOffset", "mFO"),
    "ReferenceCSI-RSresourceindex": ("refResource", "nTrp"),
    "WidebandPhaseoffset": ("phaseOffset", "mPhi"),
    "SubbandPhaseoffset": ("phaseOffset", "mPhi"),
}


def widths(tid, sentences):
    """The widths of Tables -11 to -13, for every instance of the field."""
    for sentence, rid in sentences:
        s = flat(sentence)
        if not s.startswith("ROW") or s.startswith("ROWField"):
            continue
        label, _, cell = s[3:].partition(";")
        kind, variable = WIDTHS[label]
        # Table -12 is the frequency offset report: its reference is the set for that offset.
        if tid == "12" and kind == "delayRefSet":
            kind = "freqRefSet"
        if variable is None:
            assert cell == "1", s
            value = "1"
        else:
            symbol = {"nTrp": "N_?\\{?TRP", "mD": "M_?\\{?D", "mFO": "M_?\\{?FO",
                      "mPhi": "M_?\\{?(?:Phi|Φ)"}[variable]
            assert re.match(r"(?:⌈|lceil)log_?\{?2\}?" + symbol, cell), (s, cell)
            value = f"ceilLog2 c.{variable}"
        yield (f"∀ (c : CjtcCfg) (i s : Nat), cjtcWidth c ⟨.{kind}, i, s⟩ = {value}",
               "fun _ _ _ => rfl", rid,
               f"row {label}")


def main():
    found = tables()
    out, linked, number = [], set(), {}
    for tid in ["3G", "3H", "3I", "3J", "3K", "11", "12", "13"]:
        rows = (widths(tid, found[tid]) if tid in ("11", "12", "13")
                else mapping(tid, field_rows(found[tid])))
        prefix = f"t{tid.lower()}"
        for statement, proof, rid, doc in rows:
            n = number.get(prefix, 0)
            number[prefix] = n + 1
            out.append(f"\n/-- Table {CLAUSE}-{tid}, {doc}. -/\n{g.req_attr([rid])}"
                       f"theorem {prefix}_{n} :\n    {statement} :=\n  {proof}\n")
            linked.add(rid)
        assert number.get(prefix), tid
        print(tid, number[prefix])
    header = ("import FiveGLean.TS38212.CsiSingleReports\n\n"
              "/-!\n# TS 38.212: the rows of the single report tables\n\n"
              "Generated by `tools/gen_ts38212_single_reports.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Csi.Single\n\n"
              "open FiveGLean.TS38214.Csi FiveGLean.TS38212.Csi\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Csi.Single\n",
                   encoding="utf-8")
    print(f"{len(linked)} requirements")


if __name__ == "__main__":
    main()
