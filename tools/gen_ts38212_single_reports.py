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


CJTC = "cjtcDdF [0, 1, 2] 0 0"
DD = [
    (r"TheindexofreferenceCSI-RSresourcesetfortrackingfordelayoffsetasinTable.*-11\.",
     at(CJTC, 0, entry("delayRefSet"))),
    (r"TheindexofreferenceCSI-RSresourcesetfortrackingforfrequencyoffsetasinTable.*-12\.",
     at(CJTC, 1, entry("freqRefSet"))),
    (r"ThedelayoffsetforeachCSI-RSresourceset.*orderedfromthelowesttohighest.*ID\.",
     at(CJTC, 2, entry("delayOffset", 1))),
    (r"Theinside/outsideCPindicatorforeachCSI-RSresourceset.*orderedfromthelowest.*ID\.",
     at(CJTC, 4, entry("cpIndicator", 1))),
    (r"ThefrequencyoffsetforeachCSI-RSresourceset.*orderedfromthelowesttohighest.*ID\.",
     at(CJTC, 6, entry("freqOffset", 1))),
]


def cjtc_p(row):
    if re.fullmatch(r"ThereferenceCSI-RSresourceindexasinTable.*-13\.", row):
        return at("cjtcP [0, 1, 2] 2 none", 0, entry("refResource"))
    m = re.fullmatch(r"SubbandphaseoffsetsforCSI-RSresource#(\d|\(NTRP-1\))asinTable.*-13if"
                     r"subbandreportingisconfigured,withincreasingorderofsubbandnumber;"
                     r"otherwise,widebandphaseoffsetforCSI-RSresource#(\d|\(NTRP-1\))asin.*", row)
    assert m and m[1] == m[2], row
    if m[1].isdigit():
        r = int(m[1])
        return (at("cjtcP [0, 1, 2] 2 none", 1 + r, entry("phaseOffset", r))
                + " ∧\n      " + at("cjtcP [0, 1, 2] 2 (some 2)", 1 + 2 * r,
                                     entry("phaseOffset", r)) +
                " ∧\n      " + at("cjtcP [0, 1, 2] 2 (some 2)", 2 + 2 * r,
                                  entry("phaseOffset", r, 1)))
    return at("cjtcP [0, 1, 2] 0 none", 2, entry("phaseOffset", 2))


FULL = "ueiReport ⟨true, 4, true, true, .event{}⟩"
LEAST = "ueiReport ⟨false, 1, false, false, .event1⟩"


def uei(rows):
    """Table -3I: positions follow the order of the rows; the three values for the indicated
    TCI state are alternatives at one position."""
    pos = 0
    for row, rid in rows:
        full = FULL.format(1)
        if m := re.fullmatch(r"CSIreportconfigurationindicatorasinTable.*-14,ifreported", row):
            e, optional = entry("configIndicator"), True
        elif m := re.fullmatch(r"CRIorSSBRI#(\d)asinTable.*-14(,ifreported)?", row):
            e, optional = entry("indicator", m[1]), bool(m[2])
        elif m := re.fullmatch(r"RSRP#1asinTable.*-14", row):
            e, optional = entry("rsrp", 1), False
        elif m := re.fullmatch(r"DifferentialRSRP#(\d)asinTable.*-14,ifreported", row):
            e, optional = entry("diffRsrp", m[1]), True
        elif m := re.fullmatch(r"Conditionmetindicator#(\d)inTable.*-14,ifreported", row):
            e, optional = entry("conditionMet", m[1]), True
        elif m := re.fullmatch(r"(RSRP|Differentatial\??RSRP)asinTable.*-14forthereferencesignal"
                               r"(intheindicatedTCIstate|withthevalueOfQhighestL1-RSRP).*"
                               r"issetto.event([127]).andi?f?currentBeamReportisconfigured;", row):
            diff, best, event = m[1] != "RSRP", m[2].startswith("with"), m[3]
            assert (diff, best) == (event != "1", event == "7"), row
            e = entry("diffRsrp" if diff else "rsrp", 0, 2 if best else 1)
            statement = at(FULL.format(event), pos, e)
            yield statement, "rfl", rid, f"the value for the indicated TCI state, event {event}"
            continue
        elif row == "ZeropaddingbitsOP,ifneeded":
            continue
        else:
            break
        statement, proof = at(full, pos, e), "rfl"
        if optional:
            statement += f" ∧\n      {e} ∉ {LEAST}"
            proof = "⟨rfl, by decide⟩"
        yield statement, proof, rid, row.split("asin")[0].split("inTable")[0]
        pos += 1


def cli(rows):
    for pos, (row, rid) in enumerate(rows):
        m = re.fullmatch(r"(MRI|SRS-RSRP|DifferentialSRS-RSRP)#(\d)asinTable.*-2E(,ifreported)?",
                         row)
        assert m, row
        kind = {"MRI": "mri", "SRS-RSRP": "srsRsrp", "DifferentialSRS-RSRP": "diffSrsRsrp"}[m[1]]
        e = entry(kind, m[2])
        statement, proof = at("cliReport 4", pos, e), "rfl"
        if m[3]:
            statement += f" ∧\n      {e} ∉ cliReport 1"
            proof = "⟨rfl, by decide⟩"
        yield statement, proof, rid, f"{m[1]} #{m[2]}"


def pai(rows):
    for pos, (row, rid) in enumerate(rows):
        m = re.fullmatch(r"SGCS(?:_\{)?(1|2|υMax)\}?(?:_\{)?([12])\}?asinTable.*-15"
                         r"(,ifreported)?", row)
        assert m, row
        layer = 3 if m[1] == "υMax" else int(m[1])
        e = entry("sgcs", layer, m[2])
        statement, proof = at("paiFields 3", pos, e), "rfl"
        if m[3]:
            statement += f" ∧\n      {e} ∉ paiFields 1"
            proof = "⟨rfl, by decide⟩"
        yield statement, proof, rid, f"SGCS {m[1]} {m[2]}"


def mapping(tid, rows):
    if tid == "3G":
        assert len(rows) == len(DD), rows
        for (row, rid), (pattern, statement) in zip(rows, DD):
            assert re.fullmatch(pattern, row), row
            yield statement, "rfl", rid, f"row {statement.split('⟨.')[1].split(',')[0]}"
    elif tid == "3H":
        for row, rid in rows:
            if row.startswith("NOTE:"):
                continue
            yield cjtc_p(row), ("rfl" if "∧" not in cjtc_p(row) else "⟨rfl, rfl, rfl⟩"), rid, \
                "row " + row.split("asin")[0]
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


def widths(sentences):
    for sentence, rid in sentences:
        s = flat(sentence)
        if not s.startswith("ROW") or s.startswith("ROWField"):
            continue
        label, _, cell = s[3:].partition(";")
        kind, variable = WIDTHS[label]
        if variable is None:
            assert cell == "1", s
            value = "1"
        else:
            symbol = {"nTrp": "N_?\\{?TRP", "mD": "M_?\\{?D", "mFO": "M_?\\{?FO",
                      "mPhi": "M_?\\{?(?:Phi|Φ)"}[variable]
            assert re.match(r"(?:⌈|lceil)log_?\{?2\}?" + symbol, cell), (s, cell)
            value = f"ceilLog2 c.{variable}"
        yield (f"∀ c : CjtcCfg, cjtcWidth c {entry(kind)} = {value}", "fun _ => rfl", rid,
               f"row {label}")


def main():
    found = tables()
    out, linked, number = [], set(), {}
    for tid in ["3G", "3H", "3I", "3J", "3K", "11", "12", "13"]:
        rows = (widths(found[tid]) if tid in ("11", "12", "13")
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
