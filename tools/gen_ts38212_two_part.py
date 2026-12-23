#!/usr/bin/env python3
"""Generate FiveGLean/TS38212/CsiTwoPartRows.lean: the rows of the mapping order tables of two-part
CSI reports (TS 38.212 clauses 6.3.1.1.2 and 6.3.2.1.2) as checks of `CsiTwoPartFields.lean`.

    python3 -I tools/gen_ts38212_two_part.py

Needs raw/38/38212 (converted like CI, see tools/README.md) and the CI build/requirements.json.
Every sentence of a row is consumed phrase by phrase; a phrase that is not understood stops the
generation, so no condition of a linked sentence is silently ignored. Column headings, row labels,
notes and ellipsis rows are not checked and not linked.
"""
import collections
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts38212_antenna_ports as g  # noqa: E402

OUT = Path("FiveGLean/TS38212/CsiTwoPartRows.lean")
W = r"CSI-RS resource"
NTH = {"first CRI among the non-reported M_R CRIs": ("nonReported", "first"),
       "M_R-th CRI among the non-reported M_R CRIs": ("nonReported", "last"),
       "first reported CRI": ("reported", "first"), "M-th reported CRI": ("reported", "last"),
       "(M-M_R)-th reported CRI": ("reported", "last")}

def tidy(s):
    s = re.sub(r"(?<![A-Za-z])MR", "M_R", s).replace("resources pair", "resource pair").replace("3/3C4", "3/3C/4")
    s = re.sub(r"according to Clause 5\.2\.2\.2\.1 in \[6, ?TS38\.214\]", "<cl>", s)
    s = s.replace("M_{R}", "M_R")
    s = re.sub(r"\s+", " ", s).strip()
    return s.rstrip(";.").strip()

FIELDS = [
    (r"(?:The )?\(M-M_R\)-th reported CRI|First reported CRI", "reportedCri"),
    (r"(?:First |Second )?CRI", "cri"),
    (r"Rank Indicator", "rank"), (r"Rank Combination Indicator", "rankCombination"),
    (r"Two Layer Indicators", "twoLayers"), (r"Layer Indicator", "layer"),
    (r"Zero padding bits O_?\{?P\}?", "zeroPadding"),
    (r"PMI wideband information fields X_?\{?1\}?", "x1"),
    (r"PMI wideband information fields X_?\{?2\}?", "x2"),
    (r"PMI subband information fields X_?\{?2\}?", "x2Subband"),
    (r"Wideband CQI(?= .*for the first TB)", "cqi1"), (r"Wideband CQI(?= for the second TB)", "cqi2"),
    (r"Subband differential CQI(?=.*for the first TB)", "cqi1Subband"),
    (r"Subband differential CQI(?=.*for the second TB)", "cqi2Subband"),
    (r"Indicator of the number of non-zero wideband amplitude coefficients M_?\{?0\}? for layer 0", "nonZero0"),
    (r"Indicator of the number of non-zero wideband amplitude coefficients M_?\{?1\}? for layer 1", "nonZero1"),
    (r"Indicator of the N_?\{?0\}? selected CSI-RS resources by a bitmap with N_?\{?TRP\}? bits", "resourceBitmap"),
    (r"Indicator of selected L_?\{?n\}? value combination or α_?\{?n\}? value combination with bitwidth of ⌈log_?\{?2\}?\(N_?\{?L\}?\)⌉", "combination"),
    (r"Indicator of the total number of non-zero coefficients summed across all layers K\^?\{?NZ\}?", "totalNonZero"),
]

def parse(text):
    """(entry dict, unconsumed text)."""
    s = tidy(text)
    for pat, field in FIELDS:
        m = re.match(pat, s)
        if m:
            break
    else:
        return None
    e = {"field": field, "owners": [], "half": "all", "ref": None, "conds": []}
    head = m[0]
    s = s[m.end():]
    if head.startswith("First CRI"):
        e["cri"] = "first"
    if head.startswith("Second CRI"):
        e["cri"] = "second"
    if field == "reportedCri":
        e["owners"].append(("reported", "first" if head.startswith("First") else "last"))

    def take(pat, fn=None):
        nonlocal s
        out = False
        while True:
            m = re.search(pat, s)
            if not m:
                return out
            if fn:
                fn(m)
            s = s[:m.start()] + " " + s[m.end():]
            out = True

    own = lambda *v: e["owners"].append(tuple(v))
    cond = lambda c: e["conds"].append(c)
    # the codebook alternative of an X2 field
    take(r",? ?or codebook index (?:of )?for 2 antenna ports")
    if take(r"with increasing order of subband number"):
        e["ordered"] = True
    def half(m):
        assert e["half"] in ("all", m[1]), text
        e["half"] = m[1]
    take(r"of all (even|odd) subbands", half)
    if take(r"where the first Layer Indicator and the second Layer Indicator are associated with the first resource and the second resource within the resource pair respectively"):
        assert field == "twoLayers", text
        e["pair"] = True
    if take(r"\(if the rank according to the reported RI is equal to one, this field is set to all zeros\)"):
        assert field == "nonZero1", text
        e["zeros"] = True
    take(r"if 2-layer PMI reporting is allowed according to the rank restriction in Clauses 5\.2\.2\.2\.3 and 5\.2\.2\.2\.4 \[6, TS 38\.214\]", lambda m: cond("twoLayersAllowed"))
    take(r"(?:as in Tables?|obtained from Tables?) ?(\d\.\d\.\d\.\d\.\d-\d+[A-Z]?(?:(?://?| )\d+[A-Z]?)*(?: or (?:Tables? )?\d\.\d\.\d\.\d\.\d-\d+[A-Z]?(?:/\d+[A-Z]?)*)?)",
         lambda m: e.__setitem__("ref", m[1]))
    take(r",? ?from left to right,?")
    take(r"<cl>")
    take(r"(?:this field is present only )?if N_?\{?TRP\}?>1 and restrictedCMR-Selection is configured to OFF", lambda m: cond("severalTrps"))
    take(r"this field is present only if N_?\{?L\}?>1", lambda m: cond("severalCombinations"))
    take(r"of CSI sub-report #(1|2|N_?\{?n\}?\^?\{?sub\}?)", lambda m: own("subReport", {"1": "first", "2": "second"}.get(m[1], "last")))
    take(r"CSI sub-report #(1|2|N_?\{?n\}?\^?\{?sub\}?)", lambda m: own("subReport", {"1": "first", "2": "second"}.get(m[1], "last")))
    for phrase, v in NTH.items():
        take(r"(?:, )?(?:1|M|M-M_R)? ?for the " + re.escape(phrase), lambda m, v=v: own(*v))
    take(r"(?:if )?reported part 1 is associated with one " + W + " pair", lambda m: cond("pairInPart1"))
    take(r"(?:if )?reported part 1 is associated with one " + W, lambda m: cond("singleInPart1"))
    take(r"(?:if )?associated with the (first|second) (?:CSI-RS )?resource within the (?:CSI-RS )?resource pair", lambda m: own("pair" + m[1].title(),))
    take(r"(?:if )?associated with one " + W + " pair", lambda m: own("pair",))
    take(r"(?:if )?associated with one " + W, lambda m: own("single",))
    def cri(m):
        v = {None: "sole", "first": "first", "second": "second"}[m[1]]
        assert e.get("cri", v) == v, text
        e["cri"] = v
    take(r"(?:if )?associated with (?:the (first|second) )?CRI(?: in CSI part 1)?", cri)
    take(r"(?:if )?numberOfSingleTRP-CSI-Mode1 = ?([12])", lambda m: cond("mode" + m[1]))
    take(r"(?:if )?pmi-FormatIndicator= ?(widebandPMI|subbandPMI)", lambda m: cond(m[1]))
    take(r"(?:if )?cqi-FormatIndicator= ?subbandCQI", lambda m: cond("subbandCQI"))
    take(r"if present and (?:if )?reported", lambda m: (cond("present"), cond("reported")))
    take(r"(?:if )?reported", lambda m: cond("reported"))
    take(r"if needed", lambda m: cond("needed"))
    left = re.sub(r"\b(and|if|for the first TB|for the second TB)\b|[,\s]", "", s)
    return e, left


TABLES = [
    # (clause, table suffix, prefix of the theorem names, model list)
    ("6.3.1.1.2", "9", "t", "part1Pucch"),
    ("6.3.1.1.2", "9A", "t", "part1ModeOne"),
    ("6.3.1.1.2", "9B", "t", "part1ModeTwo"),
    ("6.3.1.1.2", "9C", "t", "part1Multi"),
    ("6.3.1.1.2", "10", "t", "(wideband .pmi1to2A)"),
    ("6.3.1.1.2", "10A", "t", "widebandModeOne"),
    ("6.3.1.1.2", "10B", "t", "widebandModeTwo"),
    ("6.3.1.1.2", "10C", "t", "widebandMulti"),
    ("6.3.1.1.2", "11", "t", "(subband .pmi1to2A)"),
    ("6.3.1.1.2", "11A", "t", "subbandModeOne"),
    ("6.3.1.1.2", "11B", "t", "(subbandModeTwo .pmi1)"),
    ("6.3.1.1.2", "11C", "t", "subbandSubReports"),
    ("6.3.1.1.2", "11D", "t", "subbandMulti"),
    ("6.3.2.1.2", "3", "u", "part1Pusch"),
    ("6.3.2.1.2", "3A", "u", "part1ModeOne"),
    ("6.3.2.1.2", "3B", "u", "part1ModeTwo"),
    ("6.3.2.1.2", "3D", "u", "part1MultiPusch"),
    ("6.3.2.1.2", "4", "u", "(wideband .pmiAll)"),
    ("6.3.2.1.2", "4A", "u", "widebandModeOne"),
    ("6.3.2.1.2", "4B", "u", "widebandModeTwo"),
    ("6.3.2.1.2", "4C", "u", "widebandMultiPusch"),
    ("6.3.2.1.2", "5", "u", "(subband .pmiAll)"),
    ("6.3.2.1.2", "5C", "u", "subbandModeOne"),
    ("6.3.2.1.2", "5D", "u", "(subbandModeTwo .pmi12)"),
    ("6.3.2.1.2", "5H", "u", "subbandSubReports"),
    ("6.3.2.1.2", "5I", "u", "subbandMultiPusch"),
]
A, B = "6.3.1.1.2-", "6.3.2.1.2-"
WIDTHS = {None: "none", A + "3": "t3", A + "3/4": "t34", A + "3/4/6": "t346",
          A + "3/3C/4/5": "t3to5", A + "3/3C/4": "t33C4", A + "3/3C": "t33C", A + "3A": "t3A",
          A + "3B": "t3B", A + "5": "t5", A + "1": "pmi1", A + "1/2": "pmi12",
          A + "1/1A/1B/2/2A": "pmi1to2A",
          f"{A}1/1A/1B/2/2A or {B}1/2": "pmiAll",
          f"{A}3/3C/4/5 or {B}8/8A/8B/9/9A": "pusch3", B + "8/8A/8B/9/9A": "t8to9A",
          B + "8C": "t8C", B + "8D": "t8D", f"{B}8C or {B}8D": "t8C8D"}
ORDER = ["pairInPart1", "singleInPart1", "widebandPMI", "subbandPMI", "subbandCQI", "mode1",
         "mode2", "twoLayersAllowed", "severalTrps", "severalCombinations", "present",
         "reported", "needed"]
LEAN_COND = {"widebandPMI": "widebandPmi", "subbandPMI": "subbandPmi",
             "subbandCQI": "subbandCqi"}
# The sentences in a table that are not rows of fields.
OTHER = re.compile(r"CSI report|CSI part|CSI fields|CSI sub-report #1, CSI|Table |codebook|csi-|"
                   r"Part 2|ReportMode|pmi-FormatIndicator|NOTE|Subbands for given|where the|"
                   r"\$N|If none of|If the length|The most significant|…|\.\.\.")


def lean_entry(tid, e, text, odd):
    ref = e["ref"]
    own_width = {"resourceBitmap": "bitmapTrp", "combination": "logNL"}.get(e["field"])
    if own_width:
        assert not ref, (tid, text)
    if ref:
        fixed = ref.replace("//", "/").replace("3C 4", "3C/4")

        fixed = fixed.replace("Table ", "").replace("Tables ", "")
        if fixed != ref:
            odd.append((tid, "table list", ref))
        ref = fixed
    owners = set(e["owners"])
    if len(owners) > 1:
        # Table -10C, M-th CRI: the codebook alternative names the first reported CRI.
        assert tid == "6.3.1.1.2-10C" and owners == {("reported", "first"), ("reported", "last")}, \
            (tid, text)
        odd.append((tid, "owner", text))
        owners = {("reported", "last")}
    if not owners:
        owner = ".any"
    else:
        o = owners.pop()
        owner = f"(.{o[0]} .{o[1]})" if len(o) == 2 else f".{o[0]}"
    conds = ", ".join("." + LEAN_COND.get(c, c) for c in sorted(set(e["conds"]), key=ORDER.index))
    return (f"⟨.{e['field']}, .{own_width or WIDTHS[ref]}, [{conds}], {owner}, "
            f".{e.get('cri') or 'none'}, .{e['half']}⟩"), own_width


def main():
    out, total, linked, odd, padding, by_hand = [], 0, set(), [], [], set()
    cache = {}
    for clause, suffix, prefix, model in TABLES:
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
        checks, k = [], 0
        for no, text, _ in st:
            if t_of.get(no) != tid:
                continue
            entry = ids.get(no, [])
            found = next((i for i, (t, _) in enumerate(entry) if t == text), None)
            rid = [entry.pop(found)[1]] if found is not None else []
            if text.startswith("The number of zero padding bits"):
                padding.extend(rid)
                continue
            # The definitions of the maximum and reported payload sizes: not linked.
            if text.startswith(("$N{max}", "$N{reported")):
                continue
            if "restrictedCMR-Selection" in text:
                # The entry only says `severalTrps`: the whole condition is stated by the
                # hand-written `resourceBitmap_row`, which carries the requirement.
                by_hand.update(rid)
            parsed = parse(text)
            if parsed is None:
                # Captions state conditions that the models do not carry: not linked.
                if not text.startswith("Table "):
                    assert OTHER.match(text), (tid, text)
                continue
            e, left = parsed
            assert not left, (tid, left, text)
            if tid.endswith(("-9B", "-3B")):
                # Mode 2 reports one hypothesis: the association is a condition of the report.
                for owner, c in (("pair", "pairInPart1"), ("single", "singleInPart1")):
                    if (owner,) in e["owners"]:
                        e["conds"].append(c)
            if e["field"] == "twoLayers":
                assert e.pop("pair", False), (tid, text)
                entries = [dict(e, field="layer", owners=[(o,)]) for o in ("pairFirst", "pairSecond")]
            else:
                entries = [e]
            parts, terms = [], []
            for x in entries:
                lean, own_width = lean_entry(tid, x, text, odd)
                parts.append(f"{model}[{k}]? = some {lean}")
                terms.append("by decide")
                if x.get("ordered"):
                    parts.append(f"BySubbandNumber {model} {k}")
                    terms.append(f"bySubbandNumber _ _")
                if x.get("zeros"):
                    parts.append(f"ZeroForRankOne {model} {k}")
                    terms.append("zeroForRankOne _ _ (by decide)")
                if own_width:
                    value = "nTrp" if own_width == "bitmapTrp" else "Nat.clog 2 nL"
                    parts.append(f"(∀ nTrp nL, Widths.ownBits nTrp nL .{own_width} = some ({value}))")
                    terms.append("fun _ _ => rfl")
                k += 1
            statement = " ∧\n      ".join(parts)
            term = ", ".join(terms)
            if len(parts) > 1:
                term = f"⟨{term}⟩"
                statement = f"({statement})"
            checks.append((statement, term, rid, f"row {k}"))
        assert k, tid
        checks.append((f"{model}.length = {k}", "by decide", [], "number of rows"))
        total += len(checks)
        number, group, gids = 0, [], []

        def flush():
            nonlocal number, group, gids
            if gids:
                statement = " ∧\n      ".join(s for s, _, _ in group)
                terms = [t for _, t, _ in group]
                if len(terms) == 1:
                    body = terms[0]
                else:
                    body = "⟨" + ", ".join(t if t.startswith("fun") else f"{t}" for t in terms) + "⟩"
                names = ", ".join(dict.fromkeys(d for _, _, d in group))
                attr = g.req_attr([r for r in gids if r not in by_hand])
                out.append(f"\n/-- Table {tid}, {names}. -/\n{attr}"
                           f"theorem {prefix}{suffix}_{number} :\n    {statement} :=\n  {body}\n")
                number += 1
                linked.update(gids)
            group, gids = [], []

        for statement, term, rid, doc in checks:
            if len(gids) + len(rid) > 4:
                flush()
            group.append((statement, term, doc))
            gids += rid
        flush()
    # The sentences that give the number of zero padding bits are stated by the definition.
    for i in range(0, len(padding), 4):
        out.append("\n" + g.req_attr(padding[i:i + 4]).replace("@[", "attribute [", 1).rstrip()
                   + " zeroPaddingBits\n")
    linked.update(padding)
    header = ("import FiveGLean.TS38212.CsiTwoPartFields\n\n"
              "/-!\n# TS 38.212: the rows of the two-part CSI mapping order tables\n\n"
              "Generated by `tools/gen_ts38212_two_part.py`. Do not edit.\n-/\n\n"
              "namespace FiveGLean.TS38212.Csi.TwoPart\n")
    OUT.write_text(header + "".join(out) + "\nend FiveGLean.TS38212.Csi.TwoPart\n",
                   encoding="utf-8")
    assert len(by_hand) == 1, by_hand
    print(f"{total} checks, {len(linked - by_hand)} requirements, {len(by_hand)} linked by hand")
    for o in odd:
        print("irregular:", o)


if __name__ == "__main__":
    main()
