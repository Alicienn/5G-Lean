"""Generate FiveGLean/TS38321/Lcid.lean from the LCID tables of TS 38.321 clause 6.2.

Usage: python3 -I tools/gen_ts38321_lcid.py  (needs raw/38/38321/6.2.1.md and 6.2.4.md)
"""
import html
import re
import sys

RAW = "raw/38/38321/"


def plain(s):
    s = re.sub(r"<sub>(.*?)</sub>", r"\1", s)
    s = re.sub(r"<[^>]+>", "", s)
    return html.unescape(s).strip()


def parse_range(c):
    c = plain(c).replace("–", "-").replace("\u2013", "-")
    m = re.fullmatch(r"(\d+)\s*(?:to|-)\s*(\d+)", c)
    if m:
        return int(m.group(1)), int(m.group(2))
    m = re.fullmatch(r"(\d+)", c)
    if m:
        return int(m.group(1)), int(m.group(1))
    raise ValueError(c)


def md_table(text, title):
    i = text.index(title)
    rows = []
    for line in text[i:].split("\n")[1:]:
        if line.startswith("|"):
            rows.append([c.strip() for c in line.strip().strip("|").split("|")])
        elif rows and not line.strip():
            break
    return [r for r in rows[2:] if not r[0].startswith('NOTE')]  # drop header, separator, notes


def html_table(text, title):
    i = text.index(title)
    t = text[i:]
    t = t[t.index("<tbody>"):t.index("</tbody>")]
    rows = []
    for tr in re.findall(r"<tr.*?</tr>", t, re.S):
        tds = re.findall(r"<td[^>]*>(.*?)</td>", tr, re.S)
        if len(tds) == 3:
            rows.append(tds)
    return rows


def camel(desc):
    d = plain(desc)
    d = re.sub(r"\(.*?\)", lambda m: " " + m.group(0)[1:-1] + " ", d)
    words = [w for w in re.split(r"[^A-Za-z0-9]+", d) if w]
    out = "".join(w[0].upper() + w[1:] for w in words)
    return out[0].lower() + out[1:]


OVERRIDES = {
    ("UlLcid", 0): "ccch64",
    ("UlLcid", 35): "ccch48RedCap",
    ("UlLcid", 36): "ccch64RedCap",
    ("UlLcid", 52): "ccch48",
    ("UlLcidX", 0): "ccch48ERedCap",
    ("UlLcidX", 1): "ccch64ERedCap",
    ("UlLcid", 33): "elcid2",
    ("UlLcid", 34): "elcid1",
    ("DlLcid", 33): "elcid2",
    ("DlLcid", 34): "elcid1",
    ("DlLcid", 0): "ccch",
    ("DlLcid", 63): "padding",
    ("UlLcid", 63): "padding",
    ("SlLcid", 63): "padding",
    ("MbsLcid", 0): "mcch",
    ("SlLcid", 0): "pc5sNotProtected",
    ("SlLcid", 1): "pc5sSecurityMode",
    ("SlLcid", 2): "pc5sProtected",
    ("SlLcid", 3): "pc5Rrc",
    ("SlLcid", 20): "pc5sSecurityModeDup",
    ("SlLcid", 21): "pc5sProtectedDup",
    ("SlLcid", 22): "pc5RrcDup",
    ("SlLcid", 55): "endToEndSlSrbViaU2uRlc",
    ("SlLcid", 56): "rrcViaSlRlc0",
    ("SlLcid", 57): "rrcViaSlRlc1",
    ("UlLcidX", 2): "ccch48PucchHarqRepExceptRedCap",
    ("UlLcidX", 3): "ccch64PucchHarqRepExceptRedCap",
    ("UlLcidX", 4): "ccch48PucchHarqRepRedCap",
    ("UlLcidX", 5): "ccch64PucchHarqRepRedCap",
    ("UlLcidX", 6): "ccch48PucchHarqRepERedCap",
    ("UlLcidX", 7): "ccch64PucchHarqRepERedCap",
    ("UlLcidX", 8): "ccch48PdschRepExceptRedCap",
    ("UlLcidX", 9): "ccch64PdschRepExceptRedCap",
    ("UlLcidX", 10): "ccch48PdschRepRedCap",
    ("UlLcidX", 11): "ccch64PdschRepRedCap",
    ("UlLcidX", 12): "ccch48PdschRepERedCap",
    ("UlLcidX", 13): "ccch64PdschRepERedCap",
    ("UlLcidX", 14): "ccch48PucchHarqPdschRepExceptRedCap",
    ("UlLcidX", 15): "ccch64PucchHarqPdschRepExceptRedCap",
    ("UlLcidX", 16): "ccch48PucchHarqPdschRepRedCap",
    ("UlLcidX", 17): "ccch64PucchHarqPdschRepRedCap",
    ("UlLcidX", 18): "ccch48PucchHarqPdschRepERedCap",
    ("UlLcidX", 19): "ccch64PucchHarqPdschRepERedCap",
}

RESERVED_WORDS = {"reserved"}


def gen_table(name, rows, size, doc, lcol=0):
    """rows: list of (lo, hi, desc). Returns Lean text."""
    ents = []  # (lo, hi, kind, ctor)
    names = set()
    for lo, hi, desc in rows:
        d = plain(desc)
        if d == "Reserved":
            ents.append((lo, hi, "reserved", None))
        elif lo != hi and re.search(r"[Ii]dentity of the logical channel", d):
            c = "duplicatedLogicalChannel" if "duplication" in d else "logicalChannel"
            ents.append((lo, hi, "range", c))
        else:
            assert lo == hi, (name, lo, hi, d)
            c = OVERRIDES.get((name, lo)) or camel(d)
            ents.append((lo, hi, "named", c))
    ctors = []
    for e in ents:
        if e[2] == "named":
            assert e[3] not in names, (name, e)
            names.add(e[3])
            ctors.append((e, e[3]))
    L = []
    L.append(f"/-- {doc} -/")
    L.append(f"inductive {name} where")
    for e, c in ctors:
        L.append(f"  /-- Codepoint {e[0]}: {plain([r for r in rows if r[0]==e[0]][0][2])}. -/")
        L.append(f"  | {c}")
    rng = sorted({e[3] for e in ents if e[2] == "range"})
    for c in rng:
        L.append(f"  | {c} (n : Nat)")
    if any(e[2] == "reserved" for e in ents):
        L.append("  /-- A reserved codepoint. -/")
        L.append("  | reserved (n : Nat)")
    L.append("  deriving Repr, DecidableEq, Inhabited")
    L.append("")
    L.append(f"namespace {name}")
    L.append("")
    L.append(f"/-- The codepoint of a value of `{name}`. -/")
    L.append("def code : " + name + " → Nat")
    for e, c in ctors:
        L.append(f"  | .{c} => {e[0]}")
    for c in rng:
        L.append(f"  | .{c} n => n")
    if any(e[2] == "reserved" for e in ents):
        L.append("  | .reserved n => n")
    L.append("")
    L.append(f"/-- The value of `{name}` at a codepoint (codepoints outside the table are `reserved`). -/")
    L.append(f"def ofCode (n : Nat) : {name} :=")
    first = True
    for e in ents:
        if e[2] == "reserved":
            continue
        cond = f"n = {e[0]}" if e[0] == e[1] else f"{e[0]} ≤ n ∧ n ≤ {e[1]}"
        res = f".{e[3]}" if e[2] == "named" else f".{e[3]} n"
        L.append(f"  {'if' if first else 'else if'} {cond} then {res}")
        first = False
    L.append("  else .reserved n")
    L.append("")
    L.append("/-- Well-formed values: parameters lie in the range of their constructor. -/")
    L.append(f"def wf : {name} → Bool")
    for e, c in ctors:
        L.append(f"  | .{c} => true")
    for c in rng:
        conds = " || ".join(f"(decide ({e[0]} ≤ n) && decide (n ≤ {e[1]}))" for e in ents if e[3] == c)
        L.append(f"  | .{c} n => {conds}")
    res = [e for e in ents if e[2] == "reserved"]
    if res:
        conds = " || ".join(f"(decide ({e[0]} ≤ n) && decide (n ≤ {e[1]}))" for e in res)
        L.append(f"  | .reserved n => {conds}")
    L.append("")
    L.append("/-- Well-formedness (see `wf`). -/")
    L.append(f"def Wf (l : {name}) : Prop := l.wf = true")
    L.append("")
    L.append("set_option maxRecDepth 100000 in")
    L.append(f"theorem code_ofCode : ∀ n : Fin {size}, (ofCode n).code = n := by decide")
    L.append("")
    L.append("set_option maxRecDepth 100000 in")
    L.append(f"theorem wf_ofCode : ∀ n : Fin {size}, (ofCode n).wf = true := by decide")
    L.append("")
    arms = []
    for e, c in ctors:
        arms.append(f"  | .{c}, _ => by decide")
    for c in rng:
        L.append("set_option maxRecDepth 100000 in")
        L.append(f"theorem ofCode_{c} : ∀ n : Fin {size}, {name}.wf (.{c} n) = true → ofCode n = .{c} n := by decide")
        L.append("")
        arms.append(f"  | .{c} n, h => ofCode_{c} ⟨n, by simp only [Wf, wf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega⟩ h")
    if res:
        L.append("set_option maxRecDepth 100000 in")
        L.append(f"theorem ofCode_reserved : ∀ n : Fin {size}, {name}.wf (.reserved n) = true → ofCode n = .reserved n := by decide")
        L.append("")
        arms.append(f"  | .reserved n, h => ofCode_reserved ⟨n, by simp only [Wf, wf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h; omega⟩ h")
    L.append(f"theorem ofCode_code : ∀ (l : {name}), l.Wf → ofCode l.code = l")
    L.extend(arms)
    L.append("")
    L.append(f"end {name}")
    L.append("")
    return "\n".join(L)


def main():
    t1 = open(RAW + "6.2.1.md").read()
    t4 = open(RAW + "6.2.4.md").read()

    def rows_of(tbl, three):
        out = []
        for r in tbl:
            if three:
                lo, hi = parse_range(r[0])
                out.append((lo, hi, r[2]))
            else:
                lo, hi = parse_range(r[0])
                out.append((lo, hi, r[1]))
        return out

    parts = []
    parts.append(gen_table("DlLcid", rows_of(md_table(t1, "Table 6.2.1-1:"), False), 64,
                           "LCID values for the DL-SCH (table 6.2.1-1)."))
    parts.append(gen_table("DlElcid", rows_of(md_table(t1, "Table 6.2.1-1b:"), True), 256,
                           "One-octet eLCID codepoints for the DL-SCH (table 6.2.1-1b, index = codepoint + 64)."))
    parts.append(gen_table("MbsLcid", rows_of(md_table(t1, "Table 6.2.1-1c:"), False), 64,
                           "LCID values for MBS multicast MCCH and MBS broadcast on the DL-SCH (table 6.2.1-1c)."))
    parts.append(gen_table("UlLcid", rows_of(md_table(t1, "Table 6.2.1-2:"), False), 64,
                           "LCID values for the UL-SCH when LX is absent or 0 (table 6.2.1-2)."))
    parts.append(gen_table("UlElcid", rows_of(md_table(t1, "Table 6.2.1-2b:"), True), 256,
                           "One-octet eLCID codepoints for the UL-SCH (table 6.2.1-2b, index = codepoint + 64)."))
    hr = []
    for r in html_table(t1, "Table 6.2.1-2c:"):
        lo, hi = parse_range(r[0])
        hr.append((lo, hi, r[2]))
    parts.append(gen_table("UlLcidX", hr, 64,
                           "LCID values for the UL-SCH when the LX field is 1 (table 6.2.1-2c, index = codepoint + 2^16 + 320)."))
    parts.append(gen_table("SlLcid", rows_of(md_table(t4, "Table 6.2.4-1:"), False), 64,
                           "LCID values for the SL-SCH (table 6.2.4-1)."))
    head = '''/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 38.321 clause 6.2: LCID and eLCID values

Generated by `tools/gen_ts38321_lcid.py` from the tables of clauses 6.2.1 and
6.2.4 (do not edit by hand). Each table is an enumeration with a code map
`code`, a total inverse `ofCode` (codepoints not named by the table, and
codepoints outside it, are `reserved`), a well-formedness predicate and the
round-trip theorems `ofCode_code` (on well-formed values) and `code_ofCode`
(on every codepoint of the table).
-/

namespace FiveGLean.TS38321

-- Generated proofs use one uniform simp set for every case, so some arguments are unused.
set_option linter.unusedSimpArgs false

'''
    sys.stdout.write(head + "\n".join(parts) + "\nend FiveGLean.TS38321\n")


main()
