#!/usr/bin/env python3
"""Generate FiveGLean/TS29522/Proc/Clause*.lean: the sentences of clauses 4, 6 and 7.

Sentences stating the request processing common to the procedures become
theorems about `Proc.handle`; the others become `Proc.Step` records holding the
identifiers they name. Only identifiers and codes are emitted, never
specification prose.

Usage: python3 -I tools/gen_ts29522_proc.py
(after fetch_specs.py and convert_specs.py --ts 29.522)
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts29522_api as g  # noqa: E402

OUT = g.MOD / "Proc"
NFS = ("UDM|UDR|PCF|SMF|AMF|BSF|NRF|UPF|NWDAF|GMLC|NSACF|MB-SMF|MBSF|MBSTF|AUSF|AAnF|TSCTSF|DCCF|"
       "EASDF|HSS|NSSF|CHF|ADRF|LMF|UCMF|IMS AS|EIF")


def clean(s):
    return s.replace("\\", "").replace("“", '"').replace("”", '"').replace("\xa0", " ")


def uniq(xs):
    return list(dict.fromkeys(xs))


def features(s):
    out = []
    for m in re.finditer(r"\bfeatures?\b", s):
        before = s[max(0, m.start() - 160):m.start()]
        before = re.split(r"\b(?:if|when|the case|and the|or the)\b", before)[-1]
        out += re.findall(r'"([\w-]+)"|\b([A-Za-z0-9]+_\w+)\b', before)
    return uniq(x for p in out for x in p if x)


def step(cid, s):
    s = clean(s)
    who = re.search(r"\b(AF|NEF)\b[^,;.]{0,60}?\b(shall|may|should|can)\b", s)
    actor = who[1].lower() if who else "other"
    kw = re.search(r"\b(shall not|shall|should|may)\b", s)
    strength = {"shall not": "shallNot", None: "stated"}.get(kw[1] if kw else None, kw and kw[1])
    services = uniq(re.findall(r"\b(N[a-z0-9]{2,}(?:_\w+)+)\b", s))
    quoted = re.findall(r'"\s*([^"]{1,70}?)\s*"', s)
    types = uniq(re.findall(r"\b([A-Z][a-z0-9]+(?:[A-Z][a-z0-9]*)+)\b", s))
    fields = {
        "methods": uniq(re.findall(r"\b(GET|POST|PUT|PATCH|DELETE)\b", s)),
        "services": services,
        "nfs": uniq(re.findall(rf"(?<![\w-])({NFS})(?![\w-])", s)),
        "resources": uniq(x for x in quoted if re.fullmatch(r"[A-Z][\w\-/()]*( [\w\-/()]+)+", x)),
        "types": [t for t in types if t not in services],
        "attributes": uniq(x for x in quoted if re.fullmatch(r"[a-z]\w*", x)),
        "features": features(s),
        "causes": uniq(re.findall(r"\b([A-Z][A-Z0-9]+(?:_[A-Z0-9]+)+)\b", s)),
    }
    statuses = sorted({int(x) for x in re.findall(r"\b([1-5]\d\d) [A-Z][a-z]+", s)})
    fields["causes"] = [c for c in fields["causes"] if c not in fields["features"]]
    refs = g.references(cid, s)
    parts = [f"actor := .{actor}", f"strength := .{strength}"]
    for k, v in fields.items():
        if v:
            parts.append(f"{k} := {g.lst(g.q(x) for x in v)}")
    if statuses:
        parts.append(f"statuses := {g.lst(map(str, statuses))}")
    if refs:
        parts.append("refs := " + g.lst(f"({g.q(a)}, {g.q(b)})" for a, b in refs))
    return parts


def wrap(parts):
    lines, cur = [], "  {"
    for p in parts:
        piece = " " + p + ","
        if len(cur) + len(piece) > 98 and cur.strip() != "{":
            lines.append(cur)
            cur = "   "
        cur += piece
    lines.append(cur[:-1] + " }")
    return "\n".join(lines)


def common(s):
    """(statement, proof) when the sentence states the common request processing."""
    s = clean(s)
    if re.search(r"not authorized.*REQUEST_NOT_AUTHORIZED|check(s)? whether the .{0,30}AF is "
                 r"(also )?authori[sz]ed", s):
        return ('∀ r : Request, r.authorized = false → handle r = .rejected 403 "REQUEST_NOT_AUTHORIZED"',
                "handle_unauthorized")
    if re.search(r"user consent is not granted for all", s):
        return ("∀ r : Request, r.authorized = true → r.consent = some false →\n"
                '      handle r = .rejected 403 "USER_CONSENT_NOT_GRANTED"', "handle_noConsent")
    if re.search(r"relay this error", s):
        return ("∀ (m : String) (s : Nat) (c : String),\n"
                "      handle { method := m, backend := .error s (some c) } = .relayed s c", "handle_relay")
    if re.search(r"shall not create(, update or delete)? the resource", s):
        return ("∀ (m : String) (s : Nat) (c : Option String),\n"
                "      commits { method := m, backend := .error s c } = false", "commits_error")
    if re.search(r"error response from the \S+, the NEF shall respond to the AF with a proper error", s):
        return ("∀ (m : String) (s : Nat) (c : Option String),\n"
                "      handle { method := m, backend := .error s c } =\n"
                "        match c with | some c => .relayed s c | none => .failed s", "handle_error")
    return None


def main():
    reqs = g.requirements()
    OUT.mkdir(exist_ok=True)
    mods = {}
    for cid, items in reqs.items():
        if cid.split(".")[0] not in ("4", "6", "7"):
            continue
        key = "_".join(cid.split(".")[:3 if cid.startswith("4.4.") else 1])
        mods.setdefault(key, []).append((cid, items))
    total = 0
    for key, clauses in mods.items():
        out = [g.HEADER + f"""import FiveGLean.TS29522.Procedure

/-!
# TS 29.522 clause {key.replace('_', '.')}: procedure sentences

Generated by `tools/gen_ts29522_proc.py`. Do not edit by hand.
-/

namespace FiveGLean.TS29522.Proc.C{key}

open FiveGLean.Spec FiveGLean.TS29522.Proc
"""]
        for cid, items in clauses:
            names = []
            for n, s in items:
                total += 1
                name = f"s{g.cid_(cid)}_{n}"
                c = common(s)
                if c:
                    out.append(f"{g.attr(cid, [n])}theorem {name} :\n    {c[0]} :=\n  {c[1]}\n")
                else:
                    names.append(name)
                    out.append(f"{g.attr(cid, [n])}def {name} : Step :=\n{wrap(step(cid, s))}\n")
            if names:
                out.append(f"/-- Steps of clause {cid}. -/\ndef clause{g.cid_(cid)} : List Step :=\n"
                           + wrap_list(names) + "\n")
        out.append(f"end FiveGLean.TS29522.Proc.C{key}\n")
        (OUT / f"Clause{key}.lean").write_text("\n".join(out), encoding="utf-8")
    imports = "\n".join(f"import FiveGLean.TS29522.Proc.Clause{k}" for k in sorted(mods))
    (g.MOD / "Procedures.lean").write_text(
        g.HEADER + imports + "\n\n/-!\n# TS 29.522: every procedure of clauses 4, 6 and 7\n-/\n", encoding="utf-8")
    print(total, "sentences,", len(mods), "modules")


def wrap_list(names):
    lines, cur = [], "  ["
    for x in names:
        if len(cur) + len(x) + 2 > 96:
            lines.append(cur)
            cur = "   "
        cur += x + ", "
    lines.append(cur[:-2] + "]")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
