#!/usr/bin/env python3
"""Generate FiveGLean/TS29549/Procedures/*.lean from the converted TS 29.549.

For every service operation clause of clause 5, reads the sentences of the
standard request and response pattern and emits an `Exchange` with the theorems
that state what each group of sentences requires. Only identifiers and codes are
emitted, never specification prose. Sentences outside the pattern are listed by
`--hand` and formalized in FiveGLean/TS29549/Behaviour*.lean.

Usage: python3 -I tools/gen_ts29549_proc.py [--hand]
(after fetch_specs.py and convert_specs.py --ts 29.549)
"""
import hashlib
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract_reqs as e  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
RAW = ROOT / "raw" / "29" / "29549"
OUT = ROOT / "FiveGLean" / "TS29549" / "Procedures"

# Sentences with behaviour of their own, not covered by the standard pattern.
EXTRA = (r"[Pp]artial|immediat|\bonly\b|feature(?!s? for the)|not replace|not be updated|shall not|"
         r"location criteria|DS-TT|Npcf|Nnef|interact|store|monitoring events|QoS monitoring data|match")
# Standard sentences that the words above would otherwise exclude.
STANDARD = r"in case the HTTP (PUT|PATCH) method is used|authori[sz]ed to store"

FILES = [("Location", ["5.2."]), ("GroupConfig", ["5.3.", "5.4."]),
         ("NetworkResource", ["5.5."]), ("EventsKeys", ["5.6.", "5.7.", "5.8.", "5.9.", "5.10."]),
         ("AnalyticsA", [f"5.11.{i}." for i in range(1, 8)]),
         ("AnalyticsB", [f"5.11.{i}." for i in range(8, 16)]),
         ("DigitalAsset", ["5.14."])]

SERVERS = [("A-ADRF", "A-ADRF"), ("A-DCCF", "A-DCCF"), ("ADAE", "ADAE server"),
           ("NRM|network resource management", "NRM server"),
           ("LM |LM Server|location management", "LM server"),
           ("[Gg]roup management", "group management server"),
           ("CM Server|[Cc]onfiguration management", "CM server"),
           ("KM |[Kk]ey management", "KM server"), ("IM Server|[Ii]dentity management", "IM server"),
           ("DA [Ss]erver", "DA server"), ("SEAL [Ss]erver", "SEAL server")]


def requirements():
    meta = json.loads((RAW / "index.json").read_text(encoding="utf-8"))
    _, reqs = e.process_ts(RAW, recover=False)
    out = {}
    for cl in meta["clauses"]:
        cid = cl["clause"]
        if not cid.startswith("5."):
            continue
        text = (RAW / cl["file"]).read_text(encoding="utf-8")
        by, order = {}, []
        for u in e.units(text):
            for s in e.sentences(u):
                by[hashlib.sha256(s.encode("utf-8")).hexdigest()] = s
                order.append(s)
        rs = [(r["id"], by[r["sha256"]]) for r in reqs if r["clause"] == cid]
        if rs:
            out[cid] = (cl["title"], rs, " ".join(order))
    return out


# Clauses that describe server behaviour outside the request and response pattern.
HAND_CLAUSES = ("5.2.3", "5.2.5", "5.2.6", "5.3.2", "5.5.2")


def facet(s):
    if re.search(r'"30[78]', s):
        return "redirect"
    if re.search(EXTRA, s) and not re.search(STANDARD, s) and not re.match(r"(If|In order).*(send|invoke)", s):
        return "hand"
    if re.search(r"(shall|may) (then )?(send|invoke)\b.*\b(HTTP|GET|PUT|POST|PATCH|DELETE|operation)|"
                 r"by sending an HTTP|shall invoke|send to the .* either", s):
        return "send"
    if re.search(r"in case the HTTP (PUT|PATCH) method is used|^The (body|request body|GET message|POST message)|"
                 r"^The (request )?(URI|body|message) (may|shall) include", s):
        return "send"
    if re.search(r"^Upon (receiving|reception|receipt|the receipt)\b.*(shall|:)", s) and not re.search(r'respond with.*"2|process', s):
        return "authz"
    if re.search(r"errors? occur|unable to|On failure|on failure|not able|not authori[sz]ed|in case of (an )?error|error case|receives an error", s):
        return "failure"
    if re.search(r"^(verify|check|determine)|shall (first )?(verify|check)", s):
        return "authz"
    if re.search(r'"20\d|204 No Content|Upon success, the .* shall respond with either', s):
        return "success"
    if re.search(r"authori[sz]ed.*shall\b.*[;:]$|\b(create|delete|update|modify|return)s?\b", s):
        return "effect"
    if re.search(r"process", s):
        return "process"
    return "hand"


def q(s):
    return '"' + s + '"'


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def responder(title, sends, text):
    for s in sends:
        m = re.search(r"(?:send|invoke)\b.*?\bto (?:the |an |a )?(.*)", s)
        if m:
            for pat, name in SERVERS:
                if re.match(r"[^,]{0,40}?(" + pat + ")", m[1]):
                    return name
    for pat, name in SERVERS:
        if re.search(r"Upon [^.]*?, the (" + pat + ")", text):
            return name
    for pat, name in SERVERS:
        if re.search(pat, text):
            return name
    return "SEAL server"


def initiator(sends, text):
    for s in sends + [text]:
        m = re.search(r"\b(VAL [Ss]erver|service consumer|Service consumer|SEAL Server|consumer|"
                      r"ADAE [Ss]erver|ADAES|LM Server|NRM [Ss]erver|DA [Ss]erver|location management server) "
                      r"(?:shall|may) (?:then )?(?:send|invoke)", s)
        if m:
            return m[1][0].upper() + m[1][1:] if m[1] != "service consumer" else "service consumer"
    return "service consumer"


def exchange(title, rs, text):
    sends = [s for _, s in rs if facet(s) == "send"]
    send_text = " ".join(sends) or text
    methods = []
    for m in re.findall(r"\b(GET|PUT|POST|PATCH|DELETE)\b", send_text):
        if m.lower() not in methods:
            methods.append(m.lower())
    if not methods:
        methods = [m.lower() for m in dict.fromkeys(re.findall(r"\b(GET|PUT|POST|PATCH|DELETE)\b", text))]
    if not methods:
        methods = ["post"] if re.search(r"[Nn]otif|[Ss]ubscri|[Cc]reat|[Ss]tor", title + text) else []
        if re.search(r"[Uu]nsubscri|[Dd]elet", title):
            methods = ["delete"]
    notify = bool(re.search(r"[Nn]otify|[Nn]otifi", title)) and not re.search(r"[Ss]ubscri", title)
    if notify:
        effect = "notify"
    elif methods[:1] == ["delete"]:
        effect = "delete"
    elif methods[:1] in (["put"], ["patch"]):
        effect = "create" if re.search(r'"201|create', text) and re.search(r"[Cc]reat", title) else "update"
    elif methods[:1] == ["get"]:
        effect = "read"
    elif re.search(r'"201|shall (then |also )?create|create(s)? a(n)? (new )?(\S+ )*?resource', text):
        effect = "create"
    else:
        effect = "execute"
    codes = [int(c) for c in re.findall(r'"(2\d\d)', text)]
    codes = list(dict.fromkeys(codes))
    bodies = list(dict.fromkeys(re.findall(r"(?:the |within the )([A-Z]\w+) data (?:structure|type)", send_text)))
    start, end = initiator(sends, text), responder(title, sends, text)
    if notify:
        m = re.search(r"to (?:the |a |an )?(?:previously subscribed )?(VAL [Ss]erver|[Ss]ervice consumer|SEAL [Ss]erver|consumer)", send_text + " " + text)
        start, end = (end if start == "service consumer" else start), (m[1] if m else "service consumer")
    canon = {"VAL Server": "VAL server", "Service consumer": "service consumer", "consumer": "service consumer",
             "Consumer": "service consumer", "SEAL Server": "SEAL server", "Location management server": "LM server",
             "LM Server": "LM server", "ADAE Server": "ADAE server", "ADAES": "ADAE server",
             "NRM Server": "NRM server", "DA Server": "DA server"}
    start, end = canon.get(start, start), canon.get(end, end)
    return (f"{{ initiator := {q(start)}, responder := {q(end)},\n"
            f"    methods := {lst(['.' + m for m in methods])}, bodies := {lst([q(b) for b in bodies])},\n"
            f"    success := {lst([str(c) for c in codes])}, effect := .{effect} }}"), methods, codes, effect


# Statements of each facet, as (suffix, statement, proof).
def statements(n, facet_name, methods, codes, effect):
    x = f"{n}"
    req = f"(r : Incoming)"
    if facet_name == "authz":
        return [("unauthorized", f"{req} (h : r.authorized = false) :\n    400 ≤ ({x}.serve r).status ∧ ({x}.serve r).applied = none", f"{x}.serve_unauthorized r h"),
                ("applied", f"{req} (e : Effect) (h : ({x}.serve r).applied = some e) :\n    r.authorized = true ∧ e = {x}.effect", f"{x}.applied_authorized r e h")]
    if facet_name == "failure":
        return [("failure", f"{req} (e : ErrorStatus) (hf : r.failure = some e)\n    (hr : r.redirect = none) :\n    400 ≤ ({x}.serve r).status ∧ ({x}.serve r).applied = none", f"{x}.serve_failure r e hf hr")]
    if facet_name in ("success", "effect", "process"):
        ok = f"{req} (hm : r.method ∈ {x}.methods)\n    (ha : r.authorized = true) (hf : r.failure = none) (hr : r.redirect = none) :"
        out = [("success", f"{ok}\n    {x}.serve r = {{ status := {x}.successStatus r.noContent, applied := some .{effect} }}", f"{x}.serve_success r hm ha hf hr"),
               ]
        if codes:
            out.append(("status", f":\n    {x}.successStatus false = {codes[0]}", "rfl"))
        if codes and 204 in codes and codes[0] != 204:
            out.append(("noContent", f":\n    {x}.successStatus true = 204", "rfl"))
        out.append(("authorizedOnly", f"{req} (e : Effect) (h : ({x}.serve r).applied = some e) :\n    r.authorized = true", f"({x}.applied_authorized r e h).1"))
        out.append(("errorBlocks", f"{req} (e : ErrorStatus) (hf : r.failure = some e)\n    (hr : r.redirect = none) : ({x}.serve r).applied = none", f"({x}.serve_failure r e hf hr).2"))
        return out
    if facet_name == "redirect":
        return [("redirect", f"{req} (uri : String) (p : Bool) (hm : r.method ∈ {x}.methods)\n    (ha : r.authorized = true) (hr : r.redirect = some (uri, p)) :\n    (({x}.serve r).status = 307 ∨ ({x}.serve r).status = 308) ∧\n      ({x}.serve r).location = some uri ∧ ({x}.serve r).applied = none", f"{x}.serve_redirect r uri p hm ha hr")]
    raise ValueError(facet_name)


def main():
    data = requirements()
    hand = []
    OUT.mkdir(parents=True, exist_ok=True)
    total = 0
    for fname, prefixes in FILES:
        lines = []
        for cid, (title, rs, text) in data.items():
            if not any((cid + ".").startswith(p) for p in prefixes):
                continue
            groups = {}
            for rid, s in rs:
                groups.setdefault("hand" if cid in HAND_CLAUSES else facet(s), []).append(rid)
            if cid in HAND_CLAUSES:
                hand += rs
                continue
            hand += [(rid, s) for rid, s in rs if facet(s) == "hand"]
            groups.pop("hand", None)
            if not groups:
                continue
            body, methods, codes, effect = exchange(title, rs, text)
            if not methods:
                hand += [(rid, s) for rid, s in rs if facet(s) != "hand"]
                continue
            n = "p" + cid.replace(".", "_")
            send = groups.pop("send", [])

            def attr(ids):
                return "@[req " + " ".join(q(i) for i in ids) + "]\n" if ids else ""

            lines.append(f"/-- Service operation of clause {cid}. -/\n{attr(send[:4])}def {n} : Exchange :=\n  {body}\n")
            total += len(send[:4])
            for k in range(4, len(send), 4):
                lines.append(f"/-- Request of clause {cid}: the methods the initiator uses. -/\n{attr(send[k:k + 4])}"
                             f"theorem {n}_methods{k // 4} : {n}.methods = {lst(['.' + m for m in methods])} := rfl\n")
                total += len(send[k:k + 4])
            # Success and effect sentences share their statements.
            merged = {}
            for name, ids in groups.items():
                key = "success" if name in ("success", "effect", "process") else name
                merged.setdefault(key, []).extend(ids)
            for name, ids in merged.items():
                sts = statements(n, name, methods, codes, effect)
                chunks = [ids[k:k + 4] for k in range(0, len(ids), 4)]
                if len(chunks) > len(sts):
                    raise SystemExit(f"{cid} {name}: {len(ids)} ids for {len(sts)} statements")
                for (suffix, stmt, proof), chunk in zip(sts, chunks):
                    sep = " " if not stmt.startswith(":") else " "
                    lines.append(f"/-- Clause {cid}: {suffix} case of the operation. -/\n{attr(chunk)}"
                                 f"theorem {n}_{suffix}{sep}{stmt} :=\n  {proof}\n")
                    total += len(chunk)
        ns = "FiveGLean.TS29549.Procedures"
        head = ("/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
                "import FiveGLean.TS29549.Exchange\n\n"
                f"/-!\n# TS 29.549: SEAL service operations ({fname}, clause {', '.join(p.rstrip('.') for p in prefixes)})\n\n"
                "Generated by `tools/gen_ts29549_proc.py` from the specification text.\nDo not edit by hand.\n-/\n\n"
                f"namespace {ns}\n\nopen FiveGLean.Spec\n\n")
        (OUT / f"{fname}.lean").write_text(head + "\n".join(lines) + f"\nend {ns}\n", encoding="utf-8")
    print(f"linked {total}; hand {len(hand)}")
    if "--hand" in sys.argv:
        for rid, s in hand:
            print(rid[10:], s)


if __name__ == "__main__":
    main()
