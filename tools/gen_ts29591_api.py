#!/usr/bin/env python3
"""Generate FiveGLean/TS29591/Apis/*.lean from the converted TS 29.591.

Clause 5 (the NEF southbound APIs) uses the same tables as the SEAL APIs of
TS 29.549, so the table readers of gen_ts29549_api.py and the clause walker of
gen_ts29558_api.py are reused, with the vocabulary of `FiveGLean.TS29549`.
Only identifiers and codes are emitted, never specification prose. The
conditional presence rules of the attribute descriptions are transcribed in
ts29591_rules.txt. Sentences listed in the `hand` entry of the configuration
are formalized by hand in FiveGLean/TS29591/.

gen_ts29548_api.py calls `generate` for TS 29.548.

Usage: python3 -I tools/gen_ts29591_api.py
(after fetch_specs.py and convert_specs.py --ts 29.591)
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_ts29549_api as g  # noqa: E402
import gen_ts29558_api as h  # noqa: E402

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent


def api_name(cfg, here):
    """The API name stated in the introduction clause of the API."""
    for c in here:
        for _, sentence in cfg["_reqs"].get(c, []):
            m = re.search(rf'shall be "({cfg["prefix"]}[^"]*)"', sentence)
            if m:
                return m[1]
    raise SystemExit(f"no API name in {here[0]}")


def shared_provisions(em, cfg, fname, here, reqs_here):
    """Declarations for the sentences that every API repeats: each applies a
    provision of the common clauses to this API. Returns the ids linked."""
    major = here[0].split(".")
    api = g.ident(".".join(major[:2]))
    taken = set()
    for name, pattern, typ, body, doc in cfg["shared"]:
        ids = [i for _, i, s in reqs_here if re.search(pattern, s, re.I if name == "authorization" else 0)
               and i not in taken]
        taken.update(ids)
        for k in range(0, len(ids), 4):
            dname = f"{api}_{name}{k // 4 or ''}"
            em.decl(dname, typ, body.replace("{api_name}", api_name(cfg, here)) if k == 0 else f"{api}_{name}",
                    ids[k:k + 4], f"{doc} (API of clause {'.'.join(major[:2])}).")
    return taken


def generate(cfg):
    """Write the API modules described by `cfg` and report unlinked requirements."""
    ts = cfg["ts"]
    num = ts.replace(".", "")
    h.TS, h.API_PREFIX, h.CLAUSES = num, cfg["prefix"], cfg["clauses"]
    h.USE_PATTERN = cfg["use"]
    h.RAW = ROOT / "raw" / ts[:2] / num
    h.RULES = TOOLS / f"ts{num}_rules.txt"
    h.HAND = cfg.get("hand", set())
    out_dir = ROOT / "FiveGLean" / f"TS{num}" / "Apis"
    reqs, files = h.requirements()
    cfg = dict(cfg, _reqs=reqs)
    rules = h.load_rules()
    g.attr_rules = h.attr_rules
    g.ONE_PER_ROW = True
    out_dir.mkdir(parents=True, exist_ok=True)
    order = [c for c in files if c.startswith(cfg["clauses"])]
    linked, problems = set(), []
    want = {i for rs in reqs.values() for i, _ in rs}
    text_of = dict(sum(reqs.values(), []))
    for fname, prefixes in cfg["files"]:
        em = g.Emitter()
        apis = {}
        here = [c for c in order if any((c + ".").startswith(p) for p in prefixes)]
        reqs_here = [(c, i, s) for c in here for i, s in reqs.get(c, [])
                     if i.split(f"REQ-{num}-")[1] not in h.HAND]
        taken = shared_provisions(em, cfg, fname, here, reqs_here)
        # Sentences whose declaration refers to the tables, so it is emitted after them.
        late = {key: [i for _, i, s in reqs_here if i not in taken and re.search(cfg[key], s)]
                for key in ("negotiation", "suffixes") if key in cfg}
        taken.update(i for ids in late.values() for i in ids)
        for cid in here:
            text = re.sub(r"<span[^>]*>|</span>", "",
                          (h.RAW / files[cid][0]).read_text(encoding="utf-8"))
            key = ".".join(cid.split(".")[:2])
            api = apis.setdefault(key, {"ops": [], "types": [], "enums": [], "features": []})
            rs = [(i, s) for i, s in reqs.get(cid, []) if i not in taken]
            if rs or "<table" in text or "\n|" in text:
                h.clause(em, cid, files[cid][1], text, rs, rules, api)
        major = ".".join(here[0].split(".")[:2])
        n = g.ident(major)
        if late.get("negotiation"):
            em.decl(f"{n}_negotiate", "Features → Features",
                    f"fun offered => negotiate offered {n}_8_features", late["negotiation"],
                    f"Feature negotiation for the features of clause {major}.8.")
        if late.get("suffixes"):
            found = [m[1] for line in em.lines
                     for m in re.finditer(rf"def ({n}_3_\w+_resource) : Resource", line)]
            if not found:
                em.problems.append(f"no resource of clause {major}.3 for the suffixes")
            em.decl(f"{n}_suffixes", "List String", g.lst([f"{r}.uri" for r in found]), late["suffixes"],
                    f"The resource URIs of clause {major}.3, which give the API specific suffixes.")
        for key, api in apis.items():
            n = g.ident(key)
            if api["ops"]:
                em.lines.append(f"/-- Methods and notifications of the API of clause {key}. -/")
                em.lines.append(f"def {n}_operations : List Operation :=\n  {g.lst(api['ops'])}\n")
                em.lines.append("/-- Every redirect response of this API carries a `Location` header. -/")
                em.lines.append(f"theorem {n}_redirects_located :\n    ∀ op ∈ {n}_operations, ∀ r ∈ op.responses,\n"
                                f"      r.status = 307 ∨ r.status = 308 → r.status ∈ op.located := by decide\n")
            if api["types"]:
                em.lines.append(f"/-- Data types of the API of clause {key}. -/")
                em.lines.append(f"def {n}_types : List DataType :=\n  {g.lst(api['types'])}\n")
        ns = f"FiveGLean.TS{num}.Apis"
        head = ("/-\nCopyright (c) 2026 5G-Lean contributors. All rights reserved.\n-/\n"
                f"{cfg['imports']}\n\n"
                f"/-!\n# TS {ts}: {cfg['title']} ({fname}, clause "
                f"{', '.join(p.rstrip('.') for p in prefixes)})\n\n"
                f"Generated by `tools/gen_ts{num}_api.py` from the specification tables.\n"
                "Do not edit by hand.\n-/\n\n"
                f"namespace {ns}\n\nopen FiveGLean.Spec\nopen FiveGLean.TS29549\n\n"
                "set_option maxRecDepth 4000\n\n")
        (out_dir / f"{fname}.lean").write_text(head + "\n".join(em.lines) + f"\nend {ns}\n",
                                               encoding="utf-8")
        linked |= em.linked | taken
        problems += em.problems
    linked |= {f"REQ-{num}-{x}" for x in h.HAND}
    missing = sorted(want - linked)
    print(f"linked {len(linked & want)}/{len(want)}; missing {len(missing)}; problems {len(problems)}")
    for m in missing:
        print("  missing", m.split("-", 2)[2], text_of[m][:100])
    for p in problems[:20]:
        print("  ", p)


# Sentences of clause 5 formalized by hand in FiveGLean/TS29591/Constraints.lean.
HAND = {
    "5.1.6.2.4-001", "5.1.6.2.4-002", "5.1.6.2.4-003", "5.1.6.2.4-004", "5.1.6.2.4-005",
    "5.1.6.2.8-001", "5.8.3.2.3.1-003", "5.8.6.2.2-002", "5.8.6.2.2-003", "5.8.6.2.3-001",
    "5.9.6.2.2-001", "5.9.6.2.3-001", "5.6.1-007",
}

CONFIG = {
    "ts": "29.591",
    "hand": HAND,
    "title": "NEF southbound API definitions",
    "prefix": r"nnef-",
    "use": r"shall use the N",
    "imports": ("import FiveGLean.TS29501.Uri\nimport FiveGLean.TS29549.Framework\n"
                "import FiveGLean.TS29591.Sbi"),
    "negotiation": r"They shall be negotiated using the extensibility mechanism",
    "suffixes": r"shall be set as described in clause 5\.",
    "shared": [
        ("uri", r"request URIs used in HTTP requests",
         "String → String → String", 'fun apiRoot suffix => apiUri apiRoot "{api_name}" "v1" ++ "/" ++ suffix',
         "Structure of the request URIs"),
        ("apiUri", r"^The API URI of", "String → String",
         'fun apiRoot => apiUri apiRoot "{api_name}" "v1"', "The API URI"),
        ("apiRoot", r"\{apiRoot\} shall be set", "FiveGLean.TS29501.ApiUri → String",
         "FiveGLean.TS29501.apiRoot", "The `apiRoot` of TS 29.501"),
        ("http", r"HTTP/2", "FiveGLean.TS29500.HttpVersion → Bool → Bool → Bool", "Sbi.transportOk",
         "HTTP version and transport"),
        ("contentType", r"shall be used as content type|use of the JSON format|Problem Details",
         "Bool → FiveGLean.TS29500.MediaType", "Sbi.contentType", "Content types of the bodies"),
        ("headers", r"HTTP custom header fields",
         "FiveGLean.TS29500.ReqHeaders.CustomHeaderName → Bool → Bool", "Sbi.headerSupported",
         "Custom HTTP headers"),
        ("notifications", r"Notifications shall comply", "String → String → FiveGLean.TS29558.HttpReq",
         "Sbi.notify", "Delivery of notifications"),
        ("errorResponse", r"HTTP error responses shall be supported", "Nat → Option String → Sbi.ErrorReply",
         "Sbi.errorReply", "HTTP error responses"),
        ("errors", r"Protocol errors and application errors",
         "FiveGLean.TS29500.HttpMethod → List FiveGLean.TS29500.ErrorCauseEntry", "Sbi.mandatoryErrors",
         "Protocol and application errors to support"),
        ("authorization", r"may be authorized by means of the OAuth2",
         "Bool → Nat → List String → Option FiveGLean.TS29500.BearerToken → FiveGLean.TS29500.AuthResult",
         "Sbi.authorizeRequest", "OAuth2 authorization by local configuration"),
        ("token", r"prior to consuming services", "Bool → Option FiveGLean.TS29500.BearerToken → Bool",
         "Sbi.mayConsume", "A consumer obtains a token first"),
    ],
    "clauses": ("5.",),
    "files": [("EventExposure", ["5.1."]), ("EasDeployment", ["5.2."]),
              ("TrafficInfluence", ["5.3."]), ("EcsAddress", ["5.4."]),
              ("DnaiMapping", ["5.5."]), ("UeId", ["5.6."]), ("VflInference", ["5.7."]),
              ("Inference", ["5.8."]), ("VflTraining", ["5.9."]), ("Training", ["5.10."])],
}

if __name__ == "__main__":
    generate(CONFIG)
