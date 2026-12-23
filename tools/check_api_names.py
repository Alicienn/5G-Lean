#!/usr/bin/env python3
"""Check the protocol names written in the API modules against the specifications.

The Lean models of the service based APIs hold URIs, JSON attribute names,
enumeration values, error causes and feature names as string literals. The build
and the audit cannot tell a real name from an invented one. This tool looks
every such literal up in the specification it models:

* the OpenAPI files shipped in the specification archives (paths, methods,
  status codes, attribute names, enumeration values) and the ABNF file of the
  custom headers;
* the converted text of the specification (tables of causes, features,
  resources).

It reports a finding when

* ``path``: a URI is not a run of segments of any resource of any API
  specification;
* ``method``: an HTTP method written next to a URI is not defined for it;
* ``status``: a success code or an error status written next to an operation is
  not among its responses in the OpenAPI file;
* ``cause``: an application error cause is defined neither by its
  specification nor by the common ones;
* ``name``: a literal is found neither in its own specification nor in any
  other API specification.

Findings that are correct are listed, with the reason, in
``tools/api_names_allow.txt``. The tool exits with 1 when a finding is not listed.
See docs/API_NAMES.md for what it can and cannot detect.

Usage: python3 -I tools/check_api_names.py [--report FILE] [--elsewhere]
(after fetch_specs.py and convert_specs.py; needs PyYAML, see
tools/requirements-api.txt)
"""
import argparse
import collections
import json
import re
import sys
import zipfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "FiveGLean"
RAW = ROOT / "raw"
ZIPS = ROOT / ".cache" / "specs" / "zip"
LOCK = ROOT / "specs" / "specs.lock"
ALLOW = Path(__file__).resolve().parent / "api_names_allow.txt"

# The API specifications that are modelled. 29.500, 29.501, 29.513, 29.561 and
# 26.501 ship no OpenAPI file and are checked against their text only.
SPECS = [
    "26.501", "26.512", "29.122", "29.222", "29.500", "29.501", "29.502", "29.503",
    "29.504", "29.505", "29.507", "29.509", "29.510", "29.512", "29.513", "29.514", "29.518",
    "29.519", "29.520", "29.522", "29.531", "29.548", "29.549", "29.558", "29.561",
    "29.562", "29.565", "29.571", "29.572", "29.573", "29.591",
]

# The specifications whose error causes apply to every API.
COMMON = ("29.500", "29.501", "29.571", "29.122")

METHODS = ("get", "put", "post", "patch", "delete", "options", "head")


# --------------------------------------------------------------- Lean sources

TOKEN = re.compile(
    r"""(?P<str>"(?:[^"\\]|\\.)*")
      |(?P<line>--[^\n]*)
      |(?P<block>/-)
      |(?P<chr>'(?:[^'\\]|\\.)')
      |(?P<ident>[^\W\d][\w'.]*)
      |(?P<num>\d+)
      |(?P<op>\+\+|:=|=>|⟨|⟩|[(){}\[\],]|\S)""",
    re.VERBOSE,
)

Tok = collections.namedtuple("Tok", "kind text line decl")

# Commands after which the literals are test data, not protocol names.
TEST_COMMANDS = {"#guard", "#eval", "example"}
COMMANDS = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(#guard|#eval|example|def|theorem|structure|inductive|instance|abbrev|class)\b\s*"
    r"([^\s:({\[]*)")


def lex(text):
    """The tokens of a Lean file without comments, each with its line and the
    name of the command that holds it."""
    lines = text.split("\n")
    owner, current = [], ""
    for ln in lines:
        m = COMMANDS.match(ln)
        if m:
            current = m.group(1) if m.group(1) in TEST_COMMANDS else m.group(2)
        owner.append(current)
    out, pos, line = [], 0, 1
    while True:
        m = TOKEN.search(text, pos)
        if not m:
            return out
        line += text.count("\n", pos, m.start())
        kind, end = m.lastgroup, m.end()
        if kind == "block":
            depth = 1
            while depth and end < len(text):
                n = re.compile(r"/-|-/").search(text, end)
                if not n:
                    end = len(text)
                    break
                depth += 1 if n.group() == "/-" else -1
                end = n.end()
        elif kind not in ("line", "chr"):
            out.append(Tok(kind, m.group(), line, owner[line - 1]))
        line += text.count("\n", m.start(), end)
        pos = end


def unquote(s):
    return s[1:-1].replace('\\"', '"').replace("\\\\", "\\")


OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
CLOSE = {v: k for k, v in OPEN.items()}


def skip_operand(toks, i):
    """Index after the operand of `++` that starts at `i`."""
    n = len(toks)
    while i < n:
        t = toks[i]
        if t.text in OPEN:
            depth = 0
            while i < n:
                if toks[i].text in OPEN:
                    depth += 1
                elif toks[i].text in CLOSE:
                    depth -= 1
                    if not depth:
                        break
                i += 1
            i += 1
        elif t.kind in ("ident", "num", "str"):
            i += 1
        else:
            return i
        # An application such as `toString id` goes on while the line does.
        if i < n and toks[i].line != t.line:
            return i
        if i < n and toks[i].text in ("++", ",", ")", "]", "}", "⟩", "=", ":="):
            return i
    return i


def literals(toks):
    """(value, index of the first token) of the literals of a file; the pieces of
    a `++` chain are joined, each non literal operand written `{}`."""
    used = set()
    for i, t in enumerate(toks):
        if t.kind != "str" or i in used:
            continue
        value = unquote(t.text)
        start = i
        if i >= 2 and toks[i - 1].text == "++" and toks[i - 2].kind == "ident":
            value = "{}" + value
        j = i + 1
        while j + 1 < len(toks) and toks[j].text == "++":
            k = j + 1
            if toks[k].kind == "str":
                value += unquote(toks[k].text)
                used.add(k)
                j = k + 1
            else:
                value += "{}"
                j = skip_operand(toks, k)
        yield value, start


# Positions that hold a predicate of the model, not a protocol name: the atom of
# a condition, the second argument of a `content` rule, and the like. In them
# only names that look like protocol constants are checked.
FLAG_POSITIONS = {(".atom", 0), (".context", 0), (".content", 1), (".mapKey", 1), ("F", 0)}
MODALS = {"shall", "shallNot", "may", "should"}


def position(toks, start):
    """`(head, argument index)` of the application that holds the literal at
    `start`, for example `(".content", 1)`."""
    j, arg, depth = start - 1, 0, 0
    while j >= 0:
        t = toks[j]
        if t.text in CLOSE:
            depth += 1
        elif t.text in OPEN:
            if not depth:
                break
            depth -= 1
            arg += not depth
        elif not depth:
            if t.kind == "str":
                arg += 1
            elif t.kind == "ident":
                dotted = "." if j and toks[j - 1].text == "." else ""
                return dotted + t.text, arg
            elif t.text in (",", ":=", "=>", "++", "|", "="):
                break
        j -= 1
    return None, arg


# --------------------------------------------------------- Specification side

def segments(path):
    """Path segments, every variable written `{}`."""
    path = re.sub(r"\$?\{[^{}]*\}|<[^<>]*>", "{}", path)
    path = re.sub(r"(?<=[^/])\{\}$", "/{}", path)  # `".../v1" ++ resource`
    return tuple(s for s in path.split("/") if s)


class Api:
    """Names defined by the OpenAPI files and the text of one specification."""

    def __init__(self):
        self.words = set()
        self.paths = collections.defaultdict(dict)  # segments -> {method: statuses}

    def defines(self, name):
        """Whether the specification writes `name`. Header names are compared
        without case (RFC 9110), service operations also without the `Nxxx_` of
        their service."""
        if name in self.words:
            return True
        if name.islower() and "-" in name:
            return name in self.lower
        return "_" in name and name in self.operations

    def index(self):
        self.lower = {w.lower() for w in self.words}
        self.operations = {w.split("_", 1)[1] for w in self.words
                           if re.match(r"N[a-z0-9]+_", w)}

    def add_text(self, text):
        text = re.sub(r"\\([\\`*_{}\[\]<>()#+\-.!|~^$\"'])", r"\1", text)
        text = text.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")
        text = text.replace("‑", "-").replace("–", "-")
        text = re.sub("[\u00ad\u200b\u200c\u200d\u2060\ufeff]", "", text)  # invisible
        text = re.sub(r"\*+(?=[\w{}/])|(?<=[\w{}/])\*+", "", text)  # emphasis
        for w in re.findall(r"[A-Za-z0-9_+.\-]+", text):
            self.words.add(w.strip(".-"))
            self.words.update(p for p in w.split(".") if p)
        # Media types and URIs written in the text.
        for w in re.findall(r"[A-Za-z0-9_+.\-]+/[A-Za-z0-9_+.\-]+", text):
            self.words.add(w.strip("."))
        for w in re.findall(r"(?:\{[A-Za-z]*(?:Root|Uri)\}|(?<![\w}])/)[A-Za-z0-9_{}<>.\-/]+", text):
            seg = segments(re.sub(r"^\{[A-Za-z]*\}", "", w).rstrip("."))
            if seg:
                self.paths.setdefault(seg, {})

    def add_openapi(self, doc):
        base = ()
        servers = doc.get("servers") or []
        if servers:
            base = segments(re.sub(r"^\{apiRoot\}", "", servers[0].get("url", "")))
        self.words.update(base)
        for path, item in (doc.get("paths") or {}).items():
            full = base + segments(path)
            self.words.update(segments(path))
            for method, op in (item or {}).items():
                if method in METHODS:
                    codes = self.paths[full].setdefault(method, set())
                    codes.update(str(c) for c in (op.get("responses") or {}))
        self._walk(doc)

    def _walk(self, node):
        if isinstance(node, dict):
            for key, value in node.items():
                key = str(key)
                if key in ("description", "summary", "title"):
                    if isinstance(value, str):
                        continue
                if key in ("properties", "headers", "schemas") and isinstance(value, dict):
                    self.words.update(str(k) for k in value)
                if key in ("enum", "required") and isinstance(value, list):
                    self.words.update(str(v) for v in value)
                if key == "name" and isinstance(value, str):
                    self.words.add(value)
                if key == "content" and isinstance(value, dict):
                    self.words.update(str(k) for k in value)
                if key == "security" and isinstance(value, list):
                    for entry in value:
                        for scopes in (entry or {}).values():
                            self.words.update(str(s) for s in scopes)
                if key == "scopes" and isinstance(value, dict):
                    self.words.update(str(k) for k in value)
                self._walk(value)
        elif isinstance(node, list):
            for value in node:
                self._walk(value)


def load_specs():
    lock = {e["ts"]: e for e in json.loads(LOCK.read_text(encoding="utf-8"))}
    loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    apis = {}
    for ts in SPECS:
        api = apis[ts] = Api()
        num = ts.replace(".", "")
        clauses = sorted((RAW / ts[:2] / num).glob("*.md"))
        if not clauses:
            sys.exit(f"check_api_names: {ts} is not converted (run convert_specs.py --ts {ts})")
        for f in clauses:
            api.add_text(f.read_text(encoding="utf-8"))
        archive = ZIPS / lock[ts]["file"]
        if not archive.exists():
            sys.exit(f"check_api_names: {archive} is missing (run fetch_specs.py --ts {ts})")
        with zipfile.ZipFile(archive) as z:
            for name in sorted(z.namelist()):
                if name.endswith(".abnf"):
                    api.add_text(z.read(name).decode("utf-8-sig"))
                elif name.endswith((".yaml", ".yml")):
                    text = z.read(name).decode("utf-8-sig").replace("\t", "  ")
                    api.add_openapi(yaml.load(text, Loader=loader))
        api.index()
    return apis


# -------------------------------------------------------------------- Checks

def kind_of(value):
    """The kind of protocol name a literal looks like, or None for other text."""
    if not value or value != value.strip() or any(c.isspace() for c in value):
        return None
    if value.startswith("REQ-"):  # requirement identifier of `@[req]`
        return None
    if re.fullmatch(r"(application|multipart|text|image|audio|video)/[A-Za-z0-9.+\-]+", value):
        return "media"
    if "/" in value:
        ok = re.fullmatch(r"[A-Za-z0-9_{}<>.\-/]+", value)
        return "path" if ok and re.search(r"[a-z]{2}", value) else None
    if "=" in value:
        return "condition" if re.fullmatch(r"[\w.]+=[\w,.\-]+", value) else None
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_+.:\-]*", value) or len(value) < 3:
        return None
    return "name"


def is_constant(word):
    """An enumeration value, a cause or a feature name: `UPPER_CASE`, or a
    capital followed by lower case letters."""
    return bool(re.fullmatch(r"[A-Z][A-Z0-9]*(_[A-Z0-9]+)+|[A-Z]+[a-z0-9]+[A-Z][A-Za-z0-9]*", word))


def is_run(needle, hay):
    """Whether `needle` is a contiguous run of `hay`; `{}` of the model matches
    any segment, and `{}` of the specification matches a version such as `v1`."""
    n = len(needle)
    return any(all(a == "{}" or a == b or (b == "{}" and re.fullmatch(r"v\d+", a))
                   for a, b in zip(needle, hay[i:i + n]))
               for i in range(len(hay) - n + 1))


def path_matches(seg, apis, ts):
    """The resources that `seg` is a run of: those of its own specification when
    there are any, else those of every specification."""
    for pool in ([apis[ts]], apis.values()):
        hits = [(full, ops) for api in pool for full, ops in api.paths.items()
                if is_run(seg, full)]
        if hits:
            return hits
    return []


def is_action(toks, i):
    """Whether the literal at `i` names the action of a duty:
    `..., "takeDefaultHandling", .may, ...`."""
    tail = [t.text for t in toks[i + 1:i + 4]]
    return len(tail) == 3 and tail[:2] == [",", "."] and tail[2] in MODALS


def is_cause(toks, i, value):
    """Whether the literal at `i` is written as an application error cause."""
    if not re.fullmatch(r"[A-Z][A-Z0-9]*(_[A-Z0-9]+)+", value):
        return False
    head, _ = position(toks, i)
    if head and re.search(r"(?i)problem|cause|\.error$|Error$", head):
        return True
    if i >= 2 and toks[i - 1].text == "some" and toks[i - 2].text == ":=":
        return i >= 3 and toks[i - 3].text == "cause"
    if i >= 2 and toks[i - 1].text == ":=":
        return toks[i - 2].text == "cause"
    # `(403, "CAUSE")`
    return i >= 3 and toks[i - 1].text == "," and toks[i - 2].kind == "num" \
        and len(toks[i - 2].text) == 3


def operation_after(toks, start):
    """`(method, success codes, error statuses)` written around the path literal
    at `start`: `method := .m ... path := "..."`, `⟨.m, "..."⟩` or
    `("...", .m)`."""
    method, after = None, [t.text for t in toks[start + 1:start + 4]]
    if len(after) == 3 and after[:2] == [",", "."] and after[2] in METHODS:
        method = after[2]  # `("path", .m)`
    i = start - 1
    while method is None and i >= max(1, start - 8):
        if toks[i].text in (")", "]", "}", "⟩"):
            break
        if toks[i - 1].text == "." and toks[i].text in METHODS:
            method = toks[i].text
        elif toks[i].text.startswith(".") and toks[i].text[1:] in METHODS:
            method = toks[i].text[1:]
        i -= 1
    if method is None:
        return None, [], []
    success, errors = [], []
    depth, j = 0, start
    while j < len(toks) and j < start + 200:
        t = toks[j]
        if t.text in OPEN:
            depth += 1
        elif t.text in CLOSE:
            depth -= 1
            if depth < 0:
                break
        elif t.text in ("success", "causes") and toks[j + 1].text == ":=":
            k, level, items = j + 2, 0, []
            while k < len(toks):
                if toks[k].text == "[":
                    level += 1
                elif toks[k].text == "]":
                    level -= 1
                    if not level:
                        break
                elif toks[k].kind == "num" and len(toks[k].text) == 3:
                    items.append(toks[k].text)
                if not level:
                    break
                k += 1
            (success if t.text == "success" else errors).extend(items)
        j += 1
    return method, success, errors


Finding = collections.namedtuple("Finding", "ts check value file line decl detail")


def check_file(path, ts, apis, elsewhere):
    toks = lex(path.read_text(encoding="utf-8"))
    rel = path.relative_to(ROOT).as_posix()
    own = apis[ts]
    for value, i in literals(toks):
        t = toks[i]
        if t.decl in TEST_COMMANDS:
            continue

        def finding(check, detail=""):
            return Finding(ts, check, value, rel, t.line, t.decl, detail)

        kind = kind_of(value)
        if is_cause(toks, i, value):
            if not any(apis[n].defines(value) for n in (ts, *COMMON)):
                yield finding("cause")
        elif kind == "path":
            seg = segments(value)
            while seg and seg[0] == "{}":
                seg = seg[1:]
            if not seg:
                continue
            hits = path_matches(seg, apis, ts)
            if not hits:
                # A JSON pointer (`/sequenceNumber`) names attributes.
                if all(re.fullmatch(r"[a-z]+[A-Z]\w*", x) and own.defines(x) for x in seg):
                    continue
                yield finding("path")
                continue
            method, success, errors = operation_after(toks, i)
            if method is None:
                continue
            # Only the resources that end where the model's path ends define it.
            ends = [ops for full, ops in hits
                    if ops and len(full) >= len(seg) and is_run(seg, full[-len(seg):])]
            if not ends:
                continue
            ops = [o[method] for o in ends if method in o]
            if not ops:
                yield finding("method", method.upper())
                continue
            codes = set().union(*ops)
            missing = sorted({c for c in success + errors if c not in codes})
            if missing:
                yield finding("status", f"{method.upper()} {','.join(missing)}")
        elif kind in ("name", "media", "condition"):
            word = value.strip(".-:")
            if kind == "media":
                parts = [word]
            elif kind == "condition":  # `attribute=VALUE` of a condition atom
                parts = [p for p in re.split(r"[=,]", word) if p and is_constant(p)]
            else:
                # `a.b` a nested attribute, `a+b` several, `a:b` a qualified name
                parts = [p for p in re.split(r"[:+.]", word) if p]
                if (position(toks, i) in FLAG_POSITIONS and not is_constant(word)) \
                        or is_action(toks, i):
                    continue
            if all(own.defines(p) for p in parts):
                continue
            others = sorted(n for n, a in apis.items() if all(a.defines(p) for p in parts))
            if not others:
                yield finding("name")
            elif elsewhere:
                yield finding("elsewhere", ",".join(others[:4]))


def module_files():
    for ts in SPECS:
        directory = LEAN / ("TS" + ts.replace(".", ""))
        files = sorted(directory.rglob("*.lean")) if directory.is_dir() else []
        for f in files:
            if not f.stem.endswith("Tests") and "Test" not in f.stem:
                yield ts, f


def load_allow():
    """`{(ts, check, value): reason}` from lines `ts check value # reason`."""
    allow = {}
    if ALLOW.exists():
        for n, line in enumerate(ALLOW.read_text(encoding="utf-8").splitlines(), 1):
            if not line.strip() or line.startswith("#"):
                continue
            entry, _, reason = line.partition(" # ")
            fields = entry.split()
            if len(fields) != 3 or not reason.strip():
                sys.exit(f"{ALLOW.name}:{n}: expected `ts check value # reason`")
            allow[tuple(fields)] = reason.strip()
    return allow


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--report", type=Path, help="write every finding to this TSV file")
    ap.add_argument("--elsewhere", action="store_true",
                    help="also list names found only in another specification (information)")
    args = ap.parse_args()
    apis = load_specs()
    findings = [f for ts, path in module_files()
                for f in check_file(path, ts, apis, args.elsewhere)]
    if args.report:
        args.report.write_text("".join(
            "\t".join(str(x) for x in f) + "\n" for f in findings), encoding="utf-8")
    allow = load_allow()
    failures = [f for f in findings
                if f.check != "elsewhere" and (f.ts, f.check, f.value) not in allow]
    for f in failures:
        print(f"{f.file}:{f.line}: {f.check} {f.value!r} {f.detail} (TS {f.ts}, {f.decl})")
    stale = set(allow) - {(f.ts, f.check, f.value) for f in findings}
    for key in sorted(stale):
        print(f"warning: unused exception: {' '.join(key)}")
    print(f"check_api_names: {len(failures)} unexplained findings, {len(allow) - len(stale)} "
          f"exceptions used, {len(stale)} unused")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
