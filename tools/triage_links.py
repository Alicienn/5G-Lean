#!/usr/bin/env python3
"""Rank the `@[req]` links from the most to the least suspect, to read only the worst ones.

Deterministic, standard library only, no language model. For every link the script looks at the
sentence, the lines of the clause that govern it, the source of the declaration and the library
declarations it uses, and computes named signals (a value or a name of the sentence that the code
does not have, a declaration that nothing calls, a constant, a condition received as a `Bool`, ...).
The signals are added with fixed weights, stored in `tools/triage_weights.json`. The weights were
fitted once on past review verdicts (`validation/`), on specifications that are not used to measure
the result. A high score means "read this first", never "wrong"; a low score proves nothing.

Needs the converted specifications in raw/ (see tools/README.md: convert them as CI does) and
build/requirements.json (`python3 -I tools/validation.py fetch`).

    python3 -I tools/triage_links.py history   # features of the past verdicts, needs the full history
    python3 -I tools/triage_links.py fit       # weights from the tuning specs, leave-one-spec-out
    python3 -I tools/triage_links.py measure   # result on the held-out specs
    python3 -I tools/triage_links.py rank      # score every link of the working tree
    python3 -I tools/triage_links.py packet --out DIR   # 100 links of known verdict for a reader test

Everything with sentence text is written under build/ or DIR, never committed (copyright).
"""
import argparse
import collections
import hashlib
import json
import math
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import align_links as al  # noqa: E402
import common as c  # noqa: E402
import validation as v  # noqa: E402

WEIGHTS = c.ROOT / "tools" / "triage_weights.json"
OUT = c.BUILD / "triage"
# Specifications whose verdicts never enter the fit. Chosen before any signal was measured.
HELD_OUT = ("23502", "24229", "29244", "29571", "38331")
CORE = ("24501", "23502", "33501", "38413", "29244", "38331")
# A link is "suspect" when it is in the worst SHARE of the fitted population.
SHARE = 0.30
L2 = 10.0

# ---------------------------------------------------------------- Lean sources

DECL_HEAD = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*"
    r"(def|theorem|lemma|structure|inductive|class|instance|abbrev|opaque|axiom)\b\s*"
    r"(?:\(priority[^)]*\)\s*)?([^\s(){}\[\]:⦃]+)?")
IDENT = re.compile(r"\.?[A-Za-z_«][A-Za-z0-9_'»!?]*(?:\.[A-Za-z_«][A-Za-z0-9_'»!?]*)*")
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')
KEYWORDS = set("""def theorem lemma structure inductive class instance abbrev opaque axiom where deriving
if then else match with fun let in do return for forall exists by simp rfl decide omega exact intro at
true false Bool Nat Int List Option String Prop Type some none namespace end open section private
protected""".split())


def uncomment(text):
    """The text without comments, line breaks kept."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth:
            if two == "-/":
                depth, i = depth - 1, i + 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def split_body(code):
    """(signature, body) at the first `:=`, `where` or `|` outside brackets."""
    depth, i, n = 0, 0, len(code)
    while i < n:
        ch = code[i]
        if ch == '"':
            m = STRING.match(code, i)
            i = m.end() if m else i + 1
            continue
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif not depth:
            if code.startswith(":=", i):
                return code[:i], code[i + 2:]
            if code.startswith(" where", i) and (i + 6 == n or code[i + 6].isspace()):
                return code[:i], code[i + 6:]
            if code.startswith(" | ", i):
                return code[:i], code[i:]
        i += 1
    return code, ""


class Unit:
    """One declaration of the library, as written."""

    def __init__(self, path, name, kind, source, ids):
        self.path, self.name, self.kind, self.ids = path, name, kind, list(ids)
        self.source = source  # with comments, for the reader packet
        code = uncomment(source)
        code = re.sub(r"@\[[^\]]*\]", " ", al.split_attrs(code)[0]).strip()
        self.members = []
        self.words = self.view = None  # filled on first use
        if kind in ("inductive", "structure", "class"):
            self.members = re.findall(r"^\s*\|\s*([A-Za-z_«][A-Za-z0-9_'»]*)", code, re.M)
            if kind != "inductive":
                self.members += re.findall(r"^\s+([a-z_«][A-Za-z0-9_'»]*)\s*:(?!=)", code, re.M)
        self.code = " ".join(code.split())
        sig, body = split_body(self.code)
        self.sig, self.body = sig.strip(), body.strip()
        bound = re.findall(r"[({\[]([^(){}\[\]:]+):(?!=)", self.code) + re.findall(r"\bfun ([^=⇒|]+?)=>", self.code)
        self.binders = {w for group in bound for w in group.split()}
        bare = STRING.sub(" ", self.code)
        self.tokens = {t for t in IDENT.findall(bare) if t not in KEYWORDS}


def parse_source(path, text):
    """(units of a Lean file, [(names, ids)] of its `attribute [req ...]` commands)."""
    units, later, spaces, pending, carried = [], [], [], [], ""
    for _, chunk in al.chunks(text):
        head = uncomment(chunk).strip()
        if not head:
            carried += chunk + "\n"
            continue
        words = head.split()
        if words[0] == "namespace" and len(words) > 1:
            spaces.append(words[1])
            carried = ""
            continue
        if words[0] == "end":
            if len(words) > 1 and spaces and spaces[-1].split(".")[-1] == words[1].split(".")[-1]:
                spaces.pop()
            carried = ""
            continue
        body, ids = al.split_attrs(head)
        if words[0] == "attribute":
            if ids:
                later.append((body.split(), ids))
            carried = ""
            continue
        body = body.strip()
        m = DECL_HEAD.match(body)
        if not m:
            if body:  # another command: what was pending belonged to it
                pending, carried = [], ""
            else:  # an attribute block alone on its lines
                pending += ids
                carried += chunk + "\n"
            continue
        name = m.group(2) or "instance"
        full = ".".join(spaces + [name])
        units.append(Unit(path, full, "theorem" if m.group(1) == "lemma" else m.group(1),
                          (carried + chunk).strip(), pending + ids))
        pending, carried = [], ""
    return units, later


class Library:
    """The declarations of one version of FiveGLean, with name lookup and use counts."""

    def __init__(self, cache):
        self.cache = cache  # blob id -> (units, later), shared between versions
        self.files = {}     # path -> blob id
        self.by_last = collections.defaultdict(dict)    # last component -> {(path, name): unit}
        self.by_member = collections.defaultdict(dict)  # ctor or field -> {(path, name): unit}
        self.uses = collections.Counter()               # last component -> units naming it
        self.proof_uses = collections.Counter()         # the same, theorems only
        self.linked_later = {}                          # path -> [(names, ids)]
        self.later_index = None                         # the same, by last name component
        self.beside = {}                                # blob id -> words of its declarations
        self.version = 0                                # changes with the files

    def _add(self, path, blob, sign):
        units, later = self.cache[blob]
        for u in units:
            key = (path, u.name)
            last = u.name.rsplit(".", 1)[-1]
            names = {t.rsplit(".", 1)[-1] for t in u.tokens} - {last}
            if sign > 0:
                self.by_last[last][key] = u
                for m in u.members:
                    self.by_member[m][key] = u
            else:
                self.by_last[last].pop(key, None)
                for m in u.members:
                    self.by_member[m].pop(key, None)
            for t in names:
                self.uses[t] += sign
                if u.kind == "theorem":
                    self.proof_uses[t] += sign
        if sign > 0:
            self.linked_later[path] = later
        else:
            self.linked_later.pop(path, None)

    def move_to(self, files, read):
        """Switch to the files {path: blob id}; `read(blobs)` returns their texts."""
        self.later_index = None
        self.version += 1
        missing = {b: p for p, b in files.items() if b not in self.cache}
        for blob, text in zip(missing, read(list(missing))):
            self.cache[blob] = parse_source(missing[blob], text)
        for path, blob in list(self.files.items()):
            if files.get(path) != blob:
                self._add(path, blob, -1)
                del self.files[path]
        for path, blob in files.items():
            if path not in self.files:
                self._add(path, blob, 1)
                self.files[path] = blob

    def find(self, name, path=None):
        """The unit of the full name `name` (as in the registry), or None."""
        hits = [u for u in self.by_last.get(name.rsplit(".", 1)[-1], {}).values()
                if u.name == name or name.endswith("." + u.name)]
        hits.sort(key=lambda u: (-len(u.name), u.path != path, u.path))
        return hits[0] if hits else None

    def ids(self, unit):
        """The requirement ids of a unit, those of `attribute` commands of any file included."""
        if self.later_index is None:
            self.later_index = collections.defaultdict(list)
            for later in self.linked_later.values():
                for names, ids in later:
                    for name in names:
                        self.later_index[name.rsplit(".", 1)[-1]].append((name, ids))
        last = unit.name.rsplit(".", 1)[-1]
        return unit.ids + [i for n, ids in self.later_index.get(last, ())
                           if unit.name == n or unit.name.endswith("." + n) for i in ids]

    def words_of(self, unit):
        if unit.words is None:
            unit.words = al.vocabulary(unit.sig if unit.kind == "theorem" else unit.code)
        return unit.words

    def neighbours(self, unit):
        """[(name, words)] of the declarations of the same file."""
        blob = self.files[unit.path]
        if blob not in self.beside:
            self.beside[blob] = [(u.name, frozenset(self.words_of(u))) for u in self.cache[blob][0]]
        return self.beside[blob]

    def resolve(self, token, unit):
        """The library units a token of `unit` can mean."""
        last = token.rsplit(".", 1)[-1]
        bare = "." not in token
        if bare and (len(token) < 3 or token in unit.binders):
            return []
        found = list(self.by_last.get(last, {}).values())
        if "." in token.lstrip(".") and not token.startswith("."):
            exact = [u for u in found if u.name == token or u.name.endswith("." + token)]
            if exact:
                found = exact
        scope = unit.name.split(".")[:2]
        near = [u for u in found if u.path == unit.path] or [u for u in found if u.name.split(".")[:2] == scope]
        if not near and len(found) == 1 and not bare:
            near = found
        if not near:
            members = list(self.by_member.get(last, {}).values())
            near = [u for u in members if u.name.split(".")[:2] == scope]
        return near if len(near) <= 3 else []

    def closure(self, unit, depth=2, cap=40):
        """The library units `unit` depends on, nearest first."""
        seen, out, frontier = {(unit.path, unit.name)}, [], [unit]
        for _ in range(depth):
            following = []
            for u in frontier:
                for token in sorted(u.tokens):
                    for d in self.resolve(token, u):
                        key = (d.path, d.name)
                        if key not in seen and len(out) < cap:
                            seen.add(key)
                            out.append(d)
                            following.append(d)
            frontier = following
        return out


def git(*args, data=None):
    return subprocess.run(["git", *args], cwd=c.ROOT, input=data, capture_output=True, check=True).stdout


def tree_of(commit):
    """{path: blob id} of the Lean files of a commit, or of the working tree."""
    if commit is None:
        paths = sorted(p.relative_to(c.ROOT).as_posix() for p in (c.ROOT / "FiveGLean").rglob("*.lean"))
        return {p: "wt:" + p for p in paths}
    out = git("ls-tree", "-r", commit, "--", "FiveGLean").decode()
    return {line.split("\t", 1)[1]: line.split()[2] for line in out.splitlines() if line.endswith(".lean")}


def read_blobs(blobs):
    if not blobs:
        return []
    if blobs[0].startswith("wt:"):
        return [(c.ROOT / b[3:]).read_text(encoding="utf-8") for b in blobs]
    out = git("cat-file", "--batch", data=("\n".join(blobs) + "\n").encode())
    texts, i = [], 0
    for _ in blobs:
        j = out.index(b"\n", i)
        size = int(out[i:j].split()[2])
        texts.append(out[j + 1:j + 1 + size].decode("utf-8"))
        i = j + 2 + size
    return texts


# ---------------------------------------------------------------- sentences

class Texts:
    """Sentence and governing lines of each requirement, from raw/."""

    def __init__(self):
        self.dirs = {}
        for index in c.RAW.glob("*/*/index.json"):
            self.dirs[c.nodot(json.loads(index.read_text(encoding="utf-8"))["ts"])] = index.parent
        self.specs, self.found = {}, {}

    def spec(self, tsn):
        if tsn not in self.specs:
            spec = v.Spec(self.dirs[tsn]) if tsn in self.dirs else None
            hashes, idf, count = {}, collections.Counter(), 0
            if spec:
                # The hash of CI is not that of the text shown: take both from the extractor.
                for (clause, sha), rids in spec.occurrences.items():
                    hashes[clause, sha[:16]] = rids[0]
                for text in spec.texts.values():
                    for t in al.terms(text):
                        idf[t] += 1
                    count += 1
            self.specs[tsn] = spec, hashes, (idf, count)
        return self.specs[tsn]

    def get(self, req, sha):
        """(sentence, governing lines, idf of the TS) or None."""
        tsn = v.ts_of(req)
        spec, hashes, idf = self.spec(tsn)
        clause = req.split("-")[-2]
        rid = hashes.get((clause, sha))
        if rid is None:
            return None
        if (tsn, rid) not in self.found:
            try:
                before, _ = spec.context(clause, spec.place(clause, rid))
            except (KeyError, StopIteration):
                before = []
            self.found[tsn, rid] = spec.texts[rid], before
        return (*self.found[tsn, rid], idf)


# ---------------------------------------------------------------- signals

REFERENCE = re.compile(r"(?:\b(?:sub)?clause|\bTS|\bTR|\bTable|\bFigure|\bAnnex|\bNOTE|\bstep|\bRelease|\bRFC)"
                       r"s?\s*\d+[A-Za-z]?(?:[.\-]\d+[a-z]?)*|\[\d+\]|\b\d+\.\d+\.\d+(?:\.\d+)*[a-z]?", re.I)
NUMBER = re.compile(r"(?<![A-Za-z0-9_.\-])\d+(?![A-Za-z0-9_.\-]|\.\d)")
CODE_NUMBER = re.compile(r"(?<![A-Za-z_])(0x[0-9A-Fa-f_]+|0b[01_]+|\d[\d_]*)")
QUOTED = re.compile(r'["“]([^"“”]{2,60})["”]')
CAPS = re.compile(r"\b[A-Z][A-Z0-9\-]+(?: [A-Z][A-Z0-9\-]+)+\b")
SYMBOL = re.compile(r"\b[A-Z][A-Z0-9]*(?:_[A-Z0-9]+)+\b")  # API causes and enumeration values
TIMER = re.compile(r"\b[Tt]\d{3,4}[a-z]?\b")
FIELD = re.compile(r"\b[a-z]+[A-Z][A-Za-z0-9\-]*\b|\b[A-Za-z]+-[A-Z][A-Za-z0-9]*\b")
CONDITION = re.compile(r"\b(if|when|whenever|unless|where|in case|only|provided that|while)\b", re.I)
NEGATION = re.compile(r"\b(not|no|never|neither|without)\b", re.I)
BOUND = re.compile(r"\b(at least|at most|exceed|greater|less than|more than|maximum|minimum|up to|between|range)\b", re.I)
ORDER = re.compile(r"\b(before|after|until|upon|first|then|once)\b", re.I)
REFERS = re.compile(r"\b(as specified|as defined|as described|see (?:sub)?clause|according to|in accordance)\b", re.I)
ACTORS = ["UE", "AMF", "SMF", "UPF", "PCF", "UDM", "UDR", "AUSF", "NRF", "NEF", "gNB", "eNB", "MME", "SGW",
          "PGW", "NG-RAN", "RAN", "network", "consumer", "producer", "sender", "receiver", "server", "client",
          "source", "target", "CP function", "UP function", "P-CSCF", "S-CSCF", "I-CSCF"]
ACTOR = {a: re.compile(r"(?<![A-Za-z])" + re.escape(a) + r"(?![A-Za-z])") for a in ACTORS}
BRANCH = re.compile(r"\bif\b|\bmatch\b|→|∧|∨|&&|\|\||\bfilter\b|<|≤|>|≥|==|\s=\s|≠|\|\s")
CODE_NEGATION = re.compile(r"¬|!|≠|\bfalse\b|\bnone\b|isNone|\.not\b|\bnot\b")
CODE_BOUND = re.compile(r"<|≤|>|≥|\bmin\b|\bmax\b|\bfind\b|Icc|Ico")
BINDER = re.compile(r"[({]([^(){}:]+):\s*(Bool|Prop)\s*[)}]")


def numbers_of(code):
    out = set()
    for n in CODE_NUMBER.findall(STRING.sub(" ", code)):
        try:
            out.add(int(n.replace("_", ""), 0) if n[:2] in ("0x", "0b") else int(n.replace("_", "")))
        except ValueError:
            pass
    for s in STRING.findall(code):
        out |= {int(n) for n in re.findall(r"\d+", s)}
    return out


def share_missing(items, present):
    return sum(1 for x in items if not present(x)) / len(items) if items else 0.0


def words_in(phrase, vocab, flat):
    words = [w for w in al.WORD.findall(phrase) if w.lower() not in al.STOP and len(w) > 1]
    joined = "".join(al.WORD.findall(phrase)).lower()
    return joined in flat or all(al.norm(w) in vocab for w in words)


def weighted(text, idf):
    """[(term, camel-case parts, IDF weight)] of a text, as in `align_links.score`."""
    df, n = idf
    return [(t, parts, math.log((n + 1) / (df.get(t, 0) + 1)) + 0.1) for t, parts in al.terms(text).items()]


def found_share(words, vocab):
    total = sum(w for _, _, w in words)
    found = sum(w for t, parts, w in words if t in vocab or (parts and all(p in vocab for p in parts)))
    return found / total if total else 0.0


def code_view(lib, unit):
    """What the signals read of a declaration and of what it uses; computed once."""
    if unit.view is None or unit.view[0] != lib.version:
        deps = lib.closure(unit)
        own = unit.sig if unit.kind == "theorem" else unit.code
        # The name of the declaration is not evidence.
        last = unit.name.rsplit(".", 1)[-1]
        own = re.sub(r"(?<![A-Za-z0-9_'])" + re.escape(last) + r"(?![A-Za-z0-9_'])", " ", own)
        everything = " ".join([own] + [d.sig if d.kind == "theorem" else d.code for d in deps])
        unit.view = (lib.version, deps, own, everything, al.vocabulary(own), al.vocabulary(everything),
                     re.sub(r"[^a-z0-9]", "", everything.lower()), numbers_of(everything))
    return unit.view[1:]


def signals(lib, unit, sentence, context, idf):
    """{name: value in [0, 1]} of one link."""
    deps, own, everything, vocab_own, vocab_all, flat, numbers = code_view(lib, unit)
    last = unit.name.rsplit(".", 1)[-1]
    theorem = unit.kind == "theorem"

    text = sentence
    plain = REFERENCE.sub(" ", text)
    wanted_numbers = [int(n) for n in NUMBER.findall(plain)]
    quoted = QUOTED.findall(text)
    caps = [x for x in CAPS.findall(text) if not x.startswith(("TS ", "TR ", "NOTE"))] + SYMBOL.findall(text)
    timers = TIMER.findall(text)
    fields = [x for x in FIELD.findall(text) if len(x) > 4]
    governed = " ".join(context + [text])
    said = [a for a in ACTORS if ACTOR[a].search(text)]
    heard = [a for a in said if al.norm(a.split()[0]) in vocab_all or a.lower().replace("-", "") in flat]
    bools = sum(len(m[0].split()) for m in BINDER.findall(unit.sig))
    words = weighted(text, idf)
    n_words = len(words)
    called = lib.uses[last]
    called_by_code = called - lib.proof_uses[last]
    body = unit.body
    stripped = body.strip("() ")
    params = set(re.findall(r"\(([A-Za-z_][A-Za-z0-9_']*)[ :]", unit.sig))
    library_refs = sum(1 for d in deps if d.kind != "theorem")
    proof = body if theorem else ""

    f = {
        "word_missing_own": 1 - found_share(words, vocab_own),
        "word_missing_all": 1 - found_share(words, vocab_all),
        "number_missing": share_missing(wanted_numbers, lambda n: n in numbers),
        "has_number": float(bool(wanted_numbers)),
        "quoted_missing": share_missing(quoted, lambda q: words_in(q, vocab_all, flat)),
        "message_missing": share_missing(caps, lambda q: words_in(q, vocab_all, flat)),
        "timer_missing": share_missing(timers, lambda t: t.lower() in flat),
        "field_missing": share_missing(fields, lambda q: words_in(q, vocab_all, flat)),
        "condition_not_in_code": float(bool(CONDITION.search(governed)) and not BRANCH.search(own)),
        "condition_in_sentence": float(bool(CONDITION.search(text))),
        "condition_in_context": float(bool(CONDITION.search(" ".join(context)))),
        "bool_received": min(bools, 4) / 4,
        "bool_received_never_called": float(bools > 0 and not called_by_code),
        "negation_not_in_code": float(bool(NEGATION.search(text)) and not CODE_NEGATION.search(everything)),
        "bound_not_in_code": float(bool(BOUND.search(text)) and not CODE_BOUND.search(everything)),
        "ordering": float(bool(ORDER.search(text))),
        "refers_elsewhere": float(bool(REFERS.search(text))),
        "two_actors_one_side": float(len(said) >= 2 and len(heard) < 2),
        "actor_missing": share_missing(said, lambda a: a in heard),
        "lead_in": float(text.rstrip().endswith(":")),
        "may": float(bool(re.search(r"\bmay\b|\bMAY\b", text))),
        "should": float(bool(re.search(r"\bshould\b|\bSHOULD\b", text))),
        "shall": float(bool(re.search(r"\bshall\b|\bSHALL\b|\bmust\b", text))),
        "table_cell": float(text.count("|") >= 2),
        "conjunctions": min(len(re.findall(r"\b(?:and|or|as well as)\b", text)), 6) / 6,
        "sentence_length": min(n_words, 60) / 60,
        "code_length": min(math.log1p(len(own)), 8) / 8,
        "code_short_for_sentence": float(len(own) < 4 * len(text) / 3),
        "kind_theorem": float(theorem),
        "kind_structure": float(unit.kind in ("structure", "class")),
        "kind_inductive": float(unit.kind == "inductive"),
        "kind_abbrev_instance": float(unit.kind in ("abbrev", "instance")),
        "name_list": float(unit.kind == "inductive" and not re.search(r"\|\s*[^|]*\([^|]*:", unit.code)),
        "record_without_proof_field": float(unit.kind == "structure" and not re.search(r"<|≤|=|→|∀", unit.code)),
        "value_empty": float(stripped in ("[]", "none", '""', "#[]", "∅", "0", "{}", "True", "trivial")),
        "constant": float(not theorem and bool(body) and not params and not BINDER.search(unit.sig)
                          and "→" not in unit.sig and not BRANCH.search(body) and not body.startswith("fun")),
        "returns_argument": float(not theorem and stripped in params),
        "one_line_delegation": float(not theorem and bool(body) and len(body.split()) <= 3 and library_refs > 0),
        "proof_by_computation": float(bool(re.fullmatch(
            r"(?:by\s+)?(?:rfl|decide|trivial|simp(?:\s+only)?(?:\s*\[[^\]]*\])?|unfold [\w.' ]+)"
            r"|(?:fun [\w_ ]+=> )?⟨(?:rfl|trivial|, )+⟩", proof.strip()))),
        "theorem_over_one_definition": float(theorem and library_refs <= 1),
        "never_called": float(called == 0 and not theorem),
        "called_only_by_proofs": float(called > 0 and called_by_code == 0 and not theorem),
        "theorem_never_used": float(theorem and called == 0),
        "no_library_dependency": float(not deps),
        "dependencies": min(math.log1p(len(deps)), 4) / 4,
        "ids_on_declaration": min(len(lib.ids(unit)), 4) / 4,
    }
    mine = found_share(words, lib.words_of(unit))
    beside = max((found_share(words, vocab) for name, vocab in lib.neighbours(unit) if name != unit.name),
                 default=0.0)
    f["better_neighbour"] = max(beside - mine, 0.0)
    f["condition_as_flag"] = float(bools > 0 and bool(CONDITION.search(text)))

    # Baseline to beat: the words-of-the-sentence score of tools/align_links.py, docstring included.
    return f, round(1 - found_share(words, al.vocabulary(unit.source)), 4)


# ---------------------------------------------------------------- past verdicts

def tier(batch):
    """How much of the display a verdict of this batch certainly had in front of it."""
    if batch.endswith(v.SHOWN_MARK):
        return 3
    if batch.endswith(v.FULL_MARK):
        return 2
    return 1 if batch.endswith(v.CONTEXT_MARK) else 0


def verdicts():
    """[(tsn, req, decl, verdict, sentence hash, commit that recorded it, tier)], one per link."""
    out = []
    for path in sorted(v.REGISTRY.glob("*.tsv")):
        born = v.first_commits(path.relative_to(c.ROOT).as_posix(), False)
        rows = [(line, line.split("\t")) for line in path.read_text(encoding="utf-8").split("\n")
                if line.startswith(("link\t", "probe\t"))]
        order = {commit: i for i, commit in enumerate(
            git("log", "--reverse", "--format=%H").decode().split())}
        withdrawn = set()
        extra = v.REGISTRY / "withdrawn" / path.name
        for p in (path, extra):
            if p.exists():
                for line in p.read_text(encoding="utf-8").split("\n"):
                    f = line.split("\t")
                    if f[0] == "withdrawn" and len(f) == 6:
                        withdrawn.add((f[1], f[2], f[3]))
        voided = {f[1].partition("/")[0] for _, f in rows if f[0] == "probe" and f[2] != "ok"}
        # Sentences whose lines the older display showed wrong.
        extra, misshown = v.REGISTRY / "recheck" / path.name, set()
        if extra.exists():
            misshown = {line.split("\t")[1] for line in extra.read_text(encoding="utf-8").split("\n")
                        if line.startswith("context\t")}
        found = {}
        for line, f in rows:
            batch, verdict, req, decl, sha = f[1].partition("/")[0], f[2], f[3], f[4], f[5]
            if line not in born:
                continue
            bad = verdict != "ok"
            if not bad and ((batch, req, decl) in withdrawn or batch in voided
                            or (tier(batch) < 1 and req in misshown)):
                continue
            entry = (bad, verdict, sha, born[line], tier(batch))
            found.setdefault((req, decl), []).append(entry)
        for (req, decl), entries in sorted(found.items()):
            defects = [e for e in entries if e[0]]
            if defects:  # the first refusal: the code before any repair
                pick = min(defects, key=lambda e: order.get(e[3], 0))
            else:        # the best read `ok`
                pick = min(entries, key=lambda e: (-e[4], order.get(e[3], 0)))
            out.append((path.stem, req, decl, pick[1], pick[2], pick[3], pick[4]))
    return out


def history(args):
    """Features of every past verdict, on the code as it was before the pull request that
    recorded it, which is what the reviewer read. The same rule for good and bad verdicts."""
    texts, todo = Texts(), collections.defaultdict(list)
    if git("rev-parse", "--is-shallow-repository").strip() == b"true":
        sys.exit("the history is needed: git fetch --unshallow")
    for row in verdicts():
        todo[row[5]].append(row)
    lib, data, lost = Library({}), [], collections.Counter()
    order = git("log", "--reverse", "--format=%H").decode().split()
    for n, commit in enumerate(x for x in order if x in todo):
        lib.move_to(tree_of(commit + "^"), read_blobs)
        for tsn, req, decl, verdict, sha, _, level in todo[commit]:
            unit = lib.find(decl)
            if unit is None or req not in lib.ids(unit):
                lost["declaration or link not found", verdict == "ok"] += 1
                continue
            got = texts.get(req, sha)
            if got is None:
                lost["sentence not found", verdict == "ok"] += 1
                continue
            f, base = signals(lib, unit, *got)
            data.append({"ts": tsn, "req": req, "decl": decl, "verdict": verdict, "tier": level,
                         "commit": commit, "sha": sha, "base": base, "f": f})
        print(f"\r{n + 1}/{len(todo)} commits, {len(data)} links", end="", file=sys.stderr)
    print(file=sys.stderr)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "history.json").write_text(json.dumps(data), encoding="utf-8")
    good = sum(d["verdict"] == "ok" for d in data)
    print(f"{len(data)} links with features: {good} ok, {len(data) - good} rejected; left out: {dict(lost)}")


def load_history():
    path = OUT / "history.json"
    if not path.exists():
        sys.exit("run `python3 -I tools/triage_links.py history` first")
    return json.loads(path.read_text(encoding="utf-8"))


# ---------------------------------------------------------------- the weights

def sigmoid(z):
    return 1 / (1 + math.exp(-max(-30.0, min(30.0, z))))


def solve(a, b):
    n = len(b)
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(m[r][i]))
        m[i], m[p] = m[p], m[i]
        for r in range(i + 1, n):
            k = m[r][i] / m[i][i]
            if k:
                m[r] = [x - k * y for x, y in zip(m[r], m[i])]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (m[i][n] - sum(m[i][j] * x[j] for j in range(i + 1, n))) / m[i][i]
    return x


def logistic(data, names, steps=7):
    """Weights (first: intercept) of a logistic regression `rejected ~ signals`, L2 penalised.

    Each specification has its own offset during the fit, dropped afterwards: the share of rejected
    verdicts differs a lot from one specification to another, and a signal must not be rewarded for
    merely telling them apart."""
    specs = sorted({d["ts"] for d in data})
    first = len(names) + 1
    rows = [([(0, 1.0), (first + specs.index(d["ts"]), 1.0)]
             + [(i + 1, d["f"][k]) for i, k in enumerate(names) if d["f"][k]],
             float(d["verdict"] != "ok")) for d in data]
    size = first + len(specs)
    w = [0.0] * size
    for _ in range(steps):
        grad = [0.0] * size
        hess = [[0.0] * size for _ in range(size)]
        for x, y in rows:
            p = sigmoid(sum(w[i] * value for i, value in x))
            g, h = y - p, p * (1 - p)
            for i, a in x:
                grad[i] += g * a
                row, ha = hess[i], h * a
                for j, b in x:
                    row[j] += ha * b
        for i in range(1, size):
            penalty = L2 if i < first else 0.1
            grad[i] -= penalty * w[i]
            hess[i][i] += penalty
        hess[0][0] += 0.1
        w = [a + s for a, s in zip(w, solve(hess, grad))]
    mean = sum(w[first:]) / len(specs)
    return [w[0] + mean, *w[1:first]]


def score(model, f):
    return sigmoid(model["intercept"] + sum(k * f[name] for name, k in model["weights"].items()))


def model_of(data):
    names = sorted(data[0]["f"])
    w = logistic(data, names)
    return {"intercept": round(w[0], 5), "weights": {n: round(x, 5) for n, x in zip(names, w[1:])}}


def table(scored):
    """Printed measure of `[(tsn, score, verdict)]`, reading the worst share of each TS."""
    by_ts = collections.defaultdict(list)
    for i, (tsn, s, verdict) in enumerate(scored):
        by_ts[tsn].append((-s, hashlib.sha256(str(i).encode()).digest(), verdict))
    for items in by_ts.values():
        items.sort()
    total = collections.Counter(verdict for _, _, verdict in scored)
    bad = len(scored) - total["ok"]
    print(f"{len(scored)} links, {bad} rejected ({bad / len(scored):.1%}): "
          f"{total['hollow']} hollow, {total['wrong']} wrong, {total['noreq']} noreq")
    print(f"{'read':>5} {'hollow':>7} {'wrong':>7} {'noreq':>7} {'all':>7} {'defects in read':>16} "
          f"{'defects in rest':>16}")
    for share in (0.10, 0.20, 0.30, 0.50):
        read, rest = collections.Counter(), collections.Counter()
        for items in by_ts.values():
            cut = round(share * len(items))
            read.update(verdict for _, _, verdict in items[:cut])
            rest.update(verdict for _, _, verdict in items[cut:])
        caught = sum(read.values()) - read["ok"]
        cols = " ".join(f"{read[k] / total[k]:7.1%}" if total[k] else f"{'-':>7}"
                        for k in ("hollow", "wrong", "noreq"))
        print(f"{share:5.0%} {cols} {caught / bad:7.1%} {caught / sum(read.values()):16.1%} "
              f"{(sum(rest.values()) - rest['ok']) / sum(rest.values()):16.1%}")


def auc(scored):
    """Chance that a rejected link scores above an accepted link of the same TS."""
    won = pairs = 0.0
    by_ts = collections.defaultdict(list)
    for tsn, s, verdict in scored:
        by_ts[tsn].append((s, verdict != "ok"))
    for items in by_ts.values():
        items.sort()
        goods = i = 0
        bads = sum(b for _, b in items)
        while i < len(items):
            j = i
            while j < len(items) and items[j][0] == items[i][0]:
                j += 1
            tied_bad = sum(b for _, b in items[i:j])
            tied_good = j - i - tied_bad
            won += tied_bad * (goods + tied_good / 2)
            goods += tied_good
            i = j
        pairs += bads * goods
    return won / pairs if pairs else 0.5


def fit(args):
    data = [d for d in load_history() if d["ts"] not in HELD_OUT]
    scored = []
    for tsn in sorted({d["ts"] for d in data}):
        model = model_of([d for d in data if d["ts"] != tsn])
        scored += [(tsn, score(model, d["f"]), d["verdict"]) for d in data if d["ts"] == tsn]
    print("Tuning specs, each scored with weights fitted on the others:")
    table(scored)
    print(f"AUC {auc(scored):.3f}; words of the sentence alone (align_links) "
          f"{auc([(d['ts'], d['base'], d['verdict']) for d in data]):.3f}")
    model = model_of(data)
    ranked = sorted((score(model, d["f"]) for d in data), reverse=True)
    model["suspect_above"] = round(ranked[int(SHARE * len(ranked))], 5)
    model["held_out"] = list(HELD_OUT)
    WEIGHTS.write_text(json.dumps(model, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"wrote {WEIGHTS.relative_to(c.ROOT)} (suspect above {model['suspect_above']})")


def measure(args):
    model = json.loads(WEIGHTS.read_text(encoding="utf-8"))
    data = [d for d in load_history() if d["ts"] in HELD_OUT]
    scored = [(d["ts"], score(model, d["f"]), d["verdict"]) for d in data]
    for title, keep in (("all held-out verdicts", lambda d: True),
                        ("accepted verdicts read in the full display only",
                         lambda d: d["verdict"] != "ok" or d["tier"] >= 3)):
        print(f"\n== Held-out specs, {title}")
        sel = [s for s, d in zip(scored, data) if keep(d)]
        table(sel)
        print(f"AUC {auc(sel):.3f}; words of the sentence alone (align_links) "
              f"{auc([(d['ts'], d['base'], d['verdict']) for d in data if keep(d)]):.3f}")
    print("\n== Per held-out spec (share of the rejected links caught when reading the worst 30%)")
    for tsn in HELD_OUT:
        sel = [s for s in scored if s[0] == tsn]
        ranked = sorted(sel, key=lambda s: -s[1])
        cut = round(0.3 * len(ranked))
        bad = sum(s[2] != "ok" for s in sel)
        if bad:
            print(f"{v.dotted(tsn)}: {sum(s[2] != 'ok' for s in ranked[:cut]) / bad:.1%} of {bad} "
                  f"({len(sel)} links), AUC {auc(sel):.3f}")


# ---------------------------------------------------------------- the working tree

def rank(args):
    """Score every link of the working tree and count the suspects of each TS."""
    model = json.loads(WEIGHTS.read_text(encoding="utf-8"))
    reqs = v.load_requirements()
    texts = Texts()
    lib = Library({})
    lib.move_to(tree_of(None), read_blobs)
    registry, _ = v.load_registry()
    forced = set()
    if args.force:
        for line in Path(args.force).read_text(encoding="utf-8").split("\n"):
            cells = line.split("\t")
            req = next((x for x in cells if x.startswith("REQ-")), None)
            if req:
                forced.add((req, cells[cells.index(req) + 1]))
    out, missing = [], 0
    units = sorted({(u.path, u.name): u for group in lib.by_last.values() for u in group.values()}.items())
    for _, unit in units:
        for req in lib.ids(unit):
            row = reqs.get(req)
            got = texts.get(req, row["sha256"][:16]) if row else None
            if got is None:
                missing += 1
                continue
            f, _base = signals(lib, unit, *got)
            why = sorted(((k * f[n], n) for n, k in model["weights"].items() if k * f[n] > 0.15), reverse=True)
            s = score(model, f)
            out.append({"ts": v.ts_of(req), "req": req, "decl": unit.name, "file": unit.path, "score": s,
                        "suspect": s > model["suspect_above"] or (req, unit.name) in forced,
                        "why": (["forced"] if (req, unit.name) in forced else []) + [n for _, n in why[:3]]})
    seen = {}
    for tsn, rows in registry.items():
        for _, f in rows:
            if f[0] == "link":
                key = (f[3], f[4])
                seen[key] = seen.get(key, True) and f[2] == "ok"
    lost = forced - {(r["req"], r["decl"]) for r in out}
    out.sort(key=lambda r: ((r["req"], r["decl"]) not in forced, -r["score"], r["req"], r["decl"]))
    OUT.mkdir(parents=True, exist_ok=True)
    with open(OUT / "suspects.tsv", "w", encoding="utf-8") as fh:
        fh.write("score\trequirement\tdeclaration\tfile\tsignals\n")
        for r in out:
            if r["suspect"]:
                fh.write(f"{r['score']:.3f}\t{r['req']}\t{r['decl']}\t{r['file']}\t{','.join(r['why'])}\n")
    by_ts = collections.defaultdict(lambda: [0, 0, 0])
    for r in out:
        t = by_ts[r["ts"]]
        t[0] += 1
        if r["suspect"]:
            t[1] += 1
            # Never accepted by a reader under this name: nothing is known about it.
            t[2] += not seen.get((r["req"], r["decl"]), False)
    order = [t for t in CORE if t in by_ts] + sorted((t for t in by_ts if t not in CORE),
                                                     key=lambda t: (-by_ts[t][1], t))
    lines = [f"{'TS':>9} {'links':>7} {'suspect':>8} {'share':>6} {'suspect never accepted':>23}"]
    for tsn in order:
        n, s, unread = by_ts[tsn]
        lines.append(f"{v.dotted(tsn):>9} {n:7} {s:8} {s / n:6.1%} {unread:23}")
    total = [sum(t[i] for t in by_ts.values()) for i in range(3)]
    core = [sum(by_ts[t][i] for t in CORE if t in by_ts) for i in range(3)]
    for name, t in (("core", core), ("all", total)):
        lines.append(f"{name:>9} {t[0]:7} {t[1]:8} {t[1] / t[0]:6.1%} {t[2]:23}")
    (OUT / "by_ts.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    print(f"{missing} link(s) without a sentence in raw/; suspects in {OUT / 'suspects.tsv'}")
    if forced:
        print(f"{len(forced) - len(lost)} of {len(forced)} forced link(s) found and marked suspect")


# ---------------------------------------------------------------- the reader test

ASK = """# Link review test

Each item gives one sentence of a 3GPP specification, the lines of its clause that govern it, and the
Lean 4 declaration that claims to formalize it, followed by the library declarations it uses.

Judge every item with one word:

* `ok`: the code states the whole content of the sentence (actor, action, every condition and every
  value, in the right direction). A documented simplification that loses none of these is fine.
* `hollow`: the right subject, but content is missing: only a name, a type or a constant; a theorem
  that restates a definition; a function that returns its argument; a condition or a case left out.
* `wrong`: about something else, or it contradicts the sentence.
* `noreq`: the sentence states no requirement (table heading, `else`, bare reference).

Judge the code. Names, comments and module headers are not evidence. When in doubt, it is not `ok`.
Answer with one line per item: `<item number> <verdict> <the piece of code that carries it, or what
is missing>`.
"""


def stable(*parts):
    return hashlib.sha256("\t".join(parts).encode("utf-8")).hexdigest()


def packet(args):
    """100 held-out links of known verdict, half accepted and half rejected."""
    data = [d for d in load_history() if d["ts"] in HELD_OUT]
    good = [d for d in data if d["verdict"] == "ok" and d["tier"] >= 2]
    wanted = [("ok", good, 50)] + [(k, [d for d in data if d["verdict"] == k], n)
                                   for k, n in (("hollow", 35), ("wrong", 15))]
    picked, used = [], set()
    for _, pool, need in wanted:
        queues = collections.defaultdict(list)
        for d in sorted(pool, key=lambda d: stable(d["req"], d["decl"])):
            queues[d["ts"]].append(d)
        taken = 0
        while taken < need and any(queues.values()):
            for tsn in sorted(queues):
                while queues[tsn] and taken < need:
                    d = queues[tsn].pop(0)
                    if d["decl"] not in used and d["req"] not in used:
                        used |= {d["decl"], d["req"]}
                        picked.append(d)
                        taken += 1
                        break
    picked.sort(key=lambda d: stable("order", d["req"], d["decl"]))
    model = json.loads(WEIGHTS.read_text(encoding="utf-8"))
    texts, lib = Texts(), Library({})
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    items, answers, at = [], ["item\tverdict\tts\trequirement\tdeclaration\tcommit\tscript_score"], None
    for n, d in enumerate(picked, 1):
        lib.move_to(tree_of(d["commit"] + "^"), read_blobs)
        unit = lib.find(d["decl"])
        sentence, context, _ = texts.get(d["req"], d["sha"])
        spec = texts.spec(d["ts"])[0]
        clause = d["req"].split("-")[-2]
        used_by = lib.closure(unit)
        source = al.split_attrs(unit.source)[0].strip()
        others = "\n\n".join(al.split_attrs(u.source)[0].strip() for u in used_by)
        block = [f"## Item {n}", f"TS {v.dotted(d['ts'])}, clause {clause}: {spec.title(clause)}", "",
                 "Governing lines:", *["> " + line for line in context or ["(none)"]], "",
                 "Sentence:", "> " + sentence, "", "Declaration:", "```lean", source, "```"]
        if others:
            block += ["", "Library declarations it uses:", "```lean", others, "```"]
        items.append("\n".join(block))
        answers.append("\t".join((str(n), d["verdict"], d["ts"], d["req"], d["decl"], d["commit"],
                                  f"{score(model, d['f']):.3f}")))
    for part in range(0, len(items), 10):
        name = out / f"items-{part // 10 + 1:02d}.md"
        name.write_text(ASK + "\n" + "\n\n".join(items[part:part + 10]) + "\n", encoding="utf-8")
    (out / "README.md").write_text(
        "Reader test: give the reader the files items-*.md only, one at a time. Keep answers/ away from it.\n"
        "Then compare its answers with answers/verdicts.tsv (column verdict: ok, hollow, wrong).\n"
        "Contains specification text: do not commit or publish.\n", encoding="utf-8")
    (out / "answers").mkdir(exist_ok=True)
    (out / "answers" / "verdicts.tsv").write_text("\n".join(answers) + "\n", encoding="utf-8")
    print(f"{len(items)} items in {out}, verdicts in {out / 'answers' / 'verdicts.tsv'}: "
          f"{dict(collections.Counter(d['verdict'] for d in picked))}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name, fn in (("history", history), ("fit", fit), ("measure", measure), ("rank", rank), ("packet", packet)):
        p = sub.add_parser(name)
        p.set_defaults(fn=fn)
        if name == "rank":
            p.add_argument("--force", help="tab separated links (requirement, declaration) that are "
                                           "suspect whatever their score")
        if name == "packet":
            p.add_argument("--out", required=True)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
