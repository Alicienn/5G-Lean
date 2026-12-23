#!/usr/bin/env python3
"""Informative report: which `@[req]` links look misaligned?

A `@[req]` link says that a declaration formalizes a sentence. Coverage counts
the link and never reads the sentence. This tool compares, for every link, the
words of the requirement sentence with the words of the declaration (docstring,
name, signature, body, and at half weight the module and section headers). The
score is the share of the sentence's informative words (IDF weighted within the
TS) that the declaration also uses.

It is a heuristic, not a verdict. A low score means "read this link". A high
score does not prove that the declaration encodes the sentence: a constant or a
`rfl` theorem that repeats the words of a sentence scores high. It is therefore
NOT run as a CI gate. `docs/LINK_ALIGNMENT.md` records the manual calibration.

Needs the converted specifications in raw/ (tools/fetch_specs.py, then
tools/convert_specs.py). Sentence text is copyrighted: it is only printed or
written under build/, which is git-ignored.

Usage:
  python3 -I tools/align_links.py                 rank every linked TS
  python3 -I tools/align_links.py --ts 29.244 --list      suspect links of a TS
  python3 -I tools/align_links.py --sample 60 --seed 1    random links to read

Also writes build/align_links.json (one record per link, without sentence text).
"""
import argparse
import hashlib
import json
import math
import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common as c  # noqa: E402
import extract_reqs as ex  # noqa: E402

SUSPECT = 0.20
DOUBTFUL = 0.40

STOP = set("""a an and any are as at be been being both but by can cannot could did do does each either
for from had has have having he if in into is it its may more most must no nor not of off on one only or
other otherwise our out over per same shall should so some such than that the their them then there these
they this those to under until up upon used uses using was were what when where whether which while who
will with within without would also clause subclause table figure annex see specified defined described
according accordance following follows case given set value values ie eg etc ts tr 3gpp release note
need needed further based applicable apply applies include includes included including""".split())

# Spelled-out words and the abbreviations that Lean identifiers use for them.
SYNONYMS = [("maximum", "max"), ("minimum", "min"), ("number", "num", "nr"), ("message", "msg"),
            ("request", "req"), ("response", "rsp", "resp"), ("reject", "rej"), ("registration", "reg"),
            ("configuration", "config", "cfg", "conf"), ("information", "info"),
            ("parameter", "param"), ("identifier", "identity", "id", "ids"),
            ("authentication", "auth"), ("sequence", "seq"), ("reference", "ref"),
            ("address", "addr"), ("subscription", "subscr"), ("notification", "notify", "notif"),
            ("indication", "ind"), ("capability", "capabilities", "cap", "caps"),
            ("procedure", "proc"), ("uplink", "ul"), ("downlink", "dl"), ("length", "len"),
            ("measurement", "meas"), ("frequency", "freq"), ("temporary", "temp", "tmp"),
            ("previous", "prev"), ("received", "recv", "rcvd", "receive", "receives", "reception"),
            ("transmit", "transmission", "tx"), ("error", "err"), ("index", "idx"),
            ("accept", "acc"), ("command", "cmd"), ("context", "ctx"), ("security", "sec"),
            ("different", "differ", "differs"), ("delete", "deletes", "deletion", "remove", "removes"),
            ("send", "sends", "sent", "sending")]


def stem(word):
    if len(word) > 3 and word.endswith("s") and not word.endswith("ss"):
        word = word[:-1]
    return word[:6]


CANON = {stem(w): stem(group[0]) for group in SYNONYMS for w in group}
CANON.update({w: stem(group[0]) for group in SYNONYMS for w in group})


def norm(word):
    word = word.lower()
    return CANON.get(word) or CANON.get(stem(word)) or stem(word)


WORD = re.compile(r"[A-Za-z0-9]+")
PART = re.compile(r"[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|[A-Z]+|\d+")


def terms(text):
    """The informative words of a text: {term: camel-case parts}."""
    out = {}
    for word in WORD.findall(text):
        low = word.lower()
        if low in STOP or (len(low) < 2 and not low.isdigit()):
            continue
        parts = [norm(p) for p in PART.findall(word) if len(p) > 1 and p.lower() not in STOP]
        out[norm(low)] = parts
    return out


def vocabulary(text):
    """Every form under which a declaration mentions a word."""
    vocab, prev = set(), ""
    for word in WORD.findall(text):
        low = word.lower()
        vocab.add(norm(low))
        vocab.update(norm(p) for p in PART.findall(word))
        vocab.add(norm(prev + low))  # "keep-alive" and `keepalive`
        prev = low
    return vocab


# ---------------------------------------------------------------- Lean parsing

REQ_ID = r'"REQ-[^"]*"'
REQ_ITEM = re.compile(r'\breq((?:\s+' + REQ_ID + r')+)')
ATTR_OPEN = re.compile(r"@\[|\battribute\s*\[")
COMMAND = re.compile(
    r"^(?:/--|/-!|/-|@\[|(?:def|theorem|lemma|structure|inductive|class|instance|abbrev|namespace|end|"
    r"section|open|variable|attribute|example|mutual|private|protected|noncomputable|opaque|axiom|"
    r"macro|syntax|notation|set_option|omit|import|universe|initialize|unsafe|partial|local|scoped)\b|#)")
DECL = re.compile(
    r"\b(?:def|theorem|lemma|structure|inductive|class|instance|abbrev|opaque|axiom)\s+"
    r"(?:\(priority[^)]*\)\s*)?([^\s(){}\[\]:⦃]+)?")


def comment_lines(text):
    """Indices of the lines that start inside a block comment."""
    inside, depth, line, i = set(), 0, 0, 0
    n = len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
            continue
        if depth and two == "-/":
            depth, i = depth - 1, i + 2
            continue
        if not depth and two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if not depth and text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
                if i < n and text[i] == "\n":
                    line += 1
                    if depth:
                        inside.add(line)
            i += 1
            continue
        if text[i] == "\n":
            line += 1
            if depth:
                inside.add(line)
        i += 1
    return inside


def chunks(text):
    """Split a file into top-level commands: (first line number, text)."""
    lines = text.split("\n")
    inside = comment_lines(text)
    starts = [i for i, ln in enumerate(lines)
              if i not in inside and (COMMAND.match(ln) or ln.lstrip().startswith("@[req"))]
    if not starts or starts[0] != 0:
        starts.insert(0, 0)
    for a, b in zip(starts, starts[1:] + [len(lines)]):
        yield a + 1, "\n".join(lines[a:b])


def split_attrs(chunk):
    """Remove the attribute blocks of a command: (rest, [requirement ids])."""
    ids, rest, pos = [], [], 0
    for m in ATTR_OPEN.finditer(chunk):
        if m.start() < pos:
            continue
        depth, i = 1, m.end()
        while i < len(chunk) and depth:
            if chunk[i] == '"':
                i = chunk.find('"', i + 1)
                if i < 0:
                    i = len(chunk)
                    break
            elif chunk[i] == "[":
                depth += 1
            elif chunk[i] == "]":
                depth -= 1
            i += 1
        body = chunk[m.end():i]
        found = [x for g in REQ_ITEM.findall(body) for x in re.findall(r'"([^"]*)"', g)]
        if found:
            ids += found
            rest.append(chunk[pos:m.start()])
            pos = i
    rest.append(chunk[pos:])
    return "".join(rest), ids


class Decl:
    def __init__(self, path, line, name, text, context, ids):
        self.path, self.line, self.name = path, line, name
        self.text, self.context, self.ids = text, context, ids


def parse_file(path, rel):
    """Declarations of a file, plus its `attribute [req ...] name` commands."""
    decls, later, pending_doc, pending_ids, pending_line = [], [], "", [], 0
    module, section, spaces = "", "", []
    for line, chunk in chunks(path.read_text(encoding="utf-8")):
        if chunk.startswith("/-!"):
            module = module or chunk
            section = chunk
            continue
        if chunk.startswith("/--"):
            end = chunk.find("-/")
            pending_doc, pending_line = chunk[:end + 2], line
            chunk = chunk[end + 2:].lstrip()
            if not chunk:
                continue
        elif chunk.startswith("/-"):
            continue
        head = chunk.split(None, 2)
        if head and head[0] == "namespace" and len(head) > 1:
            spaces.append(head[1])
            continue
        if head and head[0] == "end":
            if len(head) > 1 and spaces and spaces[-1].split(".")[-1] == head[1].split(".")[-1]:
                spaces.pop()
            continue
        if chunk.startswith("attribute"):
            body, ids = split_attrs(chunk)
            if ids:
                names = body.split()
                later.append((rel, line, names, ids))
                pending_doc = ""
                continue
        body, ids = split_attrs(chunk)
        pending_ids += ids
        if ids:
            pending_line = pending_line or line
        m = DECL.search(body)
        if not m:
            if body.strip() and not body.strip().startswith("--"):
                pending_doc, pending_ids, pending_line = "", [], 0
            continue
        name = m.group(1) or "instance"
        full = ".".join(spaces + [name])
        decls.append(Decl(rel, pending_line or line, full, pending_doc + "\n" + body,
                          module + ("\n" + section if section != module else ""), pending_ids))
        pending_doc, pending_ids, pending_line = "", [], 0
    return decls, later


def load_links(roots):
    """Every (declaration, requirement id) link of the library."""
    decls, later = [], []
    files = sorted(f for r in roots for f in ([r] if r.is_file() else r.rglob("*.lean")))
    for f in files:
        d, a = parse_file(f, f.relative_to(c.ROOT).as_posix())
        decls += d
        later += a
    by_short = {}
    for d in decls:
        by_short.setdefault(d.name.split(".")[-1], []).append(d)
    extra, lost = [], []
    for rel, line, names, ids in later:
        for name in names:
            found = [d for d in by_short.get(name.split(".")[-1], [])
                     if ("." + d.name).endswith("." + name) or d.name.endswith(name.split(".")[-1])]
            found.sort(key=lambda d: (d.path != rel, Path(d.path).parent != Path(rel).parent))
            if found:
                d = found[0]
                extra.append(Decl(rel, line, d.name, d.text, d.context, ids))
            else:
                lost.append((rel, line, name, ids))
    return [d for d in decls if d.ids] + extra, lost


# -------------------------------------------------------------------- scoring

def load_sentences(wanted, published=None):
    """{id: sentence} and {ts number without dot: (document frequencies, sentences)}.

    published is the requirements.json of a CI run (artifact "requirements").
    Equation-heavy clauses convert slightly differently from one machine to
    another, which shifts local ids: with it, an id gets the sentence that has
    the hash CI recorded for it."""
    texts, idfs, by_hash = {}, {}, {}
    for index in sorted(c.RAW.glob("*/*/index.json")):
        ts = json.loads(index.read_text(encoding="utf-8"))["ts"]
        if c.nodot(ts) not in wanted:
            continue
        mine = {}
        ex.process_ts(index.parent, texts=mine)
        texts.update(mine)
        for s in mine.values():
            by_hash[hashlib.sha256(s.encode("utf-8")).hexdigest()] = s
        df = {}
        for s in mine.values():
            for t in terms(s):
                df[t] = df.get(t, 0) + 1
        n = len(mine)
        idfs[c.nodot(ts)] = (df, n)
    if published:
        texts = {r["id"]: by_hash[r["sha256"]]
                 for r in json.loads(Path(published).read_text(encoding="utf-8"))
                 if r["sha256"] in by_hash}
    return texts, idfs


def score(sentence, vocab, context, idf):
    """(score in [0, 1], number of informative terms) of a sentence."""
    df, n = idf
    total = found = 0.0
    words = terms(sentence)
    for term, parts in words.items():
        weight = math.log((n + 1) / (df.get(term, 0) + 1)) + 0.1
        total += weight
        if term in vocab or (parts and all(p in vocab for p in parts)):
            found += weight
        elif term in context or (parts and all(p in context for p in parts)):
            found += weight / 2
    return (found / total if total else 0.0), len(words)


def grade(value, informative):
    if informative < 2:
        return "fragment"
    if value < SUSPECT:
        return "suspect"
    return "doubtful" if value < DOUBTFUL else "plausible"


def ts_of(rid):
    return rid[len("REQ-"):].rsplit("-", 2)[0]


def evaluate(decls, texts, idfs):
    records, cache = [], {}
    for d in decls:
        key = (d.path, d.name)
        if key not in cache:
            cache[key] = (vocabulary(d.text + " " + d.name), vocabulary(d.context + " " + d.path))
        vocab, context = cache[key]
        for rid in d.ids:
            ts = ts_of(rid)
            if rid not in texts:
                records.append({"ts": ts, "id": rid, "decl": d.name, "file": d.path, "line": d.line,
                                "score": None, "grade": "unknown-id"})
                continue
            value, informative = score(texts[rid], vocab, context, idfs[ts])
            records.append({"ts": ts, "id": rid, "decl": d.name, "file": d.path, "line": d.line,
                            "score": round(value, 3), "grade": grade(value, informative)})
    return records


def block_linked(decls):
    """Number of links that sit in an attribute of 4 or more consecutive ids."""
    n = 0
    for d in decls:
        nums = [int(i.rsplit("-", 1)[1]) for i in d.ids]
        clauses = {i.rsplit("-", 1)[0] for i in d.ids}
        if len(d.ids) >= 4 and len(clauses) == 1 and nums == list(range(nums[0], nums[0] + len(nums))):
            n += len(nums)
    return n


def report(records, decls):
    by_ts = {}
    for r in records:
        t = by_ts.setdefault(r["ts"], {"links": 0, "suspect": 0, "doubtful": 0, "fragment": 0,
                                       "plausible": 0, "unknown-id": 0})
        t["links"] += 1
        t[r["grade"]] += 1
    blocks = {}
    for d in decls:
        blocks.setdefault(ts_of(d.ids[0]), []).append(d)
    print(f"{'TS':10} {'links':>7} {'suspect':>8} {'rate':>6} {'doubtful':>9} {'fragment':>9} {'in blocks':>10}")
    rows = sorted(by_ts.items(), key=lambda kv: (-kv[1]["suspect"] / kv[1]["links"], kv[0]))
    for ts, t in rows:
        share = block_linked(blocks.get(ts, [])) / t["links"]
        print(f"{ts:10} {t['links']:7} {t['suspect']:8} {t['suspect'] / t['links']:6.1%} "
              f"{t['doubtful']:9} {t['fragment']:9} {share:10.1%}")
    total = {k: sum(t[k] for t in by_ts.values()) for k in next(iter(by_ts.values()))}
    print(f"{'total':10} {total['links']:7} {total['suspect']:8} "
          f"{total['suspect'] / total['links']:6.1%} {total['doubtful']:9} {total['fragment']:9} "
          f"{block_linked(decls) / total['links']:10.1%}")
    if total["unknown-id"]:
        print(f"{total['unknown-id']} link(s) to ids absent from the local conversion (CI ids of "
              "equation-heavy clauses can differ): not scored.")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("paths", nargs="*", help="Lean files or directories (default: FiveGLean)")
    ap.add_argument("--ts", action="append", help="only links to this TS")
    ap.add_argument("--list", action="store_true", help="print the suspect links, worst first")
    ap.add_argument("--sample", type=int, help="print this many random links with their sentence")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--requirements", help="requirements.json of a CI run, to use its ids")
    args = ap.parse_args()
    roots = [Path(p).resolve() for p in args.paths] or [c.ROOT / "FiveGLean"]
    decls, lost = load_links(roots)
    if args.ts:
        keep = {c.nodot(t) for t in args.ts}
        for d in decls:
            d.ids = [i for i in d.ids if ts_of(i) in keep]
        decls = [d for d in decls if d.ids]
    texts, idfs = load_sentences({ts_of(i) for d in decls for i in d.ids}, args.requirements)
    missing = sorted({ts_of(i) for d in decls for i in d.ids} - set(idfs))
    if missing:
        sys.exit(f"no converted text for TS {', '.join(missing)}: run fetch_specs.py and convert_specs.py")
    records = evaluate(decls, texts, idfs)
    if not records:
        sys.exit("no @[req] link found")
    c.BUILD.mkdir(parents=True, exist_ok=True)
    (c.BUILD / "align_links.json").write_text(json.dumps(records, indent=0) + "\n", encoding="utf-8")
    decl_text = {(d.path, d.line, d.name): d.text for d in decls}

    def show(r):
        print(f"--- {r['id']}  {r['grade']} {r['score']}  {r['file']}:{r['line']} {r['decl']}")
        print("REQ :", texts.get(r["id"], "(unknown id)"))
        print(decl_text[(r["file"], r["line"], r["decl"])].strip()[:700])

    if args.sample:
        for r in random.Random(args.seed).sample(records, min(args.sample, len(records))):
            show(r)
    elif args.list:
        bad = [r for r in records if r["grade"] in ("suspect", "fragment")]
        for r in sorted(bad, key=lambda r: (r["score"] or 0, r["id"])):
            show(r)
    else:
        report(records, decls)
    for rel, line, name, ids in lost:
        print(f"warning: {rel}:{line}: declaration {name} not found ({len(ids)} id(s))", file=sys.stderr)


if __name__ == "__main__":
    main()
