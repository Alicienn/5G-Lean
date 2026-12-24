#!/usr/bin/env python3
"""Review registry of the `@[req]` links. The rule and the procedure are in docs/VALIDATION.md.

The registry is validation/<ts number without dot>.tsv. A verdict is bound to the
hash of the requirement sentence and to the two fingerprints of the Lean
declaration (`lake exe audit`), so it lapses when one of them changes.

Auditor:
  fetch                                  CI artifacts (links, requirements) of this commit
  new-auditor                            print a fresh neutral auditor id
  next --ts 24.501 --auditor aud-1a2b3c  show unreviewed links (sentence and declaration)
  record --ts 24.501 --answers FILE      record one verdict per shown link, with the marks of what was shown
  record-script --ts 38.212 --script tools/x.py --auditor aud-...
                                         record what an exhaustive comparison script confirms
Second reader (a link is validated by two readers):
  next --second --ts 24.501 --auditor aud-9f8e7d
                                         show links another reader found ok, not the verdict
  record --ts 24.501 --answers FILE
Comparison scripts only:
  sample --ts 24.501 --batch B --auditor aud-9f8e7d
                                         counter-check a sample of a script batch
Specification level:
  behaviour | scenario | waiver
Everyone:
  status [--ts 24.501] [--list]
  report                                 CI: check the registry, write build/validation.json
  check-scripts                          CI: run the comparison scripts again
  migrate --ts 24.501                    carry verdicts recorded without parameter names over
  withdraw --ts 24.501 --reason "..." [--batch B] [--decl D] [--req ID]
                                         take verdicts back (never delete a row)
  withdraw --ts 24.501 --reason "..." --counter-check [--batch B] [--checker aud-...]
                                         take counter-check draws back
  recheck [--ts 24.501]                  list the sentences whose context older versions showed wrong
  authors [--check]                      list the verdicts given by the branch that wrote the code
  unseen [--ts 24.501] [--list]          audited links read without a condition that governs the sentence
  next --unseen --ts ... --auditor ...   show those again

Needs build/links.json and build/requirements.json. `next` and `sample` also need
the converted specification in raw/ (copyrighted: sentences are only printed).
"""
import argparse
import datetime
import hashlib
import io
import json
import re
import secrets
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import align_links as al  # noqa: E402
import authorship  # noqa: E402
import common as c  # noqa: E402
import extract_reqs as ex  # noqa: E402

REGISTRY = c.ROOT / "validation"
E2E_PLAN = c.ROOT / "docs" / "E2E_PLAN.md"
# A new batch holds at most BATCH links. The counter-check of such a batch reads SMALL_SAMPLE of
# them, that of a larger or older batch SAMPLE: see "Size of the sample" in docs/VALIDATION.md.
BATCH = 100
SMALL_SAMPLE = 75
SAMPLE = 120
REJECTS = ("wrong", "hollow", "noreq")
VERDICTS = ("ok",) + REJECTS
FIELDS = {"batch": 4, "link": 9, "check": 5, "probe": 9, "skip": 4,
          "behaviour": 5, "scenario": 5, "waiver": 4, "script": 3, "rechecked": 2, "context": 2, "self": 4,
          "withdrawn": 6, "chained": 2, "hidden": 2, "shown": 3,
          "unchecked": 4}
AUDITOR = re.compile(r"aud-[0-9a-f]{6,16}")
DATE = re.compile(r"\d{4}-\d{2}-\d{2}")
REQ_ID = re.compile(r"REQ-\d{5}(?:-\d+)*-[A-Za-z0-9.]+-\d{3,}")
SCRIPT = re.compile(r"tools/[A-Za-z0-9_]+\.py")
E2E_ROW = re.compile(r"^\|\s*`(E2E-[A-Z0-9-]+)`(.*)$", re.M)


def ts_of(req):
    """TS number without its dot: 'REQ-38101-1-5.2-003' -> '38101-1'."""
    return req[len("REQ-"):].rsplit("-", 2)[0]


def dotted(tsn):
    return f"{tsn[:2]}.{tsn[2:]}"


def digest(lines):
    return hashlib.sha256("\n".join(sorted(set(lines))).encode("utf-8")).hexdigest()[:16]


def today():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")


def clean(text):
    return " ".join(str(text).split())


# ---------------------------------------------------------------- inputs

def load_requirements(path=None):
    path = path or c.BUILD / "requirements.json"
    if not path.exists():
        sys.exit(f"missing {path}: run `python3 -I tools/validation.py fetch`")
    return {r["id"]: r for r in json.loads(path.read_text(encoding="utf-8"))}


def load_links(path=None):
    """{(req, decl): record} and {theorem: [ts]} from links.json."""
    path = path or c.BUILD / "links.json"
    if not path.exists():
        sys.exit(f"missing {path}: run `python3 -I tools/validation.py fetch`")
    data = json.loads(path.read_text(encoding="utf-8"))
    links = {}
    for ln in data["links"]:
        if "own" not in ln:
            sys.exit(f"{path} has no fingerprints: it was written by an older `lake exe audit`")
        decl = re.sub(r"^_private\..*?\.0\.", "", ln["decl"])
        for req in ln["reqs"]:
            rec = {k: ln.get(k) for k in ("own", "deps", "own0", "deps0", "file", "line", "end", "uses")}
            old = links.get((req, decl))
            if old and (old["own"], old["deps"]) != (rec["own"], rec["deps"]):
                # Two private declarations with one name: review them together.
                for k in ("own", "deps", "own0", "deps0"):
                    rec[k] = digest([str(old[k]), str(rec[k])])
            links[(req, decl)] = rec
    return links, {e["theorem"]: e["ts"] for e in data.get("e2e", [])}


def current(links, reqs, key):
    """(requirement hash, own fingerprint, deps fingerprint) of a link now."""
    req = reqs.get(key[0])
    return (req["sha256"][:16] if req else "?", links[key]["own"], links[key]["deps"])


def load_registry(root=None):
    """{tsn: [(line number, fields)]} and the malformed-row errors."""
    rows, errors = {}, []
    root = root or REGISTRY
    # carried/ holds the verdicts that `migrate` bound to newer fingerprints,
    # recheck/ the requirements whose context older versions of `next` showed wrong,
    # self/ the verdicts that a thread gave on its own code (`authors`),
    # withdrawn/ the verdicts taken back (`withdraw`), chain/ the requirements governed by a
    # condition that older versions of `next` did not show (`unseen --write`).
    paths = [p for sub in ("", "carried/", "recheck/", "self/", "withdrawn/", "chain/")
             for p in sorted(root.glob(sub + "*.tsv"))]
    for path in paths:
        mine = rows.setdefault(path.stem, [])
        for n, line in enumerate(path.read_text(encoding="utf-8").split("\n"), 1):
            if not line or line.startswith("#"):
                continue
            f = line.split("\t")
            if FIELDS.get(f[0]) != len(f):
                errors.append(f"{path.name}:{n}: malformed row (kind {f[0]!r}, {len(f)} fields)")
                continue
            mine.append((n, f))
    return rows, errors


# ---------------------------------------------------------------- evaluation

# Ends the id of a batch read with the context of the right occurrence. Older
# versions showed the lines before the first occurrence of a repeated sentence.
CONTEXT_MARK = ".c"
# Ends the id of a batch read with every governing line, not only the few before.
FULL_MARK = ".f" + CONTEXT_MARK
# Ends the id of a batch whose verdicts carried the check codes of the full display.
SHOWN_MARK = ".k" + FULL_MARK
# Ends the id of a batch whose verdicts gave the marks of every block shown, not one code per link.
ALL_MARK = ".a" + SHOWN_MARK
# Characters of one display: tools that run commands for an agent cut outputs above 30000.
BUDGET = 27000


class Batch:
    def __init__(self, auditor):
        self.auditor = auditor
        self.script = None  # the comparison script that judged the batch, if not read
        self.misread = set()  # keys to read again: wrong context, own code or withdrawn
        self.withdrawn = set()
        self.partial = set()  # keys perhaps read without a governing condition: no validation
        self.rows = []     # link rows: (key, hashes, verdict)
        self.checks = {}   # checker -> population digest
        self.probes = []   # (checker, key, hashes, verdict)
        self.skips = []    # key
        self.sealed = None  # number of rows counter-checked, when rows were carried over since
        self.draw = 0  # number of counter-check draws taken back: the next one is `<batch>/<draw>`
        self.coded = False  # its verdicts carried the check codes of the full display
        self.second = []   # (checker, draw, key, hashes): counter-check `ok`s given with check codes

    def digest(self, size=None):
        return digest("\t".join((*k, *h, v)) for k, h, v in self.rows[:size])

    def sealed_size(self, seal):
        """The number of rows a counter-check sealed, when every later row only
        repeats one of their verdicts (`migrate` on another branch); else None."""
        for size in range(len(self.rows) - 1, 0, -1):
            if self.digest(size) == seal:
                known = {(k, v) for k, _, v in self.rows[:size]}
                return size if all((k, v) in known for k, _, v in self.rows[size:]) else None
        return None

    def size(self):
        """The number of links of the batch, as sealed by its counter-check."""
        return len({k for k, _, _ in self.rows[:self.sealed]})

    def sample_size(self):
        return SMALL_SAMPLE if self.coded and self.size() <= BATCH else SAMPLE

    def order(self):
        """The pairs judged ok, in the order the counter-check must read them."""
        seed = self.digest(self.sealed)
        pairs = {k for k, _, v in self.rows[:self.sealed] if v == "ok"}
        return sorted(pairs, key=lambda k: hashlib.sha256("\t".join((seed, *k)).encode()).hexdigest())

    def tag(self, name):
        """The batch field of the rows of the current counter-check draw."""
        return f"{name}/{self.draw}" if self.draw else name

    def void(self):
        return any(v != "ok" for _, _, _, v in self.probes)

    def passed(self, links, reqs):
        """True when the seeded sample of the batch was read without a defect."""
        if self.void() or not self.checks or self.sealed:
            return False
        skipped = set(self.skips)
        if any(k in links and current(links, reqs, k) == h
               for k, h, v in self.rows if k in skipped and v == "ok"):
            return False  # a skipped pair is current: it must be probed
        order = self.order()
        need = min(self.sample_size(), len(order) - len(skipped))
        probed = {k for _, k, _, _ in self.probes}
        done = probed | skipped
        return len(probed) >= need and done == set(order[:len(done)])


def parse(tsn, rows, reqs):
    """Structure of one registry file, and its coherence errors."""
    errors, batches, extra = [], {}, {"behaviour": [], "scenario": [], "waiver": []}

    def bad(n, msg):
        errors.append(f"{tsn}.tsv:{n}: {msg}")

    def who(n, auditor, date):
        if not AUDITOR.fullmatch(auditor):
            bad(n, f"auditor id {auditor!r} is not of the form aud-<hex>")
        if not DATE.fullmatch(date):
            bad(n, f"date {date!r} is not YYYY-MM-DD")

    for n, f in rows:
        if f[0] == "batch":
            who(n, f[2], f[3])
            old = batches.setdefault(f[1], Batch(f[2]))
            if old.auditor != f[2]:
                bad(n, f"batch {f[1]} is declared by two auditors")
    # Counter-check draws taken back: their rows no longer count, except a defect they found.
    gone = {f[1] for _, f in rows if f[0] == "unchecked"}
    for name, batch in batches.items():
        batch.coded = name.endswith(SHOWN_MARK)
    for tag in gone:
        if tag.partition("/")[0] in batches:
            batches[tag.partition("/")[0]].draw += 1
    for n, f in rows:
        kind = f[0]
        if kind == "script":
            batch = batches.get(f[1])
            if batch is None:
                bad(n, f"batch {f[1]} has no `batch` row")
            elif not SCRIPT.fullmatch(f[2]) or not (c.ROOT / f[2]).is_file():
                bad(n, f"{f[2]} is not a script of tools/")
            else:
                batch.script = f[2]
        elif kind in ("link", "probe", "skip"):
            batch = batches.get(f[1] if kind == "link" else f[1].partition("/")[0])
            req, decl = (f[2], f[3]) if kind == "skip" else (f[3], f[4])
            if batch is None:
                bad(n, f"batch {f[1]} has no `batch` row")
                continue
            if ts_of(req) != tsn:
                bad(n, f"{req} belongs in {ts_of(req)}.tsv")
            # An id may leave the requirement list (extractor fix): its rows stay as
            # history. A link to an unknown id already fails the Coverage job.
            if not REQ_ID.fullmatch(req):
                bad(n, f"not a requirement id: {req}")
            if kind == "skip":
                if f[1] not in gone:
                    batch.skips.append((req, decl))
                continue
            verdict, hashes = f[2], (f[5], f[6], f[7])
            if verdict not in VERDICTS:
                bad(n, f"unknown verdict {verdict!r}")
                continue
            if kind == "link":
                batch.rows.append(((req, decl), hashes, verdict))
        elif kind == "check":
            who(n, f[2], f[3])
            batch = batches.get(f[1].partition("/")[0])
            if batch is None:
                bad(n, f"batch {f[1]} has no `batch` row")
                continue
            if f[1] in gone:
                continue
            if f[2] == batch.auditor:
                bad(n, f"batch {f[1]} is counter-checked by its own auditor")
            batch.checks[f[2]] = f[4]
        elif kind == "behaviour":
            who(n, f[1], f[2])
            extra[kind].append(f[1:])
        elif kind == "scenario":
            who(n, f[3], f[4])
            extra[kind].append(f[1:])
        elif kind == "waiver":
            who(n, f[1], f[2])
            if not f[3].strip():
                bad(n, "a waiver needs a reason")
            extra[kind].append(f[1:])
    chained = any(f[0] == "chained" for _, f in rows)
    hidden = {f[1] for _, f in rows if f[0] == "hidden"}
    for name, batch in batches.items():
        if not batch.script and not name.endswith(FULL_MARK):
            batch.partial = {k for k, _, _ in batch.rows if not chained or k[0] in hidden}
    checked = any(f[0] == "rechecked" for _, f in rows)
    wrong = {f[1] for _, f in rows if f[0] == "context"}
    for n, f in rows:
        if f[0] == "withdrawn":
            if not DATE.fullmatch(f[4]) or not f[5].strip():
                bad(n, "a withdrawal needs a YYYY-MM-DD date and a reason")
            if f[1] in batches:  # whatever the fingerprint, so carried copies too
                batches[f[1]].withdrawn.add((f[2], f[3]))
    for name, batch in batches.items():
        batch.misread |= batch.withdrawn
        if batch.script:
            continue
        if not name.endswith(CONTEXT_MARK):
            batch.misread |= {k for k, _, _ in batch.rows if not checked or k[0] in wrong}
        batch.misread |= {(f[2], f[3]) for _, f in rows if f[0] == "self" and f[1] == name}
    # A counter-check `ok` is a reading when it was recorded with the check codes: the `shown`
    # row of its draw says so, and such probes follow it.
    shown = {}
    for n, f in rows:
        if f[0] == "shown":
            shown.setdefault(f[1], (n, f[2]))
    for n, f in rows:
        name = f[1].partition("/")[0] if f[0] == "probe" else None
        if name in batches and f[2] == "ok" and f[1] not in gone and f[1] in shown and n > shown[f[1]][0]:
            batches[name].second.append((shown[f[1]][1], f[1], (f[3], f[4]), (f[5], f[6], f[7])))
    # Probes last: they are compared with the sealed content of their batch.
    for n, f in rows:
        name = f[1].partition("/")[0] if f[0] == "probe" else None
        if name not in batches or f[2] not in VERDICTS or (f[1] in gone and f[2] == "ok"):
            continue
        batch, key, hashes = batches[name], (f[3], f[4]), (f[5], f[6], f[7])
        if not batch.checks and f[1] not in gone:
            bad(n, f"probe of batch {f[1]} without a `check` row")
        if (key, hashes, "ok") not in batch.rows:
            bad(n, f"probe of {key[0]} {key[1]}: the batch holds no ok verdict with these hashes")
        batch.probes.append((None, key, hashes, f[2]))  # the checker is in the `check` row
    for name, batch in batches.items():
        # A batch that failed its counter-check counts for nothing, whatever was carried
        # over or changed afterwards: there is nothing left to protect.
        if batch.void():
            continue
        for checker, seal in batch.checks.items():
            if seal != batch.digest():
                batch.sealed = batch.sealed_size(seal)
                if batch.sealed:
                    continue  # not passed any more: `migrate` restarts the counter-check
                errors.append(f"{tsn}.tsv: batch {name} changed after {checker} started to counter-check it "
                              "(add new verdicts to a new batch)")
        if batch.checks:
            done = {k for _, k, _, _ in batch.probes} | set(batch.skips)
            if done != set(batch.order()[:len(done)]):
                errors.append(f"{tsn}.tsv: the probes of batch {name} are not its seeded sample")
    return batches, extra, errors


def unread(batches, links, reqs):
    """Current links with an `ok` verdict, none of which was read with every governing line."""
    partial, full = set(), set()
    for batch in batches.values():
        if batch.void():
            continue
        for key, hashes, verdict in batch.rows:
            if verdict == "ok" and key in links and key not in batch.misread and current(links, reqs, key) == hashes:
                (partial if key in batch.partial else full).add(key)
    return partial - full


def readings(batches, links, reqs, tsn=None, readers=None):
    """{key: {(auditor, branch)}} of the readings that count towards validation: an `ok` on the
    current fingerprints, recorded with the check codes or block marks of the full display, not
    withdrawn and not on own code. Older verdicts do not show how much of the display was read.
    `readers` gives the branch that recorded a batch or a draw."""
    readers, out = readers or {}, {}
    for name, batch in batches.items():
        found = [(batch.auditor, name, k, h) for k, h, v in batch.rows
                 if v == "ok" and batch.coded and not batch.script and k not in batch.misread]
        for auditor, tag, key, hashes in found + batch.second:
            if key in links and current(links, reqs, key) == hashes:
                out.setdefault(key, set()).add((auditor, readers.get((tsn, tag))))
    return out


def two_readers(found):
    """True when two different auditors, on two different branches, are among `found`."""
    return any(a != b and (x is None or y is None or x != y) for a, x in found for b, y in found)


def link_states(batches, links, reqs, mine, tsn=None, readers=None):
    """{key: rejected | validated | audited | recheck | stale | coded} for the current links of a TS.

    A link is validated by two readings (`readings`). Passed counter-checks of samples, the rule
    before, still validate: they can no longer be drawn except for comparison scripts."""
    ok, rejected, seen, misread = {}, set(), set(), set()
    reads = readings(batches, links, reqs, tsn, readers)
    for batch in batches.values():
        passed = batch.passed(links, reqs)
        for key, hashes, verdict in batch.rows + [(k, h, v) for _, k, h, v in batch.probes]:
            if key not in links:
                continue
            seen.add(key)
            if current(links, reqs, key) != hashes:
                continue
            if verdict != "ok":
                rejected.add(key)
            elif key in batch.misread:
                misread.add(key)
            else:
                ok[key] = "validated" if passed or ok.get(key) == "validated" else "audited"
    for key in unread(batches, links, reqs):
        if ok.get(key) == "validated":
            ok[key] = "audited"
    for key, found in reads.items():
        ok[key] = "validated" if two_readers(found) or ok.get(key) == "validated" else "audited"
    return {k: "rejected" if k in rejected else ok.get(k)
            or ("recheck" if k in misread else "stale" if k in seen else "coded") for k in mine}


def scripted_links(batches, links, reqs):
    """Current links that a script confirmed and no reviewer read."""
    read, machine = set(), set()
    for batch in batches.values():
        if batch.void():
            continue
        for key, hashes, verdict in batch.rows:
            if verdict == "ok" and key in links and current(links, reqs, key) == hashes:
                (machine if batch.script else read).add(key)
    return machine - read


def behaviour_digest(links, reqs, mine):
    return digest("\t".join((*k, *current(links, reqs, k))) for k in mine)


def scenario_ok(row, tsn, e2e, plan):
    """A scenario counts when it is realized: by a theorem whose statement uses
    the TS, or by a test that the row of the scenario names."""
    ident, realized = row[0], row[1]
    if ident not in plan:
        return False
    if realized.startswith("test:"):
        return realized in plan[ident]
    return tsn in e2e.get(realized, [])


def evaluate(links, e2e, reqs, registry, plan, readers=None):
    """Per TS counts and states, and the coherence errors of the registry."""
    by_ts = {}
    for key in links:
        by_ts.setdefault(ts_of(key[0]), []).append(key)
    out, errors = {}, []
    for tsn in sorted(set(by_ts) | set(registry)):
        batches, extra, errs = parse(tsn, registry.get(tsn, []), reqs)
        errors += errs
        mine = sorted(by_ts.get(tsn, []))
        states = link_states(batches, links, reqs, mine, tsn, readers)
        reads = readings(batches, links, reqs, tsn, readers)
        for key in mine:
            if states[key] == "rejected":
                errors.append(f"{key[0]} -> {key[1]}: rejected by a review and still linked "
                              "(fix the declaration or remove the link)")
        for row in extra["scenario"]:
            if row[0] not in plan:
                errors.append(f"{tsn}.tsv: scenario {row[0]} is not in {E2E_PLAN.relative_to(c.ROOT)}")
        per_req = {}
        for key in mine:
            per_req.setdefault(key[0], set()).add(states[key])
        fresh_behaviour = any(r[2] == behaviour_digest(links, reqs, mine) for r in extra["behaviour"])
        scenarios = sorted({r[0] for r in extra["scenario"] if scenario_ok(r, tsn, e2e, plan)})
        waivers = [r[2] for r in extra["waiver"]]
        counts = {s: sum(v == s for v in states.values())
                  for s in ("validated", "audited", "recheck", "stale", "coded", "rejected")}
        if not mine:
            state = "none"
        elif counts["validated"] == len(mine) and fresh_behaviour and (scenarios or waivers):
            state = "validated"
        elif counts["validated"] + counts["audited"] == len(mine):
            state = "audited"
        else:
            state = "coded"
        out[tsn] = {
            "state": state, "links": len(mine),
            "links_audited": counts["audited"] + counts["validated"], "links_validated": counts["validated"],
            "links_validated_by_sample": sum(states[k] == "validated" and not two_readers(reads.get(k, ()))
                                             for k in mine),
            "links_read_once": sum(states[k] == "audited" and k in reads for k in mine),
            "links_stale": counts["stale"], "links_rejected": counts["rejected"],
            "links_recheck": counts["recheck"],
            "links_unread": sum(states[k] == "audited" for k in unread(batches, links, reqs) if k in states),
            "links_scripted": len(scripted_links(batches, links, reqs)),
            "requirements_linked": len(per_req),
            "requirements_audited": sum(s <= {"audited", "validated"} for s in per_req.values()),
            "requirements_validated": sum(s == {"validated"} for s in per_req.values()),
            "behaviour": fresh_behaviour, "scenarios": scenarios, "waivers": waivers,
        }
    return out, errors


def parse_plan(text):
    """{scenario id: the code spans of its table row} of docs/E2E_PLAN.md."""
    return {ident: set(re.findall(r"`([^`]+)`", rest)) for ident, rest in E2E_ROW.findall(text)}


def e2e_plan():
    return parse_plan(E2E_PLAN.read_text(encoding="utf-8")) if E2E_PLAN.exists() else {}


def load_all():
    links, e2e = load_links()
    reqs = load_requirements()
    registry, errors = load_registry()
    return links, e2e, reqs, registry, errors


# ---------------------------------------------------------------- report

SUMMED = ("links", "links_audited", "links_validated", "links_validated_by_sample", "links_read_once",
          "links_stale", "links_rejected", "links_scripted",
          "links_recheck", "links_unread",
          "requirements_linked", "requirements_audited", "requirements_validated")


def report(_args):
    links, e2e, reqs, registry, errors = load_all()
    live(registry)
    per, more = evaluate(links, e2e, reqs, registry, e2e_plan(), history()[0].readers)
    errors += more
    total = {k: sum(v[k] for v in per.values()) for k in SUMMED}
    total["requirements"] = len(reqs)
    out = {"total": total, "per_ts": {dotted(t): v for t, v in per.items()}, "errors": errors}
    c.BUILD.mkdir(parents=True, exist_ok=True)
    (c.BUILD / "validation.json").write_text(json.dumps(out, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    line = (f"validation: {total['requirements_linked']} requirements linked, "
            f"{total['requirements_audited']} audited, {total['requirements_validated']} validated "
            f"(of {total['requirements']}); {total['links_validated']} link(s) validated, of which "
            f"{total['links_validated_by_sample']} by a counter-checked sample and not by two readings; "
            f"{total['links_read_once']} read once, waiting for a second reader; "
            f"{total['links_scripted']} link(s) compared by script, not read; "
            f"{total['links_stale']} verdict(s) lapsed, {total['links_recheck']} to read again (wrong context, own code or withdrawn), "
            f"{total['links_unread']} audited link(s) read without a governing condition (not validated until "
            "read again), "
            f"{len(errors)} error(s)")
    print(line)
    md = c.BUILD / "coverage.md"
    if md.exists():
        md.write_text(md.read_text(encoding="utf-8") + "\n## Validation\n\n" + line + "\n", encoding="utf-8")
    for e in errors[:50]:
        print("error:", e, file=sys.stderr)
    sys.exit(1 if errors else 0)


def status(args):
    links, e2e, reqs, registry, errors = load_all()
    live(registry)
    per, more = evaluate(links, e2e, reqs, registry, e2e_plan(), history()[0].readers)
    wanted = c.nodot(args.ts) if args.ts else None
    print(f"{'TS':9} {'state':10} {'links':>7} {'audited':>8} {'validated':>10} {'lapsed':>7}")
    for tsn, v in per.items():
        if wanted in (None, tsn):
            print(f"{dotted(tsn):9} {v['state']:10} {v['links']:7} {v['links_audited']:8} "
                  f"{v['links_validated']:10} {v['links_stale']:7}")
    if wanted and args.list:
        batches, _, _ = parse(wanted, registry.get(wanted, []), reqs)
        mine = sorted(k for k in links if ts_of(k[0]) == wanted)
        states = link_states(batches, links, reqs, mine, wanted, history()[0].readers)
        for name, b in sorted(batches.items()):
            line = f"batch {name} by {b.auditor}: {b.size()} links, {len(b.order())} ok"
            if b.script:
                state = "void" if b.void() else "passed" if b.passed(links, reqs) else "to counter-check"
                sample = min(b.sample_size(), len(b.order()))
                line += f", compared by {b.script}, {len(b.probes)}/{sample} probed, {state}"
            print(line)
        for key in mine:
            if states[key] != "validated":
                print(f"{states[key]:9} {key[0]} {key[1]}")
    for e in errors + more:
        print("error:", e, file=sys.stderr)


# ---------------------------------------------------------------- showing texts

LEVEL = re.compile(r"^(\d+)> ")  # "2> if ...": the nesting of a procedure is written out


def step_level(line):
    m = LEVEL.match(ex.QUOTE.sub("", line))
    return int(m.group(1)) if m else None


def listed(line):
    line = ex.QUOTE.sub("", line)
    return line.startswith("- ") or bool(ex.ITEM_MARK.match(line))


def continues(line):
    """The line leaves its sentence open: the next one still depends on it."""
    return line.rstrip().endswith((":", ";", ",", " and", " or"))


def governing(lines, at):
    """Indices of the lines that govern line `at`, however far back they are."""
    if step_level(lines[at]) is not None:
        return step_chain(lines, at)
    return list_block(lines, at)


def step_chain(lines, at):
    """Parents of a numbered procedure step, the earlier branches of every `else` and
    the conditions joined by "or"/"and", then the sentence that opens the procedure."""
    chain = set()

    def branches(i, level):
        head = i
        for j in range(i - 1, -1, -1):
            other = step_level(lines[j])
            if other is None:
                if lines[j].startswith("NOTE"):
                    continue
                return
            if other > level:
                continue
            joined = (lines[head].split("> ", 1)[1].startswith("else")
                      or lines[j].rstrip(" ,;:").endswith((" or", " and")))
            if other < level or not joined:
                return
            chain.add(j)
            head = j

    need = step_level(lines[at])
    branches(at, need)
    for j in range(at - 1, -1, -1):
        level = step_level(lines[j])
        if need == 1:
            break
        if level is not None and level < need:
            chain.add(j)
            branches(j, level)
            need = level
    j = min(chain | {at}) - 1
    while j >= 0 and (step_level(lines[j]) is not None or lines[j].startswith("NOTE")):
        j -= 1
    while j >= 0:  # the opening sentence, and the lead-ins above it
        chain.add(j)
        j -= 1
        if j < 0 or not lines[j].endswith(":"):
            break
    return chain


def list_block(lines, at):
    """Lists written a), 1), i), - have lost their indentation: keep the whole list back
    to the sentence that opens it, which contains every parent."""
    line = lines[at]
    if not (listed(line) or line[:1].islower() or (at and continues(lines[at - 1]))):
        return set()
    chain, opened = set(), False
    for j in range(at - 1, -1, -1):
        prev = lines[j]
        if step_level(prev) is not None:
            break
        if prev.startswith("NOTE"):
            continue
        if listed(prev):
            if opened and prev.rstrip().endswith("."):
                break  # the last item of an earlier list
        elif prev.endswith(":"):
            opened = True
        elif not (continues(prev) or prev[:1].islower()):
            break
        chain.add(j)
    return chain


class Spec:
    """The converted text of one TS: the sentence and the place of every requirement."""

    def __init__(self, tsdir):
        meta = json.loads((tsdir / "index.json").read_text(encoding="utf-8"))
        self.dir, self.descriptive = tsdir, meta["ts"] in ex.DESCRIPTIVE
        self.clauses = {cl["clause"]: cl for cl in meta["clauses"]}
        self.texts, self.positions, self.files, self.read = {}, {}, {}, {}
        _, local = ex.process_ts(tsdir, texts=self.texts, positions=self.positions)
        self.hashes = {r["id"]: r["sha256"] for r in local}
        self.occurrences = self.group(local)

    @staticmethod
    def group(reqs):
        """{(clause, sentence hash): ids in the order of their number}."""
        out = {}
        for r in sorted(reqs, key=lambda r: (r["clause"], r["n"])):
            out.setdefault((r["clause"], r["sha256"]), []).append(r["id"])
        return out

    def locate(self, req, published):
        """The local id of the same occurrence as requirement `req` of CI, or None.
        `published` is `group` of the CI requirements of the TS: a repeated sentence
        is matched by its rank, as local numbers can be shifted."""
        key = (req["clause"], req["sha256"])
        mine, theirs = self.occurrences.get(key, []), published.get(key, [])
        return mine[theirs.index(req["id"])] if len(mine) == len(theirs) and mine else None

    def title(self, clause):
        parts = clause.split(".")
        return " / ".join(ex.display(ex.protect(self.clauses[p]["title"])) for p in
                          (".".join(parts[:i]) for i in range(1, len(parts) + 1)) if p in self.clauses)

    def lines(self, clause):
        """The non-empty lines of a clause, {unit index: line index}, and its units. The lines
        decide what governs what; self.read holds them as they are shown."""
        if clause not in self.files:
            text = (self.dir / self.clauses[clause]["file"]).read_text(encoding="utf-8")
            lines, index, units, read = [], {}, [], []
            args = {"rows": self.descriptive, "boundaries": True}
            for i, (unit, shown) in enumerate(zip(ex.units(text, **args),
                                                  ex.units(ex.protect(text), **args), strict=True)):
                line = "" if unit is ex.BOUNDARY else ex.normalise(unit)
                if line:
                    index[i] = len(lines)
                    lines.append(line)
                    units.append(unit)
                    read.append(ex.display(shown))
            self.files[clause], self.read[clause] = (lines, index, units), read
        return self.files[clause]

    def window(self, clause, at):
        """The indices of the few lines just before line `at` (all `next` used to show)."""
        lines = self.lines(clause)[0]
        near = []
        for i in range(at - 1, -1, -1):
            near.append(i)
            introduces = lines[i].endswith(":") and not ex.ITEM_MARK.match(ex.QUOTE.sub("", lines[i]))
            if len(near) >= 12 or (introduces and len(near) >= 2):
                break
        return near[::-1]

    def unseen(self, clause, at):
        """The governing lines of line `at` that lie outside its window."""
        lines = self.lines(clause)[0]
        return [lines[i] for i in sorted(governing(lines, at) - set(self.window(clause, at)))]

    def shown(self, clause, at):
        """The indices to show with line `at`: every line that governs it and the few before."""
        return governing(self.lines(clause)[0], at) | set(self.window(clause, at))

    def context(self, clause, at):
        """(the lines of `shown`, the line itself); "[...]" stands for lines left out."""
        self.lines(clause)
        lines = self.read[clause]
        before, last = [], None
        for i in sorted(self.shown(clause, at)):
            if last is not None and i != last + 1:
                before.append("[...]")
            before.append(lines[i])
            last = i
        if last is not None and at != last + 1:
            before.append("[...]")
        return before, lines[at]

    def place(self, clause, rid):
        return self.lines(clause)[1][self.positions[rid]]

    def misleading(self, rid, clause):
        """True when the lines shown before the first occurrence of the sentence
        differ from those before this occurrence."""
        wanted = self.hashes[rid]
        first = next(i for i, unit in enumerate(self.lines(clause)[2])
                     if any(hashlib.sha256(s.encode("utf-8")).hexdigest() == wanted
                            for s in ex.sentences(unit, True)))
        lines = self.lines(clause)[0]

        def shown(at):
            return [lines[i] for i in self.window(clause, at)], lines[at]
        return shown(first) != shown(self.place(clause, rid))


def spec_of(tsn):
    for index in c.RAW.glob("*/*/index.json"):
        if c.nodot(json.loads(index.read_text(encoding="utf-8"))["ts"]) == tsn:
            return Spec(index.parent)
    sys.exit(f"no converted text of TS {dotted(tsn)} in raw/: run tools/fetch_specs.py and "
             f"tools/convert_specs.py with --ts {dotted(tsn)}")


def strip_comments(code):
    """A Lean excerpt without comments and `@[...]` attributes, whitespace collapsed."""
    out, i, depth, n = [], 0, 0, len(code)
    while i < n:
        two = code[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif depth:
            if two == "-/":
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif two == "--":
            j = code.find("\n", i)
            i = n if j < 0 else j
        elif code[i] == '"':
            j = i + 1
            while j < n and code[j] != '"':
                j += 2 if code[j] == "\\" else 1
            out.append(code[i:j + 1])
            i = j + 1
        else:
            out.append(code[i])
            i += 1
    text = re.sub(r'@\[\s*req(?:\s+"[^"]*")+\s*\]', " ", "".join(out))
    return clean(text)


def check_sources(links, keys):
    """Refuse to show declarations that changed since links.json was written."""
    links_json = c.BUILD / "links.json"
    stamp = c.BUILD / "links_commit.txt"
    if stamp.exists() and stamp.stat().st_mtime >= links_json.stat().st_mtime:
        commit = stamp.read_text(encoding="utf-8").strip()
        if subprocess.run(["git", "diff", "--quiet", commit, "--", "FiveGLean"], cwd=c.ROOT).returncode:
            sys.exit(f"FiveGLean/ differs from commit {commit[:7]} of links.json: "
                     "run `lake build && lake exe audit build/links.json`")
        return
    for key in keys:
        path = c.ROOT / links[key]["file"]
        if not path.exists() or path.stat().st_mtime > links_json.stat().st_mtime:
            sys.exit(f"{links[key]['file']} is newer than build/links.json: "
                     "run `lake build && lake exe audit build/links.json`")


def clause_order(clause):
    """Sort key: 5.2 before 5.10, annexes after the numbered clauses."""
    return [(0, int(p), "") if p.isdigit() else (1, 0, p) for p in clause.split(".")]


def ranges(indices):
    """{2, 3, 4, 8} -> 'L3-L5, L9' (lines are numbered from 1)."""
    out = []
    for i in sorted(indices):
        if out and i == out[-1][1] + 1:
            out[-1][1] = i
        else:
            out.append([i, i])
    return ", ".join(f"L{a + 1}" if a == b else f"L{a + 1}-L{b + 1}" for a, b in out)


# Letters of the block marks: none that can be taken for another.
MARKS = "abcdefghjkmnpqrstuvwxyz23456789"
# Context lines that share one mark, characters of one page of a paged display.
CHUNK = 10
PAGE = 20000
MARK = re.compile(r"\s*‹[a-z0-9]{2}›")


def draw(nonce, *parts):
    return hashlib.sha256("\0".join([nonce, *parts]).encode("utf-8")).digest()


def mark(nonce, *block):
    """The two letters that stand for one block of the display; they depend on all of it."""
    h = draw(nonce, "mark", *block)
    return MARKS[h[0] % len(MARKS)] + MARKS[h[1] % len(MARKS)]


def marked(nonce, lines):
    """`lines` with their mark at the end of one of them, drawn so that nobody knows which."""
    tag = mark(nonce, *lines)
    at = int.from_bytes(draw(nonce, "spot", *lines)[:4], "big") % len(lines)
    return [*lines[:at], f"{lines[at]}  ‹{tag}›", *lines[at + 1:]], tag


def chunks(indices):
    """Runs of consecutive indices, cut into pieces of at most CHUNK."""
    runs = []
    for i in sorted(indices):
        if runs and i == runs[-1][-1] + 1 and len(runs[-1]) < CHUNK:
            runs[-1].append(i)
        else:
            runs.append([i])
    return runs


def check_hash(code):
    """What the packet keeps of marks: they are only printed."""
    return hashlib.sha256(code.encode()).hexdigest()[:16]


def code_hash(marks):
    """The hash of the marks of one item, in whatever order they are written."""
    return check_hash("".join(sorted(marks)))


def find(tsn, keys, links, reqs):
    """The text of the TS, [(key, clause, line index, sentence)] and the links not found."""
    check_sources(links, keys)
    spec = spec_of(tsn)
    published = spec.group(r for r in reqs.values() if c.nodot(r["ts"]) == tsn)
    found, lost = [], []
    for key in keys:
        if not links[key]["line"]:
            lost.append((key, "no source position"))
            continue
        req = reqs[key[0]]
        local = spec.locate(req, published)
        if local is None:
            lost.append((key, "sentence not found: the local conversion differs from CI"))
            continue
        found.append((key, req["clause"], spec.place(req["clause"], local), spec.texts[local]))
    for key, why in lost:
        print(f"not shown: {key[0]} {key[1]}: {why}", file=sys.stderr)
    return spec, found, lost


def render(spec, found, links, reqs, nonce):
    """The display of the links `found` and their packet items. A line of a clause is printed
    once for all the links of the clause, a declaration once for all its sentences there. Every
    block carries a mark, and `record` asks for all the marks of what a link was shown with:
    the context lines of its clause, its sentence, its declaration, what that uses, the end."""
    clauses = {}
    for entry in found:
        key, clause = entry[0], entry[1]
        decl = (links[key]["file"], links[key]["line"], key[1])
        clauses.setdefault(clause, {}).setdefault(decl, []).append(entry)
    out, items = [], []
    for clause, decls in clauses.items():
        lines = spec.lines(clause)[0]
        entries = [e for mine in decls.values() for e in mine]
        near = {key: spec.shown(clause, at) for key, _, at, _ in entries}
        stars = {e[2] for e in entries}
        out += ["=" * 100, f"CLAUSE {clause}: {spec.title(clause)}"]
        context, last = [], -1
        for chunk in chunks(stars.union(*near.values())):
            if chunk[0] != last + 1:
                out.append("         [...]")
            block, tag = marked(nonce, [f"  L{i + 1:<5}{'*' if i in stars else '|'} {lines[i]}" for i in chunk])
            out += block
            context.append(tag)
            last = chunk[-1]
        for (file, line, decl), mine in decls.items():
            rec = links[mine[0][0]]
            source = (c.ROOT / file).read_text(encoding="utf-8").split("\n")[line - 1:rec["end"]]
            code = "\n".join(source)
            uses = "; ".join(rec.get("uses") or [])
            out.append("-" * 100)
            code_block, code_tag = marked(nonce, source)
            uses_block, uses_tag = marked(nonce, ["uses: " + uses]) if uses else ([], "")
            for key, _, at, sentence in mine:
                no, hashes = len(items) + 1, list(current(links, reqs, key))
                under = f", read under {ranges(near[key])}" if near[key] else ""
                tag = mark(nonce, *key, *hashes, sentence)
                out.append(f"--- [{no}] {key[0]}: line L{at + 1}{under}")
                out.append(f"    REQUIREMENT: {sentence}  ‹{tag}›")
                own = [t for t in (tag, code_tag, uses_tag) if t]
                items.append({"no": no, "req": key[0], "decl": key[1], "hashes": hashes,
                              "code": strip_comments(code), "check": code_hash(own), "needs": context})
            out.append(f"--- {decl}  ({file}:{line}-{rec['end']})")
            out += code_block + uses_block
    end = mark(nonce, *out)
    out.append(f"END OF SCREEN  ‹{end}›")
    for item in items:
        item["needs"] = [check_hash(t) for t in [*item["needs"], end]]
    return "\n".join(out), items


def fitting(spec, found, links, reqs, budget):
    """(count, display, items) of the longest start of `found` that fits `budget` characters,
    one link at least; `budget` None shows all."""
    nonce, count = secrets.token_hex(8), 0
    text, items = "", []
    for count in range(len(found), 0, -1):
        text, items = render(spec, found[:count], links, reqs, nonce)
        if budget is None or len(text) <= budget:
            break
    return count, text, items


def write_pages(tsn, text):
    """The display cut at line ends into files that a reading tool shows whole."""
    folder = c.BUILD / "validation"
    folder.mkdir(parents=True, exist_ok=True)
    for old in folder.glob(f"{tsn}.page*.txt"):
        old.unlink()
    pages = [""]
    for line in text.split("\n"):
        if pages[-1] and len(pages[-1]) + len(line) >= PAGE:
            pages.append("")
        pages[-1] += line + "\n"
    paths = [folder / f"{tsn}.page{i}.txt" for i in range(1, len(pages) + 1)]
    for path, page in zip(paths, pages):
        path.write_text(page, encoding="utf-8")
    return paths


def display(tsn, text, paged=False):
    """Print the display, or with `paged` write it to files and print their names."""
    if not paged:
        print(text)
        if len(text) <= BUDGET:
            return
        print("\nThis link is longer than one output. Do not filter it: read these files instead.")
    else:
        print("Read every page with your file reading tool, not through a shell command:")
    for path in write_pages(tsn, text):
        print(f"  {path}")


def packet_path(tsn):
    return c.BUILD / "validation" / f"{tsn}.packet.json"


def save_packet(tsn, packet):
    packet_path(tsn).parent.mkdir(parents=True, exist_ok=True)
    packet_path(tsn).write_text(json.dumps(packet, indent=1) + "\n", encoding="utf-8")


def how_to_answer(tsn, probe):
    print("=" * 100)
    print(f"""Each block carries a mark ‹xx›. Write the answers file, then run
`python3 -I tools/validation.py record --ts {dotted(tsn)} --answers FILE`:
  seen <every mark of the clause lines, and the one of END OF SCREEN>
  <no> <marks of the item> ok      <the piece of code, copied from the declaration, that carries the content of the sentence>
  <no> <marks of the item> hollow  <what the sentence says that the code does not>
  <no> <marks of the item> wrong   <what the declaration is about instead, or how it contradicts the sentence>
  <no> <marks of the item> noreq   <why the sentence is not a requirement>
<marks of the item> are those of its REQUIREMENT line, its declaration and its `uses:` line, written
together (`k7m2p9`). `*` marks the lines that hold a sentence.""")
    if probe:
        print("Any verdict other than ok voids the whole batch. Judge the code, not the docstring.")
    else:
        print("Anything but ok must be fixed or unlinked in the same pull request. Judge the code, not the docstring.")


def room(batch, clause_of):
    """(links a batch can still take, clauses it holds)."""
    keys = {k for k, _, _ in batch.rows}
    return BATCH - len(keys), {clause_of(k) for k in keys} - {None}


def choose_batch(batches, auditor, todo, clause_of):
    """(name of the open batch of this auditor that takes the next links, how many), or
    (None, BATCH) to start one. `todo` is in clause order: a batch gathers neighbouring clauses,
    and one that is half full does not start a clause it cannot finish."""
    clause = clause_of(todo[0])
    pending = sum(clause_of(k) == clause for k in todo)
    fits = []
    for name, batch in batches.items():
        if batch.auditor != auditor or batch.checks or batch.script or batch.withdrawn \
                or not name.endswith(ALL_MARK):
            continue
        free, clauses = room(batch, clause_of)
        if free > 0 and (clause in clauses or pending <= free or free > BATCH // 2):
            fits.append((clause in clauses, -free, name, free))
    if not fits:
        return None, BATCH
    _, _, name, free = max(fits)
    return name, free


def second_reading(batches, links, reqs, states, tsn, auditor, branch, readers):
    """{key: rank} of the links this reviewer can bring to two readings: rank 0 when another
    reader already has a counted one, 1 when its verdicts so far do not count as readings."""
    reads = readings(batches, links, reqs, tsn, readers)

    def me(who, where):
        return who == auditor or (branch is not None and where == branch)
    first = {k for k, found in reads.items() if not any(me(*x) for x in found)}
    rest = {k for b in batches.values() if not b.script for k, h, v in b.rows
            if v == "ok" and k in links and k not in b.misread and current(links, reqs, k) == h}
    return {k: int(k not in first) for k in first | (rest - set(reads)) if states[k] == "audited"}


def next_packet(args):
    links, _, reqs, registry, _ = load_all()
    live(registry)
    tsn = c.nodot(args.ts)
    if not AUDITOR.fullmatch(args.auditor):
        sys.exit("--auditor must be an id printed by `new-auditor`")
    batches, _, errors = parse(tsn, registry.get(tsn, []), reqs)
    mine = [k for k in links if ts_of(k[0]) == tsn]
    readers = history()[0].readers
    states = link_states(batches, links, reqs, mine, tsn, readers)
    rank = {}
    if args.second:
        rank = second_reading(batches, links, reqs, states, tsn, args.auditor,
                              authorship.current_branch(), readers)
        wanted = rank.__contains__
    elif args.unseen:
        again = unread(batches, links, reqs)
        wanted = lambda k: k in again and states[k] == "audited"
    else:
        wanted = lambda k: states[k] in ("coded", "stale", "recheck")
    todo = sorted((k for k in mine if wanted(k) and k[0] in reqs),
                  key=lambda k: (rank.get(k, 0), clause_order(reqs[k[0]]["clause"]), reqs[k[0]]["n"],
                                 links[k]["file"], links[k]["line"], k))
    if args.decl:
        todo = [k for k in todo if args.decl in k[1]]
    own = own_code(todo)
    if own:
        print(f"{len(own)} link(s) left out: this branch wrote them, another thread has to read them")
        todo = [k for k in todo if k not in own]
    bad = [k for k in mine if states[k] == "rejected"]
    for k in bad:
        print(f"already rejected, fix or unlink: {k[0]} {k[1]}")
    if not todo:
        print(f"TS {args.ts}: nothing left to review")
        return
    batch, free = choose_batch(batches, args.auditor, todo,
                               lambda k: reqs[k[0]]["clause"] if k[0] in reqs else None)
    batch = batch or f"{tsn}-{args.auditor[4:]}-{secrets.token_hex(3)}{ALL_MARK}"
    size = max(1, min(args.n, 25, free))
    spec, found, _ = find(tsn, todo[:size], links, reqs)
    count, text, items = fitting(spec, found, links, reqs, None if args.pages else BUDGET)
    display(tsn, text, args.pages)
    save_packet(tsn, {"kind": "link", "auditor": args.auditor, "batch": batch, "items": items})
    what = "links waiting for a second reading" if args.second else "unreviewed links"
    print(f"\n{len(items)} of {len(todo)} {what} of TS {args.ts} shown, batch {batch} "
          f"({BATCH - free} of {BATCH} links recorded in it)")
    if args.second:
        print(f"{sum(rank[k] == 0 for k in todo)} of them already have one reading of another reviewer "
              "and are shown first: one more validates them")
    if count < len(found):
        print(f"({len(found) - count} more held back so that the output is not cut: record these, then run again)")
    how_to_answer(tsn, probe=False)


def sample(args):
    links, _, reqs, registry, _ = load_all()
    live(registry)
    tsn = c.nodot(args.ts)
    batches, _, errors = parse(tsn, registry.get(tsn, []), reqs)
    batch = batches.get(args.batch)
    if batch is None:
        sys.exit(f"no batch {args.batch} for TS {args.ts} (see `status --ts {args.ts} --list`)")
    if not batch.script:
        sys.exit("a sample no longer validates what was read: read the links a second time with "
                 f"`next --second --ts {args.ts}`")
    if not AUDITOR.fullmatch(args.auditor) or args.auditor == batch.auditor:
        sys.exit("--auditor must be a new-auditor id other than the one of the batch")
    if batch.void():
        sys.exit("this batch failed a counter-check: its links are due for a new review")
    if batch.sealed:
        sys.exit(f"rows were carried over since this counter-check started: run `migrate --ts {args.ts}` first")
    if batch.passed(links, reqs):
        sys.exit("this batch already passed its counter-check")
    order = batch.order()
    probed = {k for _, k, _, _ in batch.probes}
    skips, chosen = [], []
    need = batch.sample_size() - len(probed)
    size = max(1, min(args.n, 25, need))
    for key in order:
        if len(chosen) >= size:
            break
        if key in probed or key in batch.skips:
            continue
        if key in links and (key, current(links, reqs, key), "ok") in batch.rows:
            chosen.append(key)
        else:
            skips.append(key)
    if own_code(chosen):
        sys.exit("this branch wrote some of the sampled links: another thread has to counter-check")
    items = []
    if chosen:
        spec, found, lost = find(tsn, chosen, links, reqs)
        if lost:
            sys.exit("a sampled link could not be shown: convert the specification as CI does")
        count, text, items = fitting(spec, found, links, reqs, None if args.pages else BUDGET)
        display(tsn, text, args.pages)
        if count < len(chosen):  # the sample is read in order: keep its start only
            end = order.index(chosen[count - 1])
            skips = [k for k in skips if order.index(k) < end]
    save_packet(tsn, {"kind": "probe", "auditor": args.auditor, "batch": args.batch, "items": items,
                      "digest": batch.digest(), "draw": batch.draw, "skips": skips})
    total = min(batch.sample_size(), len(order) - len(batch.skips) - len(skips))
    print(f"\ncounter-check of batch {args.batch}: {len(probed)} of {total} read, {len(items)} shown now")
    if items:
        how_to_answer(tsn, probe=True)
    else:
        print("Nothing left to read; run `record` with an empty answers file to write the result.")


def evidence_ok(evidence, code):
    e = clean(evidence)
    return len(e.replace(" ", "")) >= 4 and e in code


def read_answers(answers, packet, links, reqs):
    """(registry rows, numbers answered, problems) of the answers to a shown packet."""
    items = {i["no"]: i for i in packet["items"]}
    rows, problems, done = [], [], set()
    lines = [x for x in answers.split("\n") if x.strip() and not x.startswith("#")]
    seen = {check_hash(t) for x in lines if x.split()[0] == "seen"
            for t in re.findall(r"[a-z0-9]{2}", " ".join(x.split()[1:]))}
    for line in lines:
        if line.split()[0] == "seen":
            continue
        parts = line.split(None, 3)
        if len(parts) != 4 or not parts[0].isdigit() or parts[2] not in VERDICTS:
            problems.append(f"not `<no> <check> <verdict> <text>`: {line[:80]}")
            continue
        no, stamp, verdict, text = int(parts[0]), parts[1], parts[2], clean(MARK.sub("", parts[3]))
        item = items.get(no)
        if item is None or no in done:
            problems.append(f"item {no} was not shown, or is answered twice")
            continue
        key = (item["req"], item["decl"])
        if code_hash(re.findall(r"[a-z0-9]{2}", stamp)) != item["check"]:
            problems.append(f"item {no}: wrong or incomplete marks: its REQUIREMENT line, its declaration and "
                            "its `uses:` line, as printed by the last `next` or `sample`")
            continue
        missing = sum(need not in seen for need in item["needs"])
        if missing:
            problems.append(f"item {no}: {missing} mark(s) of its clause lines or of END OF SCREEN are not "
                            "on a `seen` line: read the whole display")
            continue
        if key not in links or list(current(links, reqs, key)) != item["hashes"]:
            problems.append(f"item {no}: the declaration changed since it was shown")
            continue
        if verdict == "ok" and not evidence_ok(text, item["code"]):
            problems.append(f"item {no}: quote at least 4 characters of the code of the declaration "
                            "(comments and attributes do not count)")
            continue
        if verdict == "ok" and own_code([key]):
            problems.append(f"item {no}: this branch wrote the declaration or the link; "
                            "another thread has to judge it")
            continue
        done.add(no)
        rows.append([packet["kind"], packet["batch"], verdict, *key, *item["hashes"], text[:200]])
    if packet["kind"] == "probe" and len(done) != len(packet["items"]):
        problems.append("a counter-check needs one verdict for every item shown: the sample is not chosen")
    return rows, done, problems


def record(args):
    links, _, reqs, registry, _ = load_all()
    live(registry)
    tsn = c.nodot(args.ts)
    if not packet_path(tsn).exists():
        sys.exit("no packet: run `next` or `sample` first")
    packet = json.loads(packet_path(tsn).read_text(encoding="utf-8"))
    if any("needs" not in i for i in packet["items"]):
        sys.exit("these links were shown by an older version: run `next` or `sample` again")
    answers = Path(args.answers).read_text(encoding="utf-8")
    rows, done, problems = read_answers(answers, packet, links, reqs)
    if problems:
        sys.exit("nothing recorded:\n  " + "\n  ".join(problems))
    batches, _, _ = parse(tsn, registry.get(tsn, []), reqs)
    batch = batches.get(packet["batch"])
    head = []
    if packet["kind"] == "link":
        if batch is None:
            head.append(["batch", packet["batch"], packet["auditor"], today()])
        elif batch.checks:
            sys.exit("this batch is being counter-checked: run `next` again for a new batch")
    else:
        if batch is not None and not batch.script:
            sys.exit("a sample no longer validates what was read: read the links a second time with "
                     f"`next --second --ts {args.ts}`")
        if batch is None or batch.digest() != packet["digest"] or batch.draw != packet["draw"]:
            sys.exit("the batch changed since the sample was drawn: run `sample` again")
        tag = batch.tag(packet["batch"])
        if packet["auditor"] not in batch.checks:
            head.append(["check", tag, packet["auditor"], today(), packet["digest"]])
        head += [["skip", tag, *k] for k in packet["skips"]]
        rows = [[r[0], tag, *r[2:]] for r in rows]
        note = ["shown", tag, packet["auditor"]]
        if rows and all(f != note for _, f in registry.get(tsn, [])):
            head.append(note)  # these probes carried the check codes of the full display
    REGISTRY.mkdir(exist_ok=True)
    with open(REGISTRY / f"{tsn}.tsv", "a", encoding="utf-8") as f:
        for row in head + rows:
            f.write("\t".join(row) + "\n")
    packet["items"] = [i for i in packet["items"] if i["no"] not in done]
    packet["skips"] = []
    save_packet(tsn, packet)
    refused = [r for r in rows if r[2] != "ok"]
    print(f"{len(rows)} verdict(s) recorded in validation/{tsn}.tsv, {len(packet['items'])} item(s) left")
    if refused and packet["kind"] == "probe":
        print(f"DEFECT: batch {packet['batch']} is void, the script that judged it is wrong")
    for r in refused:
        print(f"fix or unlink: {r[3]} -> {r[4]} ({r[2]}: {r[8]})")
    if refused:
        print("look for the same kind of defect in the neighbouring links, whoever read them")


# ---------------------------------------------------------------- comparison scripts

def run_script(path):
    """{(req, decl): (verdict, what was compared)} written by a comparison script."""
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "verdicts.tsv"
        if subprocess.run([sys.executable, "-I", path, "--out", str(out)], cwd=c.ROOT).returncode:
            sys.exit(f"{path} failed")
        results = {}
        for line in out.read_text(encoding="utf-8").split("\n"):
            if not line:
                continue
            f = line.split("\t")
            if len(f) != 4 or f[0] not in VERDICTS or not f[3].strip():
                sys.exit(f"{path}: not `verdict<TAB>req<TAB>declaration<TAB>what was compared`: {line[:80]}")
            key = (f[1], re.sub(r"^_private\..*?\.0\.", "", f[2]))
            if results.get(key, ("ok",))[0] == "ok":
                results[key] = (f[0], clean(f[3])[:200])
    return results


def record_script(args):
    links, _, reqs, registry, _ = load_all()
    tsn = c.nodot(args.ts)
    if not AUDITOR.fullmatch(args.auditor):
        sys.exit("--auditor must be an id printed by `new-auditor`")
    tracked = subprocess.run(["git", "ls-files", "--error-unmatch", args.script], cwd=c.ROOT,
                             capture_output=True)
    if not SCRIPT.fullmatch(args.script) or tracked.returncode:
        sys.exit("--script must be a committed file tools/<name>.py")
    batches, _, _ = parse(tsn, registry.get(tsn, []), reqs)
    mine = sorted(k for k in links if ts_of(k[0]) == tsn and k[0] in reqs)
    states = link_states(batches, links, reqs, mine)
    results = run_script(args.script)
    # Unreviewed links, and every defect the script finds, also in links already read.
    chosen = [k for k in mine if k in results and states[k] != "rejected"
              and (states[k] in ("coded", "stale", "recheck") or results[k][0] != "ok")]
    if not chosen:
        print("nothing to record")
        return
    check_sources(links, chosen)
    batch = f"{tsn}-{args.auditor[4:]}-{secrets.token_hex(3)}"
    REGISTRY.mkdir(exist_ok=True)
    with open(REGISTRY / f"{tsn}.tsv", "a", encoding="utf-8") as f:
        f.write("\t".join(["batch", batch, args.auditor, today()]) + "\n")
        f.write("\t".join(["script", batch, args.script]) + "\n")
        for key in chosen:
            verdict, note = results[key]
            f.write("\t".join(["link", batch, verdict, *key, *current(links, reqs, key), note]) + "\n")
    refused = [k for k in chosen if results[k][0] != "ok"]
    print(f"batch {batch}: {len(chosen) - len(refused)} ok, {len(refused)} rejected; "
          f"{sum(k not in results and states[k] in ('coded', 'stale', 'recheck') for k in mine)} link(s) left to read")
    for k in refused:
        print(f"fix or unlink: {k[0]} -> {k[1]} ({results[k][0]}: {results[k][1]})")


def check_scripts(args):
    """Every ok verdict of a script batch that is still current must be confirmed again."""
    registry, errors = load_registry()
    used = sorted({f[2] for rows in registry.values() for _, f in rows if f[0] == "script"})
    if args.list:
        print("\n".join(used))
        return
    if used:
        links, _ = load_links()
        reqs = load_requirements()
        results = {path: run_script(path) for path in used if SCRIPT.fullmatch(path)}
        for tsn, rows in registry.items():
            batches, _, errs = parse(tsn, rows, reqs)
            errors += errs
            for name, batch in batches.items():
                if not batch.script or batch.void():
                    continue
                lost = [k for k, hashes, v in batch.rows
                        if v == "ok" and k in links and current(links, reqs, k) == hashes
                        and results[batch.script].get(k, ("", ""))[0] != "ok"]
                errors += [f"{tsn}.tsv: {batch.script} no longer confirms {k[0]} -> {k[1]} (batch {name})"
                           for k in lost]
    print(f"check-scripts: {len(used)} script(s), {len(errors)} error(s)")
    for e in errors[:50]:
        print("error:", e, file=sys.stderr)
    sys.exit(1 if errors else 0)


# ---------------------------------------------------------------- migration

def git_out(*args):
    r = subprocess.run(["git", *args], cwd=c.ROOT, capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def first_commits(path, all_refs):
    """{registry line: oldest commit that added it}."""
    log = git_out("log", "--reverse", "--date-order", "--format=commit %H", "-p", "--unified=0",
                  *(["--all"] if all_refs else []), "--", path) or ""
    found, commit = {}, None
    for line in log.split("\n"):
        if line.startswith("commit "):
            commit = line[7:]
        elif line.startswith("+") and not line.startswith("+++"):
            found.setdefault(line[1:], commit)
    return found


def declarations(text):
    """{full name: code without comments and attributes} of a Lean file."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "f.lean"
        path.write_text(text, encoding="utf-8")
        decls, _ = al.parse_file(path, "f.lean")
    out = {}
    for d in decls:
        out[d.name] = out.get(d.name, "") + strip_comments(d.text)
    return out


def same_decl(before, after, name):
    """True when the declaration `name` reads the same in two parsed files; None
    when it cannot be located."""
    hits = [k for k in after if name == k or name.endswith("." + k)]
    if hits:
        best = max(hits, key=len)
        return before.get(best) == after[best]
    return None


def same_source(old, new, name):
    """True when the declaration `name` reads the same in both versions of its file.
    Falls back to the whole file when the declaration cannot be located."""
    if old is None or new is None:
        return False
    same = same_decl(declarations(old), declarations(new), name)
    return strip_comments(old) == strip_comments(new) if same is None else same


class Sources:
    """`same_source` between a commit and the working tree, reading each file once."""

    def __init__(self):
        self.texts, self.parsed = {}, {}

    def text(self, commit, file):
        if (commit, file) not in self.texts:
            if commit is None:
                path = c.ROOT / file
                self.texts[commit, file] = path.read_text(encoding="utf-8") if path.exists() else None
            else:
                self.texts[commit, file] = git_out("show", f"{commit}:{file}")
        return self.texts[commit, file]

    def declarations(self, text):
        if text not in self.parsed:
            self.parsed[text] = declarations(text)
        return self.parsed[text]

    def unchanged(self, commit, file, name):
        old, new = self.text(commit, file), self.text(None, file)
        if old is None or new is None:
            return False
        if old == new:
            return True
        same = same_decl(self.declarations(old), self.declarations(new), name)
        return strip_comments(old) == strip_comments(new) if same is None else same


def migrated(lines, links, reqs, born, unchanged):
    """The rows to add under the current fingerprints, the counts, and the batches
    whose counter-check must start again. `lines` are all the rows of one TS."""
    rows = [line.split("\t") for line in lines]
    links_of = [(n, f) for n, f in enumerate(rows) if f[0] == "link" and len(f) == 9]
    have = {(f[1], f[3], f[4], f[5], f[6], f[7]) for _, f in links_of}
    voided = {f[1].partition("/")[0] for f in rows if f[0] == "probe" and len(f) == 9 and f[2] != "ok"}
    taken = {(f[1], f[2], f[3]) for f in rows if f[0] == "withdrawn"}
    count, added = {"carried": 0, "current": 0, "lapsed": 0}, []
    for n, f in links_of:
        key, hashes = (f[3], f[4]), (f[5], f[6], f[7])
        if (f[1], *key) in taken:
            continue
        rec = links.get(key)
        now = current(links, reqs, key) if rec else None
        if rec and (hashes == now or (f[1], *key, *now) in have):
            count["current"] += 1
            continue
        if (rec is None or f[1] in voided or key[0] not in reqs
                or hashes != (reqs[key[0]]["sha256"][:16], rec["own0"], rec["deps0"])):
            count["lapsed"] += 1
            continue
        # The code is the one reviewed, up to names: they must not have changed since.
        commit = born.get(lines[n], "HEAD")
        files = [(rec["file"], re.sub(r"^_private\..*?\.0\.", "", key[1]))]
        files += [(u.rsplit(" ", 1)[1].rsplit(":", 1)[0], u.rsplit(" ", 1)[0]) for u in rec["uses"] or []]
        if not all(unchanged(commit, file, name) for file, name in files):
            count["lapsed"] += 1
            continue
        added.append("\t".join(f[:6] + [rec["own"], rec["deps"], f[8]]))
        have.add((f[1], *key, *now))
        count["carried"] += 1
    # A counter-check is seeded by the content of its batch: it starts again, also when
    # rows carried over on another branch changed that content after it was drawn.
    content = {}
    for _, f in links_of:
        content.setdefault(f[1], []).append("\t".join((f[3], f[4], f[5], f[6], f[7], f[2])))
    touched = {line.split("\t")[1] for line in added}
    gone = {f[1] for f in rows if f[0] == "unchecked"}
    dropped = {f[1] for f in rows if f[0] == "check" and f[1] not in gone
               and (name := f[1].partition("/")[0]) not in voided
               and (name in touched or f[4] != digest(content.get(name, [])))}
    return added, count, dropped


def migrate(args):
    links, _ = load_links()
    if any(r["own0"] is None for r in links.values()):
        sys.exit("build/links.json was written by an older audit: rebuild and run `lake exe audit` again")
    check_sources(links, list(links))
    reqs = load_requirements()
    sources = Sources()
    total = {"carried": 0, "current": 0, "lapsed": 0}
    for path in [REGISTRY / f"{c.nodot(args.ts)}.tsv"]:
        if not path.exists():
            sys.exit(f"no registry file for TS {args.ts}")
        extra = REGISTRY / "carried" / path.name
        taken = REGISTRY / "withdrawn" / path.name
        lines = [x for p in (path, extra, taken) if p.exists()
                 for x in p.read_text(encoding="utf-8").split("\n") if x]
        born = first_commits(path.relative_to(c.ROOT).as_posix(), args.all_refs)
        added, count, dropped = migrated(lines, links, reqs, born, sources.unchanged)
        if added:
            extra.parent.mkdir(exist_ok=True)
            with open(extra, "a", encoding="utf-8") as f:
                f.write("\n".join(added) + "\n")
        if dropped:
            for p in (path, extra):
                if p.exists():
                    keep = [x for x in p.read_text(encoding="utf-8").split("\n")
                            if not (x.split("\t")[0] in ("check", "probe", "skip") and x.split("\t")[1] in dropped)]
                    p.write_text("\n".join(keep), encoding="utf-8")
        for k in total:
            total[k] += count[k]
        print(f"{path.name}: {count['carried']} carried over, {count['current']} already current, "
              f"{count['lapsed']} lapsed")
        for name in sorted(dropped):
            print(f"  counter-check of batch {name} removed: draw it again")
    print(f"total: {total['carried']} carried over, {total['current']} already current, {total['lapsed']} lapsed")


# ---------------------------------------------------------------- own code

_history = None


def history():
    global _history
    if _history is None:
        _history = authorship.walk(strip_comments)
    return _history


def own_code(keys):
    """The keys (req, decl) whose declaration or link the current branch wrote."""
    mine = authorship.current_branch()
    if mine is None or not keys:
        return set()
    return {k for k in keys if mine in history()[0].authors(*k)}


def self_reviews(registry, found):
    """{tsn: sorted rows of validation/self/} among the verdicts still in the registry."""
    out = {}
    for tsn, rows in registry.items():
        scripted = {f[1] for _, f in rows if f[0] == "script"}
        there = {(f[1], f[3], f[4]) for _, f in rows
                 if f[0] == "link" and f[2] == "ok" and f[1] not in scripted}
        if found.get(tsn, set()) & there:
            out[tsn] = sorted(found[tsn] & there)
    return out


def withdrawal(key, reason):
    """The row that takes back a verdict (batch, req, decl) or a draw ("unchecked", tag, "")."""
    if key[0] == "unchecked":
        return ["unchecked", key[1], today(), clean(reason)]
    return ["withdrawn", *key, today(), clean(reason)]


def withdrawn_key(f):
    """What a row of validation/withdrawn/ takes back, else None."""
    if f[0] == "withdrawn":
        return f[1], f[2], f[3]
    return ("unchecked", f[1], "") if f[0] == "unchecked" else None


def add_withdrawals(tsn, keys):
    """Append the rows that take back `keys`, {key: reason}."""
    path = REGISTRY / "withdrawn" / f"{tsn}.tsv"
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        for key, reason in sorted(keys.items()):
            f.write("\t".join(withdrawal(key, reason)) + "\n")


def draws(rows, batch=None, checker=None):
    """The counter-check draws of one TS that still count, by batch and/or checker."""
    gone = {f[1] for f in rows if f[0] == "unchecked"}
    return sorted({f[1] for f in rows if f[0] == "check" and f[1] not in gone
                   and batch in (None, f[1].partition("/")[0]) and checker in (None, f[2])})


def withdraw_draws(args, tsn, rows):
    if args.decl or args.req or not (args.batch or args.checker):
        sys.exit("--counter-check takes --batch and/or --checker: a draw is taken back whole")
    tags = draws(rows, args.batch, args.checker)
    if not tags:
        sys.exit("no counter-check left to withdraw with these filters")
    add_withdrawals(tsn, {("unchecked", tag, ""): args.reason for tag in tags})
    print(f"{len(tags)} counter-check draw(s) withdrawn in validation/withdrawn/{tsn}.tsv: their links "
          "are not validated until counter-checked again; a defect they found still counts")


def withdraw(args):
    if not args.counter_check and not (args.batch or args.decl or args.req):
        sys.exit("say what to withdraw: --batch, --decl and/or --req")
    if not clean(args.reason):
        sys.exit("a withdrawal needs a reason")
    tsn = c.nodot(args.ts)
    rows = [f for _, f in load_registry()[0].get(tsn, [])]
    if args.counter_check:
        return withdraw_draws(args, tsn, rows)
    if args.checker:
        sys.exit("--checker goes with --counter-check")
    taken = {(f[1], f[2], f[3]) for f in rows if f[0] == "withdrawn"}
    keys = {(f[1], f[3], f[4]) for f in rows if f[0] == "link" and f[2] == "ok"
            and args.batch in (None, f[1]) and args.req in (None, f[3])
            and (args.decl is None or f[4] == args.decl or f[4].endswith("." + args.decl))}
    if not keys - taken:
        sys.exit("no ok verdict left to withdraw with these filters")
    add_withdrawals(tsn, {k: args.reason for k in keys - taken})
    print(f"{len(keys - taken)} verdict(s) withdrawn in validation/withdrawn/{tsn}.tsv")


def unlisted(registry, own, deleted):
    """({tsn: self reviews}, {tsn: {key: reason}} of deleted rows) not yet in the registry files."""
    selfs, lost = {}, {}
    for tsn, keys in self_reviews(registry, own).items():
        listed = {(f[1], f[2], f[3]) for _, f in registry[tsn] if f[0] == "self"}
        if set(keys) - listed:
            selfs[tsn] = sorted(set(keys) - listed)
    for (tsn, *key), where in deleted.items():
        if not any(withdrawn_key(f) == tuple(key) for _, f in registry.get(tsn, [])):
            lost.setdefault(tsn, {})[tuple(key)] = f"row deleted from the registry by {where}"
    return selfs, lost


def live(registry):
    """Add, in memory, what `authors` has not listed yet: a pull request merged while the
    check was elsewhere must not count on main in the meantime."""
    _, own, deleted, _ = history()
    selfs, lost = unlisted(registry, own, deleted)
    for tsn, keys in selfs.items():
        registry.setdefault(tsn, []).extend((0, ["self", *k]) for k in keys)
    for tsn, keys in lost.items():
        registry.setdefault(tsn, []).extend((0, withdrawal(k, r)) for k, r in keys.items())


def authors(args):
    """Write validation/self/ and the withdrawals of deleted rows. With --check, fail when
    this branch adds or deletes rows without them; older misses only warn, so that they
    never block an unrelated pull request."""
    registry, _ = load_registry()
    _, own, deleted, fresh = history()
    selfs, lost = unlisted(registry, own, deleted)
    blocking = sum(deleted[tsn, *k].startswith("branch ") for tsn, keys in lost.items() for k in keys)
    missing = sum(map(len, lost.values()))
    for tsn, keys in sorted(lost.items()):
        print(f"TS {dotted(tsn)}: {len(keys)} deleted verdict(s) without a `withdrawn` row")
        if not args.check:
            add_withdrawals(tsn, keys)
    for tsn, new in sorted(selfs.items()):
        missing += len(new)
        blocking += sum((tsn, *k) in fresh for k in new)
        print(f"TS {dotted(tsn)}: {len(new)} verdict(s) on the reviewer's own code to list")
        if not args.check:
            listed = {(f[1], f[2], f[3]) for _, f in registry[tsn] if f[0] == "self"}
            path = REGISTRY / "self" / f"{tsn}.tsv"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("".join("self\t" + "\t".join(k) + "\n" for k in sorted(listed | set(new))),
                            encoding="utf-8")
    if args.check and missing - blocking:
        print(f"::warning::{missing - blocking} verdict(s) already on main are not listed yet (they do not "
              "count in the report): `python3 -I tools/validation.py authors` lists them")
    if args.check and blocking:
        sys.exit(f"{blocking} verdict(s) of this branch must not count (given by the branch that wrote the code, or "
                 "deleted instead of withdrawn): run `python3 -I tools/validation.py authors` and "
                 "commit validation/")


# ---------------------------------------------------------------- contexts shown wrong

def recheck(args):
    """Write validation/recheck/<ts>.tsv and say which recorded verdicts it lapses."""
    reqs = load_requirements()
    registry, _ = load_registry()
    wanted = [c.nodot(args.ts)] if args.ts else [t for t, rows in sorted(registry.items())
                                                  if any(f[0] == "link" for _, f in rows)]
    for tsn in wanted:
        spec = spec_of(tsn)
        mine = [r for r in reqs.values() if c.nodot(r["ts"]) == tsn]
        published = spec.group(mine)
        wrong, missing = [], 0
        for req in mine:
            local = spec.locate(req, published)
            if local is None:
                missing += 1
            elif spec.misleading(local, req["clause"]):
                wrong.append(req["id"])
        used = {f[3] for _, f in registry.get(tsn, []) if f[0] == "link"}
        lost = sum(1 for r in mine if r["id"] in used and spec.locate(r, published) is None)
        if lost:
            sys.exit(f"TS {dotted(tsn)}: {lost} reviewed sentence(s) not found: convert the specification as CI does")
        path = REGISTRY / "recheck" / f"{tsn}.tsv"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("".join(f"{x}\n" for x in [f"rechecked\t{today()}"] +
                                [f"context\t{r}" for r in sorted(wrong)]), encoding="utf-8")
        batches = parse(tsn, load_registry()[0].get(tsn, []), reqs)[0].values()
        misread, reread = ({key for b in batches for key, _, verdict in b.rows
                            if verdict == "ok" and (key in b.misread) == old} for old in (True, False))
        print(f"TS {dotted(tsn)}: {len(wrong)} requirement(s) with a misleading context, "
              f"{len(misread - reread)} ok verdict(s) to read again")


CONDITION = re.compile(r"(?i)\b(if|else|when|unless|while|upon|except|in case|only|for each)\b")


def write_chain(tsn, reqs):
    """Write validation/chain/<ts>.tsv: the requirements a condition governs from further
    than the few lines older versions of `next` showed. Needs the converted text."""
    spec = spec_of(tsn)
    mine = [r for r in reqs.values() if c.nodot(r["ts"]) == tsn]
    published = spec.group(mine)
    hidden = []
    for req in mine:
        local = spec.locate(req, published)  # not found: cannot be cleared
        if local is None or any(CONDITION.search(x) for x in
                                spec.unseen(req["clause"], spec.place(req["clause"], local))):
            hidden.append(req["id"])
    path = REGISTRY / "chain" / f"{tsn}.tsv"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f"{x}\n" for x in [f"chained\t{today()}"] + [f"hidden\t{r}" for r in sorted(hidden)]),
                    encoding="utf-8")
    print(f"TS {dotted(tsn)}: {len(hidden)} requirement(s) with a condition out of the old window")


def unseen(args):
    """Audited links whose `ok` verdicts were all given without a condition that governs
    the sentence: not validated until `next --unseen` has shown them again."""
    links, _, reqs, registry, _ = load_all()
    wanted = [c.nodot(args.ts)] if args.ts else [t for t, rows in sorted(registry.items())
                                                  if any(f[0] == "link" for _, f in rows)]
    if args.write:
        for tsn in wanted:
            write_chain(tsn, reqs)
        links, _, reqs, registry, _ = load_all()
    live(registry)
    for tsn in wanted:
        batches = parse(tsn, registry.get(tsn, []), reqs)[0]
        mine = [k for k in links if ts_of(k[0]) == tsn]
        states = link_states(batches, links, reqs, mine)
        todo = sorted(k for k in unread(batches, links, reqs)
                      if ts_of(k[0]) == tsn and states.get(k) == "audited")
        print(f"TS {dotted(tsn)}: {len(todo)} audited link(s) to read again with every governing line")
        if args.list:
            for key in todo:
                print(f"  {key[0]} {key[1]}")


# ---------------------------------------------------------------- specification level

def append(tsn, row):
    REGISTRY.mkdir(exist_ok=True)
    with open(REGISTRY / f"{tsn}.tsv", "a", encoding="utf-8") as f:
        f.write("\t".join(row) + "\n")
    print("\t".join(row))


def behaviour(args):
    links, _, reqs, registry, _ = load_all()
    tsn = c.nodot(args.ts)
    batches, _, _ = parse(tsn, registry.get(tsn, []), reqs)
    mine = sorted(k for k in links if ts_of(k[0]) == tsn)
    states = link_states(batches, links, reqs, mine)
    if any(s not in ("audited", "validated") for s in states.values()) or not mine:
        sys.exit("the behaviour review comes after the link review: some links are not audited")
    if not (c.ROOT / args.doc).is_file():
        sys.exit(f"--doc must be a file of the repository that reports the review: {args.doc}")
    append(tsn, ["behaviour", args.auditor, today(), behaviour_digest(links, reqs, mine), args.doc])


def scenario(args):
    _, e2e = load_links()
    tsn = c.nodot(args.ts)
    if args.id not in e2e_plan():
        sys.exit(f"{args.id} is not in the first column of a table of docs/E2E_PLAN.md")
    if args.by.startswith("test:"):
        if args.by not in e2e_plan()[args.id]:
            sys.exit(f"the row of {args.id} in docs/E2E_PLAN.md does not name `{args.by}`")
    elif args.by not in e2e:
        sys.exit(f"{args.by} is not a theorem of FiveGLean/E2E")
    elif tsn not in e2e[args.by]:
        sys.exit(f"the statement of {args.by} uses no declaration linked to TS {args.ts} "
                 f"(it uses: {', '.join(map(dotted, e2e[args.by])) or 'none'})")
    append(tsn, ["scenario", args.id, args.by, args.auditor, today()])


def waiver(args):
    append(c.nodot(args.ts), ["waiver", args.auditor, today(), clean(args.reason)])


def fetch(args):
    """Download the `links` and `requirements` artifacts of the CI run of a commit."""
    def git(*a):
        return subprocess.run(["git", *a], cwd=c.ROOT, capture_output=True, text=True, check=True).stdout.strip()

    def gh(path, binary=False):
        out = subprocess.run(["gh", "api", path], cwd=c.ROOT, capture_output=True, check=True).stdout
        return out if binary else json.loads(out)

    commit = args.commit or git("merge-base", "HEAD", "origin/main")
    commit = git("rev-parse", commit)
    repo = re.search(r"([\w.-]+/[\w.-]+?)(?:\.git)?$", git("remote", "get-url", "origin"))[1]
    runs = gh(f"repos/{repo}/actions/workflows/ci.yml/runs?head_sha={commit}")["workflow_runs"]
    got = set()
    for run in runs:
        for art in gh(f"repos/{repo}/actions/runs/{run['id']}/artifacts?per_page=100")["artifacts"]:
            if art["name"] in ("links", "requirements") and art["name"] not in got and not art["expired"]:
                data = gh(f"repos/{repo}/actions/artifacts/{art['id']}/zip", binary=True)
                c.BUILD.mkdir(parents=True, exist_ok=True)
                with zipfile.ZipFile(io.BytesIO(data)) as z:
                    name = f"{art['name']}.json"
                    (c.BUILD / name).write_bytes(z.read(name))
                got.add(art["name"])
    if got != {"links", "requirements"}:
        sys.exit(f"CI artifacts of {commit[:7]} are not available (got {sorted(got) or 'none'}): wait for "
                 "the run, or pass --commit")
    (c.BUILD / "links_commit.txt").write_text(commit + "\n", encoding="utf-8")
    print(f"build/links.json and build/requirements.json of {commit[:7]}")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)

    def cmd(name, fn, *opts):
        p = sub.add_parser(name)
        p.set_defaults(fn=fn)
        for flag, kw in opts:
            p.add_argument(flag, **kw)

    ts = ("--ts", {"required": True})
    auditor = ("--auditor", {"required": True})
    size = ("--n", {"type": int, "default": 10, "help": "links to show (at most 25)"})
    pages = ("--pages", {"action": "store_true", "help": "write the display to files instead of printing it"})
    cmd("fetch", fetch, ("--commit", {}))
    cmd("new-auditor", lambda _: print("aud-" + secrets.token_hex(4)))
    cmd("next", next_packet, ts, auditor, size, pages, ("--decl", {"help": "only declarations containing this"}),
        ("--unseen", {"action": "store_true", "help": "audited links read without a governing condition"}),
        ("--second", {"action": "store_true", "help": "links another reader found ok, to read a second time"}))
    cmd("sample", sample, ts, auditor, size, pages, ("--batch", {"required": True}))
    cmd("record", record, ts, ("--answers", {"required": True}))
    cmd("record-script", record_script, ts, auditor, ("--script", {"required": True}))
    cmd("check-scripts", check_scripts, ("--list", {"action": "store_true"}))
    cmd("migrate", migrate, ("--ts", {"required": True}), ("--all-refs", {"action": "store_true",
                             "help": "look for the commit of each verdict in every ref"}))
    cmd("recheck", recheck, ("--ts", {}))
    cmd("authors", authors, ("--check", {"action": "store_true"}))
    cmd("unseen", unseen, ("--ts", {}), ("--list", {"action": "store_true"}),
        ("--write", {"action": "store_true"}))
    cmd("withdraw", withdraw, ("--ts", {"required": True}), ("--reason", {"required": True}),
        ("--batch", {}), ("--decl", {}), ("--req", {}),
        ("--counter-check", {"action": "store_true", "help": "take counter-check draws back"}),
        ("--checker", {"help": "auditor id of the counter-checker"}))
    cmd("behaviour", behaviour, ts, auditor, ("--doc", {"required": True}))
    cmd("scenario", scenario, ts, auditor, ("--id", {"required": True}),
        ("--by", {"required": True, "help": "theorem of FiveGLean/E2E, or test:<name>"}))
    cmd("waiver", waiver, ts, auditor, ("--reason", {"required": True}))
    cmd("status", status, ("--ts", {}), ("--list", {"action": "store_true"}))
    cmd("report", report)
    args = ap.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
