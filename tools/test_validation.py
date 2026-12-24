#!/usr/bin/env python3
"""Tests of the review registry rules (tools/validation.py). No specification text needed.

Usage: python3 -I tools/test_validation.py
"""
import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_req_links  # noqa: E402
import validation as v  # noqa: E402

TSN = "24501"
AUD, CHK = "aud-000001", "aud-000002"


def fixture(n=3):
    reqs = {f"REQ-{TSN}-5.1-{i:03d}": {"sha256": f"{i:064x}"} for i in range(1, n + 1)}
    links = {(r, f"D.f{i}"): {"own": "a", "deps": "b"} for i, r in enumerate(sorted(reqs))}
    return links, reqs


def row(kind, batch, verdict, key, links, reqs):
    return [kind, batch, verdict, *key, *v.current(links, reqs, key), "note"]


def registry(links, reqs, verdicts=None, batch="B1.f.c", auditor=AUD):
    keys = sorted(links)
    verdicts = verdicts or ["ok"] * len(keys)
    return [["batch", batch, auditor, "2026-12-23"]] + [
        row("link", batch, verdict, k, links, reqs) for k, verdict in zip(keys, verdicts)]


def counter_check(rows, links, reqs, verdict="ok", checker=CHK, take=None, batch="B1.f.c"):
    batches, _, _ = v.parse(TSN, list(enumerate(rows)), reqs)
    b = batches[batch]
    order = b.order()[:v.SAMPLE if take is None else take]
    return rows + [["check", batch, checker, "2026-12-23", b.digest()]] + [
        row("probe", batch, verdict if i == 0 else "ok", k, links, reqs) for i, k in enumerate(order)]


def run(links, reqs, rows, e2e=None, plan=frozenset()):
    per, errors = v.evaluate(links, e2e or {}, reqs, {TSN: list(enumerate(rows, 1))},
                             {ident: {"test:interop"} for ident in plan})
    return per[TSN], errors


def check(name, cond):
    if not cond:
        raise AssertionError(name)


CLAUSE = """The UE shall:

1> if timer T1 is running:

2> stop timer T310;

1> else:

2> start timer T2;

2> stop timer T310;
"""


def repeated_sentence():
    """A repeated sentence is shown with the lines that introduce its own occurrence."""
    with tempfile.TemporaryDirectory() as tmp:
        tsdir = Path(tmp)
        (tsdir / "index.json").write_text(json.dumps({"ts": "36.331", "clauses": [
            {"clause": "5.1", "title": "T", "kind": "normative", "file": "5.1.md"}]}), encoding="utf-8")
        (tsdir / "5.1.md").write_text(CLAUSE, encoding="utf-8")
        spec = v.Spec(tsdir)
        _, published = v.ex.process_ts(tsdir)
        ids = [i for i, s in spec.texts.items() if s.endswith("stop timer T310;")]
        check("two occurrences", len(ids) == 2)
        first, second = sorted(ids)
        before, line = spec.context("5.1", spec.place("5.1", second))
        check("context of the second occurrence", "1> else:" in before and line.endswith("stop timer T310;"))
        check("the first one was shown before", spec.misleading(second, "5.1") and not spec.misleading(first, "5.1"))
        grouped = spec.group(published)
        check("matched by rank", [spec.locate(r, grouped) for r in published if r["id"] in ids] == [first, second])


def authorship_rules():
    """Creating, last changing or linking a declaration makes its verdict a self review."""
    def parsed(body, ids='"REQ-24501-1.1-001"'):
        return v.authorship.parse(f"namespace N\n\n@[req {ids}]\ndef f (x : Nat) : Nat := {body}\n\nend N\n",
                                  v.strip_comments)

    h = v.authorship.History()
    h.apply([], [parsed("x")], "a")
    h.apply([parsed("x")], [parsed("x + 1")], "b")
    two = '"REQ-24501-1.1-001" "REQ-24501-1.1-002"'
    h.apply([parsed("x + 1")], [parsed("x + 1", two)], "c")
    h.apply([parsed("x + 1", two)], [parsed("x + 1  -- note", two)], "d")
    h.apply([parsed("x + 1", two)], [{}, parsed("x + 1", two)], "e")  # moved to another file
    check("creator, last writer and linker", h.authors("REQ-24501-1.1-002", "N.f") == {"a", "b", "c"})
    check("another link of the same declaration", h.authors("REQ-24501-1.1-001", "N.f") == {"a", "b"})


def governing_chain():
    """Every parent of a sentence is shown, however far above it is."""
    filler = [f"3> do thing {i};" for i in range(20)]
    steps = ["The UE shall:", "1> if A; or", "1> if B:", "2> if C:", *filler, "2> else:", "3> if D:",
             *[f"4> do other thing {i};" for i in range(20)], "4> stop timer T310;"]
    shown = [steps[i] for i in sorted(v.governing(steps, len(steps) - 1))]
    check("parents, else branch, joined conditions and opening",
          shown == ["The UE shall:", "1> if A; or", "1> if B:", "2> if C:", "2> else:", "3> if D:"])
    items = ["Before.", "If the UE has no key:", "a) the AMF sends X; and", "b) if:",
             *[f"{i}) case {i};" for i in range(1, 20)], "20) the last case."]
    chain = v.governing(items, len(items) - 1)
    check("a flattened list is kept back to its opening", chain == set(range(1, len(items) - 1)))
    check("a free sentence has no chain", not v.governing(["If X:", "a) y.", "The UE shall stop."], 2))


def withdrawn_draws():
    """A counter-check taken back validates nothing; a new draw does; a defect stays."""
    links, reqs = fixture()
    base = registry(links, reqs, batch="B1.f.c")
    checked = counter_check(base, links, reqs) + [["chained", "2026-12-23"]]
    taken = ["unchecked", "B1.f.c", "2026-12-24", "read a condensed display"]
    s, e = run(links, reqs, checked + [taken])
    check("a withdrawn draw validates nothing", s["links_validated"] == 0 and s["links_audited"] == 3 and not e)
    check("nor when its rows come back after a merge", run(links, reqs, checked + [taken] + checked[4:])[0]
          ["links_validated"] == 0)
    batch = v.parse(TSN, list(enumerate(checked + [taken])), reqs)[0]["B1.f.c"]
    check("the next draw is tagged", batch.tag("B1.f.c") == "B1.f.c/1" and not batch.checks)
    again = counter_check(base, links, reqs, checker="aud-000003", batch="B1.f.c")[len(base):]
    again = [[r[0], "B1.f.c/1", *r[2:]] for r in again]
    s, e = run(links, reqs, checked + [taken] + again)
    check("a new draw validates", s["links_validated"] == 3 and not e)
    s, e = run(links, reqs, checked + [taken] + again + [["unchecked", "B1.f.c/1", "2026-12-24", "x"]])
    check("and can be withdrawn too", s["links_validated"] == 0 and not e)
    rows = [r for r in checked + [taken] + again]
    check("draws still counting", v.draws(rows) == ["B1.f.c/1"] and v.draws(rows, checker=CHK) == [])
    s, e = run(links, reqs, counter_check(base, links, reqs, verdict="wrong") + [taken])
    check("a defect found by a withdrawn draw stays", s["links_rejected"] == 1 and s["links_validated"] == 0)
    check("removing the withdrawal is seen", v.authorship.verdict_key("\t".join(taken))
          == ("unchecked", "B1.f.c", "") == v.withdrawn_key(taken))


def block_marks():
    """Every displayed block carries a mark, and `record` asks for all those of the link."""
    with tempfile.TemporaryDirectory() as tmp:
        tsdir = Path(tmp)
        (tsdir / "index.json").write_text(json.dumps({"ts": "36.331", "clauses": [
            {"clause": "5.1", "title": "T", "kind": "normative", "file": "5.1.md"}]}), encoding="utf-8")
        (tsdir / "5.1.md").write_text(CLAUSE, encoding="utf-8")
        (tsdir / "D.lean").write_text("def f := 1234\ndef g := 5678\n", encoding="utf-8")
        spec = v.Spec(tsdir)
        keys = [("REQ-36331-5.1-001", "D.f"), ("REQ-36331-5.1-002", "D.g")]
        links = {k: {"own": "a", "deps": "b", "file": str(tsdir / "D.lean"), "line": i, "end": i, "uses": ["H f:1"]}
                 for i, k in enumerate(keys, 1)}
        reqs = {k[0]: {"sha256": "0" * 64} for k in keys}
        found = [(k, "5.1", spec.place("5.1", rid), spec.texts[rid])
                 for k, rid in zip(keys, sorted(spec.texts)[-2:])]
        text, items = v.render(spec, found, links, reqs, "nonce")
        check("a line is printed once for the links of a clause", text.count("The UE shall:") == 1)
        rows = text.split("\n")
        check("the sentences are starred", sum(x[:9].rstrip().endswith("*") for x in rows) == 2)

        def tags(wanted):
            return [t for x in rows if wanted(x) for t in v.re.findall("‹(..)›", x)]
        context = tags(lambda x: x.startswith("  L"))
        own = []
        for i, name in enumerate(("D.f", "D.g")):
            at = next(n for n, x in enumerate(rows) if x.startswith(f"--- {name} "))
            block = [x for x in rows if x.startswith(f"    REQUIREMENT: {found[i][3]}")][-1:] + rows[at + 1:at + 3]
            own.append("".join(t for x in block for t in v.re.findall("‹(..)›", x)))
        end = tags(lambda x: x.startswith("END OF SCREEN"))
        check("a mark per block", context and len(end) == 1 and all(len(o) == 6 for o in own))
        check("only hashes are kept", all(len(h) == 16 for i in items for h in [i["check"], *i["needs"]]))
        check("marks change with the display", v.render(spec, found, links, reqs, "other")[0] != text)
        packet = {"kind": "link", "batch": "B", "items": items}

        def answer(*lines):
            done, _, problems = v.read_answers("\n".join(lines), packet, links, reqs)
            return len(done), problems
        seen = "seen " + " ".join(context + end)
        check("all the marks", answer(seen, f"1 {own[0]} hollow no condition") == (1, []))
        check("in any order", answer(f"1 {own[0][4:]}{own[0][:4]} hollow x y", seen)[0] == 1)
        check("no seen line", "clause lines" in answer(f"1 {own[0]} hollow x y")[1][0])
        check("context cut off the screen", answer("seen " + end[0], f"1 {own[0]} hollow x y")[0] == 0)
        check("end cut off the screen", answer("seen " + " ".join(context), f"1 {own[0]} hollow x y")[0] == 0)
        check("one block of the link missing", "incomplete" in answer(seen, f"1 {own[0][:4]} hollow x y")[1][0])
        check("the marks of another link", answer(seen, f"1 {own[1]} hollow x y")[0] == 0)
        v.own_code = lambda keys: set()
        quoted = v.read_answers(f"{seen}\n1 {own[0]} ok def f := 1234  ‹ab›", packet, links, reqs)
        check("a mark copied with the quote is dropped", not any("quote" in x for x in quoted[2]))
        many = v.fitting(spec, found, links, reqs, 10)
        check("at least one link, however long", many[0] == 1 and len(many[2]) == 1)
        check("no limit for pages", v.fitting(spec, found, links, reqs, None)[0] == 2)
    check("long runs are cut in chunks", [len(c) for c in v.chunks(range(25))] == [10, 10, 5])
    check("a gap starts a chunk", v.chunks({1, 2, 5}) == [[1, 2], [5]])


def declaration_limit():
    """More than 4 ids on a declaration fails when new, and only warns when already there."""
    def ids(n):
        return frozenset(f"REQ-{i}" for i in range(n))
    new, old = check_req_links.over_limit({"old": ids(10), "grown": ids(6), "new": ids(5), "fine": ids(4)},
                                          {"old": ids(10), "grown": ids(5), "shrunk": ids(9)})
    check("new and grown fail, the rest warns", sorted(new) == ["grown", "new"] and sorted(old) == ["old"])
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "a.lean").write_text('namespace N\n\n@[req "REQ-1" "REQ-2" "REQ-3"]\ndef f := 1\n\n'
                                          'attribute [req "REQ-4" "REQ-5"] f\n\nend N\n', encoding="utf-8")
        counted = check_req_links.linked(Path(tmp))
    check("all attributes of a declaration count", [len(x) for x in counted.values()] == [5])


def batch_size_rules():
    """A new batch takes at most 100 links of neighbouring clauses and 75 of them are read again."""
    for n, coded, need in ((60, True, 60), (100, True, 75), (100, False, 100), (130, True, 120)):
        links, reqs = fixture(n)
        name = "B1.k.f.c" if coded else "B1.f.c"
        base = registry(links, reqs, batch=name) + [["chained", "2026-12-23"]]
        check(f"a sample of {need} passes {n} links",
              run(links, reqs, counter_check(base, links, reqs, take=need, batch=name))[0]["links_validated"] == n)
        check(f"one probe less does not pass {n} links",
              run(links, reqs, counter_check(base, links, reqs, take=need - 1, batch=name))[0]["links_validated"] == 0)

    def open_batch(name, clauses):
        batch = v.Batch(AUD)
        batch.rows = [((f"R{c}-{i}", "d"), ("h",) * 3, "ok") for i, c in enumerate(clauses)]
        return {name + v.ALL_MARK: batch}

    def clause_of(key):
        return key[0][1:].split("-")[0]

    def chosen(batches, clause, pending):
        todo = [(f"R{clause}-x{i}", "d") for i in range(pending)]
        name, free = v.choose_batch(batches, AUD, todo, clause_of)
        return name and name[:2], free

    check("no batch yet", chosen({}, "1", 5) == (None, 100))
    check("the open batch takes the next clause", chosen(open_batch("B1", ["1"] * 30), "2", 90) == ("B1", 70))
    check("not a clause that does not fit when half full", chosen(open_batch("B1", ["1"] * 60), "2", 50) == (None, 100))
    check("but the rest of its own clause", chosen(open_batch("B1", ["2"] * 60), "2", 50) == ("B1", 40))
    check("a full batch takes nothing", chosen(open_batch("B1", ["2"] * 100), "2", 5) == (None, 100))
    check("nor the batch of another reviewer",
          v.choose_batch(open_batch("B1", ["1"]), CHK, [("R1-x", "d")], clause_of) == (None, 100))


def two_readings():
    """Two readers on two branches validate a link, whatever happens to their batches."""
    links, reqs = fixture()
    first = registry(links, reqs, batch="B1.k.f.c") + [["chained", "2026-12-24"]]
    second = registry(links, reqs, batch="B2.k.f.c", auditor=CHK)
    key = sorted(links)[0]

    def figures(rows, readers=None):
        per, errors = v.evaluate(links, {}, reqs, {TSN: list(enumerate(rows, 1))}, {}, readers)
        return per[TSN], errors
    s, e = figures(first)
    check("one reading is not enough", s["links_validated"] == 0 and s["links_read_once"] == 3 and not e)
    s, e = figures(first + second)
    check("two readings validate without a counter-check", s["links_validated"] == 3
          and s["links_validated_by_sample"] == 0 and s["links_read_once"] == 0 and not e)
    s, e = figures(first + registry(links, reqs, batch="B2.k.f.c"))
    check("the same auditor twice is one reader", s["links_validated"] == 0)
    same = {(TSN, "B1.k.f.c"): "branch-a", (TSN, "B2.k.f.c"): "branch-a"}
    check("two ids of one branch are one reader", figures(first + second, same)[0]["links_validated"] == 0)
    check("two branches are two readers",
          figures(first + second, dict(same, **{}) | {(TSN, "B2.k.f.c"): "branch-b"})[0]["links_validated"] == 3)
    s, e = figures(first + registry(links, reqs, ["hollow", "ok", "ok"], "B2.k.f.c", CHK))
    check("a defect of the second reader rejects that link only",
          s["links_validated"] == 2 and s["links_rejected"] == 1 and len(e) == 1)
    taken = ["withdrawn", "B2.k.f.c", *key, "2026-12-24", "condensed view"]
    s, e = figures(first + second + [taken])
    check("a withdrawn reading does not count", s["links_validated"] == 2 and s["links_audited"] == 3)
    s, e = figures(first + second + [["self", "B2.k.f.c", *key]])
    check("nor one on own code", s["links_validated"] == 2)
    s, e = figures(first + second + [["hidden", key[0]]])
    check("nor one without a governing condition", s["links_validated"] == 3)  # the full display showed it
    old = registry(links, reqs, batch="B3.f.c", auditor=CHK)
    s, e = figures(first + old)
    check("a verdict without check codes is not a reading",
          s["links_validated"] == 0 and s["links_audited"] == 3 and s["links_read_once"] == 3 and not e)
    s, e = figures(old)
    check("alone, it leaves the link audited and unread",
          s["links_audited"] == 3 and s["links_read_once"] == 0 and not e)

    # A probe is a reading when its draw was recorded with the check codes.
    probes = counter_check(first, links, reqs, take=2, batch="B1.k.f.c")[len(first):]
    s, e = figures(first + probes)
    check("a probe without the check codes is not", s["links_validated"] == 0 and not e)
    coded = [probes[0], ["shown", "B1.k.f.c", CHK], *probes[1:]]
    s, e = figures(first + coded)
    check("with them it is", s["links_validated"] == 2 and s["links_validated_by_sample"] == 0 and not e)
    failed = [probes[0], ["shown", "B1.k.f.c", CHK], [*probes[1][:2], "hollow", *probes[1][3:]], probes[2]]
    s, e = figures(first + failed)
    check("and counts beside a defect of the same draw", s["links_validated"] == 1 and s["links_rejected"] == 1)
    s, e = figures(first + coded + [["unchecked", "B1.k.f.c", "2026-12-24", "x"]])
    check("but not in a withdrawn draw", s["links_validated"] == 0)

    batches = v.parse(TSN, list(enumerate(first)), reqs)[0]
    states = v.link_states(batches, links, reqs, sorted(links))
    check("offered to another reader", v.second_reading(batches, links, reqs, states, TSN, CHK, "b", {})
          == dict.fromkeys(links, 0))
    check("not to the same one", not v.second_reading(batches, links, reqs, states, TSN, AUD, "b", {}))
    check("nor to the same branch",
          not v.second_reading(batches, links, reqs, states, TSN, CHK, "b", {(TSN, "B1.k.f.c"): "b"}))
    other = registry(links, reqs, batch="B3.f.c", auditor=CHK)[:2]  # one link, without check codes
    batches = v.parse(TSN, list(enumerate(first[:2] + other[:1] + [
        row("link", "B3.f.c", "ok", sorted(links)[1], links, reqs)])), reqs)[0]
    states = v.link_states(batches, links, reqs, sorted(links))
    check("counted readings come first, old verdicts after",
          v.second_reading(batches, links, reqs, states, TSN, CHK, "b", {})
          == {sorted(links)[0]: 0, sorted(links)[1]: 1})
    check("an old verdict does not keep its author away",
          v.second_reading(batches, links, reqs, states, TSN, AUD, "b", {}) == {sorted(links)[1]: 1})


def deletion_rules():
    """Removing an ok row is seen; moving it to another file or rewording it is not."""
    row = "link\tB1.f.c\tok\tREQ-24501-1.1-001\tN.f\ta\tb\tc\tevidence"
    files = {"1": row, "2": "", "3": row.replace("evidence", "other words")}

    def gone(*changes):
        return v.authorship.deletions(changes, lambda sha, path, new: files.get(sha, ""))

    main_file, carried = "validation/24501.tsv", "validation/carried/24501.tsv"
    check("a removed row", gone(("1", "2", main_file)) == {("24501", "B1.f.c", "REQ-24501-1.1-001", "N.f")})
    check("a moved row", not gone(("1", "2", main_file), ("2", "1", carried)))
    check("a reworded row", not gone(("1", "3", main_file)))


def main():
    governing_chain()
    deletion_rules()
    authorship_rules()
    repeated_sentence()
    links, reqs = fixture()
    first = sorted(links)[0]

    s, e = run(links, reqs, [])
    check("no verdict", s["state"] == "coded" and s["links_audited"] == 0 and not e)

    rows = registry(links, reqs)
    s, e = run(links, reqs, rows)
    check("audited", s["state"] == "audited" and s["requirements_audited"] == 3 and not e)
    check("not validated without counter-check", s["requirements_validated"] == 0)

    changed = dict(links)
    changed[first] = {"own": "c", "deps": "b"}
    s, e = run(changed, reqs, rows)
    check("own change lapses", s["state"] == "coded" and s["links_stale"] == 1 and not e)
    changed[first] = {"own": "a", "deps": "c"}
    s, e = run(changed, reqs, rows)
    check("dependency change lapses", s["links_stale"] == 1 and not e)
    newreqs = dict(reqs)
    newreqs[first[0]] = {"sha256": "f" * 64}
    s, e = run(links, newreqs, rows)
    check("sentence change lapses", s["links_stale"] == 1 and not e)

    bad = registry(links, reqs, ["wrong", "ok", "ok"])
    s, e = run(links, reqs, bad)
    check("rejected link still linked", s["links_rejected"] == 1 and len(e) == 1)
    s, e = run(changed, reqs, bad)
    check("fixed link no longer blocks", not e and s["links_stale"] == 1)
    s, e = run({k: x for k, x in links.items() if k != first}, reqs, bad)
    check("removed link no longer blocks", not e and s["state"] == "audited")

    checked = counter_check(rows, links, reqs)
    s, e = run(links, reqs, checked)
    check("validated links", s["requirements_validated"] == 3 and not e)
    check("state needs behaviour and scenario", s["state"] == "audited")
    digest = v.behaviour_digest(links, reqs, sorted(links))
    behaviour = ["behaviour", CHK, "2026-12-23", digest, "docs/x.md"]
    scenario = ["scenario", "E2E-REG", "T.ok", CHK, "2026-12-23"]
    s, e = run(links, reqs, checked + [behaviour])
    check("still needs a scenario", s["state"] == "audited")
    s, e = run(links, reqs, checked + [behaviour, scenario], {"T.ok": [TSN]}, {"E2E-REG"})
    check("validated", s["state"] == "validated" and not e)
    s, e = run(links, reqs, checked + [behaviour, scenario], {"T.ok": []}, {"E2E-REG"})
    check("scenario that does not use the TS", s["state"] == "audited" and not e)
    s, e = run(links, reqs, checked + [behaviour, scenario], {"T.ok": [TSN]})
    check("unknown scenario id", len(e) == 1)
    by_test = ["scenario", "E2E-REG", "test:interop", CHK, "2026-12-23"]
    s, e = run(links, reqs, checked + [behaviour, by_test], plan={"E2E-REG"})
    check("validated by a test", s["state"] == "validated" and not e)
    by_test = ["scenario", "E2E-REG", "test:other", CHK, "2026-12-23"]
    s, e = run(links, reqs, checked + [behaviour, by_test], plan={"E2E-REG"})
    check("test the plan does not name", s["state"] == "audited" and not e)
    check("plan rows", v.parse_plan("| `E2E-A` | x | `test:t`, `FiveGLean.E2E.b` |\n| E2E-B | y |\n")
          == {"E2E-A": {"test:t", "FiveGLean.E2E.b"}})
    s, e = run(links, reqs, checked + [behaviour, ["waiver", CHK, "2026-12-23", "data only"]])
    check("waiver", s["state"] == "validated" and not e)

    s, e = run(links, reqs, counter_check(rows, links, reqs, verdict="hollow"))
    check("a defect takes back its link only", s["links_audited"] == 2 and s["links_validated"] == 0
          and s["links_rejected"] == 1 and len(e) == 1)

    s, e = run(links, reqs, counter_check(rows, links, reqs, checker=AUD))
    check("own batch", any("own auditor" in x for x in e))
    s, e = run(links, reqs, counter_check(rows, links, reqs, take=2))
    check("partial check", s["requirements_validated"] == 0 and not e)
    partial = counter_check(rows, links, reqs, take=2)
    order = v.parse(TSN, list(enumerate(rows)), reqs)[0]["B1.f.c"].order()
    partial[-1] = row("probe", "B1.f.c", "ok", order[2], links, reqs)
    s, e = run(links, reqs, partial)
    check("hand-picked probe", any("seeded sample" in x for x in e))
    late = checked + [row("link", "B1.f.c", "hollow", first, changed, reqs)]
    s, e = run(links, reqs, late)
    check("batch is sealed", any("changed after" in x for x in e))

    # `migrate` on one branch, the counter-check on another, then both merged.
    renamed = {k: dict(x, own="n") for k, x in links.items()}
    carried = [row("link", "B1.f.c", "ok", k, renamed, reqs) for k in sorted(links)]
    s, e = run(renamed, reqs, counter_check(rows, links, reqs, verdict="hollow") + carried)
    check("carried rows of a void batch are one reading, its sample validates nothing",
          not e and s["links_audited"] == 3 and s["links_validated"] == 0)
    s, e = run(renamed, reqs, checked + carried)
    check("rows carried after the seal are audited, not validated",
          not e and s["links_audited"] == 3 and s["links_validated"] == 0)
    old = {k: {"own": "n", "deps": "b", "own0": "a", "deps0": "b", "file": "F.lean", "uses": []} for k in links}
    lines = ["\t".join(r) for r in checked + carried]
    check("migrate restarts that counter-check", v.migrated(lines, old, reqs, {}, lambda *_: True)[2] == {"B1.f.c"})

    big_links, big_reqs = fixture(200)
    big = registry(big_links, big_reqs)
    s, e = run(big_links, big_reqs, counter_check(big, big_links, big_reqs, take=119))
    check("119 probes are not enough", s["requirements_validated"] == 0 and not e)
    s, e = run(big_links, big_reqs, counter_check(big, big_links, big_reqs))
    check("120 probes validate the batch", s["requirements_validated"] == 200 and not e)

    machine = [rows[0], ["script", "B1.f.c", "tools/validation.py"]] + rows[1:]
    s, e = run(links, reqs, machine)
    check("script verdicts are counted apart", s["links_scripted"] == 3 and s["links_audited"] == 3 and not e)
    s, e = run(links, reqs, counter_check(machine, links, reqs))
    check("a script batch is validated by reading a sample", s["links_validated"] == 3 and not e)
    s, e = run(links, reqs, machine + registry(links, reqs, batch="B2.f.c", auditor=CHK))
    check("a read link is no longer counted as scripted", s["links_scripted"] == 0 and not e)
    s, e = run(links, reqs, [rows[0], ["script", "B1.f.c", "tools/absent.py"]] + rows[1:])
    check("unknown script", len(e) == 1)

    gone = {k: x for k, x in links.items() if k != first}
    s, e = run(gone, {r: x for r, x in reqs.items() if r != first[0]}, rows)
    check("a removed requirement leaves history, not an error", s["state"] == "audited" and not e)

    s, e = run(links, reqs, [["link", "nobatch", "ok", *first, "a", "b", "c", "n"]])
    check("missing batch row", len(e) == 1)

    before = "namespace D\n/-- a -/\ndef f (x : Bool) := x\ndef g := 1\n"
    check("comment and neighbour changes keep the source", v.same_source(
        before, "namespace D\n/-- b -/\ndef f (x : Bool) := x\ndef g := 2\n", "D.f"))
    check("a renamed parameter changes it", not v.same_source(before, before.replace("x", "y"), "D.f"))
    old = {k: {"own": "n", "deps": "n", "own0": "a", "deps0": "b", "file": "F.lean", "uses": []}
           for k in links}
    lines = ["\t".join(r) for r in rows]
    added, count, _ = v.migrated(lines, old, reqs, {}, lambda *_: True)
    check("migration carries valid verdicts", count["carried"] == 3 and all("\tn\tn\t" in x for x in added))
    s, e = run(old, reqs, [x.split("\t") for x in lines + added])
    check("carried verdicts count", s["links_audited"] == 3 and not e)
    check("migrating twice adds nothing", not v.migrated(lines + added, old, reqs, {}, lambda *_: True)[0])
    check("not when the source changed since", not v.migrated(lines, old, reqs, {}, lambda *_: False)[0])
    stale = {k: dict(x, own0="other") for k, x in old.items()}
    check("nor when the code changed", v.migrated(lines, stale, reqs, {}, lambda *_: True)[1]["lapsed"] == 3)

    old_tool = registry(links, reqs, batch="B9")
    s, e = run(links, reqs, old_tool)
    check("old verdicts wait for the context list", s["links_recheck"] == 3 and s["links_audited"] == 0 and not e)
    listed = old_tool + [["rechecked", "2026-12-23"], ["context", first[0]]]
    s, e = run(links, reqs, listed)
    check("only misread sentences are reread", s["links_recheck"] == 1 and s["links_audited"] == 2 and not e)
    s, e = run(links, reqs, listed + registry(links, reqs, batch="B10.f.c"))
    check("a new reading counts", s["links_audited"] == 3)

    mine = registry(links, reqs, batch="B10.f.c")
    s, e = run(links, reqs, mine + [["self", "B10.f.c", *first]])
    check("a verdict on own code is read again", s["links_recheck"] == 1 and s["links_audited"] == 2 and not e)

    taken = ["withdrawn", "B10.f.c", *first, "2026-12-23", "judged its own code"]
    s, e = run(links, reqs, mine + [taken])
    check("a withdrawn verdict does not count", s["links_recheck"] == 1 and s["links_audited"] == 2 and not e)
    copies = [r for r in mine if r[0] == "link"]
    s, e = run(links, reqs, mine + [taken] + copies)
    check("nor when its row comes back after a merge", s["links_audited"] == 2 and not e)
    s, e = run(links, reqs, mine + [taken] + registry(links, reqs, batch="B11.f.c"))
    check("a later reading counts", s["links_audited"] == 3 and not e)
    lines = ["\t".join(r) for r in registry(links, reqs, batch="B12.f.c")]
    old = {k: {**r, "own": "1" * 16, "own0": r["own"], "deps0": r["deps"],
               "file": "f.lean", "uses": []} for k, r in links.items()}
    one = "\t".join(["withdrawn", "B12.f.c", *first, "2026-12-23", "test"])
    check("migrate leaves a withdrawn verdict behind",
          len(v.migrated(lines + [one], old, reqs, {}, lambda *_: True)[0]) == 2)

    old_window = registry(links, reqs, batch="B20.c")
    listed = [["chained", "2026-12-23"], ["hidden", first[0]]]
    s, e = run(links, reqs, counter_check(old_window, links, reqs, batch="B20.c") + listed)
    check("a link read without its condition is audited, not validated",
          s["links_validated"] == 2 and s["links_audited"] == 3 and s["links_unread"] == 1 and not e)
    s, e = run(links, reqs, counter_check(old_window, links, reqs, batch="B20.c"))
    check("nothing is validated before the list is written", s["links_validated"] == 0 and s["links_unread"] == 3)
    again = registry(links, reqs, batch="B21.f.c", auditor=CHK)
    s, e = run(links, reqs, counter_check(old_window, links, reqs, batch="B20.c") + listed + again)
    check("validated once read with the whole chain", s["links_validated"] == 3 and s["links_unread"] == 0)

    check("comments are not evidence", not v.evidence_ok("secret", v.strip_comments(
        "/-- secret -/\ndef f := 1 -- secret")))
    check("attributes are not evidence", not v.evidence_ok("REQ-24501", v.strip_comments(
        '@[req "REQ-24501-5.1-001"]\ndef f := 1')))
    check("code is evidence", v.evidence_ok("x + 10", v.strip_comments("def f (x : Nat) :=\n  x + 10")))
    check("ts with a part", v.ts_of("REQ-38101-1-5.2-003") == "38101-1")
    withdrawn_draws()
    block_marks()
    batch_size_rules()
    declaration_limit()
    two_readings()
    print("test_validation: all passed")


if __name__ == "__main__":
    main()
