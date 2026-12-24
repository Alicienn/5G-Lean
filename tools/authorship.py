#!/usr/bin/env python3
"""Who wrote each declaration and each @[req] link, read from the history of main.

A review thread is its branch: every pull request is squash merged, and its number in the
commit subject gives the head branch. A verdict is a self review when the branch that recorded
it created the declaration, was the last to change its code (comments and attributes aside),
or was the last to put the requirement on it, at the moment of the verdict."""
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

import align_links as al
import common as c

PR = re.compile(r"\(#(\d+)\)\s*$")
CACHE = c.BUILD / "pr_branches.json"


def git(*args):
    return subprocess.run(["git", "-C", str(c.ROOT), *args], capture_output=True, check=True,
                          encoding="utf-8").stdout


def current_branch():
    name = os.environ.get("GITHUB_HEAD_REF") or git("rev-parse", "--abbrev-ref", "HEAD").strip()
    return None if name in ("main", "HEAD", "") else name


def pr_branches(wanted):
    """{pull request number: head branch}, from GitHub, kept in build/."""
    known = {int(k): v for k, v in json.loads(CACHE.read_text(encoding="utf-8")).items()} if CACHE.exists() else {}
    if wanted - set(known):
        repo = re.search(r"[:/]([^/:]+/[^/]+?)(?:\.git)?/?\s*$", git("remote", "get-url", "origin")).group(1)
        page = 1
        while wanted - set(known):
            out = subprocess.run(["gh", "api", f"repos/{repo}/pulls?state=all&per_page=100&page={page}",
                                  "--jq", ".[]|[.number,.head.ref]|@tsv"],
                                 capture_output=True, check=True, encoding="utf-8").stdout.split("\n")
            rows = [line.split("\t") for line in out if line]
            if not rows:
                break
            known.update({int(n): ref for n, ref in rows})
            page += 1
        CACHE.parent.mkdir(parents=True, exist_ok=True)
        CACHE.write_text(json.dumps(known), encoding="utf-8")
    missing = wanted - set(known)
    if missing:
        raise SystemExit(f"GitHub does not list pull request(s) {sorted(missing)[:5]}")
    return known


class Blobs:
    """Contents of git objects, through one `git cat-file` process."""

    def __init__(self):
        self.proc = subprocess.Popen(["git", "-C", str(c.ROOT), "cat-file", "--batch"],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def read(self, sha):
        self.proc.stdin.write(f"{sha}\n".encode())
        self.proc.stdin.flush()
        size = int(self.proc.stdout.readline().split()[2])
        data = self.proc.stdout.read(size + 1)[:-1]
        return data.decode("utf-8")


def parse(text, strip):
    """{declaration: (code without comments and attributes, requirement ids)} of a Lean file."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "f.lean"
        path.write_text(text, encoding="utf-8")
        decls, later = al.parse_file(path, "f.lean")
    out = {}
    for d in decls:
        code, ids = out.get(d.name, ("", frozenset()))
        out[d.name] = code + strip(d.text), ids | frozenset(d.ids)
    for _, _, names, ids in later:  # attribute [req ...] name
        for name in names:
            full = next((n for n in out if n == name or n.endswith("." + name)), name)
            code, have = out.get(full, ("", frozenset()))
            out[full] = code, have | frozenset(ids)
    return out


class History:
    """Authors of declarations and links, updated one change at a time."""

    def __init__(self):
        self.created, self.changed, self.linked, self.names = {}, {}, {}, {}
        self.readers = {}  # (TS, batch or counter-check draw) -> branch that recorded its verdicts

    def apply(self, before, after, branch):
        """`before` and `after` are lists of parsed files: every file one change touches."""
        old = {}
        for decls in before:
            for name, (code, ids) in decls.items():
                codes, have = old.setdefault(name, (set(), set()))
                codes.add(code)
                have.update(ids)
        for decls in after:
            for name, (code, ids) in decls.items():
                codes, have = old.get(name, ((), ()))
                if code and code not in codes:  # a declaration moved to another file is unchanged
                    self.created.setdefault(name, branch)
                    self.changed[name] = branch
                    self.names.setdefault(name.split(".")[-1], set()).add(name)
                for req in ids - set(have):
                    self.linked[name, req] = branch

    def authors(self, req, decl):
        """Branches that wrote declaration `decl` (audit name) or put `req` on it."""
        hits = [n for n in self.names.get(decl.split(".")[-1], ()) if decl == n or decl.endswith("." + n)]
        if not hits:
            return set()
        name = max(hits, key=len)
        return {self.created.get(name), self.changed.get(name), self.linked.get((name, req))} - {None}


def raw_changes(out):
    """{header line: [(old blob, new blob, path)]} of `git log --raw` or `git diff --raw`."""
    groups, header = {}, ""
    for line in out.split("\n"):
        if line.startswith(":"):
            fields, path = line.split("\t", 1)
            _, _, old, new, _ = fields.split()
            groups.setdefault(header, []).append((old, new, path))
        elif line:
            header = line
    return groups


def lean(path):
    return path.startswith("FiveGLean/") and path.endswith(".lean")


def registry_file(path, folders=()):
    """validation/x.tsv, or with `folders` a file of one of these subdirectories."""
    parts = path.split("/")
    if parts[0] != "validation" or not path.endswith(".tsv"):
        return False
    return len(parts) == 3 and parts[1] in folders if folders else len(parts) == 2


def verdict_key(line):
    """(batch, req, decl) of a row whose removal takes a decision back, else None."""
    f = line.split("\t")
    if f[0] == "link" and len(f) == 9 and f[2] == "ok":
        return f[1], f[3], f[4]
    if f[0] == "withdrawn" and len(f) == 6:
        return f[1], f[2], f[3]
    if f[0] == "unchecked" and len(f) == 4:
        return "unchecked", f[1], ""
    return None


def deletions(changes, read):
    """{(ts, batch, req, decl)} whose `ok` (or `withdrawn`) rows one change removes.
    `changes` are (old, new, path) of registry files, `read(sha, path, new)` their text.
    A row moved between files, or rewritten with other words, is not removed."""
    gone, came = set(), set()
    for old, new, path in changes:
        had = set(read(old, path, False).split("\n"))
        has = set(read(new, path, True).split("\n"))
        for lines, out in ((had - has, gone), (has - had, came)):
            out.update((Path(path).stem, *k) for k in map(verdict_key, lines) if k)
    return gone - came


def walk(strip, main="origin/main"):
    """(history, self reviews {ts: {(batch, req, decl)}}, deleted rows
    {(ts, batch, req, decl): where}, the self reviews this branch adds {(ts, batch, req, decl)})
    of main followed by this branch."""
    log = raw_changes(git("log", "--first-parent", "--reverse", "--raw", "--no-renames", "--no-abbrev",
                          "--diff-merges=first-parent", "--format=%H %s", main, "--", "FiveGLean", "validation"))
    numbers = {h: int(m.group(1)) for h in log if (m := PR.search(h))}
    branches = pr_branches(set(numbers.values()))
    steps = [(branches.get(numbers.get(h)), changes, None, f"#{numbers.get(h)}") for h, changes in log.items()]
    mine = current_branch()
    if mine:  # what this branch adds to main, committed or not
        base = git("merge-base", main, "HEAD").strip()
        changes = [x for group in raw_changes(git("diff", "--raw", "--no-renames", "--no-abbrev", base, "--",
                                                  "FiveGLean", "validation")).values() for x in group]
        untracked = git("ls-files", "--others", "--exclude-standard", "--", "FiveGLean", "validation").split()
        changes += [("0" * 40, None, p) for p in untracked]
        steps.append((mine, changes, c.ROOT, f"branch {mine}"))

    blobs, parsed, history, own, deleted = Blobs(), {}, History(), {}, {}
    fresh = set()

    def text(sha, path, tree):
        if tree and (sha is None or sha.strip("0") == ""):  # git diff leaves the worktree side blank
            return (tree / path).read_text(encoding="utf-8") if (tree / path).exists() else ""
        return "" if sha.strip("0") == "" else blobs.read(sha)

    def decls(sha, path, tree):
        if sha is None or sha.strip("0") == "":
            return parse(text(sha, path, tree), strip)
        if sha not in parsed:
            parsed[sha] = parse(blobs.read(sha), strip)
        return parsed[sha]

    for branch, changes, tree, where in steps:
        files = [x for x in changes if lean(x[2])]
        history.apply([decls(old, p, None) for old, _, p in files if old.strip("0")],
                      [decls(new, p, tree) for _, new, p in files], branch)
        rows = [x for x in changes if registry_file(x[2]) or registry_file(x[2], ("carried", "withdrawn"))]
        for key in deletions(rows, lambda sha, path, new: text(sha, path, tree if new else None)):
            deleted[key] = where
        for old, new, path in changes:
            if not registry_file(path) or branch is None:
                continue
            had = set(text(old, path, None).split("\n"))
            for line in set(text(new, path, tree).split("\n")) - had:
                f = line.split("\t")
                if f[0] in ("batch", "shown") and len(f) >= 3:
                    history.readers.setdefault((Path(path).stem, f[1]), branch)
                if f[0] == "link" and len(f) == 9 and f[2] == "ok" and branch in history.authors(f[3], f[4]):
                    own.setdefault(Path(path).stem, set()).add((f[1], f[3], f[4]))
                    if tree:
                        fresh.add((Path(path).stem, f[1], f[3], f[4]))
    return history, own, deleted, fresh
