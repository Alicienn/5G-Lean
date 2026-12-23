"""Export every ASN.1 module of the locked specs to a JSON intermediate representation.

Reads `asn1/{tsnodot}.asn` (written by convert_specs.py) and writes
`build/asn1/{tsnodot}.json`. Requires pycrate (pinned in tools/requirements-asn1.txt).

Pipeline for one TS:

1. Apply the spec errata listed in ERRATA (exact string replacements for
   defects of the published ASN.1 text, each also recorded in ambiguities.md).
2. Compile the text with pycrate_asn1c and generate the pycrate runtime Python
   module into a temporary directory, then import it. The runtime objects are
   the ones pycrate itself uses to encode and decode PER, so the IR describes
   exactly what the differential oracle (tools/asn1_diff.py) encodes.
3. Walk every type assignment and emit a node (format below). Constraints are
   the PER-visible effective constraints after pycrate resolution (references,
   parameters, set arithmetic), so the Lean generator never has to evaluate
   ASN.1 constraint expressions.

Node format (`t` is the kind; optional keys are omitted when absent):

  {"t": "REF", "ref": [module, name]}            named type, see "Reference folding"
  {"t": "NULL"} | {"t": "BOOLEAN"}
  {"t": "INTEGER", "c": C}                        value constraint
  {"t": "ENUMERATED", "root": [names], "ext": [names] | null}
  {"t": "BIT STRING", "size": C, "named": [[name, bit]], "containing": N}
  {"t": "OCTET STRING", "size": C, "containing": N}
  {"t": "<string type>", "size": C, "alpha": C}   PrintableString, UTF8String, ...
  {"t": "SEQUENCE", "root": [F], "ext": null | [F | {"group": [F]}]}
  {"t": "SEQUENCE OF", "size": C, "item": N}
  {"t": "CHOICE", "root": [A], "ext": null | [A]}
  {"t": "OPEN_TYPE", "table": T}                  T present for table-constrained open types
  Any node may carry "tabField": the class field (e.g. "id", "criticality") that a
  component takes from the same table row as the open type next to it.
  {"t": "UTCTime"}                                encoded as a VisibleString (X.680, X.691)
  {"t": "OBJECT IDENTIFIER"} and other kinds are passed through by name.

  F = {"name": s, "type": N, "opt": bool, "default": V}  (default only when present)
  A = {"name": s, "type": N}
  C = {"lb": int|null, "ub": int|null, "root": [[lo, hi]], "ext": null | [[lo, hi]]}
      `lb`/`ub` are the bounds of the root (what X.691 uses); `root`/`ext` list
      the exact value ranges (single values are [v, v]; null means MIN/MAX).
      For permitted-alphabet constraints the ranges are Unicode code points.
  T = {"key": component path of the key field relative to the open type,
       "keyField": class field name of the key, "field": class field of the
       open type, "rows": [{"key": V, "type": N, "fields": {class field: V}}],
       "extensible": bool}

Reference folding: a component whose type refers to a named type is emitted
as REF when its effective definition (after constraints added at the point of
use) is identical to the named type; otherwise it is emitted inline. Recursive
references are always REF.

Values (V) are JSON: integers, strings (ENUMERATED names), booleans, null,
{"bits": "0101"} for BIT STRING, {"hex": "0a1b"} for OCTET STRING.

Output (deterministic, byte-identical across runs):

  {"format": 1, "ts": "38.331", "pycrate": "0.8.1",
   "modules": [{"name": ..., "types": {name: N}, "values": {name: V}}]}
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ASN1_DIR = ROOT / "asn1"
OUT_DIR = ROOT / "build" / "asn1"

FORMAT = 1

# Exact-string fixes of defects in the published ASN.1 text. Each entry:
# tsnodot -> list of (old, new, reason). The old text must occur exactly once,
# so a fix that no longer applies (spec corrected) fails loudly.
ERRATA: dict[str, list[tuple[str, str, str]]] = {
    "38473": [
        (
            "ProtocolIE-ID ::= 925id-CSI-RSResourceSetToReleaseList",
            "ProtocolIE-ID ::= 925\nid-CSI-RSResourceSetToReleaseList",
            "two constant assignments are run together on one line in the docx (AMB-0006)",
        ),
    ],
}


def apply_errata(tsnodot: str, text: str) -> str:
    for old, new, reason in ERRATA.get(tsnodot, []):
        n = text.count(old)
        if n != 1:
            raise SystemExit(f"{tsnodot}: erratum '{reason}' matches {n} times (expected 1)")
        text = text.replace(old, new)
    return text


def compile_to_runtime(tsnodot: str, text: str, workdir: Path):
    """Compile with pycrate_asn1c, generate and import the runtime module."""
    from pycrate_asn1c.asnproc import compile_text, generate_modules, PycrateGenerator

    compile_text(text)
    dest = workdir / f"asn_{tsnodot}.py"
    generate_modules(PycrateGenerator, str(dest))
    spec = importlib.util.spec_from_file_location(f"asn_{tsnodot}", dest)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------
# IR construction
# ---------------------------------------------------------------------------


class Exporter:
    def __init__(self, glob):
        from pycrate_asn1rt import utils as U
        from pycrate_asn1rt.refobj import ASN1RefType
        from pycrate_asn1rt.setobj import ASN1RangeInt, ASN1RangeStr

        self.U = U
        self.RefType = ASN1RefType
        self.RangeInt = ASN1RangeInt
        self.RangeStr = ASN1RangeStr
        self.glob = glob
        self.named: dict[tuple[str, str], dict] = {}
        self.in_progress: set[tuple[str, str]] = set()
        self.unsupported: set[str] = set()

    # -- constraints --------------------------------------------------------

    def _bound(self, b):
        if b is None:
            return None
        if isinstance(b, str):
            return ord(b)
        return int(b)

    def _ranges(self, values, ranges):
        out = []
        for r in ranges:
            if isinstance(r, self.RangeStr):
                out.append([ord(r.lb), ord(r.ub)])
            else:
                out.append([self._bound(r.lb), self._bound(r.ub)])
        for v in values:
            if isinstance(v, str):
                for ch in v:
                    out.append([ord(ch), ord(ch)])
            elif isinstance(v, int):
                out.append([v, v])
            else:
                raise ValueError(f"unsupported constraint value {v!r}")
        # merge and sort (None = infinite)
        def key(r):
            return (float("-inf") if r[0] is None else r[0], float("inf") if r[1] is None else r[1])

        out.sort(key=key)
        merged: list[list] = []
        for r in out:
            if merged:
                last = merged[-1]
                if last[1] is None or (r[0] is not None and r[0] <= last[1] + 1):
                    if last[1] is not None and (r[1] is None or r[1] > last[1]):
                        last[1] = r[1]
                    continue
            merged.append(list(r))
        return merged

    def cset(self, s):
        if not s:
            return None
        root = self._ranges(s._rv, s._rr)
        lb = root[0][0] if root else None
        ub = root[-1][1] if root else None
        ext = None if s._ev is None else self._ranges(s._ev, s._er)
        # cross-check against pycrate's own root bounds
        if hasattr(s, "lb") and (self._bound(s.lb), self._bound(s.ub)) != (lb, ub):
            if not isinstance(s.lb, str):
                raise ValueError(f"root bounds mismatch {s!r}")
        return {"lb": lb, "ub": ub, "root": root, "ext": ext}

    # -- values -------------------------------------------------------------

    def value(self, obj, v):
        T = obj.TYPE
        U = self.U
        if v is None or isinstance(v, bool):
            return v
        if T == U.TYPE_INT or T == U.TYPE_ENUM:
            return v
        if T == U.TYPE_BIT_STR:
            val, ln = v[0], v[1]
            return {"bits": format(val, "0%db" % ln) if ln else ""}
        if T == U.TYPE_OCT_STR:
            return {"hex": v.hex()}
        if T in U.TYPES_STRING:
            return v
        if T == U.TYPE_TIME_UTC:
            return "".join(x for x in v if x is not None)
        if T == U.TYPE_NULL:
            return None
        if T in (U.TYPE_SEQ, U.TYPE_SET) and isinstance(v, dict):
            return {k: self.value(obj._cont[k], x) for k, x in v.items()}
        if T == U.TYPE_CHOICE and isinstance(v, tuple):
            return {"choice": v[0], "value": self.value(obj._cont[v[0]], v[1])}
        if T in (U.TYPE_SEQ_OF, U.TYPE_SET_OF) and isinstance(v, list):
            return [self.value(obj._cont, x) for x in v]
        if T == U.TYPE_OID:
            return list(v)
        return repr(v)

    # -- types --------------------------------------------------------------

    def named_target(self, obj):
        """(module, name) when obj's type is a plain reference to a named type."""
        ref = obj._typeref
        if isinstance(ref, self.RefType) and ref.called is not None:
            mod, name = ref.called
            if mod in self.glob.MOD and name in self.glob.MOD[mod]:
                target = self.glob.MOD[mod][name]
                if getattr(target, "_mode", None) == "TYPE" and not getattr(target, "_param", None):
                    return (mod, name)
        return None

    def export_named(self, mod: str, name: str) -> dict:
        key = (mod, name)
        if key in self.named:
            return self.named[key]
        self.in_progress.add(key)
        node = self.body(self.glob.MOD[mod][name])
        self.in_progress.discard(key)
        self.named[key] = node
        return node

    def node(self, obj) -> dict:
        """Node for a component: a REF when it is identical to its named type."""
        target = self.named_target(obj)
        if target is not None:
            if target in self.in_progress:
                return {"t": "REF", "ref": list(target)}
            named = self.export_named(*target)
            # a use of T that inherits T's components reaches T again through
            # them: such nested occurrences are references to T itself
            self.in_progress.add(target)
            try:
                inline = self.body(obj)
            finally:
                self.in_progress.discard(target)
            if inline == named:
                return {"t": "REF", "ref": list(target)}
            return inline
        return self.body(obj)

    def field(self, comp) -> dict:
        f = {"name": comp._name, "type": self.node(comp), "opt": bool(comp._opt)}
        if comp._def is not None:
            f["default"] = self.value(comp, comp._def)
            f["opt"] = True
        return f

    def body(self, obj) -> dict:
        node = self.body_core(obj)
        # a non-open component constrained by an information object table
        # (e.g. `criticality` next to `id`): record which class field it takes
        if obj.TYPE != self.U.TYPE_OPEN and getattr(obj, "_const_tab", None) is not None \
                and getattr(obj, "_const_tab_id", None) is not None:
            node = dict(node)
            node["tabField"] = obj._const_tab_id
        return node

    def body_core(self, obj) -> dict:
        U = self.U
        T = obj.TYPE
        if T in (U.TYPE_NULL, U.TYPE_BOOL):
            return {"t": T}
        if T == U.TYPE_TIME_UTC:
            return {"t": T}
        if T == U.TYPE_INT:
            n = {"t": T}
            c = self.cset(obj._const_val)
            if c:
                n["c"] = c
            return n
        if T == U.TYPE_ENUM:
            ext = obj._ext
            return {"t": T, "root": list(obj._root), "ext": None if ext is None else list(ext)}
        if T in (U.TYPE_BIT_STR, U.TYPE_OCT_STR) or T in U.TYPES_STRING:
            n = {"t": T}
            c = self.cset(obj._const_sz)
            if c:
                n["size"] = c
            if T in U.TYPES_STRING:
                a = self.cset(getattr(obj, "_const_alpha", None))
                if a:
                    n["alpha"] = a
            if T == U.TYPE_BIT_STR and obj._cont:
                n["named"] = sorted(([k, v] for k, v in obj._cont.items()), key=lambda kv: kv[1])
            cc = getattr(obj, "_const_cont", None)
            if cc is not None:
                n["containing"] = self.node(cc)
            return n
        if T in (U.TYPE_SEQ, U.TYPE_SET):
            ext = obj._ext
            root = [self.field(obj._cont[name]) for name in obj._root]
            names = list(obj._cont.keys())
            if names[: len(obj._root)] != list(obj._root):
                raise ValueError(f"{obj.fullname()}: root components after the extension")
            if ext is None:
                return {"t": T, "root": root, "ext": None}
            if len(names) != len(obj._root) + len(ext):
                raise ValueError(f"{obj.fullname()}: unexpected component layout")
            exts = []
            for item in obj._ext_nest:
                if isinstance(item, list):
                    exts.append({"group": [self.field(obj._cont[i]) for i in item]})
                else:
                    exts.append(self.field(obj._cont[item]))
            return {"t": T, "root": root, "ext": exts}
        if T in (U.TYPE_SEQ_OF, U.TYPE_SET_OF):
            n = {"t": T, "item": self.node(obj._cont)}
            c = self.cset(obj._const_sz)
            if c:
                n["size"] = c
            return n
        if T == U.TYPE_CHOICE:
            alts = lambda names: [{"name": a, "type": self.node(obj._cont[a])} for a in names]
            ext = obj._ext
            names = list(obj._cont.keys())
            if names[: len(obj._root)] != list(obj._root):
                raise ValueError(f"{obj.fullname()}: root alternatives after the extension")
            return {"t": T, "root": alts(obj._root), "ext": None if ext is None else alts(ext)}
        if T == U.TYPE_OPEN:
            n = {"t": T}
            tab = getattr(obj, "_const_tab", None)
            if tab is not None and obj._const_tab_at is not None:
                n["table"] = self.table(obj)
            return n
        self.unsupported.add(T)
        return {"t": T}

    def table(self, obj) -> dict:
        tab, at, fid = obj._const_tab, obj._const_tab_at, obj._const_tab_id
        # the key component: follow the relative path from the parent
        path = list(at)
        comp = obj
        for p in path:
            comp = comp._parent if p == ".." else comp._cont[p]
        key_field = comp._const_tab_id
        rows = []
        s = tab._val
        allrows = list(s.root) + list(s.ext or [])
        for row in allrows:
            if fid not in row:
                continue
            fields = {}
            for k in sorted(row):
                if k in (fid, key_field):
                    continue
                v = row[k]
                if isinstance(v, (int, str, bool)) or v is None:
                    fields[k] = v
            rows.append({"key": row[key_field], "type": self.node(row[fid]), "fields": fields})
        return {
            "key": path,
            "keyField": key_field,
            "field": fid,
            "rows": rows,
            "extensible": s.ext is not None,
        }

    def module(self, name: str) -> dict:
        mod = self.glob.MOD[name]
        types = {}
        for tname in mod["_type_"]:
            obj = mod[tname]
            if getattr(obj, "_param", None) or obj.TYPE == self.U.TYPE_CLASS:
                continue  # parameterized types are expanded at use; classes have no encoding
            types[tname] = self.export_named(name, tname)
        values = {}
        for vname in mod["_val_"]:
            obj = mod[vname]
            if obj.TYPE == self.U.TYPE_CLASS:
                continue  # information objects: their content is exported in the tables
            v = self.value(obj, obj._val)
            if isinstance(v, (int, str, bool)) or v is None or isinstance(v, (dict, list)):
                values[vname] = {"type": self.node(obj), "value": v}
        return {"name": name, "types": types, "values": values}


KNOWN_KINDS = {
    "REF", "NULL", "BOOLEAN", "INTEGER", "ENUMERATED", "BIT STRING", "OCTET STRING",
    "SEQUENCE", "SEQUENCE OF", "CHOICE", "OPEN_TYPE", "OBJECT IDENTIFIER",
    "PrintableString", "VisibleString", "IA5String", "NumericString", "UTF8String", "BMPString", "UTCTime",
}


def check_ir(ir: dict) -> list[str]:
    """Structural checks: every REF resolves and every kind is known."""
    names = {(m["name"], t) for m in ir["modules"] for t in m["types"]}
    errors: list[str] = []

    def walk(n, path):
        if isinstance(n, dict):
            t = n.get("t")
            if isinstance(t, str):
                if t not in KNOWN_KINDS:
                    errors.append(f"{path}: unknown kind {t}")
                if t == "REF" and tuple(n["ref"]) not in names:
                    errors.append(f"{path}: unresolved reference {n['ref']}")
            for k, v in n.items():
                walk(v, f"{path}/{k}")
        elif isinstance(n, list):
            for i, v in enumerate(n):
                walk(v, f"{path}/{i}")

    for m in ir["modules"]:
        walk(m, m["name"])
    return errors


def export_ts(tsnodot: str) -> tuple[str, dict]:
    import pycrate_asn1rt
    from pycrate_asn1rt.glob import GLOBAL
    from pycrate_asn1c import asnproc

    text = apply_errata(tsnodot, (ASN1_DIR / f"{tsnodot}.asn").read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory() as tmp:
        compile_to_runtime(tsnodot, text, Path(tmp))
    modnames = [m for m in asnproc.GLOBAL.MOD if not m.startswith("_")]
    ex = Exporter(GLOBAL)
    modules = [ex.module(m) for m in modnames]
    if ex.unsupported:
        print(f"{tsnodot}: kinds passed through without structure: {sorted(ex.unsupported)}", file=sys.stderr)
    ts = f"{tsnodot[:2]}.{tsnodot[2:]}"
    from importlib.metadata import version

    return ts, {"format": FORMAT, "ts": ts, "pycrate": version("pycrate"), "modules": modules}


def run_one(tsnodot: str) -> str:
    ts, ir = export_ts(tsnodot)
    errors = check_ir(ir)
    if errors:
        raise SystemExit(f"{ts}: invalid IR\n" + "\n".join(errors[:20]))
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out = OUT_DIR / f"{tsnodot}.json"
    data = json.dumps(ir, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    out.write_text(data + "\n", encoding="ascii")
    ntypes = sum(len(m["types"]) for m in ir["modules"])
    nvals = sum(len(m["values"]) for m in ir["modules"])
    return f"{ts}: {len(ir['modules'])} modules, {ntypes} types, {nvals} values -> {out.relative_to(ROOT)}"


# ASN.1 of newly scoped specifications that the pipeline cannot compile yet. They
# are skipped in the default run (not when named with --ts) and listed here so that
# nothing is dropped silently; each one is a follow-up for the ASN.1 chain.
# X.691 variant of each TS: the radio protocols (NR and E-UTRA RRC, LPP, SLPP)
# use unaligned PER; every other TS (the application protocols) uses aligned PER.
UNALIGNED_PER = frozenset({"36331", "36355", "37355", "38331", "38355"})


def aligned(tsnodot: str) -> bool:
    return tsnodot not in UNALIGNED_PER


KNOWN_UNSUPPORTED = {
    "28550": "pycrate cannot resolve the textual definition of component frameContent in PDSU",
    "37473": "pycrate: value id-MeasGapSharingConfig is undefined in the W1AP modules",
    "38455": "pycrate text parser fails on a line with two '::=' in the NRPPa modules",
}


def _child(tsnodot: str) -> str:
    # one interpreter per TS: pycrate keeps global compiler state
    r = subprocess.run(
        [sys.executable, "-I", str(Path(__file__).resolve()), "--one", tsnodot],
        capture_output=True,
        text=True,
    )
    if r.returncode != 0:
        raise RuntimeError(f"{tsnodot}: export failed\n{r.stderr}")
    return r.stdout.strip() + ("\n" + r.stderr.strip() if r.stderr.strip() else "")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ts", action="append", help="TS number (e.g. 38.331); default: every asn1/*.asn")
    ap.add_argument("--one", help=argparse.SUPPRESS)
    ap.add_argument("--jobs", type=int, default=None)
    args = ap.parse_args(argv)
    sys.setrecursionlimit(20000)
    if args.one:
        print(run_one(args.one))
        return 0
    if args.ts:
        tss = [t.replace(".", "") for t in args.ts]
    else:
        tss = sorted(p.stem for p in ASN1_DIR.glob("*.asn"))
        for t in tss:
            if t in KNOWN_UNSUPPORTED:
                print(f"NOTE: {t} skipped (known limit): {KNOWN_UNSUPPORTED[t]}", file=sys.stderr)
        tss = [t for t in tss if t not in KNOWN_UNSUPPORTED]
    if not tss:
        print("no ASN.1 modules found in asn1/ (run convert_specs.py first)", file=sys.stderr)
        return 1
    failed = False
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for ts, fut in [(t, pool.submit(_child, t)) for t in tss]:
            try:
                print(fut.result())
            except Exception as e:  # noqa: BLE001
                print(e, file=sys.stderr)
                failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
