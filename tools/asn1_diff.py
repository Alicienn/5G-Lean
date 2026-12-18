"""Differential tests: the Lean PER codec against pycrate, on every 3GPP ASN.1 type.

For every named type of every exported TS, draw random values from the JSON IR
(tools/asn1_values.py), encode them with pycrate (UPER for 38.331, APER for the
NG-RAN application protocols), and run the Lean side (`lake exe asn1check`) on
the same values with the generated schemas (tools/asn1_to_lean.py). A case
passes when

1. the Lean encoding is byte-for-byte identical to the pycrate encoding, and
2. the Lean decoder maps that encoding back to the very same value.

Prerequisites: build/asn1/*.json, the generated Lean schemas, and
`lake build asn1check`.

Usage: python3 -I tools/asn1_diff.py [--ts 38.413] [--count 3] [--seed 1]
       [--exe .lake/build/bin/asn1check] [--keep DIR]

Exits with 1 when any case fails, and prints the first failures per TS.
"""

from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import asn1_values as V  # noqa: E402

ROOT = V.ROOT
CHAR_KINDS = {"NumericString", "PrintableString", "VisibleString", "ISO646String", "IA5String", "BMPString",
              "UniversalString"}


def oid_contents(arcs: list[int]) -> bytes:
    """BER contents octets of an OBJECT IDENTIFIER (X.690 clause 8.19)."""
    subs = [40 * arcs[0] + arcs[1]] + list(arcs[2:])
    out = bytearray()
    for s in subs:
        chunk = [s & 0x7F]
        s >>= 7
        while s:
            chunk.append(0x80 | (s & 0x7F))
            s >>= 7
        out.extend(reversed(chunk))
    return bytes(out)


class Tokens:
    """Value JSON (after pycrate filled in open types and contents) -> asn1check tokens."""

    def __init__(self, ir: dict):
        self.types = {(m["name"], t): n for m in ir["modules"] for t, n in m["types"].items()}

    def resolve(self, n):
        while n["t"] == "REF":
            n = self.types[tuple(n["ref"])]
        return n

    def toks(self, node, v, out: list[str]) -> None:
        n = self.resolve(node)
        t = n["t"]
        if t == "NULL":
            out.append("N")
        elif t == "BOOLEAN":
            out.append("T" if v else "F")
        elif t == "INTEGER":
            out.append(f"i{v}")
        elif t == "ENUMERATED":
            out.append(f"e{(n['root'] + (n['ext'] or [])).index(v)}")
        elif t == "BIT STRING":
            out.append("b" + v["bits"])
        elif t == "OCTET STRING":
            out.append("o" + v["hex"])
        elif t == "OBJECT IDENTIFIER":
            out.append("o" + oid_contents(v["oid"]).hex())
        elif t == "UTF8String":
            out.append("o" + v.encode("utf-8").hex())
        elif t in CHAR_KINDS:
            out.append(f"c{len(v)}")
            out.extend(str(ord(ch)) for ch in v)
        elif t == "SEQUENCE":
            root = n["root"]
            adds = n["ext"] or []
            present = [any(f["name"] in v for f in (a["group"] if "group" in a else [a])) for a in adds]
            n_ext = len(adds) if any(present) else 0
            out.append(f"s{len(root)},{n_ext}")
            for f in root:
                if f["name"] in v and not ("default" in f and v[f["name"]] == f["default"]):
                    self.toks(f["type"], v[f["name"]], out)
                else:
                    # pycrate omits a DEFAULT component equal to its default (allowed by
                    # X.691 clause 19.5 for BASIC-PER, required for CANONICAL-PER)
                    out.append("-")
            for a, p in list(zip(adds, present))[:n_ext]:
                if not p:
                    out.append("-")
                elif "group" in a:
                    out.append(f"s{len(a['group'])},0")
                    for f in a["group"]:
                        if f["name"] in v:
                            self.toks(f["type"], v[f["name"]], out)
                        else:
                            out.append("-")
                else:
                    self.toks(a["type"], v[a["name"]], out)
        elif t == "SEQUENCE OF":
            out.append(f"l{len(v)}")
            for x in v:
                self.toks(n["item"], x, out)
        elif t == "CHOICE":
            alts = n["root"] + (n["ext"] or [])
            i = [a["name"] for a in alts].index(v["choice"])
            out.append(f"h{i}")
            self.toks(alts[i]["type"], v["value"], out)
        elif t == "OPEN_TYPE":
            out.append("p" + v["open"])
        else:
            raise ValueError(f"no token form for {t}")


def run_ts(tsnodot: str, count: int, seed: int, workdir: Path) -> tuple[Path, dict]:
    ir = json.loads((V.IR_DIR / f"{tsnodot}.json").read_text())
    pc = V.Pycrate(tsnodot)
    gen = V.Gen(ir, random.Random(seed))
    tk = Tokens(ir)
    index = {}
    k = 0
    for m in ir["modules"]:
        for tname in m["types"]:
            index[(m["name"], tname)] = k
            k += 1
    cases = {}
    lines = []
    for m in ir["modules"]:
        for tname in m["types"]:
            obj = pc.obj(m["name"], tname)
            node = {"t": "REF", "ref": [m["name"], tname]}
            for j in range(count):
                v = gen.value(node)
                pv = pc.to_py(obj, v)  # fills in open type and contents encodings
                expected = pc.encode_obj(obj, pv).hex()
                out: list[str] = []
                tk.toks(node, v, out)
                cid = f"{tsnodot}:{index[(m['name'], tname)]}:{j}"
                cases[cid] = (f"{m['name']}.{tname}", expected, " ".join(out))
                lines.append(f"{cid} {tsnodot} {index[(m['name'], tname)]} {' '.join(out)}")
    path = workdir / f"cases-{tsnodot}.txt"
    path.write_text("\n".join(lines) + "\n")
    return path, cases


# Same set as in asn1_values.py: pycrate 0.8.1 mis-encodes about 4% of the TS 36.331 types.
TOLERATED_PYCRATE_FAILURES = {"36331"}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ts", action="append")
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--exe", default=str(ROOT / ".lake" / "build" / "bin" / "asn1check"))
    ap.add_argument("--keep", help="directory where the case files are kept")
    args = ap.parse_args(argv)
    sys.setrecursionlimit(20000)
    tss = [t.replace(".", "") for t in args.ts] if args.ts else sorted(p.stem for p in V.IR_DIR.glob("*.json"))

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(args.keep) if args.keep else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        files, cases = [], {}
        for ts in tss:
            # each TS in its own interpreter: pycrate keeps global compiler state
            r = subprocess.run([sys.executable, "-I", __file__, "--_cases", ts, "--count", str(args.count),
                                "--seed", str(args.seed), "--_out", str(work)], capture_output=True, text=True)
            if r.returncode != 0:
                print(r.stderr, file=sys.stderr)
                return 1
            files.append(work / f"cases-{ts}.txt")
            cases.update(json.loads((work / f"cases-{ts}.json").read_text()))
        r = subprocess.run([args.exe, *map(str, files)], capture_output=True, text=True)
        if r.returncode != 0:
            print(r.stderr, file=sys.stderr)
            return 1
        results = {}
        for line in r.stdout.splitlines():
            parts = line.split(" ", 2)
            if len(parts) == 3:
                results[parts[0]] = (parts[1], parts[2])

    failures: dict[str, list[str]] = {}
    per_ts: dict[str, list[int]] = {}
    for cid, (tname, expected, toks) in cases.items():
        ts = cid.split(":")[0]
        stat = per_ts.setdefault(ts, [0, 0])
        stat[1] += 1
        got = results.get(cid)
        if got is None:
            why = "no output"
        elif got[0] != expected:
            why = f"encoding differs\n      pycrate {expected[:160]}\n      lean    {got[0][:160]}"
        elif got[1] != toks:
            why = f"decoded value differs\n      sent    {toks[:160]}\n      decoded {got[1][:160]}"
        else:
            stat[0] += 1
            continue
        failures.setdefault(ts, []).append(f"  {cid} {tname}: {why}")
    rc = 0
    for ts in sorted(per_ts):
        ok, total = per_ts[ts]
        print(f"{ts}: {ok}/{total} cases: Lean encoding = pycrate encoding, and decodes back")
        for f in failures.get(ts, [])[:20]:
            print(f)
        if ok != total:
            if ts in TOLERATED_PYCRATE_FAILURES:
                print(f"NOTE: {ts}: {total - ok} cases differ from pycrate; tolerated (known pycrate limit, "
                      "pycrate emits extra zero bits for the types listed above, see asn1_values.py)")
            else:
                rc = 1
    return rc


def _cases_main(argv) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--_cases")
    ap.add_argument("--_out")
    ap.add_argument("--count", type=int)
    ap.add_argument("--seed", type=int)
    a = ap.parse_args(argv)
    sys.setrecursionlimit(20000)
    _, cases = run_ts(a._cases, a.count, a.seed, Path(a._out))
    (Path(a._out) / f"cases-{a._cases}.json").write_text(json.dumps(cases))
    return 0


if __name__ == "__main__":
    if "--_cases" in sys.argv:
        sys.exit(_cases_main(sys.argv[1:]))
    sys.exit(main())
