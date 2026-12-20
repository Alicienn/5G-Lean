#!/usr/bin/env python3
"""Print Lean lists for Tables 7.4.1.5.3-3 to -5 (w_f, w_t sequences) from the converted text."""
import re

t = open("raw/38/38211/7.4.1.5.3.md").read()
a = t.index("**Table 7.4.1.5.3-3")
b = t.index("Table 7.4.1.5.3-6:")
parts = re.split(r"\*\*Table 7\.4\.1\.5\.3-(\d)[^\n]*\n", t[a:b])
for i in range(1, len(parts), 2):
    n, body = parts[i], parts[i + 1]
    rows = body.split("\n|-------|")[1].split("\n| ")
    out = []
    for r in rows:
        r = r.strip("| \n")
        m = re.match(r"(\d+)\s*\|", r)
        if not m:
            continue
        ms = re.findall(r"\\begin\{bmatrix\}(.*?)\\end\{bmatrix\}", r, re.S)
        vals = [[int(x.replace(" ", "")) for x in re.findall(r"[+-]\s*1", mm)] for mm in ms]
        if n == "3":
            vals = vals + [[1]]
        out.append("  (%s, %s, %s)" % (m[1], vals[0], vals[1]))
    print("TABLE", n)
    print(",\n".join(out))
