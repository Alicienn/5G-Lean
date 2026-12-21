#!/usr/bin/env python3
"""Generate FiveGLean/TS38211/CsiRsTable.lean from raw/38/38211/7.4.1.5.3.md (Table 7.4.1.5.3-1)."""
import re
import sys

t = open("raw/38/38211/7.4.1.5.3.md").read()
a = t.index("Table 7.4.1.5.3-1:")
b = t.index("Table 7.4.1.5.3-2:")
rows = re.findall(r"<tr[^>]*>(.*?)</tr>", t[a:b].split("</thead>")[1], re.S)


def tx(c):
    c = re.sub(r"<sub>(.*?)</sub>", r"_\1", c)
    return re.sub(r"<[^>]+>", "", c).strip().replace("\n", " ")


def nums(s):
    return [int(x) for x in re.findall(r"\d+", s)]


cdm = {"noCDM": "noCDM", "fd-CDM2": "fdCdm2", "cdm4-FD2-TD2": "cdm4", "cdm8-FD2-TD4": "cdm8"}
out = []
for r in rows:
    c = [tx(x) for x in re.findall(r"<td[^>]*>(.*?)</td>", r, re.S)]
    locs = []
    for m in re.finditer(r"\(k_(\d)(?:\+(\d+))?,l_(\d)(?:\+(\d+))?\)", c[4]):
        locs.append("⟨%s, %s, %s, %s⟩" % (m[1], m[2] or 0, m[3], m[4] or 0))
    rho = [int(float(x) * 2) for x in c[2].split(",")]
    out.append(
        "  ⟨%s, %s, %s, .%s, [%s], %s, %s, %s⟩"
        % (c[0], c[1], rho, cdm[c[3]], ", ".join(locs), nums(c[5]), nums(c[6]), nums(c[7]))
    )
sys.stdout.write(",\n".join(out))
