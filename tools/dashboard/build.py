#!/usr/bin/env python3
"""Build the static progress dashboard.

Usage: python3 -I tools/dashboard/build.py build/coverage.json site
Reads  : coverage.json (tools/coverage.py output), validation.json next to it
         (tools/validation.py report), specs/specs.lock,
         specs/scope_summary.csv, tools/dashboard/{bricks,names}.json
Writes : <outdir>/index.html (self-contained, no external requests)
"""
import csv
import html
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

LAYERS = {"J9": (1, "Physical layer"), "J7": (2, "Layer 2 (MAC, RLC, PDCP, SDAP)"),
          "J5": (3, "RRC and idle mode"), "J4": (4, "NAS"), "J3": (5, "Security"),
          "J6": (6, "RAN interfaces (NG, F1, E1, Xn)"), "J8": (7, "5G core"),
          "J1": (8, "Foundations (identifiers, formats)")}
OTHER = (9, "Other in-scope specifications")


def status(req, cov):
    if req and cov >= req * 0.99:
        return "Linked"
    return "In progress" if cov > 0 else "Not started"


# Verification state of a specification as shown to the reader, from the state
# that tools/validation.py computes from the registry (docs/VALIDATION.md).
# "Verified" is the state `validated` and nothing else.
def verification(vt):
    state = vt.get("state", "none")
    if state == "validated":
        return "Verified"
    if state == "audited":
        return "All links reviewed"
    if vt.get("links_audited", 0):
        return "Under review"
    return "Not reviewed" if vt.get("links", 0) else "-"


def build_rows(cov, val):
    lock = {e["ts"]: e for e in json.loads((ROOT / "specs/specs.lock").read_text(encoding="utf-8"))}
    summ = {}
    sp = ROOT / "specs/scope_summary.csv"
    if sp.exists():
        summ = {r["ts"]: r for r in csv.DictReader(sp.open(encoding="utf-8"))}
    names = json.loads((HERE / "names.json").read_text(encoding="utf-8"))
    per = cov.get("per_ts", {})
    checked = val.get("per_ts", {})
    rows = []
    for ts, e in lock.items():
        order, layer = LAYERS.get(e.get("wave", "")[:2], OTHER)
        if e.get("wave", "")[:3] == "J11":
            order, layer = OTHER
        sm = summ.get(ts, {})
        v = per.get(ts, {})
        req = v.get("requirements", int(sm.get("requirements") or 0))
        c = v.get("covered", 0)
        vt = checked.get(ts, {})
        name = names.get(ts) or ("5GC service API (SBI)" if ts.startswith("29.5") else sm.get("official_title", ""))
        rows.append({"ts": ts, "name": name, "layer": layer, "order": order, "version": e.get("version", ""),
                     "req": req, "cov": c, "pct": round(100 * c / req, 1) if req else 0.0,
                     "status": status(req, c),
                     "aud": vt.get("requirements_audited", 0), "val": vt.get("requirements_validated", 0),
                     "vstate": verification(vt), "verified": vt.get("state") == "validated",
                     "links": vt.get("links", 0), "lval": vt.get("links_validated", 0),
                     "behaviour": bool(vt.get("behaviour")),
                     "exercised": bool(vt.get("scenarios") or vt.get("waivers")),
                     "script": vt.get("links_scripted", 0)})
    rows.sort(key=lambda r: (r["order"], r["ts"]))
    return rows


# Sankey diagram: total -> layers -> main specifications -> verification level.
SHORT = {1: "Physical layer", 2: "Layer 2", 3: "RRC and idle mode", 4: "NAS", 5: "Security",
         6: "RAN interfaces", 7: "5G core", 8: "Foundations", 9: "Other in scope"}
MAIN_SPEC_MIN, MAIN_SPECS_PER_LAYER = 1000, 3


def share(cov, req):
    p = 100 * cov / req if req else 0.0
    if 0 < p < 1:
        return "<1%"
    if 99 < p < 100:
        return ">99%"
    return f"{p:.0f}%"


# The four levels a requirement can be at, best first: CSS suffix and wording.
LEVELS = (("val", "validated"), ("rev", "reviewed, not yet validated"),
          ("lnk", "linked, not reviewed"), ("no", "not linked"))


def levels(rows):
    """Requirements of the rows at each level of LEVELS. The four counts add up
    to the requirements, and validated is contained in reviewed and linked."""
    out = [0, 0, 0, 0]
    for r in rows:
        cov = min(r["cov"], r["req"])
        aud = min(r["aud"], cov)
        val = min(r["val"], aud)
        for i, n in enumerate((val, aud - val, cov - aud, r["req"] - cov)):
            out[i] += n
    return out


def node(label, rows, tip=None, verified=False):
    lv = levels(rows)
    req = sum(lv)
    return {"label": label, "req": req, "cov": req - lv[3], "lv": lv, "tip": tip or label,
            "verified": verified}


def sankey_tree(rows):
    """Layers in dashboard order, each with its largest specs and one node for the rest."""
    layers = []
    for order in sorted({r["order"] for r in rows}):
        rs = sorted((r for r in rows if r["order"] == order and r["req"]), key=lambda r: (-r["req"], r["ts"]))
        if not rs:
            continue
        main = []
        if order != OTHER[0]:
            main = rs[:1] + [r for r in rs[1:MAIN_SPECS_PER_LAYER] if r["req"] >= MAIN_SPEC_MIN]
        # A verified specification is never hidden inside a group.
        main += [r for r in rs if r["verified"] and r not in main]
        rest = [r for r in rs if r not in main]
        if len(rest) == 1:
            main, rest = main + rest, []
        kids = [node(("\u2713 " if r["verified"] else "") + "TS " + r["ts"], [r],
                     "TS " + r["ts"] + " " + r["name"], r["verified"]) for r in main]
        if rest:
            n = f"{len(rest)} " + ("other specs" if main else "specs")
            kids.append(node(n, rest))
        layer = node(SHORT[order], rs, rs[0]["layer"])
        layers.append((layer, kids))
    return layers


def sankey_svg(rows):
    layers = sankey_tree(rows)
    req = sum(l["req"] for l, _ in layers)
    cov = sum(l["cov"] for l, _ in layers)
    total = [sum(l["lv"][i] for l, _ in layers) for i in range(len(LEVELS))]
    if not req:
        return ""
    width, node_w, gap, slot, top = 1200, 12, 8, 19, 30
    xs = [150, 330, 700, 1030]
    k = 560 / req  # pixels per requirement, identical in every column

    def place(nodes):
        """Stack nodes, giving each at least the height of its label."""
        y = 0.0
        for n in nodes:
            n["h"] = max(n["req"] * k, 1.0)
            box = max(n["h"], slot)
            n["y"] = y + (box - n["h"]) / 2
            y += box + gap
        return y - gap

    root = {"label": "All requirements", "req": req, "cov": cov, "lv": total, "tip": "All requirements",
            "verified": False}
    specs = [s for _, kids in layers for s in kids]
    ends = [{"label": label, "req": n} for label, n in
            zip(("Validated", "Reviewed only", "Not reviewed", "Not linked"), total)]
    columns = [[root], [l for l, _ in layers], specs, ends]
    heights = [place(c) for c in columns[:3]]
    end_gap = 60  # room for the three lines of an end label
    ends_height = sum(max(n["req"] * k, 1.0) for n in ends) + end_gap * (len(ends) - 1)
    height = max(heights + [ends_height + 30])
    for c, h in zip(columns, heights):
        for n in c:
            n["y"] += top + (height - h) / 2
    y = top + (height - ends_height) / 2
    for n in ends:
        n["h"] = max(n["req"] * k, 1.0)
        n["y"] = y
        y += n["h"] + end_gap

    out = []

    def tip(text):
        return "<title>" + html.escape(text) + "</title>"

    def ribbon(x0, y0, x1, y1, count, css, text):
        if not count:
            return
        t = max(count * k, 0.75)
        m = (x0 + x1) / 2
        out.append(f'<path class="{css}" d="M{x0},{y0:.2f}C{m},{y0:.2f} {m},{y1:.2f} {x1},{y1:.2f}'
                   f'v{t:.2f}C{m},{y1 + t:.2f} {m},{y0 + t:.2f} {x0},{y0 + t:.2f}Z">{tip(text)}</path>')

    def split(b, x0, x1, y0, y1, label):
        """Flow of b's requirements, one band per level, the best one on top."""
        for (css, what), n in zip(LEVELS, b["lv"]):
            ribbon(x0, y0, x1, y1, n, "f-" + css, f"{label}: {n:,} {what}")
            y0 += n * k
            y1 += n * k

    y0 = root["y"]
    for layer, kids in layers:
        split(layer, xs[0] + node_w, xs[1], y0, layer["y"], layer["tip"])
        y0 += layer["req"] * k
        y1 = layer["y"]
        for s in kids:
            split(s, xs[1] + node_w, xs[2], y1, s["y"], s["tip"])
            y1 += s["req"] * k
    at = [n["y"] for n in ends]
    for s in specs:
        y0 = s["y"]
        for i, ((css, what), n) in enumerate(zip(LEVELS, s["lv"])):
            ribbon(xs[2] + node_w, y0, xs[3], at[i], n, "f-" + css, f"{s['tip']}: {n:,} {what}")
            y0 += n * k
            at[i] += n * k

    def rect(x, n, css, text):
        out.append(f'<rect class="{css}" x="{x}" y="{n["y"]:.2f}" width="{node_w}" height="{n["h"]:.2f}">'
                   f'{tip(text)}</rect>')

    def label(x, y, anchor, *parts):
        spans = "".join(f'<tspan x="{x}" dy="{18 if i else 0}" class="{c}">{html.escape(t)}</tspan>'
                        for i, (t, c) in enumerate(parts))
        out.append(f'<text x="{x}" y="{y:.2f}" text-anchor="{anchor}">{spans}</text>')

    def full(n):
        val, rev = n["lv"][0], n["lv"][0] + n["lv"][1]
        return (("Verified. " if n["verified"] else "") + f"{n['tip']}: of {n['req']:,} requirements, "
                f"{n['cov']:,} linked, {rev:,} reviewed, {val:,} validated")

    def short(n):
        rev = n["lv"][0] + n["lv"][1]
        return (f"{n['req']:,} \u00b7 {share(n['cov'], n['req'])} linked"
                + (f" \u00b7 {share(rev, n['req'])} reviewed" if rev else ""))

    rect(xs[0], root, "n", full(root))
    mid = root["y"] + root["h"] / 2
    label(xs[0] - 8, mid - 14, "end", (root["label"], "b"), (f"{req:,}", "d"))
    for x, col in ((xs[1], columns[1]), (xs[2], specs)):
        for n in col:
            rect(x, n, "n-val" if n["verified"] else "n", full(n))
            out.append(f'<text x="{x + node_w + 6}" y="{n["y"] + n["h"] / 2 + 4.5:.2f}">'
                       f'<tspan class="b">{html.escape(n["label"])}</tspan>'
                       f'<tspan class="d" dx="8">{short(n)}</tspan></text>')
    for n, (css, _) in zip(ends, LEVELS):
        text = f"{n['label']}: {n['req']:,} requirements ({share(n['req'], req)})"
        rect(xs[3], n, "n-" + css, text)
        label(xs[3] + node_w + 8, n["y"] + n["h"] / 2 - 4, "start",
              (n["label"], "b big"), (f"{n['req']:,}", "d"), (share(n["req"], req) + " of total", "d"))
    for x, anchor, head in ((xs[0] + node_w, "end", "Total"), (xs[1], "start", "Layer"),
                            (xs[2], "start", "Main specifications"), (xs[3], "start", "Verification")):
        out.append(f'<text class="d" x="{x}" y="14" text-anchor="{anchor}">{head}</text>')
    summary = (f"Of {req:,} requirements, {cov:,} are linked to Lean declarations ({share(cov, req)}), "
               f"{total[0] + total[1]:,} are reviewed and {total[0]:,} are validated.")
    return (f'<svg viewBox="0 0 {width} {height + top + 8:.0f}" role="img" aria-label="{html.escape(summary)}">'
            + "".join(out) + "</svg>")


def bar(row):
    req = row["req"] or 1
    return ('<span class="lv">' + "".join(
        f'<i class="b-{css}" style="width:{100 * n / req:.3f}%"></i>'
        for (css, _), n in zip(LEVELS, levels([row])) if n and css != "no") + "</span>")


def left_to_verify(r):
    left = []
    if r["links"] > r["lval"]:
        left.append(f"{r['links'] - r['lval']:,} more validated link(s)")
    if not r["behaviour"]:
        left.append("a behaviour review")
    if not r["exercised"]:
        left.append("an end-to-end scenario or a waiver")
    return ", ".join(left)


def verification_summary(rows):
    verified = [r for r in rows if r["verified"]]
    text = (f"<b>{len(verified)} of {len(rows)} specifications verified.</b>"
            if verified else f"<b>No specification is verified yet</b> (0 of {len(rows)}).")
    open_rows = [r for r in rows if not r["verified"] and r["lval"]]
    if open_rows:
        r = max(open_rows, key=lambda r: (r["lval"] / r["links"], r["lval"]))
        text += (f" Closest: TS {html.escape(r['ts'])}, {r['lval']:,} of {r['links']:,} links validated. "
                 f"Still needed: {html.escape(left_to_verify(r))}. "
                 f"{share(r['cov'], r['req'])} of its requirements are linked.")
    return "<p>" + text + "</p>"


def tile(r):
    lv = levels([r])
    cov, rev, val = r["req"] - lv[3], lv[0] + lv[1], lv[0]
    badge = ('<span class="tag ok">\u2713 Verified</span>' if r["verified"]
             else '<span class="tag">All links reviewed</span>' if r["vstate"] == "All links reviewed" else "")
    figures = f"{share(cov, r['req'])} linked<br>" + (
        f"{share(rev, r['req'])} reviewed<br>{share(val, r['req'])} validated" if rev else "not reviewed")
    css = "tile verified" if r["verified"] else "tile" if rev else "tile untouched"
    return (f'<div class="{css}" title="{html.escape("TS " + r["ts"] + " " + r["name"])}">'
            f'<b>TS {html.escape(r["ts"])}</b>{badge}{bar(r)}<span class="mut">{figures}</span></div>')


def brick_map(rows):
    """Specifications of each layer as tiles: verified first, then by progress of the review."""
    out = []
    for order in sorted({r["order"] for r in rows}):
        rs = [r for r in rows if r["order"] == order]
        started = sorted((r for r in rs if r["cov"]),
                         key=lambda r: (not r["verified"], -r["val"] / (r["req"] or 1),
                                        -r["aud"] / (r["req"] or 1), -r["cov"], r["ts"]))
        head = f"{sum(r['verified'] for r in rs)} verified of {len(rs)} specs"
        if len(rs) > len(started):
            head += f", {len(rs) - len(started)} not started (no tile)"
        out.append(f'<h3>{html.escape(rs[0]["layer"])} <span class="mut">{head}</span></h3>')
        if started:
            out.append('<div class="tiles">' + "".join(map(tile, started)) + "</div>")
    return "".join(out)


PAGE = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>5G-Lean progress</title>
<style>
:root{color-scheme:light dark;--bg:light-dark(#f4f5f6,#141517);--card:light-dark(#fff,#1d1f22);--ink:light-dark(#111,#eee);--mut:light-dark(#555,#aaa);--line:light-dark(#d4d6da,#2c2f33);--m:#1a7f37;--w:#b35900;--n:#888;--val:#008300;--rev:light-dark(#2a78d6,#3987e5);--lnk:light-dark(#eda100,#c98500);--no:light-dark(#7d838c,#8b919a)}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,sans-serif}
main{max-width:1200px;margin:auto;padding:24px 16px 48px}h1{margin:0 0 4px}h2{margin:28px 0 8px;font-size:18px}
.mut{color:var(--mut)}.bar{height:14px;border-radius:7px;background:var(--line);overflow:hidden;margin:6px 0}
.bar i{display:block;height:100%;background:var(--m)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:12px}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px}
table{width:100%;border-collapse:collapse;background:var(--card);border:1px solid var(--line);border-radius:10px;overflow:hidden}
th,td{padding:6px 10px;text-align:left;border-bottom:1px solid var(--line);vertical-align:top}th{font-size:13px;color:var(--mut)}
td.n,th.n{text-align:right;font-variant-numeric:tabular-nums}
.s{font-weight:600}.Merged,.Linked{color:var(--m)}.In{color:var(--w)}.Not{color:var(--n)}
input,select{padding:6px;border:1px solid var(--line);border-radius:6px;background:var(--card);color:var(--ink);margin-right:8px}
.wrap{overflow-x:auto}
.sankey{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:8px;margin-top:8px}
.sankey svg{display:block;width:100%;min-width:960px;height:auto;fill:var(--ink);font-size:13px}
.sankey path{stroke:none}.sankey path:hover{fill-opacity:.95}
.f-val{fill:var(--val);fill-opacity:.85}.f-rev{fill:var(--rev);fill-opacity:.7}.f-lnk{fill:var(--lnk);fill-opacity:.55}.f-no{fill:var(--no);fill-opacity:.22}
.n{fill:var(--mut)}.n-val{fill:var(--val)}.n-rev{fill:var(--rev)}.n-lnk{fill:var(--lnk)}.n-no{fill:var(--no)}
.sankey text{paint-order:stroke;stroke:var(--card);stroke-width:3px;stroke-linejoin:round}
.sankey .b{font-weight:600}.sankey .big{font-size:15px}.sankey .d{fill:var(--mut)}
.key{display:flex;flex-wrap:wrap;gap:4px 16px;margin:8px 0}.key span{display:inline-flex;align-items:center;gap:6px}
.key i{width:14px;height:14px;border-radius:3px;flex:none}
.b-val{background:var(--val)}.b-rev{background:var(--rev)}.b-lnk{background:var(--lnk)}.b-no{background:var(--line)}
h3{margin:18px 0 6px;font-size:15px}h3 .mut{font-weight:400;font-size:13px}
.tiles{display:grid;grid-template-columns:repeat(auto-fill,minmax(150px,1fr));gap:8px}
.tile{background:var(--card);border:1px solid var(--line);border-radius:8px;padding:8px;font-size:13px;line-height:1.4}
.tile.verified{border:2px solid var(--val)}.tile.untouched{border-style:dashed}
.tag{display:block;font-size:12px;color:var(--mut)}.tag.ok{color:var(--ink);font-weight:600}
.lv{display:flex;gap:2px;height:10px;border-radius:5px;background:var(--line);overflow:hidden;margin:6px 0}
.lv i{display:block;height:100%}
</style></head><body><main>
<h1>5G-Lean progress</h1>
<div class="mut" id="meta"></div>
<h2>Overall</h2><div id="overall"></div>
<h2>At a glance</h2>
__SUMMARY__
<div class="key"><span><i class="b-val"></i>Validated: every link read by two reviewers</span><span><i class="b-rev"></i>Reviewed, not yet validated</span><span><i class="b-lnk"></i>Linked to Lean, not reviewed (may be wrong)</span><span><i class="b-no"></i>Not linked yet</span></div>
<div class="mut">\u2713 Verified marks a whole specification: all its links validated, its behaviour reviewed, and an end-to-end scenario or a written waiver. It says the links are right, not that every requirement is linked. Computed from the validation registry, never set by hand.</div>
<p class="mut">Requirements flowing from the total to each layer and its largest specifications. Swipe sideways on a phone; hover a flow for exact counts.</p>
<div class="wrap sankey">__SANKEY__</div>
<h2>Verification by specification</h2>
<div class="mut">One tile per specification with linked requirements, verified ones first. A dashed tile has not been reviewed at all. Bars and percentages are shares of all the requirements of the specification.</div>
__BRICKS__
<h2>Layers</h2><div class="grid" id="layers"></div>
<h2>Components</h2><div class="wrap"><table id="bricks"></table></div>
<h2>Specifications</h2>
<div><input id="q" placeholder="Filter (TS number or name)"><select id="st"><option value="">All statuses</option><option>Linked</option><option>In progress</option><option>Not started</option></select></div>
<div class="wrap" style="margin-top:8px"><table id="ts"></table></div>
</main>
<script>
const D=__DATA__;
const E=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!==undefined)e.textContent=x;return e};
const cls=s=>s.split(" ")[0];
const f=n=>n.toLocaleString("en-US");
document.getElementById("meta").textContent="Commit "+D.commit+" · generated "+D.generated;
function bar(p){const b=E("div","bar"),i=E("i");i.style.width=Math.min(100,p)+"%";b.append(i);return b}
const tot=D.rows.reduce((a,r)=>[a[0]+r.req,a[1]+r.cov,a[2]+r.aud,a[3]+r.val],[0,0,0,0]);
const o=document.getElementById("overall");
const figure=(n,what)=>o.append(E("div","",f(n)+" of "+f(tot[0])+" requirements "+what+" ("+(100*n/tot[0]).toFixed(2)+" %)"),bar(100*n/tot[0]));
figure(tot[1],"linked to Lean declarations");
figure(tot[3],"validated: every link read by two reviewers");
const byScript=D.rows.reduce((a,r)=>a+r.script,0);
o.append(E("div","mut",f(tot[2])+" requirements audited so far (first pass done). "+f(byScript)+" links were compared by a script instead of being read. A link is not a proof of correctness until it is validated, and a few percent of hollow links can remain among the validated ones."+(D.sampled?" "+f(D.sampled)+" links are validated by the former rule, a counter-checked sample, and not by two readings.":"")));
const cnt={};D.rows.forEach(r=>cnt[r.status]=(cnt[r.status]||0)+1);
o.append(E("div","mut",D.rows.length+" specifications: "+["Linked","In progress","Not started"].map(s=>(cnt[s]||0)+" "+s.toLowerCase()).join(", ")));
const L={};D.rows.forEach(r=>{const l=L[r.layer]||(L[r.layer]={o:r.order,req:0,cov:0,val:0,n:0});l.req+=r.req;l.cov+=r.cov;l.val+=r.val;l.n++});
const lg=document.getElementById("layers");
Object.entries(L).sort((a,b)=>a[1].o-b[1].o).forEach(([k,l])=>{const c=E("div","card");c.append(E("b","",k),bar(l.req?100*l.cov/l.req:0),E("div","mut",f(l.cov)+" linked, "+f(l.val)+" validated, of "+f(l.req)+" requirements · "+l.n+" TS"));lg.append(c)});
function table(id,head,rows){const t=document.getElementById(id);t.replaceChildren();const h=E("tr");head.forEach(x=>h.append(E("th",x[1],x[0])));t.append(h);
 rows.forEach(r=>{const tr=E("tr");r.forEach((c,i)=>{const td=E("td",head[i][1]+(head[i][2]?" s "+cls(c):""),c);tr.append(td)});t.append(tr)})}
table("bricks",[["Layer",""],["Component",""],["Specs",""],["Status","",1],["PRs",""],["Detail",""]],D.bricks.map(b=>[b.layer,b.component,b.specs,b.status,b.prs,b.detail]));
function draw(){const q=document.getElementById("q").value.toLowerCase(),s=document.getElementById("st").value;
 table("ts",[["TS",""],["Name",""],["Layer",""],["Version",""],["Requirements","n"],["Linked","n"],["%","n"],["Audited","n"],["Validated","n"],["Status","",1],["Validation",""]],
 D.rows.filter(r=>(!s||r.status==s)&&(!q||(r.ts+" "+r.name).toLowerCase().includes(q))).map(r=>[r.ts,r.name,r.layer,r.version,f(r.req),f(r.cov),r.pct.toFixed(1),f(r.aud),f(r.val),r.status,r.vstate]))}
document.getElementById("q").oninput=draw;document.getElementById("st").onchange=draw;draw();
</script></body></html>"""


def main(cov_path, outdir):
    import datetime
    import os
    cov = json.loads(Path(cov_path).read_text(encoding="utf-8"))
    vpath = Path(cov_path).with_name("validation.json")
    val = json.loads(vpath.read_text(encoding="utf-8")) if vpath.exists() else {}
    data = {"rows": build_rows(cov, val), "bricks": json.loads((HERE / "bricks.json").read_text(encoding="utf-8")),
            "sampled": val.get("total", {}).get("links_validated_by_sample", 0),
            "commit": os.environ.get("DASHBOARD_COMMIT", "unknown")[:7],
            "generated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")}
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    page = (PAGE.replace("__SUMMARY__", verification_summary(data["rows"]))
            .replace("__SANKEY__", sankey_svg(data["rows"]))
            .replace("__BRICKS__", brick_map(data["rows"]))
            .replace("__DATA__", blob))
    (out / "index.html").write_text(page, encoding="utf-8")
    print(len(data["rows"]), "specifications")


if __name__ == "__main__":
    main(*sys.argv[1:3])
