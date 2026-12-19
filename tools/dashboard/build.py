#!/usr/bin/env python3
"""Build the static progress dashboard.

Usage: python3 -I tools/dashboard/build.py build/coverage.json site
Reads  : coverage.json (tools/coverage.py output), specs/specs.lock,
         specs/scope_summary.csv, tools/dashboard/{bricks,names}.json
Writes : <outdir>/index.html (self-contained, no external requests)
"""
import csv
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
        return "Merged"
    return "In progress" if cov > 0 else "Not started"


def build_rows(cov):
    lock = {e["ts"]: e for e in json.loads((ROOT / "specs/specs.lock").read_text(encoding="utf-8"))}
    summ = {}
    sp = ROOT / "specs/scope_summary.csv"
    if sp.exists():
        summ = {r["ts"]: r for r in csv.DictReader(sp.open(encoding="utf-8"))}
    names = json.loads((HERE / "names.json").read_text(encoding="utf-8"))
    per = cov.get("per_ts", {})
    rows = []
    for ts, e in lock.items():
        order, layer = LAYERS.get(e.get("wave", "")[:2], OTHER)
        if e.get("wave", "")[:3] == "J11":
            order, layer = OTHER
        sm = summ.get(ts, {})
        v = per.get(ts, {})
        req = v.get("requirements", int(sm.get("requirements") or 0))
        c = v.get("covered", 0)
        name = names.get(ts) or ("5GC service API (SBI)" if ts.startswith("29.5") else sm.get("official_title", ""))
        rows.append({"ts": ts, "name": name, "layer": layer, "order": order, "version": e.get("version", ""),
                     "req": req, "cov": c, "pct": round(100 * c / req, 1) if req else 0.0,
                     "status": status(req, c)})
    rows.sort(key=lambda r: (r["order"], r["ts"]))
    return rows


PAGE = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>5G-Lean progress</title>
<style>
:root{color-scheme:light dark;--bg:light-dark(#f4f5f6,#141517);--card:light-dark(#fff,#1d1f22);--ink:light-dark(#111,#eee);--mut:light-dark(#555,#aaa);--line:light-dark(#d4d6da,#2c2f33);--m:#1a7f37;--w:#b35900;--n:#888}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,sans-serif}
main{max-width:1200px;margin:auto;padding:24px 16px 48px}h1{margin:0 0 4px}h2{margin:28px 0 8px;font-size:18px}
.mut{color:var(--mut)}.bar{height:14px;border-radius:7px;background:var(--line);overflow:hidden;margin:6px 0}
.bar i{display:block;height:100%;background:var(--m)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:12px}
.card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:12px}
table{width:100%;border-collapse:collapse;background:var(--card);border:1px solid var(--line);border-radius:10px;overflow:hidden}
th,td{padding:6px 10px;text-align:left;border-bottom:1px solid var(--line);vertical-align:top}th{font-size:13px;color:var(--mut)}
td.n,th.n{text-align:right;font-variant-numeric:tabular-nums}
.s{font-weight:600}.Merged{color:var(--m)}.In{color:var(--w)}.Not{color:var(--n)}
input,select{padding:6px;border:1px solid var(--line);border-radius:6px;background:var(--card);color:var(--ink);margin-right:8px}
.wrap{overflow-x:auto}
</style></head><body><main>
<h1>5G-Lean progress</h1>
<div class="mut" id="meta"></div>
<h2>Overall</h2><div id="overall"></div>
<h2>Layers</h2><div class="grid" id="layers"></div>
<h2>Components</h2><div class="wrap"><table id="bricks"></table></div>
<h2>Specifications</h2>
<div><input id="q" placeholder="Filter (TS number or name)"><select id="st"><option value="">All statuses</option><option>Merged</option><option>In progress</option><option>Not started</option></select></div>
<div class="wrap" style="margin-top:8px"><table id="ts"></table></div>
</main>
<script>
const D=__DATA__;
const E=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!==undefined)e.textContent=x;return e};
const cls=s=>s.split(" ")[0];
const f=n=>n.toLocaleString("en-US");
document.getElementById("meta").textContent="Commit "+D.commit+" · generated "+D.generated;
function bar(p){const b=E("div","bar"),i=E("i");i.style.width=Math.min(100,p)+"%";b.append(i);return b}
const tot=D.rows.reduce((a,r)=>[a[0]+r.req,a[1]+r.cov],[0,0]);
const o=document.getElementById("overall");
o.append(E("div","",f(tot[1])+" of "+f(tot[0])+" requirements linked to Lean declarations ("+(100*tot[1]/tot[0]).toFixed(2)+" %)"),bar(100*tot[1]/tot[0]));
const cnt={};D.rows.forEach(r=>cnt[r.status]=(cnt[r.status]||0)+1);
o.append(E("div","mut",D.rows.length+" specifications: "+["Merged","In progress","Not started"].map(s=>(cnt[s]||0)+" "+s.toLowerCase()).join(", ")));
const L={};D.rows.forEach(r=>{const l=L[r.layer]||(L[r.layer]={o:r.order,req:0,cov:0,n:0});l.req+=r.req;l.cov+=r.cov;l.n++});
const lg=document.getElementById("layers");
Object.entries(L).sort((a,b)=>a[1].o-b[1].o).forEach(([k,l])=>{const c=E("div","card");c.append(E("b","",k),bar(l.req?100*l.cov/l.req:0),E("div","mut",f(l.cov)+" / "+f(l.req)+" requirements · "+l.n+" TS"));lg.append(c)});
function table(id,head,rows){const t=document.getElementById(id);t.replaceChildren();const h=E("tr");head.forEach(x=>h.append(E("th",x[1],x[0])));t.append(h);
 rows.forEach(r=>{const tr=E("tr");r.forEach((c,i)=>{const td=E("td",head[i][1]+(head[i][2]?" s "+cls(c):""),c);tr.append(td)});t.append(tr)})}
table("bricks",[["Layer",""],["Component",""],["Specs",""],["Status","",1],["PRs",""],["Detail",""]],D.bricks.map(b=>[b.layer,b.component,b.specs,b.status,b.prs,b.detail]));
function draw(){const q=document.getElementById("q").value.toLowerCase(),s=document.getElementById("st").value;
 table("ts",[["TS",""],["Name",""],["Layer",""],["Version",""],["Requirements","n"],["Linked","n"],["%","n"],["Status","",1]],
 D.rows.filter(r=>(!s||r.status==s)&&(!q||(r.ts+" "+r.name).toLowerCase().includes(q))).map(r=>[r.ts,r.name,r.layer,r.version,f(r.req),f(r.cov),r.pct.toFixed(1),r.status]))}
document.getElementById("q").oninput=draw;document.getElementById("st").onchange=draw;draw();
</script></body></html>"""


def main(cov_path, outdir):
    import datetime
    import os
    cov = json.loads(Path(cov_path).read_text(encoding="utf-8"))
    data = {"rows": build_rows(cov), "bricks": json.loads((HERE / "bricks.json").read_text(encoding="utf-8")),
            "commit": os.environ.get("DASHBOARD_COMMIT", "unknown")[:7],
            "generated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")}
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    out = Path(outdir)
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(PAGE.replace("__DATA__", blob), encoding="utf-8")
    print(len(data["rows"]), "specifications")


if __name__ == "__main__":
    main(*sys.argv[1:3])
