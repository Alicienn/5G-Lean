#!/usr/bin/env python3
"""Generate FiveGLean/TS24501/Msg/Tables.lean from the 24.501 clause 8 tables.

Reads raw/24/24501/8.{2,3}.<n>.1.md (message content tables) and 9.7.md
(message type values), and emits one `MsgSpec` per message with its IEs
(IEI, name, reference clause, presence, format, length) and the requirement
IDs of the sentences of the message clause listed in `PERMISSIONS`.
Deterministic. Usage: python3 -I tools/gen_nas_messages.py
"""
import json, re, glob, os, sys

RAW = 'raw/24/24501'
OUT = 'FiveGLean/TS24501/Msg/Tables.lean'

DIRS = {'ue to network': 'ueToNetwork', 'network to ue': 'networkToUE', 'both': 'both',
        'amf to ue': 'networkToUE', 'ue to amf': 'ueToNetwork'}

# A table row states the IE, its direction and that it is optional, nothing else.
# Only the sentences that say no more than that are linked; a sentence with a presence
# condition or with a statement about the content of the IE is not.
PERMISSIONS = {
    "REQ-24501-8.2.6.10-001", "REQ-24501-8.2.7.15-001", "REQ-24501-8.2.7.18-001",
    "REQ-24501-8.2.7.19-001", "REQ-24501-8.2.7.2-001", "REQ-24501-8.2.7.20-001",
    "REQ-24501-8.2.7.21-001", "REQ-24501-8.2.7.3-001", "REQ-24501-8.2.7.4-001",
    "REQ-24501-8.2.7.43-001", "REQ-24501-8.2.7.44-001", "REQ-24501-8.2.7.45-001",
    "REQ-24501-8.2.7.46-001", "REQ-24501-8.2.7.56-001", "REQ-24501-8.2.7.57-001",
    "REQ-24501-8.2.7.60-001", "REQ-24501-8.2.7.61-001", "REQ-24501-8.2.7.64-001",
    "REQ-24501-8.2.7.8-001", "REQ-24501-8.2.8.2-001", "REQ-24501-8.2.9.8-001",
    "REQ-24501-8.2.14.4-001", "REQ-24501-8.2.14.7-001", "REQ-24501-8.2.17.7-001",
    "REQ-24501-8.2.18.7-001", "REQ-24501-8.2.19.10-001", "REQ-24501-8.2.19.11-001",
    "REQ-24501-8.2.19.19-001", "REQ-24501-8.2.19.28-001", "REQ-24501-8.2.19.29-001",
    "REQ-24501-8.2.19.3-001", "REQ-24501-8.2.19.30-001", "REQ-24501-8.2.19.39-001",
    "REQ-24501-8.2.19.4-001", "REQ-24501-8.2.19.40-001", "REQ-24501-8.2.19.41-001",
    "REQ-24501-8.2.19.42-001", "REQ-24501-8.2.19.43-001", "REQ-24501-8.2.19.44-001",
    "REQ-24501-8.2.19.45-001", "REQ-24501-8.2.19.48-001", "REQ-24501-8.2.19.6-001",
    "REQ-24501-8.2.19.7-001", "REQ-24501-8.2.19.8-001", "REQ-24501-8.2.19.9-001",
    "REQ-24501-8.3.14.2-001",
}

def clause_key(c):
    return [(0, int(p)) if p.isdigit() else (1, p) for p in re.split(r'[.]', c)]

def reqs_by_clause():
    d = json.load(open('build/requirements.json'))
    m = {}
    for r in d:
        if not r['id'].startswith('REQ-24501-'):
            continue
        m.setdefault(r['clause'], []).append(r['id'])
    return m

def text(c):
    return re.sub(r'\s+', ' ', re.sub(r'<[^>]+>', ' ', c)).strip()

def msg_types():
    f = open(f'{RAW}/9.7.md').read()
    mm, sm = {}, {}
    cur = mm
    for row in re.findall(r'<tr[^>]*>(.*?)</tr>', f, re.S):
        cells = [text(c).replace('\\', '') for c in re.findall(r'<td[^>]*>(.*?)</td>', row, re.S)]
        if any('5GS session management messages' in c for c in cells):
            cur = sm
        if len(cells) >= 10 and all(c in ('0', '1') for c in cells[:8]):
            v = int(''.join(cells[:8]), 2)
            name = cells[9]
            cl = re.search(r'clause\s+(8\.[0-9.]+[0-9A-Z])\)?', name)
            cur[cl.group(1) if cl else re.sub(r'\s+', ' ', name).lower()] = v
    return mm, sm

def q(x):
    return x.replace('\\', '\\\\').replace('"', '\\"')

def lenb(ln):
    # Length column of the table: whole IE in octets, `a-b`, `a-n`, `n` or `a`; 1/2 for half octets.
    ln = ln.strip()
    if '1/2' in ln:
        return ('none', 'none')
    m = re.match(r'^(\d+)-(\d+)$', ln)
    if m: return (f'some {m.group(1)}', f'some {m.group(2)}')
    m = re.match(r'^(\d+)-[a-z]+$', ln)
    if m: return (f'some {m.group(1)}', 'none')
    m = re.match(r'^(\d+)$', ln)
    if m: return (f'some {m.group(1)}', f'some {m.group(1)}')
    return ('none', 'none')

def lean_ident(name):
    name = name.replace('5GMM', 'FiveGMM').replace('5GSM', 'FiveGSM')
    w = re.findall(r'[A-Za-z0-9]+', name)
    s = ''.join(x[:1].upper() + x[1:].lower() for x in w)
    s = s[:1].lower() + s[1:]
    return '_' + s if s[0].isdigit() else s

def main():
    reqs = reqs_by_clause()
    mmt, smt = msg_types()
    # The clause of a message is taken from the caption of its table: the converted file name can
    # differ (the specification numbers the clause of SECURITY MODE REJECT 8.6.27.1).
    def message_clause(p):
        cap = re.search(r'Table\s+(8\.[23]\.[0-9]+)\.1\.1:\s+[A-Z0-9 ]+?\s+message\s+content', open(p).read())
        return cap.group(1) + '.1' if cap else os.path.basename(p)[:-3]
    files = sorted(glob.glob(f'{RAW}/8.*.1.md'), key=lambda p: clause_key(message_clause(p)))
    out = []
    seen = {}
    anomalies = []
    for p in files:
        base = message_clause(p)
        mclause = base[:-2]
        if mclause.count('.') != 2 or not mclause.startswith(('8.2.', '8.3.')):
            continue
        f = open(p).read()
        mn = re.search(r'Message type: (.+)', f)
        if not mn:
            continue
        name = mn.group(1).strip()
        dr = re.search(r'Direction: (.+)', f)
        direction = dr.group(1).strip() if dr else '?'
        tbl = f.split('<table', 1)[1] if '<table' in f else ''
        rows = []
        for r in re.findall(r'<tr[^>]*>(.*?)</tr>', tbl, re.S):
            cells = [text(c) for c in re.findall(r'<td[^>]*>(.*?)</td>', r, re.S)]
            if len(cells) == 6:
                rows.append(cells)
        proto = '5GMM' if mclause.startswith('8.2') else '5GSM'
        mtv = (mmt if proto == '5GMM' else smt)
        v = mtv.get(mclause)
        if v is None:
            v = mtv.get(name.lower())
        if v is None:
            anomalies.append(f'no message type for {mclause} {name}')
            continue
        imp, non = [], []
        started = False
        for iei, ie, ref, pres, fmt, ln in rows:
            if 'message identity' in ie.lower() or ref.startswith('Message type'):
                started = True
                continue
            if not started:
                continue
            rc = re.findall(r'\b(9\.[0-9]+(?:\.[0-9]+)*[A-Z]?)\b', ref)
            rclause = rc[-1] if rc else ''
            fmt = fmt.strip()
            rec = (iei.strip(), ie, rclause, pres.strip(), fmt, ln.strip())
            (non if iei.strip() else imp).append(rec)
        ident = lean_ident(name)
        if ident in seen:
            ident += 'C' + mclause.replace('.', '_')
        seen[ident] = 1
        out.append((ident, name, mclause, proto, direction, v, imp, non))

    def shape(iei, fmt, ln):
        n = re.match(r'^(\d+)', ln)
        n = int(n.group(1)) if n else 1
        if iei.endswith('-'):
            return f'.tv1 0x{iei[:-1]}'
        i = f'0x{iei}' if iei else None
        if fmt == 'V':
            return '.v1' if '1/2' in ln else f'.v3 {n}'
        if fmt == 'LV': return '.lv'
        if fmt == 'LV-E': return '.lve'
        if fmt == 'T': return f'.t2 {i}'
        if fmt == 'TV': return f'.tv3 {i} {n - 1}'
        if fmt == 'TLV': return f'.tlv {i}'
        if fmt == 'TLV-E': return f'.tlve {i}'
        anomalies.append(f'unknown format {fmt!r} {iei!r} {ln!r}')
        return '.v1'

    L = []
    L.append('/-')
    L.append('Copyright (c) 2026 5G-Lean contributors. All rights reserved.')
    L.append('-/')
    L.append('import FiveGLean.TS24501.Msg.Spec')
    L.append('')
    L.append('/-!')
    L.append('# TS 24.501 clause 8: message content tables (GENERATED)')
    L.append('')
    L.append('Generated by `tools/gen_nas_messages.py` from the message tables of clause 8')
    L.append('and the message type values of clause 9.7. Do not edit by hand.')
    L.append('-/')
    L.append('')
    L.append('namespace FiveGLean.TS24501.Msg')
    L.append('')
    L.append('open FiveGLean.TS24007')
    L.append('')
    allnames = []
    for ident, name, mclause, proto, direction, v, imp, non in out:
        ids = list(reqs.get(mclause, []))
        for sub in sorted(c for c in reqs if c.startswith(mclause + '.')):
            ids += reqs[sub]
        ids = sorted(set(ids) & PERMISSIONS)
        L.append(f'/-- {name} (clause {mclause}). -/')
        if ids:
            L.append('@[req ' + ' '.join(f'"{i}"' for i in ids) + ']')
        L.append(f'def {ident} : MsgSpec where')
        L.append(f'  name := "{q(name)}"')
        L.append(f'  clause := "{mclause}"')
        L.append(f'  proto := .{"fiveGMM" if proto == "5GMM" else "fiveGSM"}')
        dirm = DIRS.get(direction.lower(), 'both')
        if direction.lower() not in DIRS:
            anomalies.append(f'direction {direction!r} for {mclause}')
        L.append(f'  direction := .{dirm}')
        L.append(f'  messageType := 0x{v:02X}')
        def ies(lst):
            if not lst:
                return '[]'
            s = '[\n'
            for iei, ie, rc, pres, fmt, ln in lst:
                s += (f'    {{ name := "{q(ie)}", refClause := "{rc}", presence := .{pres if pres in ("M","C","O") else "O"}, '
                      f'shape := {shape(iei, fmt, ln)}, lenMin := {lenb(ln)[0]}, lenMax := {lenb(ln)[1]} }},\n')
            return s + '  ]'
        L.append(f'  imperative := {ies(imp)}')
        L.append(f'  nonImperative := {ies(non)}')
        L.append('')
        allnames.append(ident)
    L.append('/-- Every 5GS NAS message of clause 8, in clause order. -/')
    L.append('def allMessages : List MsgSpec := [')
    L.append(',\n'.join('  ' + n for n in allnames))
    L.append(']')
    L.append('')
    L.append('end FiveGLean.TS24501.Msg')
    open(OUT, 'w').write('\n'.join(L) + '\n')
    print(f'{len(out)} messages; anomalies:', *anomalies, sep='\n  ')

main()
