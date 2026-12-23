#!/usr/bin/env python3
"""Generate FiveGLean/TS24301/Codec/Tables.lean from the message tables of TS 24.301 clause 8.

Reads raw/24/24301/8.*.md (message content tables) and 9.8.md (message type values) and emits one
`MsgSpec` per message with its information elements (name, reference clause, presence, format,
length). The SERVICE REQUEST and the security protected message have no message type and are
written by hand in Codec/Message.lean. EMM TRANSPORT, which is not a standard L3 message either,
is left out.

Deterministic. Usage: python3 -I tools/gen_eps_nas_messages.py
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RAW = f'{ROOT}/raw/24/24301'
OUT = f'{ROOT}/FiveGLean/TS24301/Codec/Tables.lean'

DIRS = {'ue to network': 'ueToNetwork', 'network to ue': 'networkToUE', 'both': 'both'}


def clause_key(c):
    return [(0, int(p)) if p.isdigit() else (1, p) for p in c.split('.')]


def text_of(cell):
    return re.sub(r'\s+', ' ', re.sub(r'<[^>]+>', ' ', cell)).strip()


def quoted(x):
    return x.replace('\\', '\\\\').replace('"', '\\"')


def bounds(length):
    """The Length column: the whole IE in octets, `a-b`, `a-n` or `a`; 1/2 for half octets."""
    if '1/2' in length:
        return ('none', 'none')
    if m := re.match(r'^(\d+)-(\d+)$', length):
        return (f'some {m.group(1)}', f'some {m.group(2)}')
    if m := re.match(r'^(\d+)-[a-z]+$', length):
        return (f'some {m.group(1)}', 'none')
    if m := re.match(r'^(\d+)$', length):
        return (f'some {m.group(1)}', f'some {m.group(1)}')
    return ('none', 'none')


def identifier(name):
    words = re.findall(r'[A-Za-z0-9]+', name)
    s = ''.join(w[:1].upper() + w[1:].lower() for w in words)
    return s[:1].lower() + s[1:]


def message_types():
    """{(esm, name in lower case): value} of tables 9.8.1 and 9.8.2."""
    out, esm = {}, False
    for line in open(f'{RAW}/9.8.md'):
        if 'Table 9.8.2' in line and line.startswith('Table'):
            esm = True
        cells = [c.strip() for c in line.strip().strip('|').split('|')]
        if len(cells) >= 10 and all(c in ('0', '1') for c in cells[:8]):
            out[(esm, cells[9].lower())] = int(''.join(cells[:8]), 2)
    return out


def rows_of(text):
    rows = []
    table = text.split('<table', 1)[1].split('</table>', 1)[0]
    for r in re.findall(r'<tr[^>]*>(.*?)</tr>', table, re.S):
        cells = [text_of(c) for c in re.findall(r'<td[^>]*>(.*?)</td>', r, re.S)]
        if len(cells) == 7:  # a table, or one of its rows, with an empty column
            cells = cells[:6] if not cells[6] else [cells[0], cells[1] or cells[2], *cells[3:]]
        if len(cells) == 6:
            rows.append(cells)
    return rows


def shape(iei, fmt, length, where):
    n = re.match(r'^(\d+)', length)
    n = int(n.group(1)) if n else 1
    if iei.endswith('-'):
        return f'.tv1 0x{iei[:-1]}'
    i = f'0x{iei}' if iei else None
    if fmt == 'V':
        return '.v1' if '1/2' in length else f'.v3 {n}'
    if fmt in ('LV', 'LV-E'):
        return '.lv' if fmt == 'LV' else '.lve'
    if i and fmt == 'T':
        return f'.t2 {i}'
    if i and fmt == 'TV':
        return f'.tv3 {i} {n - 1}'
    if i and fmt in ('TLV', 'TLV-E'):
        return f'.tlv {i}' if fmt == 'TLV' else f'.tlve {i}'
    sys.exit(f'{where}: unknown format {fmt!r} with IEI {iei!r} and length {length!r}')


def main():
    types = message_types()
    files = sorted(glob.glob(f'{RAW}/8.[23].*.md'),
                   key=lambda p: clause_key(os.path.basename(p)[:-3]))
    messages, seen = [], set()
    for path in files:
        text = open(path).read()
        name = re.search(r'^Message type: (.+)$', text, re.M)
        if not name or '<table' not in text:
            continue
        name = name.group(1).strip().replace('\\', '')
        if name in ('SERVICE REQUEST', 'SECURITY PROTECTED NAS MESSAGE', 'EMM TRANSPORT'):
            continue
        clause = os.path.basename(path)[:-3]
        esm = clause.startswith('8.3.')
        value = types.get((esm, name.lower()))
        if value is None:
            sys.exit(f'{clause}: no message type for {name}')
        direction = re.search(r'^Direction: (.+)$', text, re.M).group(1).strip().lower()
        direction = DIRS.get(direction, 'both')
        imperative, optional, started = [], [], False
        for iei, ie, ref, presence, fmt, length in rows_of(text):
            if ref.startswith('Message type'):
                started = True
                continue
            if not started:
                continue
            refs = re.findall(r'\b(9\.[0-9]+(?:\.[0-9]+)*[A-Z]?)\b', ref)
            row = (iei.strip(), ie.replace('\\', ''), refs[-1] if refs else '', presence.strip(),
                   fmt.strip(), length.strip())
            (optional if row[0] else imperative).append(row)
        if not started:
            sys.exit(f'{clause}: no message type row')
        ident = identifier(name)
        if ident in seen:
            ident += {'ueToNetwork': 'FromUe', 'networkToUE': 'ToUe'}[direction]
        seen.add(ident)
        messages.append((ident, name, clause, esm, value, direction, imperative, optional))

    lines = [
        '/-', 'Copyright (c) 2026 5G-Lean contributors. All rights reserved.', '-/',
        'import FiveGLean.TS24501.Msg.Spec', '',
        '/-!', '# TS 24.301 clause 8: message content tables (GENERATED)', '',
        'Generated by `tools/gen_eps_nas_messages.py` from the message tables of clause 8 and the',
        'message type values of clause 9.8. Do not edit by hand.', '-/', '',
        'namespace FiveGLean.TS24301.Codec', '',
        'open FiveGLean.TS24007', 'open FiveGLean.TS24501.Msg (MsgSpec IESpec)', '',
    ]
    for ident, name, clause, esm, value, direction, imperative, optional in messages:
        lines += [f'/-- {name} (clause {clause}). -/', f'def {ident} : MsgSpec where',
                  f'  name := "{quoted(name)}"', f'  clause := "{clause}"',
                  f'  proto := .{"esm" if esm else "emm"}', f'  direction := .{direction}',
                  f'  messageType := 0x{value:02X}']
        for field, rows in (('imperative', imperative), ('nonImperative', optional)):
            entries = []
            for iei, ie, ref, presence, fmt, length in rows:
                where = f'{clause} {ie}'
                if presence not in ('M', 'C', 'O'):
                    sys.exit(f'{where}: presence {presence!r}')
                lo, hi = bounds(length)
                entries.append(
                    f'    {{ name := "{quoted(ie)}", refClause := "{ref}", presence := .{presence},\n'
                    f'      shape := {shape(iei, fmt, length, where)}, lenMin := {lo}, '
                    f'lenMax := {hi} }}')
            lines.append(f'  {field} := [' + (']' if not entries else ''))
            if entries:
                lines.append(',\n'.join(entries) + ' ]')
        lines.append('')
    lines += ['/-- Every message of clause 8 that has a message type. -/',
              'def messages : List MsgSpec := [']
    idents = [m[0] for m in messages]
    lines.append(',\n'.join('  ' + ', '.join(idents[i:i + 3]) for i in range(0, len(idents), 3))
                 + ' ]')
    lines += ['', 'end FiveGLean.TS24301.Codec', '']
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, 'w').write('\n'.join(lines))
    print(f'gen_eps_nas_messages: {len(messages)} messages')


if __name__ == '__main__':
    main()
