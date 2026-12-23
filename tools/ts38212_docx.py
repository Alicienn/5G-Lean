"""Reader of the tables of a .docx specification, equations included (standard library only).

Equations are read from their source: the OMML of the document, and the MTEF stream ("Equation
Native") of the MathType and Equation Editor OLE objects. Nothing goes through pandoc or
LibreOffice, so the reading is independent of tools/convert_specs.py and of the generators.
An equation is written back as linear text: ``_{}``, ``^{}``, ``frac{a}{b}``, ``mat{a&b}``,
``sum{low}{high}{body}``, fences as their characters.
"""
import io
import re
import struct
import unicodedata
import zipfile
import xml.etree.ElementTree as ET


# ------------------------------------------------------------ MTEF (versions 3 and 5)


class P:
    def __init__(s,d): s.d=d; s.i=0
    def b(s):
        v=s.d[s.i]; s.i+=1; return v
    def u16(s):
        v=struct.unpack_from('<H',s.d,s.i)[0]; s.i+=2; return v
    def z(s):
        j=s.d.index(0,s.i); v=s.d[s.i:j]; s.i=j+1; return v
    def nudge(s):
        dx,dy=s.b(),s.b()
        if dx==128 and dy==128: s.i+=4

def size(p):
    t=p.b()
    if t==101: p.i+=2
    elif t==100: p.i+=3
    else: p.i+=1

def ruler(p):
    n=p.b(); p.i+=3*n

def objects3(p):
    out=[]
    while p.i<len(p.d):
        tag=p.b(); t,o=tag&15,tag>>4
        if t==0: return out
        if t in (1,2,3,4,5,6) and o&8: p.nudge()
        if t==1:
            if o&4: p.i+=2
            if o&2:
                assert p.b()&15==7; ruler(p)
            out.append(('line',[] if o&1 else objects3(p)))
        elif t==2:
            face=p.b(); ch=p.u16(); emb=objects3(p) if o&2 else []
            out.append(('char',chr(ch),face-128,emb))
        elif t==3:
            sel,var,opt=p.b(),p.b(),p.b()
            out.append(('tmpl',sel,var,opt,objects3(p)))
        elif t==4:
            p.i+=2
            if o&2:
                assert p.b()&15==7; ruler(p)
            out.append(('pile',objects3(p)))
        elif t==5:
            p.i+=3; r,c=p.b(),p.b(); p.i+=(2*(r+1)+7)//8+(2*(c+1)+7)//8
            out.append(('matrix',r,c,objects3(p)))
        elif t==6: out.append(('embell',p.b()))
        elif t==7: ruler(p)
        elif t==8:
            p.i+=2; p.z()
        elif t==9: size(p)
        elif t in (10,11,12,13,14): pass
        else: raise ValueError('rec %d'%t)
    return out

def nibbles(p,count):
    # arrays of dimensions: unit nibble, digits, terminated by 0xF
    done=0; 
    while done<count:
        v=p.b()
        for x in (v>>4,v&15):
            if done>=count: break
            if x==15: done+=1
    
def objects5(p):
    out=[]
    while p.i<len(p.d):
        t=p.b()
        if t==0: return out
        if t==1:
            o=p.b()
            if o&8: p.nudge()
            if o&4: p.i+=2
            if o&2:
                assert p.b()==7; ruler(p)
            out.append(('line',[] if o&1 else objects5(p)))
        elif t==2:
            o=p.b()
            if o&8: p.nudge()
            face=p.b()-128; ch=None
            if not o&0x20: ch=p.u16()
            if o&0x04: p.i+=1
            if o&0x10: p.i+=2
            emb=objects5(p) if o&1 else []
            out.append(('char',chr(ch) if ch is not None else '?',face,emb))
        elif t==3:
            o=p.b()
            if o&8: p.nudge()
            sel=p.b(); var=p.b()
            if var&0x80: var=(var&0x7f)|(p.b()<<7)
            opt=p.b()
            out.append(('tmpl',sel,var,opt,objects5(p)))
        elif t==4:
            o=p.b()
            if o&8: p.nudge()
            p.i+=2
            if o&2:
                assert p.b()==7; ruler(p)
            out.append(('pile',objects5(p)))
        elif t==5:
            o=p.b()
            if o&8: p.nudge()
            p.i+=3; r,c=p.b(),p.b(); p.i+=(2*(r+1)+7)//8+(2*(c+1)+7)//8
            out.append(('matrix',r,c,objects5(p)))
        elif t==6:
            o=p.b()
            if o&8: p.nudge()
            out.append(('embell',p.b()))
        elif t==7: ruler(p)
        elif t==8: p.i+=2
        elif t==9: size(p)
        elif t in (10,11,12,13,14): pass
        elif t==15: p.i+=1
        elif t==16:
            o=p.b(); p.i+=2*(4 if o&1 else 3)
            if o&4: p.z()
        elif t==17: p.b(); p.z()
        elif t==18:
            p.b()
            for _ in range(2):   # sizes, spaces: nibble-coded dimensions
                n=p.b(); done=0
                while done<n:
                    v=p.b()
                    for x in (v>>4,v&15):
                        if x==15 and done<n: done+=1
            n=p.b()
            for _ in range(n):
                if p.b()!=0: p.i+=1
        elif t==19: p.z()
        else: raise ValueError('rec %d at %d'%(t,p.i))
    return out

def parse_mtef(native):
    hdr=struct.unpack_from('<H',native,0)[0]
    total=struct.unpack_from('<I',native,8)[0]
    m=native[hdr:hdr+total]
    p=P(m); ver=p.b(); p.i+=4
    if ver==3: tree=objects3(p)
    elif ver==5:
        p.z(); p.b(); tree=objects5(p)
    else: raise ValueError('mtef %d'%ver)
    return ver,tree,len(m)-p.i


# ------------------------------------------------------------ OLE container, OMML, tables

W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
M = '{http://schemas.openxmlformats.org/officeDocument/2006/math}'
R = '{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
O = '{urn:schemas-microsoft-com:office:office}'


def cfb_stream(data, want):
    ss = 1 << struct.unpack_from('<H', data, 30)[0]
    mss = 1 << struct.unpack_from('<H', data, 32)[0]
    dirstart = struct.unpack_from('<I', data, 48)[0]
    cutoff = struct.unpack_from('<I', data, 56)[0]
    minifat_start = struct.unpack_from('<I', data, 60)[0]
    difat = [x for x in struct.unpack_from('<109I', data, 76) if x < 0xFFFFFFFA]
    sec = lambda i: data[ss * (i + 1):ss * (i + 2)]
    fat = []
    for i in difat:
        fat += struct.unpack('<%dI' % (ss // 4), sec(i))

    def chain(s, f):
        while s < 0xFFFFFFFA:
            yield s
            s = f[s]
    read = lambda s: b''.join(sec(i) for i in chain(s, fat))
    dirs = read(dirstart)
    entries = []
    for o in range(0, len(dirs), 128):
        e = dirs[o:o + 128]
        n = struct.unpack_from('<H', e, 64)[0]
        entries.append((e[:max(n - 2, 0)].decode('utf-16le'), struct.unpack_from('<I', e, 116)[0],
                        struct.unpack_from('<I', e, 120)[0]))
    mini = read(entries[0][1])
    b = read(minifat_start) if minifat_start < 0xFFFFFFFA else b''
    mf = struct.unpack('<%dI' % (len(b) // 4), b)
    for name, start, size in entries:
        if name == want:
            if size < cutoff:
                return b''.join(mini[mss * i:mss * (i + 1)] for i in chain(start, mf))[:size]
            return read(start)[:size]
    return None


FENCES = {1: ('(', ')'), 2: ('{', '}'), 3: ('[', ']'), 4: ('|', '|'), 6: ('⌊', '⌋'), 7: ('⌈', '⌉'), 0: ('⟨', '⟩')}


def from_mtef(ver, tree):
    out = []
    for x in tree:
        k = x[0]
        if k == 'char':
            if x[1] not in '\ueb04\ueb02\ueb05\ueb01':
                out.append(x[1])
        elif k == 'line':
            out.append(from_mtef(ver, x[1]))
        elif k == 'pile':
            out.append(' ; '.join(from_mtef(ver, [y]) for y in x[1]))
        elif k == 'matrix':
            cells = [from_mtef(ver, [y]) for y in x[3] if y[0] == 'line']
            out.append('mat{' + '&'.join(cells) + '}')
        elif k == 'tmpl':
            sel, var = x[1], x[2]
            slots = [from_mtef(ver, y[1]) for y in x[4] if y[0] == 'line']
            if sel in FENCES:
                a, b = FENCES[sel]
                out.append(a + ''.join(slots) + b)
            elif (ver == 3 and sel == 15) or (ver == 5 and sel in (27, 28, 29)):
                sub, sup = (slots + ['', ''])[:2]
                if sub:
                    out.append('_{' + sub + '}')
                if sup:
                    out.append('^{' + sup + '}')
            elif (ver == 3 and sel == 14) or (ver == 5 and sel == 11):
                out.append('frac{' + slots[0] + '}{' + slots[1] + '}')
            elif (ver == 3 and sel == 29) or (ver == 5 and sel == 16):
                body, lo, hi = (slots + ['', '', ''])[:3]
                out.append('sum{' + lo + '}{' + hi + '}{' + body + '}')
            else:
                out.append('T%d.%d[' % (sel, var) + '|'.join(slots) + ']')
    return ''.join(out)


def mval(el, path):
    x = el.find(path)
    return None if x is None else x.get(M + 'val', '')


def from_omml(el):
    tag = el.tag
    kids = lambda name: ''.join(from_omml(c) for e in el.findall(M + name) for c in e)
    if tag == M + 't' or tag == W + 't':
        return el.text or ''
    if tag in (M + 'rPr', M + 'ctrlPr', W + 'rPr', M + 'fPr', M + 'sSubPr', M + 'sSupPr', W + 'del', W + 'instrText'):
        return ''
    if tag == M + 'sSub':
        return kids('e') + '_{' + kids('sub') + '}'
    if tag == M + 'sSup':
        return kids('e') + '^{' + kids('sup') + '}'
    if tag == M + 'sSubSup':
        return kids('e') + '_{' + kids('sub') + '}^{' + kids('sup') + '}'
    if tag == M + 'sPre':
        return '_{' + kids('sub') + '}^{' + kids('sup') + '}' + kids('e')
    if tag == M + 'd':
        a = mval(el, f'{M}dPr/{M}begChr')
        b = mval(el, f'{M}dPr/{M}endChr')
        sep = mval(el, f'{M}dPr/{M}sepChr')
        parts = [''.join(from_omml(c) for c in e) for e in el.findall(M + 'e')]
        return ('(' if a is None else a) + ('|' if sep is None else sep).join(parts) + (')' if b is None else b)
    if tag == M + 'f':
        nobar = mval(el, f'{M}fPr/{M}type') == 'noBar'
        if nobar:
            return 'mat{' + kids('num') + '&' + kids('den') + '}'
        return 'frac{' + kids('num') + '}{' + kids('den') + '}'
    if tag == M + 'nary':
        chr_ = mval(el, f'{M}naryPr/{M}chr')
        name = 'sum' if chr_ == '∑' else 'nary' + str(chr_)
        return name + '{' + kids('sub') + '}{' + kids('sup') + '}{' + kids('e') + '}'
    if tag == M + 'm':
        cells = [''.join(from_omml(c) for c in e) for mr in el.findall(M + 'mr') for e in mr.findall(M + 'e')]
        return 'mat{' + '&'.join(cells) + '}'
    if tag == M + 'eqArr':
        cells = [''.join(from_omml(c) for c in e) for e in el.findall(M + 'e')]
        return 'mat{' + '&'.join(cells) + '}'
    if tag == M + 'limLow':
        return kids('e') + '_{' + kids('lim') + '}'
    if tag == M + 'rad':
        return 'sqrt{' + kids('e') + '}'
    return ''.join(from_omml(c) for c in el)


class Docx:
    def __init__(self, data):
        z = zipfile.ZipFile(io.BytesIO(data))
        self.z = z
        rels = ET.fromstring(z.read('word/_rels/document.xml.rels'))
        self.rels = {r.get('Id'): r.get('Target') for r in rels}
        self.body = ET.fromstring(z.read('word/document.xml')).find(W + 'body')

    def equation(self, obj):
        ole = obj.find('.//' + O + 'OLEObject')
        if ole is None:
            return '⟨object⟩'
        data = self.z.read('word/' + self.rels[ole.get(R + 'id')])
        native = cfb_stream(data, 'Equation Native')
        if native is None:
            return '⟨object⟩'
        ver, tree, _ = parse_mtef(native)
        return from_mtef(ver, tree)

    def run(self, r):
        align = r.find(f'{W}rPr/{W}vertAlign')
        align = None if align is None else align.get(W + 'val')
        out = []
        for c in r:
            if c.tag == W + 't':
                out.append(c.text or '')
            elif c.tag in (W + 'tab', W + 'br', W + 'cr'):
                out.append(' ')
            elif c.tag == W + 'noBreakHyphen':
                out.append('-')
            elif c.tag == W + 'object':
                out.append(self.equation(c))
            elif c.tag == W + 'sym':
                out.append('⟨sym %s⟩' % c.get(W + 'char'))
        text = ''.join(out)
        if text.strip() and align == 'subscript':
            return '_{' + text + '}'
        if text.strip() and align == 'superscript':
            return '^{' + text + '}'
        return text

    def para(self, p):
        out = []

        def walk(el):
            for c in el:
                if c.tag == W + 'r':
                    out.append(self.run(c))
                elif c.tag in (M + 'oMath', M + 'oMathPara'):
                    out.append(from_omml(c))
                elif c.tag not in (W + 'pPr', W + 'del'):
                    walk(c)
        walk(p)
        return clean(''.join(out))

    def tables(self):
        """{caption number: (title, cells)}; a cell is (row, col, rowspan, colspan, [paragraphs])."""
        out, caption = {}, None
        for el in self.body:
            if el.tag == W + 'p':
                t = self.para(el)
                m = re.match(r'Table\s*([0-9][0-9A-Za-z.]*-[0-9A-Za-z-]+)\s*:?(.*)', t)
                if m:
                    caption = (m[1], m[2].strip())
                elif t:
                    caption = None if not re.match(r'\(', t) else caption
            elif el.tag == W + 'tbl':
                if caption:
                    out.setdefault(caption[0], []).append((caption[1], self.grid(el)))
                caption = None
        return out

    def grid(self, tbl):
        cells, above = [], {}
        for r, tr in enumerate(tbl.findall(W + 'tr')):
            before = tr.find(f'{W}trPr/{W}gridBefore')
            col = 0 if before is None else int(before.get(W + 'val'))
            for tc in tr.findall(W + 'tc'):
                span = tc.find(f'{W}tcPr/{W}gridSpan')
                span = 1 if span is None else int(span.get(W + 'val'))
                merge = tc.find(f'{W}tcPr/{W}vMerge')
                if merge is not None and merge.get(W + 'val', 'continue') == 'continue' and col in above:
                    above[col][2] += 1
                else:
                    cell = [r, col, 1, span, [x for x in (self.para(p) for p in tc.iter(W + 'p')) if x]]
                    cells.append(cell)
                    above[col] = cell
                col += span
        return cells


def clean(s):
    s = unicodedata.normalize('NFKC', s)
    for a, b in (('−', '-'), ('–', '-'), ('‑', '-'), ('‒', '-'), ('\u200b', ''), ('\xa0', ' '), ('⋅', '*'), ('·', '*'),
                 ('×', '*'), ('∙', '*'), ('•', '*'), ('\u2061', ''), ('\u2062', ''), ('\ufeff', '')):
        s = s.replace(a, b)
    return re.sub(r'\s+', ' ', s).strip()
