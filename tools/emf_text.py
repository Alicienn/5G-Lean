"""Print the text of the EMF figures of a 3GPP docx, row by row.

pandoc drops images, but most PDU-format figures of the 3GPP layer-2
specifications (TS 38.321, 38.322, 38.323, 37.324, 38.340) are EMF drawings
whose labels are EMR_EXTTEXTOUTW records. This tool prints, for every EMF in
the docx (in document order), the text strings grouped by vertical position,
which is enough to recover the bit layout of a header ("Oct 1: D/C | R | R |
R | PDCP SN").

Usage: python3 -I tools/emf_text.py path/to/spec.docx [figure-substring]

Standard library only. Output is copyrighted figure content: print it, never
commit it.
"""

import collections
import re
import struct
import sys
import zipfile

EMR_EXTTEXTOUTW = 84


def emf_texts(data: bytes):
    """Yield (y, x, text) for every EMR_EXTTEXTOUTW record."""
    i = 0
    while i + 8 <= len(data):
        rtype, size = struct.unpack_from("<II", data, i)
        if size < 8:
            break
        if rtype == EMR_EXTTEXTOUTW and i + 52 <= len(data):
            x, y = struct.unpack_from("<ii", data, i + 36)
            nchars, off = struct.unpack_from("<II", data, i + 44)
            raw = data[i + off:i + off + 2 * nchars]
            yield y, x, raw.decode("utf-16le", "replace")
        i += size


def figure_order(z: zipfile.ZipFile):
    """Media paths of the images in document order, with the caption that follows."""
    rels = z.read("word/_rels/document.xml.rels").decode("utf-8")
    rid_to_target = dict(re.findall(r'Id="(rId\d+)"[^>]*Target="(media/[^"]+)"', rels))
    doc = z.read("word/document.xml").decode("utf-8")
    out = []
    for m in re.finditer(r'r:(?:embed|id)="(rId\d+)"', doc):
        target = rid_to_target.get(m.group(1))
        if not target or not target.endswith(".emf"):
            continue
        tail = re.sub(r"<[^>]+>", "", doc[m.end():m.end() + 6000])
        cap = re.search(r"Figure\s+[A-Z0-9.\-]+[^.]{0,120}", tail)
        out.append(("word/" + target, cap.group(0).strip() if cap else ""))
    return out


def main() -> None:
    path = sys.argv[1]
    want = sys.argv[2] if len(sys.argv) > 2 else None
    with zipfile.ZipFile(path) as z:
        for media, caption in figure_order(z):
            if want and want not in caption:
                continue
            rows = collections.defaultdict(list)
            for y, x, s in emf_texts(z.read(media)):
                rows[y].append((x, s))
            print(f"== {caption or media}")
            for y in sorted(rows):
                print("   " + " | ".join(s for _, s in sorted(rows[y])))


if __name__ == "__main__":
    main()
