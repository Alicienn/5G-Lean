# Spec-acquisition tooling

Python 3.13, standard library only (plus `pandoc` and LibreOffice `soffice` on the PATH; LibreOffice converts legacy equation objects and .doc files). Run every tool
from the repository root with `python3 -I tools/<name>.py`.

Raw specification text is copyrighted: `.cache/`, `build/`, `raw/` and `asn1/`
are git-ignored and must never be committed. Only `specs/specs.lock`, the tools
and the requirement identifiers (no sentence text) are public.

## Pipeline

| Step | Command | Reads | Writes |
|---|---|---|---|
| 1. Lock | `lock_specs.py [--wave J4]` | `specs/scope.toml`, 3GPP archive | `specs/specs.lock`, `.cache/specs/zip/` |
| 2. Fetch | `fetch_specs.py [--wave J4] [--ts 24.501]` | `specs/specs.lock` | `.cache/specs/zip/` (SHA-256 verified) |
| 3. Convert | `convert_specs.py [--wave J5] [--ts 38.331] [--force]` | zips | `raw/{series}/{tsnodot}/{clause}.md`, `index.json`, `asn1/{tsnodot}.asn` |
| 4. Extract | `extract_reqs.py` | `raw/` | `build/requirements.json` |
| 5. Coverage | `coverage.py` | `build/requirements.json`, `build/links.json` | `build/coverage.json`, `build/coverage.md` |

`common.py` holds shared helpers.

* **lock_specs.py** expands the scope (ranges such as `29.500-29.599`) against
  the archive series listing, picks the latest Release 19 zip of each TS
  (version letter `j`; `v` = 3 base-36 digits for major.minor.patch, so
  `j40` = 19.4.0), downloads it and writes the sorted JSON lock
  `{ts, wave, version, file, url, sha256, size}`. A TS without a Release 19
  version is skipped with a printed note.
* **fetch_specs.py** is idempotent and fails loudly on a hash mismatch.
* **convert_specs.py** uses `pandoc -f docx -t gfm --wrap=none`, splits the
  result per clause (`5.3.3`, annex `A.2`; unnumbered headings stay in the
  previous clause; preamble is `0.md`; the table of contents is dropped;
  images are dropped) and extracts ASN.1 between `-- ASN1START` and
  `-- ASN1STOP` straight from the docx XML so indentation is preserved. The
  output is deterministic. Specs that ship only a legacy `.doc` are reported as
  unsupported; zips with several `.docx` (e.g. TS 29.522) are concatenated in
  sorted file-name order.
* **extract_reqs.py** documents its sentence-splitting and skipping rules in its
  header. IDs are `REQ-{tsnodot}-{clause}-{n:03d}`.
* **coverage.py** exits with 1 when `links.json` references an unknown
  requirement id; uncovered requirements are not an error.

## Typical run

    python3 -I tools/lock_specs.py
    python3 -I tools/fetch_specs.py --wave J4
    python3 -I tools/convert_specs.py --wave J4
    python3 -I tools/extract_reqs.py
    python3 -I tools/coverage.py

## Known limitations

* The 29.5xx zips also ship OpenAPI `.yaml` files; they are not used yet.
* Normative keywords are matched lexically; a "may" that is not a permission
  is still counted. Sentence splitting is heuristic.
* The conversion is CPU-bound (pandoc takes 20-60 s on large specs); it runs
  one pandoc process per CPU.

## Figures

`emf_text.py <spec.docx> [caption-substring]` prints the labels of the EMF
figures of a docx row by row (pandoc drops images). Most layer-2 PDU and MAC CE
formats are EMF drawings, so this recovers their bit layouts. The zip in
`.cache/specs/zip/` holds the docx; unzip it to a scratch directory first.
