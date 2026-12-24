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

The sentences, and therefore which requirement ids can be matched, depend on the converter
versions. CI runs on `ubuntu-latest`. On TS 38.212, pandoc 3.7.0.2 with LibreOffice 26.2
reproduces the CI requirement list exactly; pandoc 3.1.3 with LibreOffice 24.2 (Ubuntu 24.04)
misses 3033 of its sentences. Before linking requirements,
compare the sha256 values of a local extraction with the `requirements` artifact of CI.

Some entries of the requirement list are markup alone: the fence of a formula block, or a
table row without any value (696 of the 10396 entries of TS 38.212). The TS 38.212 generators
do not link them; hand-written links should not either.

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
* **Literal angle brackets are text** (XML element names such as `<msg-type>`, URIs, `<`
  comparisons in formulas); only HTML elements and comments are markup. Which sentences count and
  how they are numbered is still decided on the text without them (`legacy_normalise`), so ids did
  not move when this was fixed on 2026-12-23. Tests: `python3 -I tools/test_extract_reqs.py`.
* **Entries with no content are not requirements** (a "``` math" fence line, a LaTeX environment
  or delimiter line, a row or line of punctuation and dots only). Values, formulas and sentence
  fragments are counted. A skipped entry keeps its number, so the ids of a clause can have holes.
* **Requirement ids never change.** Lean files cite them, so a change of the
  extraction rules may only add requirements, numbered after the existing ones
  of their clause (see "Recovery rules" in `extract_reqs.py`). Requirements
  added that way carry `"recovered": true` in `build/requirements.json`; on
  2026-12-22 this added text that earlier rules dropped (action lists cut by a
  note or by table markup, "Definition" sub-clauses, capitalised "Shall"/"May",
  "need not"), so a specification that was at 100 % may show new gaps. To list
  them for one specification:

      jq -r '.[] | select(.ts=="29.502" and .recovered) | .id' build/requirements.json

* **coverage.py** exits with 1 when `links.json` references an unknown
  requirement id; uncovered requirements are not an error.

## Ranking the links to read

`triage_links.py` ranks the `@[req]` links from the most to the least suspect, without a language
model. It helps to choose what to read and validates nothing: see [../docs/LINK_TRIAGE.md](../docs/LINK_TRIAGE.md).

## Scope derivation (official sources only)

`specs/scope.toml` is derived from official 3GPP data, never from memory.
These tools run before the pipeline above:

| Step | Command | Reads | Writes |
|---|---|---|---|
| A. Enumerate | `enumerate_ts.py` | `https://www.3gpp.org/ftp/Specs/latest/Rel-19/<NN>_series/` (series 21-38) and the cover page of each zip | `specs/ts_catalog.json` (ts, kind TS or TR, version, TSG, official title) |
| B. Portal tags | `portal_list.py` | the 3GPP portal list that TS 21.205 points to (`releases=194`, `tech=3,4`) and its 5G-only (`tech=4`) and 4G-only (`tech=3`) sub-lists | `specs/portal_tags.json` |
| C. Classify | `classify_scope.py` | A and B, hand-written waves of `scope.toml` | generated J3b and J11a-J11j waves in `scope.toml`, `specs/scope_out.csv` (every excluded spec with its reason) |
| D. Lock, fetch, convert, extract | steps 1-4 above | `specs/scope.toml` | `specs/specs.lock`, `build/requirements.json` |
| E. Summary | `scope_summary.py` | `specs/specs.lock`, `build/requirements.json` | `specs/scope_summary.csv` (ts, title, wave, version, requirements) |

Classification rule: a TS is in scope when it is tagged 5G in the portal (the
official technology tag of Release 19) or is already in a hand-written wave.
Technical Reports (cover page "3GPP TR") are informative and out. A TS tagged
4G only (LTE/EPS) or without any 4G/5G tag (2G, 3G, generic) is out and listed
in `specs/scope_out.csv`. Specs with several parts (for example 38.101-1) are
separate entries. The portal pager only works as an ASP.NET postback, which
`portal_list.py` reproduces; the `.cache/` copies are not committed.

## Requirement link check

`check_imports.py` fails and names every module under `FiveGLean/` that `FiveGLean.lean` does not
import, directly or not (such a module is never built or audited). A module meant to stay apart goes
in its `EXCEPTIONS`, with the reason.

`check_req_links.py [path ...]` fails if a Lean `@[req ...]` attribute links more than 4
requirement ids (default paths: `FiveGLean/TS38213` and `FiveGLean/TS38214`). The rule: at most 4
ids per declaration, and every linked requirement must really be encoded by that declaration; a
declaration that formalizes more (for example the rows of a table) is split into smaller
declarations that each carry their own ids. It needs no specification text and runs in the CI Lean
job before the build.

`align_links.py` is an informative report (not run in CI) that lists the links whose sentence and
declaration share few words. It needs the converted specifications. What it can and cannot tell,
and the manual audit that calibrates it, are in `docs/LINK_ALIGNMENT.md`.

## Review registry

`validation.py` records the review of each `@[req]` link and computes what is audited and
validated; `test_validation.py` tests its rules. Both run in CI. Procedure: `docs/VALIDATION.md`.

## API name check

`check_api_names.py` fails if a URI, attribute name, enumeration value, error cause or feature name
written in an API module is not found in the specification (OpenAPI files and converted text).
Correct findings are listed with their reason in `api_names_allow.txt`. It needs the fetched and
converted specifications and `requirements-api.txt`, and runs in the CI specifications job. Checks
and limits: `docs/API_NAMES.md`.

`check_api_types.py` compares the structures, enumerations and status codes of the same modules with
the data type definitions, the response tables and the error tables, and keeps
`docs/UNMODELLED_ATTRIBUTES.md` complete (`--write-omitted` regenerates it). Its exceptions are in `api_types_allow.txt`, its renamed
types in `api_types_map.txt`.

`check_api_openapi.py` compares the compiled models (dumped by `DumpApiModels.lean`) with the
OpenAPI files alone: operations, status codes, bodies, query parameters, resource URIs, presence and
field types. Its exceptions are in `api_openapi_allow.txt`. `openapi_fixes.py` holds the names that
the generators take from the files because the tables write them differently. CI job "OpenAPI
comparison".

## Typical run

    python3 -I tools/lock_specs.py
    python3 -I tools/fetch_specs.py --wave J4
    python3 -I tools/convert_specs.py --wave J4
    python3 -I tools/extract_reqs.py
    python3 -I tools/coverage.py

## Known limitations

* The OpenAPI `.yaml` files of the 29.5xx zips are only read by the `check_api_*.py` tools.
* Normative keywords are matched lexically; a "may" that is not a permission
  is still counted. Sentence splitting is heuristic.
* The conversion is CPU-bound (pandoc takes 20-60 s on large specs); it runs
  one pandoc process per CPU.

## Figures

`emf_text.py <spec.docx> [caption-substring]` prints the labels of the EMF
figures of a docx row by row (pandoc drops images). Most layer-2 PDU and MAC CE
formats are EMF drawings, so this recovers their bit layouts. The zip in
`.cache/specs/zip/` holds the docx; unzip it to a scratch directory first.
