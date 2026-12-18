# ASN.1 in 5G-Lean

The RRC (TS 38.331, UPER) and NG-RAN application protocols (NGAP 38.413, XnAP 38.423,
F1AP 38.473, APER) are defined in ASN.1. ASN.1 schemas become Lean *data* (`FiveGLean.ASN1.Ty`)
handled by one generic PER codec proved correct once (see the runtime section).

## Schema export and generation (J2-b)

### 1. JSON intermediate representation

`tools/asn1_export.py` compiles every `asn1/{tsnodot}.asn` (extracted by `convert_specs.py`)
with pycrate (version pinned in `tools/requirements-asn1.txt`) and writes
`build/asn1/{tsnodot}.json`. CI runs it in the *Specifications and requirements* job and
publishes the result as the `asn1-ir` artifact.

    python3 -m pip install -r tools/requirements-asn1.txt
    python3 -I tools/asn1_export.py [--ts 38.331]

Design choices:

- **Source of truth is pycrate's runtime model.** The exporter generates and imports the pycrate
  runtime module, the very objects pycrate uses to encode PER. The IR therefore describes what the
  differential oracle encodes, and every constraint is already resolved: references, parameterized
  types (`ProtocolIE-Container {...}`, `SetupRelease {...}`), value-set arithmetic and size
  constraints arrive as plain integer ranges (`lb`/`ub` of the root plus the exact root and
  extension ranges).
- **Information object sets are resolved.** A table-constrained open type (NGAP/F1AP/XnAP
  protocol IE values, extensions, elementary procedures) carries its table: key path, key field,
  and one row per object with the key value (IE id, procedure code), the IE type and the simple
  class fields (criticality, presence).
- **References are kept where they are exact.** A component whose type refers to a named type is
  emitted as `REF` only when its effective definition equals the named type (no extra constraint
  at the point of use); otherwise it is inlined. Recursive references are always `REF`.
  Parameterized types and information object classes are not exported as named types (they are
  expanded at each use).
- **Spec defects** are fixed by an explicit exact-string `ERRATA` table (each entry also recorded
  in `ambiguities.md`). An erratum that no longer matches makes the export fail.
- **Determinism.** JSON with sorted keys, no whitespace, ASCII only; the output is byte-identical
  across runs. Each TS is exported in its own interpreter (pycrate keeps global compiler state).
- The exporter checks that every `REF` resolves and that every kind is known.

The node format is documented in the header of `tools/asn1_export.py`.

Current output (Release 19 lock): 38.331: 6 modules, 2870 types; 38.413: 1297 types;
38.423: 1535 types; 38.473: 1846 types.

### 2. Random values and IR self-test

`tools/asn1_values.py` draws random values from the IR alone (bounds, extension values,
optional components, extension additions and groups, open types whose key, criticality and value
agree with one row of the information object table, contents constraints filled with the encoding
of the contained value) and checks that pycrate accepts each one and round-trips it with the codec
of the TS (UPER for 38.331, APER for the others). CI runs it on every named type of every module
(`--count 3`); locally 60 000 values (`--count 8`) pass. The same generator feeds the differential
harness, and its value JSON format is documented in the script header.

pycrate 0.8.1 decodes BIT STRING values of 16K bits or more (fragmented length determinant,
X.691 clause 11.9.3.8) incorrectly; its encoder is correct (cross-checked with asn1tools for
16 384 to 70 000 bits). The self-test therefore only encodes such values, and the differential
harness compares encodings (pycrate encoder against the Lean encoder) and decodes with Lean.

Known gaps:

- E1AP: TS 38.463 V19.0.0 is a stub that points to TS 37.483, which is not in `specs/scope.toml`
  yet. Adding 37.483 to the scope brings E1AP in with no change to the tools.
- `OBJECT IDENTIFIER` (only in `PrivateIE-ID`, private extensions) is passed through without
  structure.
