# ASN.1 and PER in 5G-Lean

## Design: deep embedding (J2-a)

RRC (TS 38.331, unaligned PER) and the RAN application protocols NGAP, F1AP,
E1AP and XnAP (aligned PER) are specified in ASN.1. 5G-Lean does not generate
one codec per ASN.1 type. Instead:

1. Every ASN.1 type becomes Lean *data*: a term of `FiveGLean.ASN1.Ty`
   (`FiveGLean/ASN1/Schema.lean`), the PER-visible view of the type with its
   effective constraints already resolved (X.691 clause 10.3).
2. Every abstract value is a term of the schema-independent type
   `FiveGLean.ASN1.Val`.
3. One generic codec, parameterized by `aligned : Bool` (APER or UPER),
   encodes and decodes any `Val` against any `Ty` (`FiveGLean/ASN1/PER.lean`).
4. Its round-trip theorem is proved once, for every schema
   (`FiveGLean/ASN1/PERProofs.lean`).

The normative reference is ITU-T X.691 (PER) and X.680 (ASN.1 notation); these
are not 3GPP documents, so the codec cites X.691 clause numbers in docstrings
instead of `@[req]` requirement IDs.

## Schema contract (`Schema.lean`)

The schema generator (J2-b, `tools/asn1_to_lean.py`) targets the following
encoding of ASN.1 into `Ty`:

| ASN.1 | `Ty` | `Val` |
|---|---|---|
| BOOLEAN | `boolean` | `bool b` |
| NULL | `null` | `null` |
| INTEGER with effective constraint | `integer {lb, ub, ext}` | `int i` |
| ENUMERATED | `enumerated root ext` (root identifiers sorted by value, then extension identifiers; `ext = none` if not extensible) | `enum idx` |
| BIT STRING (SIZE ...) | `bitString {lb, ub, ext}` | `bits` |
| OCTET STRING (SIZE ...), also with CONTAINING | `octetString {lb, ub, ext}` | `octets` |
| IA5String, PrintableString, VisibleString, NumericString, BMPString, UniversalString | `charString kind alphabet size` (effective permitted alphabet as sorted inclusive ranges) | `chars` (code points) |
| UTF8String | `utf8String` | `octets` (UTF-8 bytes) |
| SEQUENCE, SET | `sequence root ext` (root components in PER order, components after a second ellipsis included; `ext = some additions`) | `seq root ext` |
| SEQUENCE OF, SET OF | `sequenceOf elem size` | `seqOf` |
| CHOICE | `choice root ext` (root alternatives in canonical tag order) | `choice idx v` |
| open type (class field `&Value`, `&Type`) | `openType` | `open bytes` |
| reference to another type | `ref i` (index into `Env.types`) | |

Rules:

* Tags, named numbers, value-only constraints that are not PER-visible and
  module structure are resolved by the generator; they do not reach `Ty`.
* An environment `Env` holds the types of one or more modules; `Env.names[i]`
  is the ASN.1 name of `Env.types[i]`. A TS whose ASN.1 spans several modules
  (NGAP-PDU-Descriptions, NGAP-PDU-Contents, NGAP-IEs, ...) gets one `Env`.
* Extension additions are `ExtAdd.single` or `ExtAdd.group` (`[[ ... ]]`).
  Values of additions unknown to the schema are kept as `Val.open` bytes so
  that a decoded message re-encodes to the same bits.
* `Val.seq root ext`: `ext` has one entry per extension addition up to the
  length of the extension bitmap. X.691 clause 19.7 makes the bitmap as long as
  the number of extension additions of the type, so an application builds `ext`
  with one entry (`none` when absent) per known addition, or `[]` when no
  addition is present. A decoded value keeps exactly the bitmap it received.
* DEFAULT components carry their default `Val` in `Presence.default`; PER
  encodes them like OPTIONAL components.
* BIT STRING with a named bit list: the trailing-zero rule of X.691 clause 16.2
  is a value normalization and is not applied by the codec; the generator
  treats such types as plain BIT STRING.
* New `Ty` constructors may be added (for example OBJECT IDENTIFIER, REAL);
  existing constructors keep their meaning.

## Fuel

The codec takes a `fuel : Nat` argument decremented at every nesting level of
the value, so that it is structurally recursive and evaluates by `decide`
or `rfl` in proofs. Any value has a finite depth, so for every value there is
enough fuel; the round-trip theorem holds for every fuel for which the encoder
succeeds.

## Codec (`PER.lean`, `Bits.lean`)

* `Bits.lean`: non-negative-binary-integer and 2's-complement encodings
  (X.691 clauses 11.3, 11.4), position-aware encoders `Enc` (bit position to
  emitted bits) and decoders `Dec` (position and input to value, new position
  and rest), and the round-trip predicate `RT e d x` with its composition
  lemmas.
* `PER.lean`: constrained whole numbers (11.5), normally small numbers (11.6),
  semi-constrained and unconstrained whole numbers (11.7, 11.8), length
  determinants with fragmentation (11.9), open types (11.2), then one clause
  per type: BOOLEAN (12), INTEGER (13), ENUMERATED (14), BIT STRING (16),
  OCTET STRING (17), NULL (18), SEQUENCE and SET (19, 21), SEQUENCE OF and
  SET OF (20, 22), CHOICE (23), known-multiplier and UTF8 strings (30.5, 30.6).
* Entry points: `PER.uperEncode`, `PER.uperDecode`, `PER.aperEncode`,
  `PER.aperDecode` (`Env → Ty → Val → Option (List UInt8)` and back) produce
  and read complete encodings (11.1). The modules do not import Mathlib, so
  executables can import them.
* Encoders check at run time the local inverse properties they rely on (a
  number fits its field, an octet list converts back); these checks always
  hold for encodable values and keep the round-trip proof structural.
* BASIC-PER: DEFAULT components present in the value are encoded; SET OF
  values keep their order.

## Tests

`FiveGLean/ASN1/Tests.lean` checks 49 values (integers of every range class,
enumerations, bit and octet strings of fixed, bounded, extensible and
unbounded sizes including fragmentation at 16K and 64K, character strings,
UTF8String, SEQUENCE with OPTIONAL, extension additions and groups,
SEQUENCE OF, CHOICE with extension alternatives) against encodings computed
by pycrate, in both variants, and decodes and re-encodes each of them.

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
