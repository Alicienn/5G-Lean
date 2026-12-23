# ASN.1 and PER in 5G-Lean

## Design: deep embedding (J2-a)

RRC (TS 38.331 and TS 36.331, unaligned PER) and the RAN application protocols NGAP, F1AP,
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
| UTCTime | `charString` of kind VisibleString, unconstrained | `chars` (`YYMMDDhhmmssZ`) |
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
* BIT STRING with a named bit list: the generator maps such types to plain
  `bitString`; X.691 clauses 16.2 and 16.3 fix the transmitted value, computed
  by `PER.namedBitsValue sz bits`, which applications apply before encoding.
* A present DEFAULT component equal to its default value is refused by the
  encoder: give it as `none` (X.691 clause 19.5).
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

## Proofs (`PERPrims.lean`, `PERProofs.lean`)

* `PERPrims.lean`: one round-trip lemma per primitive (constrained whole
  numbers, fragmentation, constrained and normally small lengths, size
  constraints, semi-constrained and unconstrained whole numbers, normally
  small numbers, INTEGER, indices, characters, open types).
* `PERProofs.lean`: SEQUENCE components, extension additions, SEQUENCE,
  CHOICE, one level of the codec (`rt_step`), then by induction on the fuel:

```lean
theorem roundTrip (env : Env) (al : Bool) :
    ∀ (fuel : Nat) (t : Ty) (v : Val), RT (encode env al fuel t v) (decode env al fuel t) v

theorem roundTrip_bytes (env : Env) (al : Bool) (fuel : Nat) (t : Ty) (v : Val)
    (os : List UInt8) (h : encodeBytes env al fuel t v = some os) :
    decodeBytes env al fuel t os = some v
```

`RT e d x` states: for every start position `p`, if `e p = some bs` then for
every continuation `s`, `d.run p (bs ++ s) = some (x, p + bs.length, s)`. The
theorems depend only on the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). They hold for every schema, so every 3GPP ASN.1 module
generated as `Ty` data inherits them with no per-type proof.

## Review

The V3 blind review against X.691 clauses 10 to 30 is in
`review/reports/asn1-per.json`, its resolution in
`review/reports/asn1-per.resolution.md`.

## Limits

Unsupported, the encoder returns `none`: SEQUENCE preambles of 64K bits or
more (19.3), ALIGNED choice or enumeration indices with more than 64K root
values, REAL, OBJECT IDENTIFIER, time and embedded types. Values with
`Val.seq _ ext` use `ext = []` when no extension addition is present.

## Schema export, generation and differential tests (J2-b)

Pipeline (all in the CI job *ASN.1 schemas and differential tests*):

    asn1/*.asn --asn1_export.py--> build/asn1/*.json --asn1_to_lean.py--> FiveGLean/Gen/ASN1/**.lean
                                         |                                      |
                                   asn1_values.py (random values)        lake exe asn1check
                                         |                                      |
                                   pycrate encodings  <----- asn1_diff.py ----->  Lean encodings

    python3 -m pip install -r tools/requirements-asn1.txt
    python3 -I tools/asn1_export.py          # IR, about 30 s for 38.331
    python3 -I tools/asn1_values.py          # IR self-test against pycrate
    python3 -I tools/asn1_to_lean.py         # Lean schemas
    lake build FiveGLeanGen asn1check        # about 15 s for the four TS
    python3 -I tools/asn1_diff.py            # differential tests

### 1. JSON intermediate representation (`tools/asn1_export.py`)

Compiles every `asn1/{tsnodot}.asn` (extracted by `convert_specs.py`) with pycrate (version
pinned in `tools/requirements-asn1.txt`) and writes `build/asn1/{tsnodot}.json`, published by CI
as the `asn1-ir` artifact. The node format is documented in the script header.

- **Source of truth is pycrate's runtime model.** The exporter generates and imports the pycrate
  runtime module, the very objects pycrate uses to encode PER. The IR therefore describes what the
  differential oracle encodes, and every constraint is already resolved: references, parameterized
  types (`ProtocolIE-Container {...}`, `SetupRelease {...}`), value-set arithmetic and size
  constraints arrive as plain integer ranges (`lb`/`ub` of the root plus the exact root and
  extension ranges).
- **Information object sets are resolved.** A table-constrained open type (NGAP/F1AP/XnAP
  protocol IE values, extensions, elementary procedures) carries its table: key path, key field,
  and one row per object with the key value (IE id, procedure code), the IE type and the simple
  class fields (criticality, presence). Components that take a class field from the same row
  (`id`, `criticality`) are marked with `tabField`.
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

### 2. Random values and IR self-test (`tools/asn1_values.py`)

Draws random values from the IR alone (bounds, extension values, optional components, extension
additions and groups, open types whose key, criticality and value agree with one row of the
information object table, contents constraints filled with the encoding of the contained value)
and checks that pycrate accepts each one and round-trips it with the codec of the TS (UPER for
the radio protocols listed in `asn1_export.UNALIGNED_PER`, APER for the others). CI runs it on every named type (`--count 3`).

### 3. Lean schemas (`tools/asn1_to_lean.py`)

One `Env` per TS (`FiveGLean.Gen.ASN1.TS38331.env`, ...), holding the named types of all its
modules in module order; `Ty.ref i` is an index into it. Each named type is a `def` with a
docstring giving its module and the TS clause where it is defined (found in `raw/`). Types are
split into part files of 150 definitions that build in parallel; `FiveGLean.Gen.ASN1.schemas`
lists every TS with its environment and PER variant. The mapping to `Ty` follows the schema
contract above; specifics:

- ENUMERATED keeps pycrate's order, which is the X.691 clause 14 order here (no 3GPP enumeration
  has explicit numbers).
- Contents constraints (`OCTET STRING (CONTAINING X)`) are not PER-visible: plain `octetString`.
- An extensible permitted-alphabet constraint is not PER-visible (X.691 clause 10.3): the full
  alphabet of the kind is used.
- OBJECT IDENTIFIER (only `PrivateIE-ID`) becomes `octetString {}`: X.691 clause 24 encodes it as
  a length determinant followed by the BER contents octets, which is exactly the encoding of an
  unconstrained OCTET STRING whose value is those octets.
- No `@[req]` links: ASN.1 definitions are not normative sentences, so no requirement ID points
  at them; the docstring records the clause instead.

**The generated Lean is not committed.** It is a transcription of the copyrighted ASN.1 text,
so like `asn1/` it is git-ignored (`FiveGLean/Gen/`) and regenerated by CI. It forms the
separate library `FiveGLeanGen`, outside `FiveGLean.lean`; a module that needs a 3GPP type
imports `FiveGLean.Gen.ASN1.TS38331` (or another TS) and must therefore be built after the
generation step. Current size: 38.331: 2870 types; 38.413: 1297; 38.423: 1535; 38.473: 1846
(7548 in all), building in about 15 s.

### 4. Differential tests (`tools/asn1_diff.py`, `lake exe asn1check`)

For every named type of every TS, random values are encoded by pycrate and by the Lean codec
(`asn1check` reads the values in a small token notation documented in `Asn1Check.lean`). A case
passes when the Lean encoding equals the pycrate encoding byte for byte and the Lean decoder
returns the very same value. CI runs 3 values per type (about 22 600 cases); locally, 6 values
per type with two seeds (90 576 cases) all pass.

Normalizations, both allowed by X.691:

- pycrate omits a DEFAULT component whose value equals the default (CANONICAL-PER behaviour,
  allowed in BASIC-PER by X.691 clause 19.5); the Lean codec encodes what the value contains, so
  the harness sends such components as absent.
- Open types and contents constraints carry the complete encoding of the inner value computed by
  pycrate (X.691 clause 11.2); the inner values themselves are covered by the cases of their own
  types.

pycrate 0.8.1 defects found by the harness (cross-checked with asn1tools 0.167, whose encodings
the Lean codec matches):

- BIT STRING of 16K bits or more (fragmented length, X.691 clause 11.9.3.8): pycrate's decoder
  fails, its encoder is correct up to 81 919 bits. The self-test only encodes such values.
- BIT STRING of 81 920 bits or more (a 64K fragment followed by further fragments): pycrate's
  encoder truncates the value. Random values are capped at 81 919 bits; the Lean encoding of a
  125 974-bit APER value was checked equal to asn1tools.

Known gaps:

- E1AP: TS 38.463 V19.0.0 is a stub that points to TS 37.483, which is not in `specs/scope.toml`
  yet. Adding 37.483 to the scope brings E1AP in with no change to the tools.
- Values come from a random generator; the TS contain no normative example encodings to replay.
  Captured traces (srsRAN, Open5GS) can be fed to `asn1check` later in the same token form.
