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
