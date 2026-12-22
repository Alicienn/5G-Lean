# Waivers and abstractions: TS 29.518 data types (clause 6.x.6)

* **Generated tables.** `DataTypes.lean` transcribes attribute names, types,
  presence columns and cardinalities.
* **Situations.** A condition such as "if this is a local broadcast session" is a
  named atom that the sender declares. The rules check an instance against the
  declared situations; they do not derive them from procedure state.
* **Content sentences.** "Shall contain X" is checked as the declared source of
  the attribute's value; the value itself is opaque.
* **Binary data and enumerations** (`DataCommValues.lean`). Example message lists
  and NGAP IE or message names are transcribed, not decoded. Only the 5GS NAS
  message part and the UE security capability are connected to the TS 24.501
  codecs; NGAP, GTP-C and LPP payloads stay opaque octets.

## Annex remarks

REQ-29518-A.2-001 to A.2-005, A.3-001 and A.3-002 are `description` texts of the
OpenAPI annex (when a header is returned, which key a map uses, how reports are
described). They repeat behaviour of clauses 5 and 6 and have no declaration of
their own.

## EBI Assignment (clause 5.2.2.6)

`EbiAssignment.lean` does not choose which identities to revoke: the specification
leaves this to local policy, and `revoke` only shows the priority based choice.
The set of identities the AMF can assign is a parameter.
