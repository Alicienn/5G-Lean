# Resolution of the V3 review of the PER codec (`asn1-per.json`)

Review of `Schema.lean`, `Bits.lean` and `PER.lean` against ITU-T X.691 clauses
10 to 30: 130 subclauses, 0 high, 3 medium, 4 low findings.

| Finding | Severity | Resolution |
|---|---|---|
| F1 (16.2, 16.3 NamedBitList trailing zeros) | medium | Fixed: `PER.namedBitsValue` computes the transmitted value (trailing zeros removed, padded to the size lower bound); the generator maps NamedBitList types to `Ty.bitString`, applications normalize with this function. Documented in `docs/ASN1.md`. |
| F2 (19.5 DEFAULT equal to its default) | medium | Fixed: `Presence.allows` makes the encoder refuse a present DEFAULT component equal to its default value; such a value is given as `none` (the CANONICAL-PER choice, allowed by BASIC-PER). |
| F3 (19.7 bitmap length) | medium | Fixed: the encoder requires at least one entry per extension addition of the type when an addition is present; longer lists (additions from a newer version, kept as open types) stay allowed. |
| F4 (all-missing group or extension list) | low | Kept: values use `[]` for "no extension addition present" and `none` for an absent group; documented convention. |
| F5 (19.3 preamble of 64K bits or more) | low | Kept as unsupported (never occurs in 3GPP modules); the encoder fails. |
| F6 (11.1.3.2 encoding carried in a BIT STRING) | low | Out of scope of `encodeBytes`, which produces octet encodings (11.1.3.1); `encode` gives the raw field-list for other uses. |
| F7 (ALIGNED index ranges above 64K) | low | Kept as unsupported (enumerations and choices in 3GPP modules have far fewer than 64K values). |
