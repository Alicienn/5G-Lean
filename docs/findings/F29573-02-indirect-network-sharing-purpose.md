# F29573-02: INDIRECT_NETWORK_SHARING cannot be negotiated on N32-c

TS 29.573 V19.7.0 and V20.1.0 (clause 6.1.5.3.9 has no such value in either); TS 29.500,
clause 5.2.3.3.11 (read in V20.0.0).
Kind: inconsistency between two specifications. Severity: low to medium.

## Text

* TS 29.500 clause 5.2.3.3.11 lists `INDIRECT_NETWORK_SHARING` in the ABNF of
  `3gpp-Sbi-Interplmn-Purpose` and says that the values specified in TS 29.573 clause 6.1.5.3.9
  are used.
* Table 6.1.5.3.9-1 of TS 29.573 does not define `INDIRECT_NETWORK_SHARING`.
* TS 29.573 clause 6.2.4.2.2: a request whose purpose does not match any purpose exchanged in
  the Security Capability Negotiation is answered with `REQUESTED_PURPOSE_NOT_ALLOWED`.

## Why it matters

A network function may state `INDIRECT_NETWORK_SHARING` as TS 29.500 allows. Two SEPPs that
negotiate the values of the table only cannot agree on it, so the request is refused.

## Witness

`FiveGLean.TS29573.indirectSharing_not_defined` and `indirectSharing_refused`
(`FiveGLean/TS29573/Api.lean`).

## Suggested change

Add the value to Table 6.1.5.3.9-1 and to the OpenAPI enumeration of TS 29.573, or remove it
from TS 29.500.
