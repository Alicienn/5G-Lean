# F7: reusing the SMF of an existing PDU Session

- Specification: TS 23.501 V19.9.0, clause 6.3.2 (SMF selection).
- Severity: low (wording; both readings are implementable).

## The two sentences

The clause first requires the same SMF for a new PDU Session to the same DNN and S-NSSAI
when the subscription indicates interworking with EPS, or that the same SMF shall be used.
It then says:

1. "In addition, if the UE Context in the AMF provides a SMF ID for an existing PDU session
   to the same DNN, S-NSSAI, the AMF uses the stored SMF ID for the additional PDU
   Session."
2. "Otherwise, if UE subscription data does not indicate the support for interworking with
   EPS for this DNN and S-NSSAI, a different SMF ... may be selected."

## Why they conflict

The AMF holds the SMF ID of every existing PDU Session in the UE Context. Read without a
condition, sentence 1 therefore always forces the same SMF and leaves sentence 2 (load
balancing, graceful shutdown) without any case. Sentence 2 also names only the
interworking condition, not the "same SMF" one.

## What the model does

`FiveGLean.TS23501.Operations.reuseSmf` requires the existing SMF only when interworking
with EPS or the "same SMF" subscription applies, so that sentence 2 keeps a meaning.
