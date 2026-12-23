# F33220-1: the OSCORE payload formats of clause P.3.5 do not match the procedure of clause P.3.2

- **Specification**: TS 33.220 (Rel-19), clauses P.3.2 and P.3.5.
- **Kind**: contradiction. **Severity**: medium (two implementers can build incompatible CBOR arrays).

## Text

Clause P.3.2 gives the Application Answer (step 3) the payload *Selected KISS, N2, UE-SID*, and
clause P.3.3 uses `UE-SID` as the UE Sender ID.

Clause P.3.5 gives the CBOR array of the Response Payload as *B-TID, Selected KISS, N1, NAF-SID,
? OSC-INP* and labels that block "Request Payload". It carries neither `N2` nor `UE-SID`.

The same clause P.3.5 omits the CoAP security protocol identifier from the request array, although
clause P.3.2 step 1 iii) lists it first in the payload.

## Consequence

A NAF that follows P.3.5 literally sends no `UE-SID`, so the UE cannot build the OSCORE security
context of clause P.3.3.

## Reading taken by the model

`FiveGLean.TS33220.OscoreResponse` follows clause P.3.2 (selected key, `N2`, `UE-SID`), and
`OscoreRequest` keeps the protocol identifier (`REQ-33220-P.3.2-018`, `P.3.3-004`). The response
array of P.3.5 looks like a copy of the request array that was not edited.
