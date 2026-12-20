# Waivers and abstractions: TS 29.502 clause 5.2.2.2

All 170 normative requirements of clause 5.2.2.2 are tightly linked with `@[req]` (at most 4 IDs per attribute, each on a declaration that directly encodes the cited rule) in `FiveGLean/TS29502/SmContextCreate.lean`, except one extracted ID that is waived:

* `REQ-29502-5.2.2.2.1-031`: Cross-reference ("See clause 4.3.2.2.1 of TS 23.502 [3];") matched by the lexical extractor; it introduces no standalone TS 29.502 protocol rule beyond the SPAE notification attribute already formalized under `REQ-29502-5.2.2.2.1-030` and `REQ-29502-5.2.2.2.1-052`.

## Modelling abstractions

* **HTTP/2 transport and status codes.** `FiveGLean.TS29502.SmContextCreate` reuses `HttpMethod`, `ProblemDetails`, `isErrorStatusCode`, `lookupStatusEntry`, and `lookupServerError` from `FiveGLean.TS29500`.
* **N1/N2 payloads.** N1 SM Reject and NGAP N2 SM transfer containers (TS 38.413 clauses 9.3.4.1, 9.3.4.3, 9.3.4.8, 9.3.4.14, 9.3.4.23) are represented as abstract tagged values in `SmCreateN2SmInfo` and `SmContextCreateError.n1SmReject`.
* **External NF interactions.** Release/notification/subscription actions toward UPF, PCF, CHF, UDM, (R)AN, H-SMF, anchor SMF, and AMF are emitted as values of `SmCreateSideEffect` rather than executing multi-NF message sequences.
* **SM context references.** Individual SM context identifiers are modelled as monotonic natural numbers (`SmCreateState.nextRef`), formatted into the `Location` URI path by `SmCreateLocationHeader.toString`.
* **Sub-clause 5.2.2.2.11.** Void in TS 29.502 Release 19; no requirements exist for it.
