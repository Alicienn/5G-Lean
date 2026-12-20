# Waivers and abstractions: TS 29.518 UE-specific N1/N2 message operations (clause 5.2.2.3)

Of the 183 requirement IDs in clause 5.2.2.3, 182 are linked directly with `@[req]` in
`FiveGLean/TS29518/N1N2.lean`, and 1 is waived below.

## Waived requirement IDs

* **REQ-29518-5.2.2.3.5.7-009**: Extraction artifact from the unnumbered sub-heading
  of clause 5.2.2.3.5.8 (LCS-UPP connection procedure). That sentence repeats the
  clause 5.2.2.3.5.1 applicability header, and clause 5.2.2.3.5.8 itself is not part of
  the extracted requirement list for this packet.

## Modeling abstractions

* **HTTP/SBI reuse**: HTTP methods, `ProblemDetails`, status-code range checks and
  per-method allow-lists reuse `FiveGLean.TS29500.Http` and `FiveGLean.TS29500.StatusCodes`.
* **Opaque payloads and identifiers**: NAS containers, N2 SM/NRPPa/RAN payloads, QoS
  profiles, CN N3 tunnel info, MM contexts, S-NSSAIs, TAIs, cell IDs and URIs are
  represented as strings or natural numbers; byte-level codecs belong to their respective
  specifications (TS 24.501, TS 38.413, TS 29.571).
* **Small AMF state**: `AmfState` tracks UE CM states across 3GPP and non-3GPP access,
  PDU session ownership (including relocation SMF ID), paging state, pending transfers,
  explicit subscriptions, NRF default notification URIs and emitted side-effect records.
* **Consumer-side obligations**: Rules governing NF Service Consumer behaviour after
  receiving `ATTEMPTING_TO_REACH_UE`, `retryAfter`, `INVALID_SM_CONTEXT`,
  `UE_IN_NON_ALLOWED_AREA`, `Location` URIs, or failure notifications are modeled as
  explicit computable policy helpers and predicates.
* **NRF discovery and routing**: Default notification subscription lookup follows
  TS 29.510 Tables 6.2.6.2.3-1 and 6.2.6.2.4-1 using `AmfState.defaultNrfUris`; network
  transport and NRF HTTP exchanges are abstracted away.
* **Status-code and cause mapping**: Notice that clause 5.2.2.3.1.2 mandates
  `INVALID_SM_CONTEXT` for a mismatched SMF instance ID (`403 Forbidden`), which is
  listed in Table 6.1.7.3-1 even though Table 6.1.3.5.3.1-2 only enumerates
  `SM_CONTEXT_RELOCATION_REQUIRED`; the model follows Table 6.1.7.3-1 and clause
  5.2.2.3.1.2.
