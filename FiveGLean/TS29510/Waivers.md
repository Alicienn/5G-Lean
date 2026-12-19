# Waivers and abstractions: TS 29.510 clauses 5.2.2.2 to 5.2.2.4

98 of the 108 requirements of these clauses are linked with `@[req]`; the 10 below are waived.

## Waived requirements

Behaviour of the NF service consumer, or of OA&M, outside the NRF:

* **REQ-29510-5.2.2.2.2-012**: the consumer may register unknown shared data and retry. This is the consumer's choice; the NRF side (the error and the identifiers conveyed) is modelled by `register_unknown_shared`.
* **REQ-29510-5.2.2.2.2-014**: the consumer may retry without shared data identifiers, or the failure is due to misconfiguration. Same reason.
* **REQ-29510-5.2.2.2.2-020**: the NF should send an OPTIONS request before registering. The OPTIONS operation is not part of clauses 5.2.2.2 to 5.2.2.4 and is not modelled.
* **REQ-29510-5.2.2.2.2-021**: the NRF may indicate capabilities (compression, supported attributes) in the OPTIONS response. Same reason.
* **REQ-29510-5.2.2.3.1C-001 and 5.2.2.3.1C-002, 5.2.2.3.1D-001 and 5.2.2.3.1D-002**: consistency of a Shared Data replacement or update at all consumers sharing it, and the single conveying consumer, are OA&M obligations across several NFs. The NRF model has one request stream and a single Shared Data copy, so there is nothing to check.
* **REQ-29510-5.2.2.3.2-007**: the NF may limit the load information it reports by configuration (thresholds). This is NF-internal; the NRF accepts any `replaceLoad`.
* **REQ-29510-5.2.2.3.2-008**: the NF shall not send `If-Match` in a heart-beat that modifies nothing. This is an obligation of the NF. The NRF model accepts any request and handles the precondition uniformly.

## Abstractions

* **JSON and HTTP.** Bodies are Lean records; a body that cannot be decoded is `none`. Headers are reduced to `Location` and the `If-Match` entity tag (a natural number). ProblemDetails is a cause string plus offending identifiers.
* **NF profile.** Only the attributes the clauses name are typed (`nfInstanceId`, `nfType`, `nfStatus`, `heartBeatTimer`, `nfServices`, `customInfo`, `load`, `sharedDataIds`, `nrfInfo`); every other attribute, vendor-specific ones included, is an opaque key-value list stored unchanged. Services are names only.
* **JSON Patch.** Only the operations the clauses need are modelled (`PatchOp`, `SdOp`); a patch is applied atomically and a failure is a 409. Annex B (which attributes the NRF adds or changes in a response) is not modelled: the response body is the stored profile, as the text allows ("complete NF Profile").
* **Heart-beat.** A heart-beat is a PATCH made only of status and load operations that sets `nfStatus` to `REGISTERED` or `UNDISCOVERABLE`. The check that the NF contacts the NRF in time is the NRF's supervision, not a request, and is not modelled; an OA&M interval change is the request `oamSetHeartBeat`.
* **Redirection and internal errors** are configuration flags (`redirectTo`, `internalError`) that apply to every request.
* **Entity tags** are counters bumped when the profile changes.
* **Unsupported feature.** Shared Data requests answer 501 when "Shared-Data-Registration" is not supported (TS 29.500 general behaviour, not a numbered requirement of these clauses).
