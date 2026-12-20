/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

# TS 29.502 handover model: waived requirements

The packet models SMF context state, tunnel selection, cancellation, execution, and access
switching. These sentences are individually waived because their content is an external
procedure reference or an opaque signalling payload that the compact state model does not
represent.

## Waived requirement IDs

* **REQ-29502-5.2.2.3.4.2-008** — Allows additional preparation request information when needed; the open-ended information elements are not enumerated by this compact request type.
* **REQ-29502-5.2.2.3.4.2-012** — Conditions a supported-features response on feature negotiation and the updated context's supported feature set; the model records requested features but does not implement feature negotiation.
* **REQ-29502-5.2.2.3.4.2-015** — Specifies the error response envelope for failed preparation; HTTP status and `SmContextUpdateError` serialization are outside the state model.
* **REQ-29502-5.2.2.3.4.2-016** — Requires an N2 unsuccessful-transfer payload carrying the failure cause; NGAP transfer encoding is not represented.
* **REQ-29502-5.2.2.3.4.2-017** — Constrains the application error cause to a table of defined errors; the error table and response cause type are outside this module.
* **REQ-29502-5.2.2.3.4.2-022** — Carries the target access resource-allocation failure cause in N2 SM information; the transfer payload is not represented.
* **REQ-29502-5.2.2.3.4.2-027** — Specifies the error response envelope after target resource allocation failure; HTTP and error structure serialization are outside the state model.
* **REQ-29502-5.2.2.3.4.2-028** — Requires a preparation-unsuccessful N2 transfer containing the cause; NGAP transfer encoding is not represented.
* **REQ-29502-5.2.2.3.4.2-029** — Requires a specific application error cause on target allocation failure; the error table and response cause type are outside this module.
* **REQ-29502-5.2.2.3.4.2-031** — Requires the AMF to initiate cancellation after a target-side NGAP failure; NGAP message handling is outside the SMF context transition model.
* **REQ-29502-5.2.2.3.4.3-005** — Carries the UE's LADN presence indication in the request; this model includes only the fallback rule for an absent indication and not LADN request payloads.
* **REQ-29502-5.2.2.3.4.3-006** — Carries an optional secondary RAT data usage report from the source access node; report encoding and accounting are outside the tunnel state model.
* **REQ-29502-5.2.2.3.4.3-007** — Allows additional request information when needed; the open-ended information elements are not enumerated by the compact handover state.
* **REQ-29502-5.2.2.3.4.3-013** — Delegates execution behavior to TS 23.501 clause 5.6.5; that external procedure is outside this TS 29.502 module.
* **REQ-29502-5.2.2.3.4.3-019** — Delegates intermediate-SMF handover-failure handling to clause 5.2.2.8.2.12; the intermediate-SMF procedure is outside this packet.
* **REQ-29502-5.2.2.3.5.1-001** — Delegates the end-to-end inter-access handover procedure to TS 23.502 clause 4.9.2; this packet models only the Update SM Context state effect.
* **REQ-29502-5.2.2.3.5.2-006** — Specifies the error response envelope when an access handover cannot proceed; HTTP status and `SmContextUpdateError` serialization are outside the state model.
* **REQ-29502-5.2.2.3.5.2-007** — Requires an N1 SM rejection payload in the error response; NAS message encoding is outside this module.
* **REQ-29502-5.2.2.3.5.2-008** — Permits network slice admission before tunnel establishment; slice admission policy and timing are outside the SM context state model.
