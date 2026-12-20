# Waivers and abstractions: TS 29.244 clause 5.4

One hundred and forty-six of the one hundred and forty-eight normative sentences of TS 29.244 clause 5.4 (5.4.3–5.4.17) are linked with `@[req]` in `Pcc.lean`. The remaining two requirements delegate normative behaviour to external 3GPP Technical Specifications and are waived below:

* **REQ-29244-5.4.10-001**: Preserving EPC online and offline charging requirements for the PS domain across a split SGW, PGW, and TDF architecture references the complete charging specification in TS 32.251, which is outside this TS 29.244 module; the PFCP-level usage measurement, quota, threshold, final-quota redirect, and monitoring-time mechanisms are formalized in `5.4.10-002` through `5.4.10-008`.
* **REQ-29244-5.4.11-005**: Provisioning the FAR identified by `FAR ID for Quota Action` according to the `sdfHandl` instruction received from the PCF or local policies is defined externally by TS 29.512 (and operator policy); the zero-quota trigger and FAR-ID-for-Quota-Action plumbing are formalized in `REQ-29244-5.4.11-004` and `measureTraffic`.
