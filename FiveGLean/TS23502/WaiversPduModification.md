# Waivers and abstractions: TS 23.502 clauses 4.3.3.1, 4.3.3.2, 4.3.3.3

Every requirement of clauses 4.3.3.2 and 4.3.3.3 is linked with `@[req]` in
`FiveGLean/TS23502/PduModification.lean` except the following five items (clause 4.3.3.1
has no extracted normative requirement IDs):

* **REQ-23502-4.3.3.2-001**: introductory sentence introducing the list of step-1 trigger events; the individual triggers are formalized in `ModTriggerKind`, `ModSmfTrigger`, `modUeBuildRequest`, `modPcfStep`, `modRanReleaseFlow`, and `modAmfCeModeB`.
* **REQ-23502-4.3.3.2-009**: provenance and internal encoding of the Port Management Information Container received from DS-TT are specified in TS 23.501 clause 5.28.3; this procedure model carries it as an opaque `Option Nat` field (`ModUeRequest.portMgmtInfo`).
* **REQ-23502-4.3.3.2-011**: illustrative examples of causes triggering a PCF-initiated SM Policy Association Modification (clauses 4.16.5.2 and 4.3.6.2 step 5); represented as input variants of `ModPcfTrigger`.
* **REQ-23502-4.3.3.2-018**: cross-reference to local policy and (R)AN triggers specified in clauses 4.2.6 and 4.9.1; represented abstractly as `ModSmfTrigger.localPolicy` and `ModSmfTrigger.ranTriggered`.
* **REQ-23502-4.3.3.2-021**: transport-network TSN CNC Status group interworking (CN-TL/AN-TL) is defined in TS 23.501 clause 4.4.8; represented abstractly by `ModSmfTrigger.tnCncStatusGroup`.
