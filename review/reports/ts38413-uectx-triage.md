# TS 38.413 UeContext review triage

- F1 (8.3.1.2-031, 8.3.4.2-015, MICO All PLMN ignores TAI List): accepted; modelled as a `use` effect, the TAI list is not interpreted (Waivers.md, Review triage).
- F2 (8.3.12.2-001/002, Failed to Resume lists): accepted; admission is an environment decision passed in the `extra` IEs.
- F3 (8.3.12.2-006, release of failed PDU sessions): fixed; `resumeStep` now also releases and removes the PDU sessions the node itself reports in the Failed to Resume List of the request. QoS flow level release remains outside the PDU-session granularity of the model.
- F4 (8.3.12.2-008, Suspend Request Indication): accepted; AMF-internal decision supplied by the resume decision input (existing waiver, now also in Review triage).
- F6 (8.3.13.2-001, NR Paging Long eDRX): accepted; applied by AMF paging logic outside the interface model.
- F19 (8.3.1.2-030, UE Radio Capability for Paging in CNAI): accepted; sub-IE emits a `use` effect, the update itself is performed by the environment.
