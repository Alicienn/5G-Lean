# Waivers of the UeContext group (TS 38.413 clause 8.3)

Normative sentences that are not formalized as machine behaviour, with the reason.
Every other requirement of clause 8.3 is linked with `@[req]` to a declaration.

| Requirement | Reason |
| --- | --- |
| REQ-38413-8.3.1.2-010 | Behaviour of the SMF (removal of the Additional Transport Layer Information); the SMF is outside the NG-RAN node and AMF models. |
| REQ-38413-8.3.6.2-007 | The sentence refers to the HANDOVER REQUEST message, which does not belong to the CONNECTION ESTABLISHMENT INDICATION procedure; it is handled by the handover group and the Ranging and Sidelink Positioning service is outside the model. |
| REQ-38413-8.3.12.2-005 | Behaviour of the SMF (QoS Flow Failed to Resume List); the SMF is outside the model. The AMF only forwards the list built by the SMF. |
| REQ-38413-8.3.12.2-008 | The AMF considers that the NG-RAN node requests an immediate transition to RRC IDLE with Suspend as specified in TS 23.502: an AMF-internal decision, supplied to the model by the `AmfEnv` resume decision input. |

## Review triage

Findings of the blind review of this group that are justified modelling choices. The effects `Eff.use` and `Act.mtHandling` hand the received information to the environment of the node, which applies it "as specified elsewhere" (TS 23.501, TS 23.502, TS 38.304); the NG interface only determines which information is held and which uses are triggered.

| Requirement | Decision |
| --- | --- |
| REQ-38413-8.3.1.2-031, REQ-38413-8.3.4.2-015 | Considering the full PLMN as registration area and ignoring the TAI List for RRC Inactive is the consequence of the `use` effect on MICO All PLMN (`micoAllPlmnKey`); the TAI list is not interpreted by this model. |
| REQ-38413-8.3.1.2-030 | The check-and-update of the UE radio capability for paging is a use by the environment; the model emits the `use` effect for the sub-IE and the paging update for the top-level IE. |
| REQ-38413-8.3.12.2-001, REQ-38413-8.3.12.2-002 | Which PDU sessions or QoS flows the node can admit is a decision of the node environment, supplied in the `extra` IEs of the `resume` input; the model does not decide admission. |
| REQ-38413-8.3.12.2-008 | The Suspend Request Indication is read by the AMF resume decision (`AmfEnv`); see the waiver above. |
| REQ-38413-8.3.13.2-001 | The NR Paging Long eDRX Information for RRC INACTIVE is applied by the AMF paging logic (TS 38.304, TS 23.502), outside the interface model. |
