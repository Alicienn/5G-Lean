# Waivers of the UeContext group (TS 38.413 clause 8.3)

Normative sentences that are not formalized as machine behaviour, with the reason.
Every other requirement of clause 8.3 is linked with `@[req]` to a declaration.

| Requirement | Reason |
| --- | --- |
| REQ-38413-8.3.1.2-010 | Behaviour of the SMF (removal of the Additional Transport Layer Information); the SMF is outside the NG-RAN node and AMF models. |
| REQ-38413-8.3.6.2-007 | The sentence refers to the HANDOVER REQUEST message, which does not belong to the CONNECTION ESTABLISHMENT INDICATION procedure; it is handled by the handover group and the Ranging and Sidelink Positioning service is outside the model. |
| REQ-38413-8.3.12.2-005 | Behaviour of the SMF (QoS Flow Failed to Resume List); the SMF is outside the model. The AMF only forwards the list built by the SMF. |

## Review triage

All findings of the blind review of this group are fixed in the model (none is waived):

- 8.3.1.2-031, 8.3.4.2-015 (MICO All PLMN): the rule on the sub-IE emits `Eff.ignore` of the
  `TAI List for RRC Inactive` (root component 4 of the Core Network Assistance Information, when
  present) and `Eff.use fullPlmnRegistrationArea`.
- 8.3.1.2-030 (UE Radio Capability for Paging inside the Core Network Assistance Information):
  `icsAccept` checks and updates it (`computePagingCap`) exactly like the top-level IE.
- 8.3.12.2-001, 8.3.12.2-002, 8.3.12.2-006: the UE CONTEXT RESUME REQUEST is derived from the
  node admission decision (`ResumeAdmission`) applied to the suspended PDU sessions held in the UE
  context: failed sessions go to the `PDU Session Resource Failed to Resume List` with a cause, admitted
  sessions to the `PDU Session Resource Resume List` with the `UE Context Resume Request Transfer` that
  carries the `QoS Flow Failed to Resume List`; PDU sessions and QoS flows failed to resume (in the
  request and in the response, decoded by `OpenViews.resumeRespQosFailed`) are released.
- 8.3.12.2-008: the AMF reads the Suspend Request Indication (`AmfState.suspendRequested`,
  `AmfOut.considerSuspendRequest`) when it is supported; the answer (Suspend Response Indication) is the
  AMF resume decision "as specified in TS 23.502", an input of the model.
- 8.3.13.2-001: the `5GC Action` choice carries the NR Paging Long eDRX Information for RRC INACTIVE
  of "HLCom Activate" and the AMF passes it in `AmfOut.mtHandling`.

The effects `Eff.use` and `Act.mtHandling` hand the received information to the environment of the
node, which applies it "as specified elsewhere" (TS 23.501, TS 23.502, TS 38.304); the NG interface only
determines which information is held and which uses are triggered.
