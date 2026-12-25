# Waivers of the UeContext group (TS 38.413 clause 8.3)

Normative sentences that are not formalized as machine behaviour, with the reason.
Every other requirement of clause 8.3 is linked with `@[req]` to a declaration, except
8.3.1.2-036 and 8.3.4.2-020 (the node may ask the core network for MT communication handling: not
modelled) and 8.3.1.2-046 (the requested location reporting of clause 8.12 is not started from the Initial
Context Setup).

| Requirement | Reason |
| --- | --- |
| REQ-38413-8.3.1.2-010 | Behaviour of the SMF (removal of the Additional Transport Layer Information); the SMF is outside the NG-RAN node and AMF models. |
| REQ-38413-8.3.6.2-007 | Waived only under the reading `RangingReading.asWritten` (default): the sentence refers to the HANDOVER REQUEST message, which does not belong to the CONNECTION ESTABLISHMENT INDICATION procedure; it is handled by the handover group and the Ranging and Sidelink Positioning service is outside the model, so no declaration is linked. Under `RangingReading.ceiIe` it is formalized (`connEstRulesFor`), see AMB-6403 and the section "Both readings" below. |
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

## Both readings (contested points)

Where the text allows two readings, the machine implements both and the node configuration (`GnbCfg`)
selects one; every safety theorem (`Theorems.lean`, `Composition/UeContext*.lean`) is stated for all
values of the parameters. The default is the reading that was implemented before the review of the
parameters. Each choice has an entry in `ambiguities.md`.

| ID | Requirements | Parameter | Readings |
| --- | --- | --- | --- |
| AMB-6401 | REQ-38413-8.3.3.4-001, REQ-38413-8.3.2.2-001 | `GnbCfg.relocExpiryReading : ExpiryReading` | `requestIfNone` (default): no second UE CONTEXT RELEASE REQUEST at the expiry of `TNGRELOCOverall` while the node's own request is unanswered; `requestAlways`: only a UE CONTEXT RELEASE COMMAND (the procedure initiated towards the node) suppresses the request, a pending request does not. |
| AMB-6402 | REQ-38413-8.3.12.2-001, -002, -006 | `GnbCfg.qosResume : QosResumeReading` | `flowLevel` (default): a PDU session with only some QoS flows admitted is admitted, the other flows are in the `QoS Flow Failed to Resume List` and released as QoS flows; `sessionLevel`: such a PDU session is a PDU session the node cannot admit (`PDU Session Resource Failed to Resume List`, released as a whole). |
| AMB-6403 | REQ-38413-8.3.6.2-007 | `GnbCfg.rangingCei : RangingReading` | `asWritten` (default): the sentence is about the HANDOVER REQUEST, nothing is done for a CONNECTION ESTABLISHMENT INDICATION; `ceiIe`: editorial slip, the IE of the CONNECTION ESTABLISHMENT INDICATION is stored and taken into account if supported. |
| AMB-6404 | REQ-38413-8.3.4.3-002 | `GnbCfg.failureUsesOldAmfId : Bool` | `false` (default): the UE CONTEXT MODIFICATION FAILURE carries the New AMF UE NGAP ID; `true`: the Old one ("may use ... New ... or Old ..."). Existing parameter, recorded here for completeness. |

Tests for every value: `Tests.lean` (`relocTwice`, `relocCmd`, `resQos`, `resReqQ`, `ceiRanging`, `mod7`).
Safety for all values: `relocExpiry_safe`, `relocExpiry_readings`, `resumeStep_partition`,
`recvCei_no_message` (`Theorems.lean`), and the composition theorems of `Composition/UeContext*.lean`,
which quantify over the whole `GnbCfg`.

## Finding fixed while composing the group

`recvRetrieve` (the AMF receiving a RETRIEVE UE INFORMATION) returned the empty `AmfState`, which
dropped the UE-associated logical NG-connection of the AMF. The procedure is not UE-associated; the
handler now keeps the state (`recvRetrieve s m`). Found by the identifier invariants of
`Composition/UeContextStep.lean` (`AmfBoth`, provenance of identifiers).
