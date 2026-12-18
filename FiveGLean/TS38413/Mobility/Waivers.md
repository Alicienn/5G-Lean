# Waivers: TS 38.413 clause 8.4 (Mobility)

No requirement of clause 8.4 is waived: all 300 requirement IDs are linked with `@[req]`.

Several IE-handling sentences are formalized as data-driven rules (`Rules.lean`) whose effect is a
`Directive` for the environment (the NG-RAN node or AMF internals). The model fixes the observable
behaviour (message, state, directive); the internal action itself ("use it for paging", "use it
for MDT", ...) is outside the model.

## Review triage

Findings of the blind review (see `review/reports/ts38413-mobility-triage.md`). Every finding is
fixed in the model except the parts disputed below, each with the sentence of the clause that shows
that nothing more is required.

Fixed:

- F1: the sentences of "Upon receipt of the HANDOVER REQUEST message" (UE AMBR, Mobility
  Restriction List, UE Security Capabilities, Security Context, UE Slice Maximum Bit Rate List, PDU
  Set QoS parameters) are rules (`hoUeAmbr`, `hoMobilityRestrictionStore`,
  `hoUeSecurityCapabilities`, `hoSecurityContext`, `hoUeSliceMbr`, `hoPduSetQos`); the
  configuration of the PDU sessions is the `admit` directive.
- F2: `ackTransferOk` checks, per PDU session, the UP transport layer information, that every QoS
  flow of the request is reported in exactly one of the QoS Flow Setup Response List and the QoS
  Flow Failed to Setup List, the redundant UP transport layer information when the request carries
  a redundant UL one, the ECN status when a QoS flow requests it, and the PDU Set based Handling
  Indicator when supported. A session that fails the check is reported as failed.
- F3: when the Source Node ID is received and the node decides that the direct forwarding path is
  available, the Target to Source Transparent Container must contain the Direct Forwarding Path
  Availability IE (`directPathOk`).
- F4: the NPN Access Information IE is required for a CAG target cell in an inter-system handover
  from E-UTRAN (`npnAccessOk`).
- F5, F14, F15: tested; the No PDU Session paths also require the IAB-MT context stated by the
  sentences (mobile IAB-MT for the HANDOVER REQUIRED, IAB-MT or mobile IAB-MT for the PATH SWITCH
  REQUEST, Mobile IAB Authorized for the HANDOVER REQUEST) and the feature support.
- F7: one DAPS Response Information for each DRB requested with DAPS, no "supported" gate.
- F9: the roaming and access restrictions of the UE are decided by `accessRestrictionsOf` (no
  restriction without Mobility Restriction List or with the particular ARP value; CAG access only
  with the Allowed PNI-NPN List) and reported with the `accessRestrictions` output.
- F10: the Network Slice Area Scope of MDT is ignored when the MDT Activation is "Logged MDT only", the
  PNI-NPN Area Scope of MDT when the Area Scope of MDT is "PNI-NPN Based MDT" (`mdtIgnoredKeys`,
  directive with the handling `ignore`).
- F13: the RRC INACTIVE TRANSITION REPORT messages are produced (`rrcStateChange`, `psReportInit`) for
  "subsequent state transition report" and "single RRC connected state report".
- F16: on the expiry of TNGRELOCoverall the node requests the AMF to release the UE context
  (8.3.3.4-001) with the cause "TNGRELOCoverall expiry"; the HANDOVER CANCEL is no longer sent.
- F19: the Path Switch Request Transfer must carry the DL NG-U UP TNL information and the list of
  accepted QoS flows, plus the PDU Set based Handling Indicator and the ECN status when supported
  (`psTransferOk`); each failed setup transfer carries a cause (`psFailedTransferOk`). A PATH SWITCH
  REQUEST that lacks it is not sent (`invalidTransfer`).

Disputed (not required by the clause):

- F2, the remaining items of the Handover Request Acknowledge Transfer list. "The *Data Forwarding
  Accepted* IE if the data forwarding for the QoS flow is accepted." and "In case of intra-system
  handover, if the target NG-RAN node accepts the downlink data forwarding ..., it may include the
  *DL Forwarding UP TNL Information* IE" are decisions of the node (presence is the decision, there
  is nothing to check it against). "If the *PDU Session Type* IE is set to "ethernet" and the
  redundancy requirement is fulfilled using a secondary NG-RAN node, the NG-RAN node shall, if
  supported, include the *Global RAN Node ID of Secondary NG-RAN Node* IE": whether a secondary node
  is used is internal to the node. "The security result associated to the PDU session." has no
  condition in the clause and the IE is optional in the transfer definition (clause 9.3.4.11:
  "Security Result | O"), so no presence rule can be derived.
- F7, failure behaviour. The clause gives no reaction to a missing DAPS response; the model follows
  "If the target NG-RAN node does not admit any of the PDU session resources, or a failure occurs
  during the Handover Preparation, it shall send the HANDOVER FAILURE message to the AMF with an
  appropriate cause value." (8.4.2.3), and never emits an acknowledge that lacks content required by
  the clause (`checkAdmitted_conform`).
- F9, the use of the Mobility Restriction List ("determine a target for subsequent mobility action",
  "select a proper SCG", "assign proper RNA(s)") is the `consider` directive of the node.
- F14, the "consider ... and behave as specified in TS 23.501" part of the AMF and of the node is a
  directive for the environment.
