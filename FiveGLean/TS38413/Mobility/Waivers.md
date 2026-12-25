# Waivers: TS 38.413 clause 8.4 (Mobility)

No requirement of clause 8.4 is waived. The requirements that are not linked with `@[req]` are
listed under "Sentences the rule tables do not cover in full" below.

Several IE-handling sentences are formalized as data-driven rules (`Rules.lean`) whose effect is a
`Directive` for the environment (the NG-RAN node or AMF internals), with each IE value and the
identities of the list items that contain it. The model fixes the observable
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

Contested readings (both implemented, selected by `Cfg.readings`, see `ambiguities.md` AMB-6201 to
AMB-6208). The disputed items are no longer waived: the machine implements the strict and the
relaxed reading of each sentence, and the safety theorems hold for every value of the parameter
(they are proved for every `Cfg`). `fwdOk` carries the `@[req]` links of 8.4.2.2-008 and -011.
8.4.2.2-020 and -030 are checked but not linked: the model never reads their condition (the PDU
Session Type "ethernet", the use of indirect data forwarding), which the caller folds into
`FwdChoice.secondary` and `FwdChoice.dlFwd`.

| ID | REQ | Sentence | `strict` | `relaxed` (default, former behaviour) |
|---|---|---|---|---|
| AMB-6201 | 8.4.2.2-008 | "The *Data Forwarding Accepted* IE if the data forwarding for the QoS flow is accepted." | every QoS flow whose forwarding the node accepted (`FwdChoice.dataFwdAccepted`) has the IE in the QoS Flow Setup Response List | presence is the decision of the node, not checked |
| AMB-6202 | 8.4.2.2-011 | "The security result associated to the PDU session." | every admitted session carries the Security Result IE | optional ("Security Result \| O", 9.3.4.11), not checked |
| AMB-6203 | 8.4.2.2-020 | "... redundancy requirement is fulfilled using a secondary NG-RAN node, the NG-RAN node shall, if supported, include the *Global RAN Node ID of Secondary NG-RAN Node* IE" | the IE is present for the sessions in `FwdChoice.secondary` (if the node supports it, key `hoAckSecondaryNode`) | not checked |
| AMB-6204 | 8.4.2.2-023 | "... it may include the *DL Forwarding UP TNL Information* IE" (intra-system) | the IE is present for the sessions in `FwdChoice.dlFwd` | "may": not checked |
| AMB-6205 | 8.4.2.2-024 | "... it may include the *UL Forwarding UP TNL Information* IE" (intra-system) | present for the sessions in `FwdChoice.ulFwd` | not checked |
| AMB-6206 | 8.4.2.2-027 | "... the target NG-RAN node may include the *DL Forwarding UP TNL Information* IE for the DRB" | a DRB of the Data Forwarding Response DRB List carries it for the sessions in `FwdChoice.drbFwd` | not checked |
| AMB-6207 | 8.4.2.2-030 | "... it shall include the *DL Forwarding UP TNL Information* IE" (inter-system, indirect forwarding) | the IE is present for the sessions in `FwdChoice.dlFwd` when the handover is not intra-system | not checked |
| AMB-6208 | F7, 8.4.2.3 | failure behaviour when the acknowledge would lack content required of the Target to Source Transparent Container (DAPS Response Information 8.4.2.2-091/092, Direct Forwarding Path Availability 8.4.2.2-095/096, NPN Access Information 8.4.2.2-032) | (default) HANDOVER FAILURE with "no resources" | the acknowledge is sent as built by the node; only "no admitted session" or a failed preparation (8.4.2.3-001) give a HANDOVER FAILURE |

The conditions of the sentences ("accepts the data forwarding", "secondary NG-RAN node") are
decisions of the node and are inputs of the allocation result (`AllocResult.fwd`). Under a `strict`
reading a session whose transfer lacks the required content is reported as failed in the
acknowledge (cause "no resources"), as for the other content checks (`ackTransferOk`,
`checkAdmitted_conform`). The 8.4.2.2-030 sentence names the *PDU Session Resource Setup Response
Transfer* IE; the model reads it as the DL Forwarding UP TNL Information of the Handover Request
Acknowledge Transfer (the only transfer IE of the acknowledge), AMB-6207.

Still not required by the clause (unchanged):

- F9, the use of the Mobility Restriction List ("determine a target for subsequent mobility action",
  "select a proper SCG", "assign proper RNA(s)") is the `consider` directive of the node.
- F14, the "consider ... and behave as specified in TS 23.501" part of the AMF and of the node is a
  directive for the environment.

## Sentences the rule tables do not cover in full (not linked)

- 8.4.2.2-056 and 8.4.4.2-046 (CN MT Communication Handling): the rules `hoCnMtComm` and
  `psCnMtComm` report the IE to the node, but the request for CN based MT communication handling
  that the node may then make is not modelled.
- 8.4.2.2-100 (active MBS session list): the rule `hoMbsActive` passes the list on, but nothing
  identifies the joined MBS sessions to be considered inactive.
- 8.4.2.4-004, -005 and -006 (serving PLMN not supported, Allowed PNI-NPN List or Serving NID not
  giving access to the target cell): `rejectReason?` rejects, but it takes the outcome of each
  condition from the node configuration and reads neither the IEs nor the Target Cell ID.
- 8.4.1.3-002 (PNI-NPN information of the cell in HANDOVER PREPARATION FAILURE), 8.4.2.2-119
  (Partially Allowed NSSAI), 8.4.4.2-030, -031, -032 (CN packet delay budgets, burst arrival
  time), -061, -063, -065, -067, -091 (V2X, A2X and ProSe authorization), -070, -073, -076,
  -079, -094 (sidelink, A2X and ProSe AMBR), -089 (MDT PLMN list), -101 (Partially Allowed
  NSSAI), -102 (Ranging and Sidelink Positioning service information): the sentences replace,
  update or overwrite something the node already stores. The rules only report the received IE
  with the handling `replace` or `update`; `GnbState` keeps no such value, so nothing is replaced.
  Modelling a UE context in `GnbState` would link them again.
- 8.4.2.2-123 (area scope "defined only by" the Network Slice Area Scope and the Area Scope of
  MDT): the directive carries the slice scope only.
