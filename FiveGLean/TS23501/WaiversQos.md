# Waivers and abstractions: TS 23.501 clauses 5.7.1 and 5.7.2

Every one of the 122 normative sentences in TS 23.501 clauses 5.7.1 and 5.7.2 is linked with
`@[req]` in `FiveGLean/TS23501/Qos.lean`; none is waived.

The following modelling abstractions apply:

* **Abstract packets and filters.** `QosPacket` captures protocol, source/destination ports, and
  VLAN tag rather than full IP/Ethernet frame headers; `QosPacketFilter` uses optional field
  equalities and an explicit `matchAll` flag. Unstructured PDU sessions bypass packet filters and
  match the default QoS rule directly (`QosRule.matches`).
* **External TS references.** PCC rule contents, dynamic PCC deployment, and PCF policy decisions
  (TS 23.503), NAS QoS signalling encoding (TS 24.501), N4 PDR/QER encoding (clause 5.8 / TS 29.244),
  and procedure sequencing (TS 23.502) are represented as explicit boolean/option inputs to the
  SMF, NG-RAN, UPF, and UE functions. Wireline-specific parameters (clause 5.7.2.9, TS 23.316)
  have no requirement IDs in `.cache/REQS.txt`.
* **Standardized Non-GBR 5QIs.** `qosStandardizedNonGbr5Qis` records the Non-GBR 5QI values from
  Table 5.7.4-1 of Release 19 (5, 6, 7, 8, 9, 10, 69, 70, 79, 80).
* **Alternative QoS Profile ordering.** `qosFindBestAlt` evaluates `alts` in list order, assuming
  the SMF provides the list sorted from highest to lowest priority; no monotonicity constraint is
  imposed on GFBR, PDB, or PER values across entries.
* **Notification control hysteresis and timers.** RAN hysteresis before declaring recovery and
  the SMF configured timer after handover are abstracted as boolean parameters
  (`explicitDegradeWithinTimer`, `ulOk`, `dlOk`, `forceRelease`).
* **Post-handover subsequent notifications (REQ-23501-5.7.2.4.1-011).** Handover acceptance under
  an Alternative QoS Profile sets `treatedAsNotified := true` in `qosRanAdmissionWithAlt`; subsequent
  notifications are then produced by `qosNotifStepNoAlt` / `qosNotifStepWithAlt`.
* **UE-Slice-MBR feasibility and pre-emption.** Rate values are natural numbers (e.g. kbps).
  `qosSliceAdmitGbr` and `qosSliceAggregateOk` check the numerical GFBR and aggregate bounds;
  pre-emption decisions under resource contention reuse `QosArp.canPreEmpt`.
* **Permissive and recommendation sentences.** Sentences using `may`, `should`, or `should not`
  (such as `REQ-23501-5.7.1.1-005`, `REQ-23501-5.7.1.4-004`, `REQ-23501-5.7.1.8-008`,
  `REQ-23501-5.7.2.2-003`, `REQ-23501-5.7.2.2-008`) are formalized as computable predicates or
  data constructors (`QosFlow.defaultShouldBeNonGbr`, `qosDefaultReflectiveRecommended`,
  `qosUeEnforcesMfbr`, `QosArp.isServingNetworkAuthorized`, `QosArp.defaultFlowSafe`,
  `QosRoamingAction`).
