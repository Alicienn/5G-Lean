# TS 38.413 mobility (clause 8.4) review triage

All medium findings are FIXED in the model unless a part is DISPUTED with the quoted sentence.

- F1 fixed: rules `hoUeAmbr`, `hoMobilityRestrictionStore`, `hoUeSecurityCapabilities`, `hoSecurityContext`, `hoUeSliceMbr`, `hoPduSetQos` (Tests: F1 guards).
- F2 fixed for the items derivable from the request: UP TNL information, QoS flows (every requested flow in exactly one of the setup/failed lists), redundant UP TNL, ECN status, PDU Set based Handling Indicator. Disputed: Data Forwarding Accepted ("The *Data Forwarding Accepted* IE if the data forwarding for the QoS flow is accepted."), forwarding tunnels ("it may include the *DL Forwarding UP TNL Information* IE"), Global RAN Node ID of Secondary NG-RAN Node ("if the redundancy requirement is fulfilled using a secondary NG-RAN node, the NG-RAN node shall, if supported, include ..."): node decisions. Security result: optional in the IE definition ("Security Result | O", 9.3.4.11) and without condition in 8.4.2.2 ("The security result associated to the PDU session.").
- F3 fixed: `directPathOk`; the container must contain the Direct Forwarding Path Availability IE when the Source Node ID is received and the node decides the path is available.
- F4 fixed: `npnAccessOk`; required for a CAG target cell, inter-system handover from E-UTRAN.
- F5 fixed and tested (the setup list is ignored, no id, no failed entry; the condition now also requires the Mobile IAB Authorized IE and the feature support, as in "In addition, if the *No PDU Session Indication* IE is contained in the HANDOVER REQUEST message, the NG-RAN node shall, if supported, ...").
- F6 fixed earlier (cause "no resources" in the unsuccessful transfer).
- F7 fixed: one DAPS Response Information for each requested DRB, no "supported" gate. Disputed (failure behaviour): "If the target NG-RAN node does not admit any of the PDU session resources, or a failure occurs during the Handover Preparation, it shall send the HANDOVER FAILURE message to the AMF with an appropriate cause value." (8.4.2.3).
- F9 fixed: `accessRestrictionsOf` and the `accessRestrictions` output (absence of the Mobility Restriction List, particular ARP value, Allowed PNI-NPN List).
- F10 fixed: `mdtIgnoredKeys`; the directives carry the handling `ignore` for "Logged MDT only" and "PNI-NPN Based MDT".
- F13 fixed: `rrcStateChange` and `psReportInit` produce the RRC INACTIVE TRANSITION REPORT messages ("single RRC connected state report", "subsequent state transition report", UE state).
- F14 fixed and tested: no SMF directive with PDU Session ID 0; the condition includes the UE being a (mobile) IAB-MT and the support ("If the UE is a mobile IAB-MT and the *PDU Session ID* IE contained in the HANDOVER REQUIRED message indicates no PDU session identity assigned as defined in TS 24.007 [58], the AMF shall, if supported, ...").
- F15 fixed and tested (a control scenario shows the Switched List rule firing with a PDU session).
- F16 fixed: on the expiry of TNGRELOCoverall the node requests the AMF to release the UE context ("If the UE Context Release procedure is not initiated towards the NG-RAN node before the expiry of the timer TNGRELOCOverall, the NG-RAN node shall request the AMF to release the UE context." 8.3.3.4); no HANDOVER CANCEL is sent. The earlier behaviour was a modelling choice contradicted by this sentence.
- F19 fixed: `psTransferOk` and `psFailedTransferOk`; a PATH SWITCH REQUEST whose transfer lacks the accepted QoS flows is not sent.
