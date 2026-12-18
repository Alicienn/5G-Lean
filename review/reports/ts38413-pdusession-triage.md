# Triage of the V3 review of PDU session management (TS 38.413 clause 8.2)

Every medium finding was re-checked against the raw clause text (`raw/38/38413/8.2.*.md`)
and the ASN.1. Outcome recorded in `FiveGLean/TS38413/PduSession/Waivers.md` ("Review triage").

- F1 (8.2.3.2-039): FIXED. The failed tunnel is identified by the DL NG-U UP TNL of the User Plane Failure Indication (`ModTransfer.upFail`); `release` removes only that bearer and its QoS flows. Raw: "trigger the PDU Session Resource Notify procedure to release the tunnel and the associated QoS flows."
- F2 (8.2.3.2-038, -040, -041): FIXED. `ModOk.upAct` is mandatory and `upActOf` always yields one of the three actions for a supporting node (theorem `upActOf_isSome`). Raw: "shall, if supported, consider that the NG-U tunnel ... experienced a user plane failure, and perform one of the below actions".
- F3 (8.2.3.2-024): FIXED. A flow with an UL NG-U UP TNL Information (`QosFlow.ulTnl`) fails unless the response carries its DL TNL. Raw: "if the *UL NG-U UP TNL Information* IE is included, the NG-RAN node shall, if supported, include the *DL NG-U UP TNL Information* IE in the *QoS Flow Add or Modify Response Item* IE".
- F4 (8.2.3.2-029, -033): FIXED. Per-bearer UL TNL (`Sess.ulOf`, `redUlOf`) updated from the (UL, DL) pairs of the UL NG-U UP TNL Modify List. Raw: "update the transport layer information for the uplink data accordingly for the concerned transport bearers identified by the *DL NG-U UP TNL Information* IE".
- F5 (8.2.1.2-013, -014; 8.2.3.2-034, -036): FIXED. UL TNL lists in the requests, redundant bearers (`redBearers`) in the responses. Raw: "shall include the *Redundant QoS Flow per TNL Information* IE in the *PDU Session Resource Setup Response Transfer* IE".
- F6 (8.2.3.2-004): FIXED. The S-NSSAI is the `id-S-NSSAI` extension IE of the item. Raw: "the NG-RAN node shall replace the previously provided S-NSSAI by the received S-NSSAI for the concerned PDU session".
- F7 (8.2.3.2-037): FIXED. IE values stored; only the rates present are updated. Raw: "only update the maximum integrity protected data rate uplink and/or the maximum integrity protected data rate downlink".
- F8 (8.2.1.2-024): FIXED. Result IEs carry the value, equal to the performed state. Raw: "shall notify whether it performed the user plane integrity protection or ciphering by including the *Integrity Protection Result* IE or *Confidentiality Protection Result* IE".
- F9 (8.2.1.2-067): FIXED. Raw says "should": the AMF may resend the UE AMBR (`resendAmbr`); the slice list is no longer tied to `ambrSent`. Raw: "The *UE Aggregate Maximum Bit Rate* IE should be sent to the NG-RAN node if the AMF has not sent it previously."
- F10 (8.2.1.4-004): DISPUTED. Raw: "For each PDU session resource which failed to be setup, the *PDU Session Resource Setup Unsuccessful Transfer* IE shall be included containing a cause value" (8.2.1.2); the Response Transfer requires the mandatory *QoS Flow per TNL Information* IE (`dLQosFlowPerTNLInformation QosFlowPerTNLInformation`, `associatedQosFlowList SIZE(1..maxnoofQosFlows)` in the ASN.1), so a session with no established flow cannot be reported in a Response Transfer.
- F13 (8.2.5.2-016): FIXED. `Sess.deassociateDrb` clears only the DRB of the flow, which stays in the UE context. Raw: "de-associate the corresponding DRB for the concerned QoS flow".

Counts: fixed 10, disputed 1 (medium findings F1-F10, F13).
