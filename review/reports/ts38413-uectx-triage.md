# TS 38.413 UeContext review triage

Status of every medium finding. All are FIXED in the Lean model; none is disputed.

- F1 (8.3.1.2-031, 8.3.4.2-015, MICO All PLMN ignores TAI List): fixed. The MICO All PLMN rule (`cnaiRules`) emits `Eff.ignore taiListForInactiveKey` (when the TAI List for RRC Inactive is present) and `Eff.use fullPlmnRegistrationArea`. Tests `mico1`, `mico2` and `cnaiMsg` guards. Quote: "consider that the registration area for the UE is the full PLMN and ignore the *TAI List for RRC Inactive* IE".
- F2 (8.3.12.2-001/002, Failed to Resume lists): fixed. `resumeStep` takes a `ResumeAdmission` (node admission and QoS flow level decision) and derives the PDU Session Resource Resume List (with the UE Context Resume Request Transfer carrying the QoS Flow Failed to Resume List) and the Failed to Resume List (with cause) from the suspended PDU sessions of the UE context; the lists in `extra` are replaced. Tests `res1`, `resReq` guards.
- F3 (8.3.12.2-006, release of failed PDU sessions): fixed; now also at QoS flow granularity (`releaseQosFlows`, request side from `ResumeAdmission.qosFailed`, response side from `OpenViews.resumeRespQosFailed`).
- F4 (8.3.12.2-008, Suspend Request Indication): fixed. `recvResumeReq` reads the IE (if supported), sets `AmfState.suspendRequested` and emits `AmfOut.considerSuspendRequest`. Tests `res5`, `res6`, `res7`. The AMF answer is its decision per TS 23.502 (input `resumeDecision`).
- F6 (8.3.13.2-001, NR Paging Long eDRX): fixed. The 5GC Action choice carries the NR Paging Long eDRX Information for RRC INACTIVE for HLCom Activate; `AmfOut.mtHandling` carries it (none for HLCom Deactivate). Tests `mt1`, `mt3`.
- F19 (8.3.1.2-030, UE Radio Capability for Paging in CNAI): fixed. `icsAccept` triggers the check-and-update (`computePagingCap`, UE RADIO CAPABILITY INFO INDICATION) for the sub-IE of the Core Network Assistance Information as for the top-level IE. Tests `pag1`, `pag2`.
