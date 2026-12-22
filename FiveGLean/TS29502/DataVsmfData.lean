/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataPduSessionUpdatedData

/-!
# TS 29.502 clauses 6.1.6.2.15 to 6.1.6.2.17: updates towards the V-SMF and status notification

`VsmfUpdateData`, `VsmfUpdatedData` and `StatusNotification`.
-/

namespace FiveGLean.TS29502.Data.VsmfUpdate

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `VsmfUpdateData`. -/
inductive A where
  | requestIndication | sessionAmbr | qosFlowsAddModRequestList | qosFlowsRelRequestList
  | epsBearerInfo | assignEbiList | revokeEbiList | modifiedEbiList | pti | n1SmInfoToUe
  | alwaysOnGranted | hsmfPduSessionUri | newSmfId | newSmfPduSessionUri | supportedFeatures
  | cause | n1smCause | backOffTimer | maReleaseInd | maAcceptedInd | additionalCnTunnelInfo
  | dnaiList | n4Info | n4InfoExt1 | n4InfoExt2 | n4InfoExt3 | smallDataRateControlEnabled
  | qosMonitoringInfo | epsPdnCnxInfo | n9DataForwardingInd | n9InactivityTimer | hrsboInfo
  | localOffloadMgtInfo | altHplmnSnssai | pduSessionRetainInd | pendingUpdateInfoList
  | netLocInfoReqInd | uliChangeGranularity | serviceLevelAaContainer
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | sessionAmbrModified | flowsToAddOrModify | flowsToRelease | epsBearerInfoChanged
  | ebiAssignRequested | ebiRevocationRequested | arpChangedForAllocatedEbi
  | responseToUeRequest | n1SmNotInterpreted | alwaysOnCase | hsmfUriCase | newAnchorNotSignalled
  | featureSupported | maReleaseOverOneAccess | maUpgradeAccepted | maOtherAccessRequested
  | dnaiFromPcf | noMoreDnaiOfInterest | n4Control | n4ExtraControl | n4PsaChange | n4BpAndPsaChange
  | smallDataRateApplicabilityChanged | qosMonitoringActivated | toEpsWithN26Indication
  | epsPdnContextChanged | n9SimultaneousChange | hrsboUpdateNeeded | localOffloadingUpdate
  | retainForAlternativeHplmnSlice | netLocNeeded | uliGranularityNeeded | serviceLevelAaCommand
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.15-001"]
def requestIndication : R := shall .requestIndication .always ["request type"]

@[req "REQ-29502-6.1.6.2.15-002" "REQ-29502-6.1.6.2.15-003"]
def sessionAmbr : R := shall .sessionAmbr (.is .sessionAmbrModified) ["new Session AMBR"]

@[req "REQ-29502-6.1.6.2.15-004"]
def qosFlowsAddModRequestList : R :=
  shall .qosFlowsAddModRequestList (.is .flowsToAddOrModify)

@[req "REQ-29502-6.1.6.2.15-005"]
def qosFlowsRelRequestList : R := shall .qosFlowsRelRequestList (.is .flowsToRelease)

@[req "REQ-29502-6.1.6.2.15-006" "REQ-29502-6.1.6.2.15-007"]
def epsBearerInfo : R :=
  shall .epsBearerInfo (.is .epsBearerInfoChanged) ["epsBearerInfo of new or changed EBIs"]

/-- A received `epsBearerInfo` of an EBI is complete and replaces any earlier one of that EBI. -/
@[req "REQ-29502-6.1.6.2.15-008"]
def mergeEpsBearerInfo (stored received : List (Nat × String)) : List (Nat × String) :=
  received ++ stored.filter fun p => !received.any fun q => q.1 == p.1

@[req "REQ-29502-6.1.6.2.15-009"]
def assignEbiList : R := shall .assignEbiList (.is .ebiAssignRequested)

@[req "REQ-29502-6.1.6.2.15-010" "REQ-29502-6.1.6.2.15-011"]
def revokeEbiList : R := shall .revokeEbiList (.is .ebiRevocationRequested) ["EBIs to revoke"]

@[req "REQ-29502-6.1.6.2.15-012"]
def modifiedEbiList : R := shall .modifiedEbiList (.is .arpChangedForAllocatedEbi)

@[req "REQ-29502-6.1.6.2.15-013" "REQ-29502-6.1.6.2.15-014"]
def pti : R := shall .pti (.is .responseToUeRequest) ["PTI of the corresponding request"]

@[req "REQ-29502-6.1.6.2.15-015" "REQ-29502-6.1.6.2.15-016"]
def n1SmInfoToUe : R :=
  shall .n1SmInfoToUe (.is .n1SmNotInterpreted) ["n1SmInfoToUe binary data"]

@[req "REQ-29502-6.1.6.2.15-017" "REQ-29502-6.1.6.2.15-018"]
def alwaysOnGranted : R := shall .alwaysOnGranted (.is .alwaysOnCase) ["true", "false"]

@[req "REQ-29502-6.1.6.2.15-019" "REQ-29502-6.1.6.2.15-021"]
def hsmfPduSessionUri : R :=
  shall .hsmfPduSessionUri (.is .hsmfUriCase) ["PDU session resource URI in the H-SMF"]

@[req "REQ-29502-6.1.6.2.15-020"]
def hsmfPduSessionUriOtherwise : R :=
  shallNot .hsmfPduSessionUri (.not (.is .hsmfUriCase))

@[req "REQ-29502-6.1.6.2.15-022" "REQ-29502-6.1.6.2.15-023"]
def newSmfId : R :=
  permitted .newSmfId (.is .newAnchorNotSignalled) ["new anchor SMF instance ID"]

@[req "REQ-29502-6.1.6.2.15-024" "REQ-29502-6.1.6.2.15-025"]
def newSmfPduSessionUri : R :=
  shall .newSmfPduSessionUri (.has .newSmfId) ["PDU session resource URI in the new anchor SMF"]

@[req "REQ-29502-6.1.6.2.15-026"]
def supportedFeatures : R :=
  shall .supportedFeatures (.and (.has .hsmfPduSessionUri) (.is .featureSupported))

@[req "REQ-29502-6.1.6.2.15-027"]
def cause : R := permitted .cause .always ["cause of the modification"]

@[req "REQ-29502-6.1.6.2.15-028"]
def n1smCause : R := permitted .n1smCause .always ["5GSM cause as two hexadecimal characters"]

/-- A 5GSM cause as two hexadecimal characters of the cause value. -/
@[req "REQ-29502-6.1.6.2.15-029"]
def encodeN1smCause (cause : BitVec 8) : List Char :=
  FiveGLean.TS29502.Data.HsmfUpdateError.encode5gsmCause cause

/-- "Invalid mandatory information" is encoded as "60". -/
@[req "REQ-29502-6.1.6.2.15-030"]
theorem encode_cause_60 : encodeN1smCause 0x60 = ['6', '0'] := by decide

@[req "REQ-29502-6.1.6.2.15-031"]
def backOffTimer : R := permitted .backOffTimer .always ["back-off timer in seconds"]

@[req "REQ-29502-6.1.6.2.15-032" "REQ-29502-6.1.6.2.15-033"]
def maReleaseInd : R :=
  shall .maReleaseInd (.is .maReleaseOverOneAccess) ["access requested to be released"]

@[req "REQ-29502-6.1.6.2.15-034" "REQ-29502-6.1.6.2.15-035"]
def maAcceptedInd : R :=
  shall .maAcceptedInd (.is .maUpgradeAccepted) ["true"] (.is .maUpgradeAccepted)

@[req "REQ-29502-6.1.6.2.15-036" "REQ-29502-6.1.6.2.15-037"]
def additionalCnTunnelInfo : R :=
  shall .additionalCnTunnelInfo (.is .maOtherAccessRequested)
    ["additional N9 tunnel of the UPF"]

@[req "REQ-29502-6.1.6.2.15-038" "REQ-29502-6.1.6.2.15-039"]
def dnaiList : R :=
  shall .dnaiList (.and (.is .dnaiFromPcf) (.not (.is .noMoreDnaiOfInterest)))
    ["DNAIs relevant for the PDU session"] (.not (.is .noMoreDnaiOfInterest))

/-- With no more DNAI of interest, `dnaiList` is present and encoded as an empty array. -/
@[req "REQ-29502-6.1.6.2.15-042"]
def dnaiListEmptied : R :=
  shall .dnaiList (.is .noMoreDnaiOfInterest) ["[]"] (.is .noMoreDnaiOfInterest)

/-- With DTSSA-Ext1 the list should be the full list of DNAIs of interest, without those supported
by the anchor SMF. -/
@[req "REQ-29502-6.1.6.2.15-040"]
def dnaiListFull (ofInterest anchorSupported : List String) : List String :=
  ofInterest.filter fun d => !anchorSupported.contains d

/-- The DNAIs the I-SMF knows after an update: unchanged when `dnaiList` is absent; an empty array
means that there is no more DNAI of interest. -/
@[req "REQ-29502-6.1.6.2.15-041" "REQ-29502-6.1.6.2.15-042"]
def updateDnaiList (stored : List String) (received : Option (List String)) : List String :=
  received.getD stored

@[req "REQ-29502-6.1.6.2.15-043"]
def n4Info : R := permitted .n4Info (.is .n4Control)

@[req "REQ-29502-6.1.6.2.15-044"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraControl)

@[req "REQ-29502-6.1.6.2.15-045"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4PsaChange)

@[req "REQ-29502-6.1.6.2.15-046"]
def n4InfoExt3 : R := permitted .n4InfoExt3 (.is .n4BpAndPsaChange)

@[req "REQ-29502-6.1.6.2.15-047" "REQ-29502-6.1.6.2.15-048"]
def smallDataRateControlEnabled : R :=
  shall .smallDataRateControlEnabled (.is .smallDataRateApplicabilityChanged) ["true", "false"]

@[req "REQ-29502-6.1.6.2.15-049"]
def qosMonitoringInfo : R := permitted .qosMonitoringInfo (.is .qosMonitoringActivated)

@[req "REQ-29502-6.1.6.2.15-050"]
def epsPdnCnxInfo : R := shall .epsPdnCnxInfo (.is .toEpsWithN26Indication)

@[req "REQ-29502-6.1.6.2.15-051"]
def epsPdnCnxInfoChanged : R := shall .epsPdnCnxInfo (.is .epsPdnContextChanged)

@[req "REQ-29502-6.1.6.2.15-052" "REQ-29502-6.1.6.2.15-053"]
def n9DataForwardingInd : R :=
  shall .n9DataForwardingInd (.is .n9SimultaneousChange) ["true", "false"]

@[req "REQ-29502-6.1.6.2.15-054"]
def n9InactivityTimer : R :=
  permitted .n9InactivityTimer .always ["inactivity detection timer in seconds"]

@[req "REQ-29502-6.1.6.2.15-055"]
def hrsboInfo : R := permitted .hrsboInfo (.is .hrsboUpdateNeeded) ["HR-SBO information"]

/-- Received HR-SBO information replaces any earlier one. -/
@[req "REQ-29502-6.1.6.2.15-056"]
def replaceHrsbo {I : Type} (received stored : Option I) : Option I :=
  received.orElse fun _ => stored

@[req "REQ-29502-6.1.6.2.15-057"]
def localOffloadMgtInfo : R := permitted .localOffloadMgtInfo (.is .localOffloadingUpdate)

/-- Received Local Offloading Management information replaces any earlier one. -/
@[req "REQ-29502-6.1.6.2.15-058"]
def replaceLocalOffload {I : Type} (received stored : Option I) : Option I :=
  received.orElse fun _ => stored

@[req "REQ-29502-6.1.6.2.15-059" "REQ-29502-6.1.6.2.15-060"]
def altHplmnSnssai : R :=
  shall .altHplmnSnssai (.is .retainForAlternativeHplmnSlice) ["alternative HPLMN S-NSSAI"]

@[req "REQ-29502-6.1.6.2.15-061" "REQ-29502-6.1.6.2.15-062"]
def pduSessionRetainInd : R :=
  shall .pduSessionRetainInd (.is .retainForAlternativeHplmnSlice) ["true"]

/-- The information listed may be piggybacked later: the I-SMF or V-SMF should not send an Update
that carries only changes of listed information; a new list replaces the earlier one. -/
@[req "REQ-29502-6.1.6.2.15-063" "REQ-29502-6.1.6.2.15-064"]
def updateShouldWait (pending changed : List String) : Bool :=
  !changed.isEmpty && changed.all fun c => pending.contains c

@[req "REQ-29502-6.1.6.2.15-065"]
def replacePending (stored : List String) (received : Option (List String)) : List String :=
  received.getD stored

@[req "REQ-29502-6.1.6.2.15-066" "REQ-29502-6.1.6.2.15-067"]
def netLocInfoReqInd : R := shall .netLocInfoReqInd (.is .netLocNeeded) ["true"]

@[req "REQ-29502-6.1.6.2.15-068" "REQ-29502-6.1.6.2.15-070"]
def uliChangeGranularity : R :=
  permitted .uliChangeGranularity (.is .uliGranularityNeeded) ["ULI change granularity"]

/-- With `uliChangeGranularity`, a ULI change at that granularity is reported immediately. -/
@[req "REQ-29502-6.1.6.2.15-069"]
def reportUliImmediately {G : Type} [BEq G] (needed : Option G) (changedAt : List G) : Bool :=
  match needed with
  | some g => changedAt.contains g
  | none => false

@[req "REQ-29502-6.1.6.2.15-071"]
def serviceLevelAaContainer : R :=
  permitted .serviceLevelAaContainer (.is .serviceLevelAaCommand)

/-- All rules of the table. -/
def rules : List R :=
  [requestIndication, sessionAmbr, qosFlowsAddModRequestList, qosFlowsRelRequestList,
    epsBearerInfo, assignEbiList, revokeEbiList, modifiedEbiList, pti, n1SmInfoToUe,
    alwaysOnGranted, hsmfPduSessionUri, hsmfPduSessionUriOtherwise, newSmfId,
    newSmfPduSessionUri, supportedFeatures, cause, n1smCause, backOffTimer, maReleaseInd,
    maAcceptedInd, additionalCnTunnelInfo, dnaiList, dnaiListEmptied, n4Info, n4InfoExt1, n4InfoExt2, n4InfoExt3,
    smallDataRateControlEnabled, qosMonitoringInfo, epsPdnCnxInfo, epsPdnCnxInfoChanged,
    n9DataForwardingInd, n9InactivityTimer, hrsboInfo, localOffloadMgtInfo, altHplmnSnssai,
    pduSessionRetainInd, netLocInfoReqInd, uliChangeGranularity, serviceLevelAaContainer]

#guard !valid rules (ctx []) (msg [])
#guard valid rules (ctx []) (msg [(.requestIndication, "request type")])
#guard mergeEpsBearerInfo [(5, "a"), (6, "b")] [(5, "c")] == [(5, "c"), (6, "b")]
#guard updateDnaiList ["x"] (some []) == []

end FiveGLean.TS29502.Data.VsmfUpdate

namespace FiveGLean.TS29502.Data.VsmfUpdated

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `VsmfUpdatedData`. -/
inductive A where
  | qosFlowsAddModList | qosFlowsRelList | qosFlowsFailedtoAddModList
  | qosFlowsVsmfRejectedAddModList | qosFlowsFailedtoRelList | n1SmInfoFromUe | unknownN1SmInfo
  | ueLocation | ueTimeZone | addUeLocation | assignedEbiList | failedToAssignEbiList
  | releasedEbiList | secondaryRatUsageReport | secondaryRatUsageInfo | n4Info | n4InfoExt1
  | n4InfoExt2 | n4InfoExt3 | modifiedEbiListNotDelivered | ecnMarkingCongestionInfoStatus
  | pduSetSupportInd | qosMonitoringPdSupported | qosMonitoringPdMethods
  | qosMonitoringCongestionSupported | availBitRateMonSupported | serviceLevelAaContainer
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | flowsEstablishedOrModified | flowsReleased | flowsFailedToAddModify | flowsFailedToRelease
  | knownN1SmNotInterpreted | unknownN1SmReceived | locationAvailable | timeZoneAvailable
  | netLocRequested | previousAnTypeNon3gpp | threeGppLocationAvailable | ebisAssigned
  | ebiAssignFailed | ebiRevocationOrAmfRevoked | secondaryRatReport | n4Response
  | n4ExtraResponse | n4PsaChange | n4BpAndPsaChange | modifiedEbiNotDeliverable
  | ecnStatusReceived | pduSetIndicatorReceived | qmeSupported | pdCapabilityChanged
  | pdMonitoringSupported | emeciSupported | congestionCapabilityChanged | avabitSupported
  | bitRateCapabilityChanged | serviceLevelAaComplete
  deriving DecidableEq, Repr

abbrev R := Rule A F String

/-- Flows were successfully established, modified or released. -/
def flowsChanged : Cond A F := .or (.is .flowsEstablishedOrModified) (.is .flowsReleased)

@[req "REQ-29502-6.1.6.2.16-001" "REQ-29502-6.1.6.2.16-002"]
def qosFlowsAddModList : R :=
  shall .qosFlowsAddModList (.is .flowsEstablishedOrModified)

@[req "REQ-29502-6.1.6.2.16-003"]
def qosFlowsRelList : R := shall .qosFlowsRelList (.is .flowsReleased)

@[req "REQ-29502-6.1.6.2.16-004"]
def qosFlowsFailedtoAddModList : R :=
  shall .qosFlowsFailedtoAddModList (.is .flowsFailedToAddModify)

@[req "REQ-29502-6.1.6.2.16-005" "REQ-29502-6.1.6.2.16-006"]
def qosFlowsVsmfRejectedAddModList : R :=
  permitted .qosFlowsVsmfRejectedAddModList (.has .qosFlowsFailedtoAddModList)
    ["QFIs failed due to rejection by the V-SMF"]

/-- The N1 message that reverts rules and parameters of failed flows covers only flows that the
V-SMF did not reject; when the V-SMF rejected all of them, no message is sent. -/
@[req "REQ-29502-6.1.6.2.16-007" "REQ-29502-6.1.6.2.16-008"]
def n1RevertFlows (failed rejectedByVsmf : List Nat) : Option (List Nat) :=
  let rest := failed.filter fun q => !rejectedByVsmf.contains q
  if rest.isEmpty then none else some rest

@[req "REQ-29502-6.1.6.2.16-009"]
def qosFlowsFailedtoRelList : R :=
  shall .qosFlowsFailedtoRelList (.is .flowsFailedToRelease)

@[req "REQ-29502-6.1.6.2.16-010" "REQ-29502-6.1.6.2.16-011"]
def n1SmInfoFromUe : R :=
  shall .n1SmInfoFromUe (.is .knownN1SmNotInterpreted) ["n1SmInfoFromUe binary data"]

@[req "REQ-29502-6.1.6.2.16-012" "REQ-29502-6.1.6.2.16-013"]
def unknownN1SmInfo : R :=
  shall .unknownN1SmInfo (.is .unknownN1SmReceived) ["unknownN1SmInfo binary data"]

@[req "REQ-29502-6.1.6.2.16-014" "REQ-29502-6.1.6.2.16-016"]
def ueLocation : R :=
  shall .ueLocation (.and (.is .locationAvailable) flowsChanged) ["UE location information"]

@[req "REQ-29502-6.1.6.2.16-015"]
def ueLocationRequested : R :=
  shall .ueLocation (.and (.is .netLocRequested) (.is .locationAvailable))

@[req "REQ-29502-6.1.6.2.16-017" "REQ-29502-6.1.6.2.16-019"]
def ueTimeZone : R :=
  shall .ueTimeZone (.and (.is .timeZoneAvailable) flowsChanged) ["new UE time zone"]

@[req "REQ-29502-6.1.6.2.16-018"]
def ueTimeZoneRequested : R :=
  shall .ueTimeZone (.and (.is .netLocRequested) (.is .timeZoneAvailable))

@[req "REQ-29502-6.1.6.2.16-020" "REQ-29502-6.1.6.2.16-021"]
def addUeLocation : R :=
  permitted .addUeLocation
    (.and (.is .previousAnTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.16-022" "REQ-29502-6.1.6.2.16-023"]
def assignedEbiList : R := shall .assignedEbiList (.is .ebisAssigned) ["assigned EBIs"]

@[req "REQ-29502-6.1.6.2.16-024"]
def failedToAssignEbiList : R := shall .failedToAssignEbiList (.is .ebiAssignFailed)

@[req "REQ-29502-6.1.6.2.16-025" "REQ-29502-6.1.6.2.16-026"]
def releasedEbiList : R :=
  shall .releasedEbiList (.is .ebiRevocationOrAmfRevoked) ["EBIs released at the AMF"]

@[req "REQ-29502-6.1.6.2.16-027"]
def secondaryRatUsageReport : R :=
  permitted .secondaryRatUsageReport (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.16-028"]
def secondaryRatUsageInfo : R := permitted .secondaryRatUsageInfo (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.16-029"]
def n4Info : R := permitted .n4Info (.is .n4Response)

@[req "REQ-29502-6.1.6.2.16-030"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraResponse)

@[req "REQ-29502-6.1.6.2.16-031"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4PsaChange)

@[req "REQ-29502-6.1.6.2.16-032"]
def n4InfoExt3 : R := permitted .n4InfoExt3 (.is .n4BpAndPsaChange)

@[req "REQ-29502-6.1.6.2.16-033" "REQ-29502-6.1.6.2.16-034"]
def modifiedEbiListNotDelivered : R :=
  should .modifiedEbiListNotDelivered (.is .modifiedEbiNotDeliverable) ["true"]

@[req "REQ-29502-6.1.6.2.16-035" "REQ-29502-6.1.6.2.16-036"]
def ecnMarkingCongestionInfoStatus : R :=
  shall .ecnMarkingCongestionInfoStatus (.is .ecnStatusReceived)
    ["QoS flows with ECN or congestion monitoring status"]

@[req "REQ-29502-6.1.6.2.16-037" "REQ-29502-6.1.6.2.16-038"]
def pduSetSupportInd : R :=
  shall .pduSetSupportInd (.is .pduSetIndicatorReceived) ["true", "false"]

@[req "REQ-29502-6.1.6.2.16-039" "REQ-29502-6.1.6.2.16-040"]
def qosMonitoringPdSupported : R :=
  shall .qosMonitoringPdSupported (.and (.is .qmeSupported) (.is .pdCapabilityChanged))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.16-041" "REQ-29502-6.1.6.2.16-042"]
def qosMonitoringPdMethods : R :=
  should .qosMonitoringPdMethods
    (.and (.has .qosMonitoringPdSupported) (.is .pdMonitoringSupported))
    ["supported packet delay monitoring methods"]

@[req "REQ-29502-6.1.6.2.16-043" "REQ-29502-6.1.6.2.16-044"]
def qosMonitoringCongestionSupported : R :=
  shall .qosMonitoringCongestionSupported (.and (.is .qmeSupported)
    (.and (.is .emeciSupported) (.is .congestionCapabilityChanged)))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.16-045" "REQ-29502-6.1.6.2.16-046"]
def availBitRateMonSupported : R :=
  shall .availBitRateMonSupported
    (.and (.is .avabitSupported) (.is .bitRateCapabilityChanged))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.16-047"]
def serviceLevelAaContainer : R :=
  permitted .serviceLevelAaContainer (.is .serviceLevelAaComplete)

/-- All rules of the table. -/
def rules : List R :=
  [qosFlowsAddModList, qosFlowsRelList, qosFlowsFailedtoAddModList,
    qosFlowsVsmfRejectedAddModList, qosFlowsFailedtoRelList, n1SmInfoFromUe, unknownN1SmInfo,
    ueLocation, ueLocationRequested, ueTimeZone, ueTimeZoneRequested, addUeLocation,
    assignedEbiList, failedToAssignEbiList, releasedEbiList, secondaryRatUsageReport,
    secondaryRatUsageInfo, n4Info, n4InfoExt1, n4InfoExt2, n4InfoExt3,
    modifiedEbiListNotDelivered, ecnMarkingCongestionInfoStatus, pduSetSupportInd,
    qosMonitoringPdSupported, qosMonitoringPdMethods, qosMonitoringCongestionSupported,
    availBitRateMonSupported, serviceLevelAaContainer]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.netLocRequested, .locationAvailable]) (msg [])
#guard n1RevertFlows [1, 2] [2] == some [1]

end FiveGLean.TS29502.Data.VsmfUpdated

namespace FiveGLean.TS29502.Data.Status

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `StatusNotification`. -/
inductive A where
  | statusInfo | smallDataRateStatus | apnRateStatus | targetDnaiInfo | oldPduSessionRef
  | newSmfId | epsPdnCnxInfo | interPlmnApiRoot | intraPlmnApiRoot
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ciotAndSmallDataStatus | ciotAndApnStatus | ssc23ReestablishmentOrIsmf | statusUnchanged
  | ssc3RuntimeCoordination | statusUpdated | causeChangedAnchorSmf | epsPdnContextChanged
  | interPlmnInfoChanged
  deriving DecidableEq, Repr

abbrev R := Rule A F String

/-- `resourceStatus` UPDATED with cause CHANGED_ANCHOR_SMF. -/
def anchorChanged : Cond A F := .and (.is .statusUpdated) (.is .causeChangedAnchorSmf)

@[req "REQ-29502-6.1.6.2.17-001"]
def statusInfo : R := shall .statusInfo .always ["status of the PDU session"]

@[req "REQ-29502-6.1.6.2.17-002" "REQ-29502-6.1.6.2.17-003"]
def smallDataRateStatus : R :=
  shall .smallDataRateStatus (.is .ciotAndSmallDataStatus) ["small data rate status"]

@[req "REQ-29502-6.1.6.2.17-004" "REQ-29502-6.1.6.2.17-005"]
def apnRateStatus : R :=
  shall .apnRateStatus (.is .ciotAndApnStatus) ["APN rate control status"]

@[req "REQ-29502-6.1.6.2.17-006" "REQ-29502-6.1.6.2.17-007"]
def targetDnaiInfo : R :=
  shall .targetDnaiInfo (.is .ssc23ReestablishmentOrIsmf) ["target DNAI information"]

@[req "REQ-29502-6.1.6.2.17-008" "REQ-29502-6.1.6.2.17-009" "REQ-29502-6.1.6.2.17-010"]
def oldPduSessionRef : R :=
  shall .oldPduSessionRef (.and (.is .statusUnchanged) (.is .ssc3RuntimeCoordination))
    ["absolute URI of the PDU session in the old SMF"]

@[req "REQ-29502-6.1.6.2.17-011" "REQ-29502-6.1.6.2.17-012"]
def newSmfId : R := permitted .newSmfId anchorChanged ["new H-SMF or SMF instance ID"]

@[req "REQ-29502-6.1.6.2.17-013" "REQ-29502-6.1.6.2.17-014"]
def epsPdnCnxInfo : R :=
  shall .epsPdnCnxInfo (.is .epsPdnContextChanged) ["EPS PDN context on the new anchor SMF"]

@[req "REQ-29502-6.1.6.2.17-015" "REQ-29502-6.1.6.2.17-016"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.and (.is .interPlmnInfoChanged) anchorChanged) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.17-017" "REQ-29502-6.1.6.2.17-018"]
def intraPlmnApiRoot : R :=
  should .intraPlmnApiRoot (.and (.is .interPlmnInfoChanged) anchorChanged) ["intra-PLMN apiRoot"]

/-- All rules of the table. -/
def rules : List R :=
  [statusInfo, smallDataRateStatus, apnRateStatus, targetDnaiInfo, oldPduSessionRef, newSmfId,
    epsPdnCnxInfo, interPlmnApiRoot, intraPlmnApiRoot]

#guard !valid rules (ctx []) (msg [])
#guard missingRecommended rules (ctx [.interPlmnInfoChanged, .statusUpdated,
  .causeChangedAnchorSmf]) (msg []) == [.interPlmnApiRoot, .intraPlmnApiRoot]

end FiveGLean.TS29502.Data.Status
