/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.11: `HsmfUpdateData`

The attribute table of the Update request that the V-SMF or I-SMF sends to the H-SMF or SMF.
-/

namespace FiveGLean.TS29502.Data.HsmfUpdate

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `HsmfUpdateData` (`fiveGMmCauseValue` is `5gMmCauseValue`, `notifyList` is the
`NotifyList` row). -/
inductive A where
  | requestIndication | pei | vcnTunnelInfo | icnTunnelInfo | additionalCnTunnelInfo
  | servingNetwork | anType | additionalAnType | ratType | ueLocation | ueTimeZone
  | addUeLocation | pauseCharging | pti | n1SmInfoFromUe | unknownN1SmInfo
  | qosFlowsRelNotifyList | qosFlowsVsmfRejectedList | qosFlowsNotifyList | notifyList
  | epsBearerId | hoPreparationIndication | revokeEbiList | cause | ngApCause | fiveGMmCauseValue
  | alwaysOnRequested | epsInterworkingInd | secondaryRatUsageReport | secondaryRatUsageInfo
  | anTypeCanBeChanged | maReleaseInd | maNwUpgradeInd | maRequestInd | unavailableAccessInd
  | psaInfo | ulclBpInfo | n4Info | n4InfoExt1 | n4InfoExt2 | presenceInLadn | vsmfPduSessionUri
  | ismfPduSessionUri | vsmfId | ismfId | iupfId | vSmfServiceInstanceId | iSmfServiceInstanceId
  | dlServingPlmnRateCtl | dnaiList | supportedFeatures | roamingChargingProfile
  | moExpDataCounter | vplmnQos | securityResult | upSecurityInfo | amfNfId | guami
  | secondaryRatUsageDataReportContainer | smPolicyNotifyInd | pcfUeCallbackInfo
  | satelliteBackhaulCat | maxIntegrityProtectedDataRateUl | maxIntegrityProtectedDataRateDl
  | upCnxState | ecsAddrConfigInfos | hrsboInfo | localOffloadMgtInfo | altSnssai
  | nsReplTerminInd | disasterRoamingInd | pduSetSupportInd | ecnMarkingCongestionInfoStatus
  | qosMonitoringPdSupported | qosMonitoringPdMethods | qosMonitoringCongestionSupported
  | availBitRateMonSupported | udmGroupId | amfResynchedInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | peiAvailableNotYetProvided | vcnTunnelCase | icnTunnelCase | additionalTunnelChangedOrMa
  | servingNetworkChanged | accessTypeChanged | maResourcesOverOtherAccess
  | ratTypeAvailableAndChanged | ueLocationToReport | ueTimeZoneToReport | anTypeNon3gpp
  | threeGppLocationAvailable | pauseChargingEnabled | pauseChargingStartOrStop
  | ueRequestedModificationOrRelease
  | knownN1SmNotInterpreted | unknownN1SmReceived | qosFlowsReleased
  | flowsRejectedAtEstablishment | gbrNotificationCase | upSecurityEnforcementCase
  | handoverRejectedUpSecurity | epsHandoverExecutionN26 | noResourceAllocated
  | epsPreparationOrExecutionN26OrN2Ismf | preparationInProgress | executionOrN2IsmfExecution
  | ebiRevocation | pcscfOr5gAnOrSliceReleaseProcedure | ngapCauseForwardable
  | fivegmmCauseForwardable | alwaysOnAllowed | epsInterworkingForwardable
  | secondaryRatReport | accessTypeCanBeChangedCase | oneAccessReleaseRequested
  | maUpgradeAllowed | maEstablishment | accessUnavailable | psaInsertedOrRemoved
  | ulclBpInserted | n4TrafficReporting | n4ExtraReporting | n4PsaChange | xnIsmfChangeLadn
  | vsmfChanged | ismfChanged | iupfInsertedOrChanged | dlRateControlChanged
  | dlRateControlDisabled | ismfChangeHandoverN16a | featureSupportedByNew
  | interPlmnVsmfChange | moExceptionDataFromAmf | securityResultFromRan
  | upSecurityFromXn | amfIdInUpdateSmContext | epsHandoverSecondaryRatReports
  | smPolicyNotifyNewFromAmf | smPolicyNotifyRequired | fiveGsatBackhaulCase
  | integrityRateFromUe | serviceRequestUpToBeEstablished | upActivatedToSync
  | qosMonitoringNgRanReport | ecsModifiedByNef | hrsboAuthorizationCase
  | hrsboInfoChanged | localOffloadingApplies | transferToAlternativeSnssai
  | replacedSnssaiAvailable | disasterRoaming | pduSetSupportChanged | ecnStatusCase
  | qmeSupported | pdReportable | targetAmfWithoutQme | emeciSupported
  | congestionReportable | avabitSupported | bitRateReportable | targetAmfWithoutAvabit
  | pdMonitoringSupported | udmGroupFromAmf | dataResynchInitiated
  deriving DecidableEq, Repr

abbrev R := Rule A F String

/-- A change of the V-SMF or I-SMF. -/
def smfChanged : Cond A F := .or (.has .vsmfId) (.has .ismfId)

@[req "REQ-29502-6.1.6.2.11-001"]
def requestIndication : R := shall .requestIndication .always ["request type"]

@[req "REQ-29502-6.1.6.2.11-002" "REQ-29502-6.1.6.2.11-003"]
def pei : R := shall .pei (.is .peiAvailableNotYetProvided) ["permanent equipment identifier"]

@[req "REQ-29502-6.1.6.2.11-004" "REQ-29502-6.1.6.2.11-005"]
def vcnTunnelInfo : R :=
  shall .vcnTunnelInfo (.is .vcnTunnelCase) ["new N9 tunnel on the visited CN side"]

@[req "REQ-29502-6.1.6.2.11-006" "REQ-29502-6.1.6.2.11-007"]
def icnTunnelInfo : R := shall .icnTunnelInfo (.is .icnTunnelCase) ["new N9 tunnel of the I-UPF"]

@[req "REQ-29502-6.1.6.2.11-008" "REQ-29502-6.1.6.2.11-009"]
def additionalCnTunnelInfo : R :=
  shall .additionalCnTunnelInfo (.is .additionalTunnelChangedOrMa)
    ["additional N9 tunnel of the UPF"]

@[req "REQ-29502-6.1.6.2.11-010"]
def servingNetwork : R :=
  shall .servingNetwork (.is .servingNetworkChanged) ["serving PLMN ID, with NID for SNPN"]

@[req "REQ-29502-6.1.6.2.11-011" "REQ-29502-6.1.6.2.11-012"]
def anType : R := shall .anType (.is .accessTypeChanged) ["new access network type"]

@[req "REQ-29502-6.1.6.2.11-013"]
def additionalAnTypeValue : R :=
  permitted .additionalAnType .always ["additional access network type"]

@[req "REQ-29502-6.1.6.2.11-014"]
def additionalAnType : R := shall .additionalAnType (.is .maResourcesOverOtherAccess)

@[req "REQ-29502-6.1.6.2.11-015"]
def ratType : R := shall .ratType (.is .ratTypeAvailableAndChanged) ["RAT type used by the UE"]

@[req "REQ-29502-6.1.6.2.11-016" "REQ-29502-6.1.6.2.11-017"]
def ueLocation : R :=
  shall .ueLocation (.is .ueLocationToReport) ["new UE location information"]

@[req "REQ-29502-6.1.6.2.11-018" "REQ-29502-6.1.6.2.11-019"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneToReport) ["new UE time zone"]

@[req "REQ-29502-6.1.6.2.11-020" "REQ-29502-6.1.6.2.11-021"]
def addUeLocation : R :=
  permitted .addUeLocation (.and (.is .anTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.11-022" "REQ-29502-6.1.6.2.11-023"]
def pauseCharging : R :=
  shall .pauseCharging (.and (.is .pauseChargingEnabled) (.is .pauseChargingStartOrStop))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.11-024" "REQ-29502-6.1.6.2.11-025"]
def pti : R := shall .pti (.is .ueRequestedModificationOrRelease) ["PTI received from the UE"]

@[req "REQ-29502-6.1.6.2.11-026" "REQ-29502-6.1.6.2.11-027"]
def n1SmInfoFromUe : R :=
  shall .n1SmInfoFromUe (.is .knownN1SmNotInterpreted) ["n1SmInfoFromUe binary data"]

@[req "REQ-29502-6.1.6.2.11-028" "REQ-29502-6.1.6.2.11-029"]
def unknownN1SmInfo : R :=
  shall .unknownN1SmInfo (.is .unknownN1SmReceived) ["unknownN1SmInfo binary data"]

@[req "REQ-29502-6.1.6.2.11-030" "REQ-29502-6.1.6.2.11-031"]
def qosFlowsRelNotifyList : R :=
  shall .qosFlowsRelNotifyList (.or (.is .qosFlowsReleased) (.is .flowsRejectedAtEstablishment))

@[req "REQ-29502-6.1.6.2.11-032" "REQ-29502-6.1.6.2.11-033"]
def qosFlowsVsmfRejectedList : R :=
  permitted .qosFlowsVsmfRejectedList (.has .qosFlowsRelNotifyList) ["QFIs rejected by the V-SMF"]

/-- The N1 message that the H-SMF sends to remove rules and parameters of rejected flows covers only
flows that the V-SMF did not reject; when the V-SMF rejected all of them, no message is sent. -/
@[req "REQ-29502-6.1.6.2.11-034" "REQ-29502-6.1.6.2.11-035"]
def n1RemovalFlows (rejected rejectedByVsmf : List Nat) : Option (List Nat) :=
  let rest := rejected.filter fun q => !rejectedByVsmf.contains q
  if rest.isEmpty then none else some rest

@[req "REQ-29502-6.1.6.2.11-036" "REQ-29502-6.1.6.2.11-037"]
def qosFlowsNotifyList : R := shall .qosFlowsNotifyList (.is .gbrNotificationCase)

@[req "REQ-29502-6.1.6.2.11-038" "REQ-29502-6.1.6.2.11-039"]
def notifyList : R :=
  shall .notifyList (.or (.is .upSecurityEnforcementCase) (.is .handoverRejectedUpSecurity))

/-- The notification cause of an unfulfilled UP integrity or ciphering enforcement. -/
@[req "REQ-29502-6.1.6.2.11-040"]
def upSecurityNotifyCause (integrityFulfilled cipheringFulfilled : Bool) : Option String :=
  if integrityFulfilled && cipheringFulfilled then none else some "UP_SEC_NOT_FULFILLED"

@[req "REQ-29502-6.1.6.2.11-041" "REQ-29502-6.1.6.2.11-042"]
def epsBearerId : R :=
  shall .epsBearerId (.is .epsHandoverExecutionN26) ["EPS bearer IDs handed over to 5GS"]
    (.not (.is .noResourceAllocated))

@[req "REQ-29502-6.1.6.2.11-043"]
def epsBearerIdEmpty : R := holds .epsBearerId ["empty array"] (.is .noResourceAllocated)

@[req "REQ-29502-6.1.6.2.11-044" "REQ-29502-6.1.6.2.11-045"]
def hoPreparationIndication : R :=
  shall .hoPreparationIndication (.is .epsPreparationOrExecutionN26OrN2Ismf) ["true", "false"]

/-- Whether the PGW-C/SMF switches the DL user plane: not while a preparation is in progress; then
with the N9 tunnel information of `vcnTunnelInfo` or `icnTunnelInfo`. -/
@[req "REQ-29502-6.1.6.2.11-046" "REQ-29502-6.1.6.2.11-047"]
def dlSwitchTunnel {T : Type} (preparation : Bool) (vcn icn : Option T) : Option T :=
  if preparation then none else vcn.orElse fun _ => icn

@[req "REQ-29502-6.1.6.2.11-048"]
def hoPreparationTrue : R :=
  holds .hoPreparationIndication ["true"] (.is .preparationInProgress)

@[req "REQ-29502-6.1.6.2.11-049"]
def hoPreparationFalse : R :=
  holds .hoPreparationIndication ["false"] (.is .executionOrN2IsmfExecution)

@[req "REQ-29502-6.1.6.2.11-050" "REQ-29502-6.1.6.2.11-051"]
def revokeEbiList : R := shall .revokeEbiList (.is .ebiRevocation) ["EBIs to revoke"]

@[req "REQ-29502-6.1.6.2.11-052" "REQ-29502-6.1.6.2.11-053"]
def cause : R :=
  shall .cause (.is .pcscfOr5gAnOrSliceReleaseProcedure) ["NF service consumer cause"]

@[req "REQ-29502-6.1.6.2.11-054" "REQ-29502-6.1.6.2.11-055"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseForwardable) ["NGAP cause"]

@[req "REQ-29502-6.1.6.2.11-056"]
def fiveGMmCauseValue : R := shall .fiveGMmCauseValue (.is .fivegmmCauseForwardable)

@[req "REQ-29502-6.1.6.2.11-057" "REQ-29502-6.1.6.2.11-058"]
def alwaysOnRequested : R := shall .alwaysOnRequested (.is .alwaysOnAllowed) ["true"]
  (.is .alwaysOnAllowed)

@[req "REQ-29502-6.1.6.2.11-059" "REQ-29502-6.1.6.2.11-060"]
def epsInterworkingInd : R :=
  permitted .epsInterworkingInd (.is .epsInterworkingForwardable) ["EPS interworking indication"]

@[req "REQ-29502-6.1.6.2.11-061"]
def secondaryRatUsageReport : R :=
  permitted .secondaryRatUsageReport (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.11-062"]
def secondaryRatUsageInfo : R := permitted .secondaryRatUsageInfo (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.11-063" "REQ-29502-6.1.6.2.11-064"]
def anTypeCanBeChanged : R :=
  shall .anTypeCanBeChanged (.is .accessTypeCanBeChangedCase) ["true"]
    (.is .accessTypeCanBeChangedCase)

@[req "REQ-29502-6.1.6.2.11-065" "REQ-29502-6.1.6.2.11-066"]
def maReleaseInd : R :=
  shall .maReleaseInd (.is .oneAccessReleaseRequested) ["access to be released"]

@[req "REQ-29502-6.1.6.2.11-067" "REQ-29502-6.1.6.2.11-068"]
def maNwUpgradeInd : R := shall .maNwUpgradeInd (.is .maUpgradeAllowed) ["true", "false"]

@[req "REQ-29502-6.1.6.2.11-069" "REQ-29502-6.1.6.2.11-070"]
def maRequestInd : R := shall .maRequestInd (.is .maEstablishment) ["true"] (.is .maEstablishment)

@[req "REQ-29502-6.1.6.2.11-071" "REQ-29502-6.1.6.2.11-072"]
def unavailableAccessInd : R :=
  shall .unavailableAccessInd (.is .accessUnavailable) ["unavailable access"]

@[req "REQ-29502-6.1.6.2.11-073"]
def psaInfo : R := shall .psaInfo (.is .psaInsertedOrRemoved)

@[req "REQ-29502-6.1.6.2.11-074"]
def ulclBpInfo : R := shall .ulclBpInfo (.is .ulclBpInserted)

@[req "REQ-29502-6.1.6.2.11-075"]
def n4Info : R := permitted .n4Info (.is .n4TrafficReporting)

@[req "REQ-29502-6.1.6.2.11-076"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraReporting)

@[req "REQ-29502-6.1.6.2.11-077"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4PsaChange)

@[req "REQ-29502-6.1.6.2.11-078" "REQ-29502-6.1.6.2.11-079"]
def presenceInLadn : R := shall .presenceInLadn (.is .xnIsmfChangeLadn) ["IN", "OUT"]

@[req "REQ-29502-6.1.6.2.11-080" "REQ-29502-6.1.6.2.11-081"]
def vsmfPduSessionUri : R :=
  shall .vsmfPduSessionUri (.is .vsmfChanged) ["PDU session callback URI in the new V-SMF"]

@[req "REQ-29502-6.1.6.2.11-082" "REQ-29502-6.1.6.2.11-083"]
def ismfPduSessionUri : R :=
  shall .ismfPduSessionUri (.is .ismfChanged) ["PDU session callback URI in the new I-SMF"]

@[req "REQ-29502-6.1.6.2.11-084" "REQ-29502-6.1.6.2.11-085"]
def vsmfId : R := shall .vsmfId (.is .vsmfChanged) ["new V-SMF identifier"]

@[req "REQ-29502-6.1.6.2.11-086" "REQ-29502-6.1.6.2.11-087"]
def ismfId : R := shall .ismfId (.is .ismfChanged) ["new I-SMF identifier"]

@[req "REQ-29502-6.1.6.2.11-088" "REQ-29502-6.1.6.2.11-089"]
def iupfId : R := shall .iupfId (.is .iupfInsertedOrChanged) ["I-UPF instance ID"]

@[req "REQ-29502-6.1.6.2.11-090" "REQ-29502-6.1.6.2.11-091" "REQ-29502-6.1.6.2.11-092"]
def vSmfServiceInstanceId : R :=
  permitted .vSmfServiceInstanceId (.is .vsmfChanged) ["serviceInstanceId of the new V-SMF"]

@[req "REQ-29502-6.1.6.2.11-093" "REQ-29502-6.1.6.2.11-094" "REQ-29502-6.1.6.2.11-095"]
def iSmfServiceInstanceId : R :=
  permitted .iSmfServiceInstanceId (.is .ismfChanged) ["serviceInstanceId of the new I-SMF"]

@[req "REQ-29502-6.1.6.2.11-096" "REQ-29502-6.1.6.2.11-097"]
def dlServingPlmnRateCtl : R :=
  shall .dlServingPlmnRateCtl (.is .dlRateControlChanged)
    ["maximum DL NAS data PDUs per deci hour"] (.not (.is .dlRateControlDisabled))

@[req "REQ-29502-6.1.6.2.11-098"]
def dlServingPlmnRateCtlDisabled : R :=
  holds .dlServingPlmnRateCtl ["null"] (.is .dlRateControlDisabled)

@[req "REQ-29502-6.1.6.2.11-099" "REQ-29502-6.1.6.2.11-100"]
def dnaiList : R :=
  shall .dnaiList (.is .ismfChangeHandoverN16a) ["DNAIs supported by the new I-SMF"]

@[req "REQ-29502-6.1.6.2.11-101"]
def supportedFeatures : R :=
  shall .supportedFeatures (.and smfChanged (.is .featureSupportedByNew))

/-- On a change of V-SMF or I-SMF an absent `supportedFeatures` means that the new one supports
none. -/
@[req "REQ-29502-6.1.6.2.11-102"]
def newSmfFeatures (change : Bool) (features : Option (List Nat)) (stored : List Nat) : List Nat :=
  if change then features.getD [] else features.getD stored

@[req "REQ-29502-6.1.6.2.11-103" "REQ-29502-6.1.6.2.11-104"]
def roamingChargingProfile : R :=
  permitted .roamingChargingProfile (.is .interPlmnVsmfChange) ["VPLMN roaming charging profile"]

@[req "REQ-29502-6.1.6.2.11-105" "REQ-29502-6.1.6.2.11-106"]
def moExpDataCounter : R :=
  shall .moExpDataCounter (.is .moExceptionDataFromAmf) ["MO exception data counter"]

@[req "REQ-29502-6.1.6.2.11-107"]
def vplmnQos : R := permitted .vplmnQos .always ["VPLMN QoS of the default QoS flow"]

@[req "REQ-29502-6.1.6.2.11-108" "REQ-29502-6.1.6.2.11-109"]
def securityResult : R := shall .securityResult (.is .securityResultFromRan) ["security result"]

@[req "REQ-29502-6.1.6.2.11-110" "REQ-29502-6.1.6.2.11-111"]
def upSecurityInfo : R :=
  shall .upSecurityInfo (.is .upSecurityFromXn) ["user plane security information"]

@[req "REQ-29502-6.1.6.2.11-112" "REQ-29502-6.1.6.2.11-113"]
def amfNfId : R := shall .amfNfId (.is .amfIdInUpdateSmContext) ["serving AMF identifier"]

@[req "REQ-29502-6.1.6.2.11-114" "REQ-29502-6.1.6.2.11-115"]
def guami : R := shall .guami (.has .amfNfId) ["serving AMF GUAMI"]

/-- The V-SMF or I-SMF passes the report container on according to operator policy, unchanged. -/
@[req "REQ-29502-6.1.6.2.11-117"]
def forwardRatReport (policyPass : Bool) (container : Option String) : Option String :=
  if policyPass then container else none

@[req "REQ-29502-6.1.6.2.11-116" "REQ-29502-6.1.6.2.11-118"]
def secondaryRatUsageDataReportContainer : R :=
  shall .secondaryRatUsageDataReportContainer
    (.is .epsHandoverSecondaryRatReports) ["Base64 Secondary RAT Usage Data Report"]

@[req "REQ-29502-6.1.6.2.11-119"]
def smPolicyNotifyInd : R := shall .smPolicyNotifyInd (.is .smPolicyNotifyNewFromAmf)

@[req "REQ-29502-6.1.6.2.11-120" "REQ-29502-6.1.6.2.11-121" "REQ-29502-6.1.6.2.11-122"]
def smPolicyNotifyValue : R :=
  permitted .smPolicyNotifyInd (.is .smPolicyNotifyRequired) ["true"]

@[req "REQ-29502-6.1.6.2.11-123" "REQ-29502-6.1.6.2.11-124"]
def pcfUeCallbackInfo : R :=
  shall .pcfUeCallbackInfo (.has .smPolicyNotifyInd) ["PCF for the UE callback information"]

@[req "REQ-29502-6.1.6.2.11-125" "REQ-29502-6.1.6.2.11-126"]
def satelliteBackhaulCat : R :=
  shall .satelliteBackhaulCat (.is .fiveGsatBackhaulCase)
    ["satellite backhaul category from the AMF, or NON_SATELLITE"]

@[req "REQ-29502-6.1.6.2.11-127" "REQ-29502-6.1.6.2.11-128"]
def maxIntegrityProtectedDataRateUl : R :=
  shall .maxIntegrityProtectedDataRateUl (.is .integrityRateFromUe)
    ["maximum integrity protected uplink rate"]

@[req "REQ-29502-6.1.6.2.11-129" "REQ-29502-6.1.6.2.11-130"]
def maxIntegrityProtectedDataRateDl : R :=
  shall .maxIntegrityProtectedDataRateDl (.is .integrityRateFromUe)
    ["maximum integrity protected downlink rate"]

@[req "REQ-29502-6.1.6.2.11-131" "REQ-29502-6.1.6.2.11-132" "REQ-29502-6.1.6.2.11-133"]
def upCnxState : R :=
  shall .upCnxState (.or (.is .serviceRequestUpToBeEstablished) (.is .upActivatedToSync))

@[req "REQ-29502-6.1.6.2.11-134"]
def upCnxStateQosMonitoring : R := shall .upCnxState (.is .qosMonitoringNgRanReport)

@[req "REQ-29502-6.1.6.2.11-135" "REQ-29502-6.1.6.2.11-136"]
def ecsAddrConfigInfos : R :=
  shall .ecsAddrConfigInfos (.is .ecsModifiedByNef) ["ECS address configuration"]

/-- Received ECS address configuration replaces any earlier value in the SMF. -/
@[req "REQ-29502-6.1.6.2.11-136"]
def replaceEcs {E : Type} (received stored : Option E) : Option E :=
  received.orElse fun _ => stored

@[req "REQ-29502-6.1.6.2.11-137" "REQ-29502-6.1.6.2.11-138" "REQ-29502-6.1.6.2.11-139"]
def hrsboInfo : R :=
  shall .hrsboInfo (.or (.is .hrsboAuthorizationCase) (.is .hrsboInfoChanged))
    ["HR-SBO information"]

@[req "REQ-29502-6.1.6.2.11-140"]
def localOffloadMgtInfo : R := shall .localOffloadMgtInfo (.is .localOffloadingApplies)

@[req "REQ-29502-6.1.6.2.11-141" "REQ-29502-6.1.6.2.11-142"]
def altSnssai : R := shall .altSnssai (.is .transferToAlternativeSnssai) ["alternative S-NSSAI"]

@[req "REQ-29502-6.1.6.2.11-143" "REQ-29502-6.1.6.2.11-145" "REQ-29502-6.1.6.2.11-146"]
def nsReplTerminInd : R := shall .nsReplTerminInd (.is .replacedSnssaiAvailable) ["true"]

/-- A termination of Network Slice Replacement moves the PDU session back to the replaced slice. -/
@[req "REQ-29502-6.1.6.2.11-144"]
def sliceAfterReplacement {S : Type} (terminated : Bool) (alternative replaced : S) : S :=
  if terminated then replaced else alternative

@[req "REQ-29502-6.1.6.2.11-147" "REQ-29502-6.1.6.2.11-148"]
def disasterRoamingInd : R :=
  permitted .disasterRoamingInd (.is .disasterRoaming) ["true", "false"]

@[req "REQ-29502-6.1.6.2.11-149" "REQ-29502-6.1.6.2.11-150"]
def pduSetSupportInd : R :=
  shall .pduSetSupportInd (.is .pduSetSupportChanged) ["true", "false"]

@[req "REQ-29502-6.1.6.2.11-151" "REQ-29502-6.1.6.2.11-152"]
def ecnMarkingCongestionInfoStatus : R :=
  shall .ecnMarkingCongestionInfoStatus (.is .ecnStatusCase)
    ["QoS flows with ECN or congestion monitoring status"]

@[req "REQ-29502-6.1.6.2.11-153" "REQ-29502-6.1.6.2.11-155"]
def qosMonitoringPdSupported : R :=
  shall .qosMonitoringPdSupported
    (.and (.is .qmeSupported) (.or (.is .pdReportable) (.is .targetAmfWithoutQme)))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.11-154"]
def qosMonitoringPdUnknown : R :=
  holds .qosMonitoringPdSupported ["UNKNOWN"] (.is .targetAmfWithoutQme)

@[req "REQ-29502-6.1.6.2.11-156" "REQ-29502-6.1.6.2.11-157"]
def qosMonitoringPdMethods : R :=
  should .qosMonitoringPdMethods
    (.and (.has .qosMonitoringPdSupported) (.is .pdMonitoringSupported))
    ["supported packet delay monitoring methods"]

@[req "REQ-29502-6.1.6.2.11-158" "REQ-29502-6.1.6.2.11-160"]
def qosMonitoringCongestionSupported : R :=
  shall .qosMonitoringCongestionSupported
    (.and (.is .qmeSupported) (.and (.is .emeciSupported)
      (.or (.is .congestionReportable) (.is .targetAmfWithoutQme))))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.11-159"]
def qosMonitoringCongestionUnknown : R :=
  holds .qosMonitoringCongestionSupported ["UNKNOWN"] (.is .targetAmfWithoutQme)

/-- A received capability value replaces the earlier one. -/
@[req "REQ-29502-6.1.6.2.11-161" "REQ-29502-6.1.6.2.11-165"]
def latestValue {C : Type} (received stored : Option C) : Option C :=
  received.orElse fun _ => stored

@[req "REQ-29502-6.1.6.2.11-162" "REQ-29502-6.1.6.2.11-164"]
def availBitRateMonSupported : R :=
  shall .availBitRateMonSupported
    (.and (.is .avabitSupported) (.or (.is .bitRateReportable) (.is .targetAmfWithoutAvabit)))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.11-163"]
def availBitRateMonUnknown : R :=
  holds .availBitRateMonSupported ["UNKNOWN"] (.is .targetAmfWithoutAvabit)

@[req "REQ-29502-6.1.6.2.11-166" "REQ-29502-6.1.6.2.11-167"]
def udmGroupId : R := shall .udmGroupId (.is .udmGroupFromAmf) ["re-discovered UDM group"]

@[req "REQ-29502-6.1.6.2.11-168" "REQ-29502-6.1.6.2.11-169"]
def amfResynchedInd : R := shall .amfResynchedInd (.is .dataResynchInitiated) ["true"]

/-- All rules of the table. -/
def rules : List R :=
  [requestIndication, pei, vcnTunnelInfo, icnTunnelInfo, additionalCnTunnelInfo, servingNetwork,
    anType, additionalAnTypeValue, additionalAnType, ratType, ueLocation, ueTimeZone,
    addUeLocation, pauseCharging, pti, n1SmInfoFromUe, unknownN1SmInfo, qosFlowsRelNotifyList,
    qosFlowsVsmfRejectedList, qosFlowsNotifyList, notifyList, epsBearerId, epsBearerIdEmpty,
    hoPreparationIndication, hoPreparationTrue, hoPreparationFalse, revokeEbiList, cause,
    ngApCause, fiveGMmCauseValue, alwaysOnRequested, epsInterworkingInd, secondaryRatUsageReport,
    secondaryRatUsageInfo, anTypeCanBeChanged, maReleaseInd, maNwUpgradeInd, maRequestInd,
    unavailableAccessInd, psaInfo, ulclBpInfo, n4Info, n4InfoExt1, n4InfoExt2, presenceInLadn,
    vsmfPduSessionUri, ismfPduSessionUri, vsmfId, ismfId, iupfId, vSmfServiceInstanceId,
    iSmfServiceInstanceId, dlServingPlmnRateCtl, dlServingPlmnRateCtlDisabled, dnaiList,
    supportedFeatures, roamingChargingProfile, moExpDataCounter, vplmnQos, securityResult,
    upSecurityInfo, amfNfId, guami, secondaryRatUsageDataReportContainer, smPolicyNotifyInd,
    smPolicyNotifyValue, pcfUeCallbackInfo, satelliteBackhaulCat, maxIntegrityProtectedDataRateUl,
    maxIntegrityProtectedDataRateDl, upCnxState, upCnxStateQosMonitoring, ecsAddrConfigInfos,
    hrsboInfo, localOffloadMgtInfo, altSnssai, nsReplTerminInd, disasterRoamingInd,
    pduSetSupportInd, ecnMarkingCongestionInfoStatus, qosMonitoringPdSupported,
    qosMonitoringPdUnknown, qosMonitoringPdMethods, qosMonitoringCongestionSupported,
    qosMonitoringCongestionUnknown, availBitRateMonSupported, availBitRateMonUnknown, udmGroupId,
    amfResynchedInd,
    holds .alwaysOnRequested ["false"] (.not (.is .alwaysOnAllowed)),
    holds .maRequestInd ["false"] (.not (.is .maEstablishment)),
    holds .qosMonitoringPdSupported ["SUPPORTED"]
      (.and (.is .pdMonitoringSupported) (.not (.is .targetAmfWithoutQme))),
    holds .qosMonitoringPdSupported ["NOT_SUPPORTED", "UNKNOWN"]
      (.not (.is .pdMonitoringSupported))]

#guard !valid rules (ctx []) (msg [])
#guard valid rules (ctx []) (msg [(.requestIndication, "request type")])
#guard n1RemovalFlows [1, 2] [1, 2] == none
#guard n1RemovalFlows [1, 2] [1] == some [2]
#guard upSecurityNotifyCause true false == some "UP_SEC_NOT_FULFILLED"

end FiveGLean.TS29502.Data.HsmfUpdate
