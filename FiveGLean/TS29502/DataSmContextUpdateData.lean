/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.4: `SmContextUpdateData`

The attribute table of the Update SM Context request. Values are tags that name what the value of
an attribute denotes.
-/

namespace FiveGLean.TS29502.Data.SmContextUpdate

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextUpdateData`. -/
inductive A where
  | pei | servingNfId | smContextStatusUri | guami | servingNetwork | backupAmfInfo | anType
  | additionalAnType | anTypeToReactivate | anTypeOfN1N2Info | ratType | presenceInLadn
  | ueLocation | ueTimeZone | addUeLocation | upCnxState | hoState | toBeSwitched
  | failedToBeSwitched | n1SmMsg | n2SmInfo | n2SmInfoType | targetId | targetServingNfId
  | dataForwarding | n9ForwardingTunnel | n9DlForwardingTnlList | n9UlForwardingTnlList
  | n9DlForwardingTunnel | n9InactivityTimer | epsBearerSetup | revokeEbiList | release | cause
  | ngApCause | fiveGMmCauseValue | sNssai | traceData | epsInterworkingInd | anTypeCanBeChanged
  | n2SmInfoExt1
  | n2SmInfoTypeExt1 | maReleaseInd | maNwUpgradeInd | maRequestInd | n3gPathSwitchExecutionInd
  | exemptionInd | supportedFeatures | moExpDataCounter | extendedNasSmTimerInd | forwardingFTeid
  | forwardingBearerContexts | ddnFailureSubs | skipN2PduSessionResRelInd
  | secondaryRatUsageDataReportContainer | smPolicyNotifyInd | pcfUeCallbackInfo
  | satelliteBackhaulCat | cnBasedMt | geoSatelliteId | servingSatelliteId | altSnssai
  | altHplmnSnssai | nsReplTerminInd | sliceAreaRestrictInd | qosMonitoringPdSupported
  | qosMonitoringPdMethods | qosMonitoringCongestionSupported | availBitRateMonSupported
  | ueLevelMeasConfig | udmGroupId | amfResynchedInd | localOffloadingMgtAllowedInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | peiAvailableNotYetProvided | interAmfChangeOrN2AmfChange | consumerIsAmf
  | amfBackupModification | backupDeletion | indirectNetworkSharing | accessTypeChanged
  | ueRegisteredBothAccesses | maResourcesOverOtherAccessRequested | maReactivation
  | maBothAccessTypes | ratTypeAvailableAndChanged | ladnProcedure | dnnIsLadn
  | ueLocationToReport | ueTimeZoneToReport | anTypeNon3gpp | threeGppLocationAvailable
  | upActivationOrDeactivation | handoverRequest | xnHandover | xnSetupFailed
  | n1SmReceivedFromUe | n2SmReceivedFromAn | n2HandoverPreparation | n2AmfChange
  | dataForwardingCase | n9ForwardingCase | n9DlListCase | n9UlListCase | n9DlTunnelCase
  | epsHandoverN26 | ebiRevocation | networkInitiatedRelease | releaseProcedureCase
  | ngapCauseAvailable | fivegmmCauseFromUe | snssaiMappedDiffers   | traceChange
  | traceDeactivation | interworkingChanged | accessTypeCanBeChangedCase
  | moreThanOneN2SmInfo | oneMaAccessReleased | maUpgradeAllowed | maEstablishment
  | n3gPathSwitchRequested | smfSupportsN3gPathSwitch | amfExemptedNasCongestion
  | newAmfFeatureSupported | moExceptionDataNonZero | ceModeBRestrictionChanged
  | idleN26WithForwarding | forwardingFTeidReceived | bearerContextsReceived
  | ddnFailureSubscriptionChanged | epsHandoverSecondaryRatReports | smPolicyNotifyRequired
  | fiveGsatSupported | backhaulCategoryChanged | cnBasedMtApplied | geoSatelliteIdChanged
  | ueSatelliteIdChanged | transferToAlternativeSnssai | hrPduSession | replacedSnssaiAvailable
  | areaRestrictionChanged | qmeSupported | pdMonitoringReportable | congestionReportable
  | avabitSupported | bitRateMonReportable | ueLevelMeasTask | udmGroupRediscovered
  | dataResynchInitiated | localOffloadingAllowedChanged | noEpsResourceAllocated
  | smfSupportsEmeci | pdMonitoringSupported
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.4-001" "REQ-29502-6.1.6.2.4-002"]
def pei : R := shall .pei (.is .peiAvailableNotYetProvided) ["permanent equipment identifier"]

@[req "REQ-29502-6.1.6.2.4-003" "REQ-29502-6.1.6.2.4-004"]
def servingNfId : R :=
  shall .servingNfId (.is .interAmfChangeOrN2AmfChange) ["identifier of the serving NF"]

@[req "REQ-29502-6.1.6.2.4-005" "REQ-29502-6.1.6.2.4-006" "REQ-29502-6.1.6.2.4-007"]
def smContextStatusUri : R :=
  shall .smContextStatusUri (.has .servingNfId) ["SM context status callback URI"]

@[req "REQ-29502-6.1.6.2.4-008" "REQ-29502-6.1.6.2.4-009"]
def guami : R := shall .guami (.and (.has .servingNfId) (.is .consumerIsAmf)) ["serving AMF GUAMI"]

@[req "REQ-29502-6.1.6.2.4-010" "REQ-29502-6.1.6.2.4-011"]
def servingNetwork : R :=
  shall .servingNetwork (.has .servingNfId) ["serving core network PLMN ID, with NID for SNPN"]
    (.not (.is .indirectNetworkSharing))

@[req "REQ-29502-6.1.6.2.4-012"]
def servingNetworkSharing : R :=
  holds .servingNetwork ["selected PLMN ID of the participating operator"]
    (.is .indirectNetworkSharing)

@[req "REQ-29502-6.1.6.2.4-013"]
def backupAmfInfo : R :=
  shall .backupAmfInfo (.and (.is .consumerIsAmf) (.is .amfBackupModification))

@[req "REQ-29502-6.1.6.2.4-014"]
def backupAmfInfoDeletion : R := holds .backupAmfInfo ["null"] (.is .backupDeletion)

@[req "REQ-29502-6.1.6.2.4-015" "REQ-29502-6.1.6.2.4-016"]
def anType : R := shall .anType (.is .accessTypeChanged) ["access network type"]

@[req "REQ-29502-6.1.6.2.4-017"]
def additionalAnTypeValue : R :=
  permitted .additionalAnType (.is .ueRegisteredBothAccesses) ["additional access network type"]

@[req "REQ-29502-6.1.6.2.4-018"]
def additionalAnType : R := shall .additionalAnType (.is .maResourcesOverOtherAccessRequested)

@[req "REQ-29502-6.1.6.2.4-019"]
def anTypeToReactivate : R :=
  permitted .anTypeToReactivate (.is .maReactivation) ["access type to re-activate"]

@[req "REQ-29502-6.1.6.2.4-020" "REQ-29502-6.1.6.2.4-021"]
def anTypeOfN1N2Info : R :=
  should .anTypeOfN1N2Info (.and (.or (.has .n1SmMsg) (.has .n2SmInfo)) (.is .maBothAccessTypes))
    ["access type the N1 or N2 information came from"]

@[req "REQ-29502-6.1.6.2.4-022"]
def ratType : R := shall .ratType (.is .ratTypeAvailableAndChanged) ["RAT type used by the UE"]

@[req "REQ-29502-6.1.6.2.4-023" "REQ-29502-6.1.6.2.4-024"]
def presenceInLadn : R :=
  shall .presenceInLadn (.and (.is .ladnProcedure) (.is .dnnIsLadn)) ["IN", "OUT"]

@[req "REQ-29502-6.1.6.2.4-025" "REQ-29502-6.1.6.2.4-026"]
def ueLocation : R := shall .ueLocation (.is .ueLocationToReport) ["UE location information"]

@[req "REQ-29502-6.1.6.2.4-027" "REQ-29502-6.1.6.2.4-028"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneToReport) ["UE time zone"]

@[req "REQ-29502-6.1.6.2.4-029" "REQ-29502-6.1.6.2.4-030"]
def addUeLocation : R :=
  permitted .addUeLocation (.and (.is .anTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.4-031" "REQ-29502-6.1.6.2.4-032"]
def upCnxState : R :=
  shall .upCnxState (.is .upActivationOrDeactivation) 

@[req "REQ-29502-6.1.6.2.4-033" "REQ-29502-6.1.6.2.4-034"]
def hoState : R := shall .hoState (.is .handoverRequest)

@[req "REQ-29502-6.1.6.2.4-035" "REQ-29502-6.1.6.2.4-036"]
def toBeSwitched : R :=
  shall .toBeSwitched (.is .xnHandover) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-037" "REQ-29502-6.1.6.2.4-038"]
def failedToBeSwitched : R :=
  shall .failedToBeSwitched (.and (.is .xnHandover) (.is .xnSetupFailed)) ["true"]

@[req "REQ-29502-6.1.6.2.4-039" "REQ-29502-6.1.6.2.4-040"]
def n1SmMsg : R := shall .n1SmMsg (.is .n1SmReceivedFromUe) ["N1 SM message binary data"]

@[req "REQ-29502-6.1.6.2.4-041" "REQ-29502-6.1.6.2.4-042"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2SmReceivedFromAn) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.4-043" "REQ-29502-6.1.6.2.4-044"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.4-045" "REQ-29502-6.1.6.2.4-046"]
def targetId : R :=
  shall .targetId (.and (.is .n2HandoverPreparation) (.has .hoState))
    ["target RAN node ID and TAI"]

@[req "REQ-29502-6.1.6.2.4-047" "REQ-29502-6.1.6.2.4-048"]
def targetServingNfId : R :=
  shall .targetServingNfId (.and (.is .n2HandoverPreparation)
    (.and (.is .n2AmfChange) (.has .hoState))) ["identifier of the target serving NF"]

@[req "REQ-29502-6.1.6.2.4-049" "REQ-29502-6.1.6.2.4-050"]
def dataForwarding : R := shall .dataForwarding (.is .dataForwardingCase) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-051" "REQ-29502-6.1.6.2.4-052"]
def n9ForwardingTunnel : R :=
  shall .n9ForwardingTunnel (.is .n9ForwardingCase) ["N9 forwarding tunnel of the I-UPF"]

@[req "REQ-29502-6.1.6.2.4-053" "REQ-29502-6.1.6.2.4-054"]
def n9DlForwardingTnlList : R :=
  shall .n9DlForwardingTnlList (.is .n9DlListCase) ["N9 DL indirect forwarding tunnels"]

@[req "REQ-29502-6.1.6.2.4-055" "REQ-29502-6.1.6.2.4-056"]
def n9UlForwardingTnlList : R :=
  shall .n9UlForwardingTnlList (.is .n9UlListCase) ["N9 UL indirect forwarding tunnels"]

@[req "REQ-29502-6.1.6.2.4-057" "REQ-29502-6.1.6.2.4-058"]
def n9DlForwardingTunnel : R :=
  shall .n9DlForwardingTunnel (.is .n9DlTunnelCase) ["N9 DL forwarding tunnel of the BP or UL CL"]

@[req "REQ-29502-6.1.6.2.4-059"]
def n9InactivityTimer : R :=
  permitted .n9InactivityTimer .always ["inactivity detection timer in seconds"]

@[req "REQ-29502-6.1.6.2.4-060" "REQ-29502-6.1.6.2.4-061"]
def epsBearerSetup : R :=
  shall .epsBearerSetup (.is .epsHandoverN26) ["EPS bearer contexts set up in EPS"]
    (.not (.is .noEpsResourceAllocated))

@[req "REQ-29502-6.1.6.2.4-062"]
def epsBearerSetupEmpty : R := holds .epsBearerSetup ["empty array"] (.is .noEpsResourceAllocated)

@[req "REQ-29502-6.1.6.2.4-063" "REQ-29502-6.1.6.2.4-064"]
def revokeEbiList : R := shall .revokeEbiList (.is .ebiRevocation) ["EBIs to revoke"]

@[req "REQ-29502-6.1.6.2.4-065" "REQ-29502-6.1.6.2.4-066" "REQ-29502-6.1.6.2.4-067"]
def release : R :=
  shall .release (.or (.is .networkInitiatedRelease) (.is .releaseProcedureCase)) ["true"]
    (.or (.is .networkInitiatedRelease) (.is .releaseProcedureCase))

/-- The values of `release`; false (default) means that no release is required. -/
def releaseValues : R := permitted .release .always ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-068"]
def cause : R := permitted .cause .always ["cause of the requested modification"]

@[req "REQ-29502-6.1.6.2.4-069" "REQ-29502-6.1.6.2.4-070"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseAvailable) ["NGAP cause"]

@[req "REQ-29502-6.1.6.2.4-071"]
def fiveGMmCauseValue : R :=
  shall .fiveGMmCauseValue (.is .fivegmmCauseFromUe) ["5GMM cause received from the UE"]

@[req "REQ-29502-6.1.6.2.4-072" "REQ-29502-6.1.6.2.4-073"]
def sNssai : R :=
  shall .sNssai (.is .snssaiMappedDiffers) ["S-NSSAI for the serving PLMN"]
    (.not (.has .nsReplTerminInd))

@[req "REQ-29502-6.1.6.2.4-074"]
def sNssaiReplaced : R :=
  shall .sNssai (.has .nsReplTerminInd) ["replaced S-NSSAI"] (.has .nsReplTerminInd)

@[req "REQ-29502-6.1.6.2.4-075" "REQ-29502-6.1.6.2.4-076"]
def traceData : R :=
  shall .traceData (.is .traceChange) ["complete trace data"] (.not (.is .traceDeactivation))

@[req "REQ-29502-6.1.6.2.4-077"]
def traceDataDeactivation : R := holds .traceData ["null"] (.is .traceDeactivation)

@[req "REQ-29502-6.1.6.2.4-078" "REQ-29502-6.1.6.2.4-079"]
def epsInterworkingInd : R :=
  permitted .epsInterworkingInd (.is .interworkingChanged) ["EPS interworking indication"]

@[req "REQ-29502-6.1.6.2.4-080" "REQ-29502-6.1.6.2.4-081"]
def anTypeCanBeChanged : R :=
  shall .anTypeCanBeChanged (.is .accessTypeCanBeChangedCase) ["true"]
    (.is .accessTypeCanBeChangedCase)

@[req "REQ-29502-6.1.6.2.4-082" "REQ-29502-6.1.6.2.4-083"]
def n2SmInfoExt1 : R :=
  shall .n2SmInfoExt1 (.is .moreThanOneN2SmInfo) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.4-084" "REQ-29502-6.1.6.2.4-085"]
def n2SmInfoTypeExt1 : R := shall .n2SmInfoTypeExt1 (.has .n2SmInfoExt1) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.4-086"]
def maReleaseInd : R := shall .maReleaseInd (.is .oneMaAccessReleased)

@[req "REQ-29502-6.1.6.2.4-087" "REQ-29502-6.1.6.2.4-088"]
def maNwUpgradeInd : R := shall .maNwUpgradeInd (.is .maUpgradeAllowed) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-089" "REQ-29502-6.1.6.2.4-090"]
def maRequestInd : R := shall .maRequestInd (.is .maEstablishment) ["true"] (.is .maEstablishment)

@[req "REQ-29502-6.1.6.2.4-091"]
def n3gPathSwitchExecutionInd : R :=
  permitted .n3gPathSwitchExecutionInd
    (.and (.is .n3gPathSwitchRequested) (.is .smfSupportsN3gPathSwitch)) ["true"]

@[req "REQ-29502-6.1.6.2.4-092"]
def exemptionInd : R := shall .exemptionInd (.is .amfExemptedNasCongestion)

@[req "REQ-29502-6.1.6.2.4-093"]
def supportedFeatures : R :=
  shall .supportedFeatures (.and (.or (.has .servingNfId) (.has .targetServingNfId))
    (.is .newAmfFeatureSupported))

/-- On an AMF change, an absent `supportedFeatures` means that the new AMF supports none. -/
@[req "REQ-29502-6.1.6.2.4-094"]
def newAmfFeatures (amfChange : Bool) (features : Option (List Nat)) (stored : List Nat) :
    List Nat :=
  if amfChange then features.getD [] else features.getD stored

@[req "REQ-29502-6.1.6.2.4-095" "REQ-29502-6.1.6.2.4-096"]
def moExpDataCounter : R :=
  shall .moExpDataCounter (.is .moExceptionDataNonZero) ["MO exception data counter"]

@[req "REQ-29502-6.1.6.2.4-097" "REQ-29502-6.1.6.2.4-098"
  "REQ-29502-6.1.6.2.4-099" "REQ-29502-6.1.6.2.4-100"]
def extendedNasSmTimerInd : R :=
  shall .extendedNasSmTimerInd (.is .ceModeBRestrictionChanged) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-101" "REQ-29502-6.1.6.2.4-102"]
def forwardingFTeid : R :=
  shall .forwardingFTeid (.and (.is .idleN26WithForwarding) (.is .forwardingFTeidReceived))
    ["Base64 Forwarding F-TEID of the Context Acknowledge"]

@[req "REQ-29502-6.1.6.2.4-103" "REQ-29502-6.1.6.2.4-104"]
def forwardingBearerContexts : R :=
  shall .forwardingBearerContexts (.and (.is .idleN26WithForwarding) (.is .bearerContextsReceived))
    ["Bearer Contexts of the Context Acknowledge"]

@[req "REQ-29502-6.1.6.2.4-105" "REQ-29502-6.1.6.2.4-106"]
def ddnFailureSubs : R := shall .ddnFailureSubs (.is .ddnFailureSubscriptionChanged)

/-- A received subscription of DDN failure replaces any earlier `ddnFailureSubs`: the states that
may be stored after the request. The table says nothing about the other cases. -/
@[req "REQ-29502-6.1.6.2.4-107"]
def ddnFailureSubsAllowed {α : Type} [BEq α] (subscribes : α → Bool) (received result : Option α) :
    Bool :=
  match received with
  | some r => !subscribes r || result == some r
  | none => true

@[req "REQ-29502-6.1.6.2.4-108" "REQ-29502-6.1.6.2.4-109"
  "REQ-29502-6.1.6.2.4-110" "REQ-29502-6.1.6.2.4-111"]
def skipN2PduSessionResRelInd : R :=
  permitted .skipN2PduSessionResRelInd (.has .release) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-112" "REQ-29502-6.1.6.2.4-113"]
def secondaryRatUsageDataReportContainer : R :=
  shall .secondaryRatUsageDataReportContainer (.is .epsHandoverSecondaryRatReports)
    ["Base64 Secondary RAT Usage Data Report"]

@[req "REQ-29502-6.1.6.2.4-114" "REQ-29502-6.1.6.2.4-115" "REQ-29502-6.1.6.2.4-116"]
def smPolicyNotifyInd : R := permitted .smPolicyNotifyInd (.is .smPolicyNotifyRequired) ["true"]

@[req "REQ-29502-6.1.6.2.4-117" "REQ-29502-6.1.6.2.4-118"]
def pcfUeCallbackInfo : R :=
  shall .pcfUeCallbackInfo (.has .smPolicyNotifyInd) ["PCF for the UE callback information"]

@[req "REQ-29502-6.1.6.2.4-119" "REQ-29502-6.1.6.2.4-120"]
def satelliteBackhaulCat : R :=
  permitted .satelliteBackhaulCat
    (.and (.is .fiveGsatSupported) (.is .backhaulCategoryChanged))
    ["satellite backhaul category, or no satellite backhaul"]

@[req "REQ-29502-6.1.6.2.4-121"]
def cnBasedMt : R := permitted .cnBasedMt (.is .cnBasedMtApplied) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-122" "REQ-29502-6.1.6.2.4-123"]
def geoSatelliteId : R := shall .geoSatelliteId (.is .geoSatelliteIdChanged) ["GEO satellite ID"]

@[req "REQ-29502-6.1.6.2.4-124" "REQ-29502-6.1.6.2.4-125"]
def servingSatelliteId : R :=
  shall .servingSatelliteId (.is .ueSatelliteIdChanged) ["new serving satellite ID"]

@[req "REQ-29502-6.1.6.2.4-126" "REQ-29502-6.1.6.2.4-127"]
def altSnssai : R := shall .altSnssai (.is .transferToAlternativeSnssai) ["alternative S-NSSAI"]

@[req "REQ-29502-6.1.6.2.4-128" "REQ-29502-6.1.6.2.4-129"]
def altHplmnSnssai : R :=
  shall .altHplmnSnssai (.and (.is .hrPduSession) (.is .transferToAlternativeSnssai))
    ["alternative HPLMN S-NSSAI"]

@[req "REQ-29502-6.1.6.2.4-130" "REQ-29502-6.1.6.2.4-132" "REQ-29502-6.1.6.2.4-133"]
def nsReplTerminInd : R :=
  shall .nsReplTerminInd (.is .replacedSnssaiAvailable) ["true"]

/-- A termination of Network Slice Replacement moves the PDU session back to the replaced slice. -/
@[req "REQ-29502-6.1.6.2.4-131"]
def sliceAfterReplacement {S : Type} (terminated : Bool) (alternative replaced : S) : S :=
  if terminated then replaced else alternative

@[req "REQ-29502-6.1.6.2.4-134" "REQ-29502-6.1.6.2.4-135"]
def sliceAreaRestrictInd : R :=
  shall .sliceAreaRestrictInd (.is .areaRestrictionChanged) ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-136" "REQ-29502-6.1.6.2.4-137" "REQ-29502-6.1.6.2.4-138"]
def qosMonitoringPdSupported : R :=
  shall .qosMonitoringPdSupported (.and (.is .qmeSupported) (.is .pdMonitoringReportable))
    ["SUPPORTED", "NOT_SUPPORTED"]

/-- A received QoS monitoring capability replaces the earlier value. -/
@[req "REQ-29502-6.1.6.2.4-139" "REQ-29502-6.1.6.2.4-144" "REQ-29502-6.1.6.2.4-148"]
def latestValue {α : Type} (received stored : Option α) : Option α :=
  received.orElse fun _ => stored

@[req "REQ-29502-6.1.6.2.4-140" "REQ-29502-6.1.6.2.4-141"]
def qosMonitoringPdMethods : R :=
  should .qosMonitoringPdMethods (.and (.has .qosMonitoringPdSupported) (.is
    .pdMonitoringSupported))
    ["supported packet delay monitoring methods"]

/-- The fact `pdMonitoringSupported` is the value SUPPORTED of `qosMonitoringPdSupported`. -/
def pdSupportedValue : List R :=
  [holds .qosMonitoringPdSupported ["SUPPORTED"] (.is .pdMonitoringSupported),
    holds .qosMonitoringPdSupported ["NOT_SUPPORTED"] (.not (.is .pdMonitoringSupported))]

@[req "REQ-29502-6.1.6.2.4-142" "REQ-29502-6.1.6.2.4-143"]
def qosMonitoringCongestionSupported : R :=
  shall .qosMonitoringCongestionSupported
    (.and (.is .qmeSupported) (.and (.is .smfSupportsEmeci) (.is .congestionReportable)))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-145" "REQ-29502-6.1.6.2.4-146" "REQ-29502-6.1.6.2.4-147"]
def availBitRateMonSupported : R :=
  shall .availBitRateMonSupported (.and (.is .avabitSupported) (.is .bitRateMonReportable))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.4-149" "REQ-29502-6.1.6.2.4-150"]
def ueLevelMeasConfig : R :=
  shall .ueLevelMeasConfig (.is .ueLevelMeasTask) ["UE level measurement configuration"]

@[req "REQ-29502-6.1.6.2.4-151" "REQ-29502-6.1.6.2.4-152"]
def udmGroupId : R :=
  shall .udmGroupId (.is .udmGroupRediscovered) ["re-discovered UDM group"]

@[req "REQ-29502-6.1.6.2.4-153" "REQ-29502-6.1.6.2.4-154"]
def amfResynchedInd : R := shall .amfResynchedInd (.is .dataResynchInitiated) ["true"]

@[req "REQ-29502-6.1.6.2.4-155" "REQ-29502-6.1.6.2.4-156" "REQ-29502-6.1.6.2.4-157"]
def localOffloadingMgtAllowedInd : R :=
  shall .localOffloadingMgtAllowedInd (.is .localOffloadingAllowedChanged) ["true", "false"]

/-- In shared networks the Primary PLMN ID goes in ECGI or NCGI and the Core Network Operator PLMN
  ID
in the TAI and the serving network, when AMF and SMF are of the same PLMN. -/
@[req "REQ-29502-6.1.6.2.4-158" "REQ-29502-6.1.6.2.4-159"]
def sharedNetworkPlmns (samePlmn : Bool) (primary operator : String) : Option (String × String) :=
  if samePlmn then some (primary, operator) else none

/-- All rules of the table. -/
def rules : List R :=
  [pei, servingNfId, smContextStatusUri, guami, servingNetwork, servingNetworkSharing,
    backupAmfInfo, backupAmfInfoDeletion, anType, additionalAnTypeValue, additionalAnType,
    anTypeToReactivate, anTypeOfN1N2Info, ratType, presenceInLadn, ueLocation, ueTimeZone,
    addUeLocation, upCnxState, hoState, toBeSwitched, failedToBeSwitched, n1SmMsg, n2SmInfo,
    n2SmInfoType, targetId, targetServingNfId, dataForwarding, n9ForwardingTunnel,
    n9DlForwardingTnlList, n9UlForwardingTnlList, n9DlForwardingTunnel, n9InactivityTimer,
    epsBearerSetup, epsBearerSetupEmpty, revokeEbiList, release, releaseValues, cause, ngApCause,
      fiveGMmCauseValue, sNssai,
    sNssaiReplaced, traceData, traceDataDeactivation, epsInterworkingInd, anTypeCanBeChanged,
    n2SmInfoExt1, n2SmInfoTypeExt1, maReleaseInd, maNwUpgradeInd, maRequestInd,
    n3gPathSwitchExecutionInd, exemptionInd, supportedFeatures, moExpDataCounter,
    extendedNasSmTimerInd, forwardingFTeid, forwardingBearerContexts, ddnFailureSubs,
    skipN2PduSessionResRelInd, secondaryRatUsageDataReportContainer, smPolicyNotifyInd,
    pcfUeCallbackInfo, satelliteBackhaulCat, cnBasedMt, geoSatelliteId, servingSatelliteId,
    altSnssai, altHplmnSnssai, nsReplTerminInd, sliceAreaRestrictInd, qosMonitoringPdSupported,
    qosMonitoringPdMethods, qosMonitoringCongestionSupported, availBitRateMonSupported,
    ueLevelMeasConfig, udmGroupId, amfResynchedInd, localOffloadingMgtAllowedInd] ++
      pdSupportedValue ++
    [holds .maRequestInd ["false"] (.not (.is .maEstablishment))]

-- A deactivation of the user plane carries only `upCnxState`.
#guard valid rules (ctx [.upActivationOrDeactivation])
  (msg [(.upCnxState, "DEACTIVATED")])
-- An inter-AMF change without the GUAMI is rejected.
#guard !valid rules (ctx [.interAmfChangeOrN2AmfChange, .consumerIsAmf])
  (msg [(.servingNfId, "identifier of the serving NF"),
    (.smContextStatusUri, "SM context status callback URI")])
#guard newAmfFeatures true none [1, 2] == []
#guard sliceAfterReplacement true 1 2 == 2

/-- A message that changes the serving AMF also carries the callback URI. -/
theorem statusUri_on_amf_change (f : F → Bool) (m : Msg A String)
    (h : valid rules f m = true) (hs : (m .servingNfId).isSome = true) :
    (m .smContextStatusUri).isSome = true :=
  valid_required (r := smContextStatusUri) h (by simp [rules]) rfl
    (by simpa [smContextStatusUri, shall, Cond.eval] using hs)

end FiveGLean.TS29502.Data.SmContextUpdate
