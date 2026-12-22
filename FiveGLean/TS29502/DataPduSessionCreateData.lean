/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.9: `PduSessionCreateData`

The attribute table of the Create request that the V-SMF or I-SMF sends to the H-SMF or SMF.
-/

namespace FiveGLean.TS29502.Data.PduSessionCreate

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `PduSessionCreateData` (`fiveG...` stands for names that start with a digit). -/
inductive A where
  | supi | unauthenticatedSupi | pei | pduSessionId | dnn | selectedDnn | sNssai | altSnssai
  | hplmnSnssai | vsmfId | ismfId | iupfId | servingNetwork | requestType | epsBearerId
  | pgwS8cFteid | vsmfPduSessionUri | ismfPduSessionUri | vcnTunnelInfo | icnTunnelInfo
  | n9ForwardingTunnelInfo | additionalCnTunnelInfo | anType | additionalAnType | ratType
  | ueLocation | ueTimeZone | addUeLocation | gpsi | n1SmInfoFromUe | unknownN1SmInfo
  | supportedFeatures | hPcfId | pcfId | pcfGroupId | pcfSetId | hoPreparationIndication
  | selMode | alwaysOnRequested | udmGroupId | routingIndicator | hNwPubKeyId
  | epsInterworkingInd | vSmfServiceInstanceId | iSmfServiceInstanceId | recoveryTime
  | roamingChargingProfile | chargingId | smfChargingId | oldPduSessionId | epsBearerCtxStatus
  | amfNfId | guami | maxIntegrityProtectedDataRateUl | maxIntegrityProtectedDataRateDl
  | cpCiotEnabled | cpOnlyInd | invokeNef | maRequestInd | maNwUpgradeInd | dnaiList
  | presenceInLadn | secondaryRatUsageInfo | smallDataRateStatus | apnRateStatus
  | dlServingPlmnRateCtl | upSecurityInfo | vplmnQos | oldSmContextRef | redundantPduSessionInfo
  | oldPduSessionRef | smPolicyNotifyInd | pcfUeCallbackInfo | satelliteBackhaulCat
  | upipSupported | upCnxState | disasterRoamingInd | hrsboInfo | ecsAddrConfigInfos
  | localOffloadMgtInfo | pduSetSupportInd | ecnMarkingCongestionInfoStatus
  | qosMonitoringPdSupported | qosMonitoringPdMethods | qosMonitoringCongestionSupported
  | availBitRateMonSupported | pgwChangeInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | emergencyRegistered | uiccless | supiUnauthenticated | peiAvailable | epsMobilityN26
  | epsPreparationN26 | hrPduSession | ismfSession | otherDnnSelected | establishmentProcedure
  | consumerSupportsSliceReplacement | snssaiToBeReplaced | lboWithIsmf | iupfInsertedAlone
  | indirectNetworkSharing | requestTypeReceivedSingleAccess | refersExisting
  | maPduEstablishment | n26EpsHandover | serviceRequestIsmfInsertionBufferedData
  | maOrUpgradeAllowedBothAccesses | maRequestedBothAccesses | ratTypeAvailable
  | ueLocationAvailable | ueTimeZoneAvailable | anTypeNon3gpp | threeGppLocationAvailable
  | gpsiAvailable | knownN1SmNotInterpreted | unknownN1SmReceived | featureSupported
  | epsPreparationOrN2WithIsmf | selModeAvailable | alwaysOnAllowed
  | epsInterworkingReceivedForwardable | ismfReceivedEpsInterworking | hrChargingIdAssigned
  | scidSupportedByBoth | scidSupportUnknown | oldPduSessionIdSameSmfSsc3
  | epsBearerStatusReceived | amfIdReceivedNotRegulatory | maxIpDataRateUlAvailable
  | maxIpDataRateDlAvailable | cpCiotReceivedTrue | cpOnly | cpCiotAndNef | maRequestedByUe
  | maUpgradeAllowed | ismfInsertionN16a | xnIsmfInsertionLadn | secondaryRatReport
  | smallDataRateReceived | apnRateReceived | dlRateControlWithCiot | upSecurityFromXnInsertion
  | vplmnQosRequired | oldSmContextRefReceived | rsnReceivedWithIsmf | oldPduSessionRefReceived
  | smPolicyNotifyReceived | smPolicyNotifyTrue | fiveGsatBackhaulReceived | upipEpsSupported
  | serviceRequestIsmfInsertion | disasterRoaming | hrsboRequested | ecsReceivedFromNef
  | localOffloadingApplies | pduSetXnInsertion | ecnStatusReceived | qmeSupported
  | pdInfoAvailable | pdMonitoringSupported | emeciSupported | congestionInfoAvailable
  | avabitSupported | bitRateInfoAvailable | pgwChangeReceived
  deriving DecidableEq, Repr

abbrev R := Rule A F String

/-- The N26 idle mode mobility and handover exception. -/
def notN26 : Cond A F := .not (.is .epsMobilityN26)

/-- The attribute `maRequestInd` is present with the value true. -/
def maTrue : Cond A F := .and (.has .maRequestInd) (.is .maRequestedByUe)

@[req "REQ-29502-6.1.6.2.9-001" "REQ-29502-6.1.6.2.9-002"]
def supi : R := shall .supi (.not (.and (.is .emergencyRegistered) (.is .uiccless)))
  ["subscriber SUPI"]

@[req "REQ-29502-6.1.6.2.9-003" "REQ-29502-6.1.6.2.9-004"]
def unauthenticatedSupi : R :=
  shall .unauthenticatedSupi
    (.and (.has .supi) (.and (.is .supiUnauthenticated) (.is .emergencyRegistered)))
    ["true"] (.is .supiUnauthenticated)

@[req "REQ-29502-6.1.6.2.9-005" "REQ-29502-6.1.6.2.9-006" "REQ-29502-6.1.6.2.9-007"]
def pei : R :=
  shall .pei (.or (.is .peiAvailable) (.and (.is .emergencyRegistered)
    (.or (.is .uiccless) (.is .supiUnauthenticated)))) ["permanent equipment identifier"]

@[req "REQ-29502-6.1.6.2.9-008"]
def pduSessionId : R := shall .pduSessionId notN26 ["PDU session ID"]

@[req "REQ-29502-6.1.6.2.9-009"]
def dnn : R := shall .dnn .always ["requested DNN", "requested full DNN"]

@[req "REQ-29502-6.1.6.2.9-010"]
def dnnFullHr : R := holds .dnn ["requested full DNN"] (.is .hrPduSession)

/-- In LBO and non-roaming scenarios a DNN without Operator Identifier belongs to the serving core
network operator. -/
@[req "REQ-29502-6.1.6.2.9-010" "REQ-29502-6.1.6.2.9-011"]
def dnnOperator (hasOperatorId : Bool) (servingOperator explicit : String) : String :=
  if hasOperatorId then explicit else servingOperator

@[req "REQ-29502-6.1.6.2.9-012" "REQ-29502-6.1.6.2.9-013"]
def selectedDnn : R :=
  shall .selectedDnn (.is .otherDnnSelected) ["selected DNN", "selected full DNN"]

@[req "REQ-29502-6.1.6.2.9-014"]
def selectedDnnFullHr : R := holds .selectedDnn ["selected full DNN"] (.is .hrPduSession)

@[req "REQ-29502-6.1.6.2.9-014" "REQ-29502-6.1.6.2.9-015"]
def selectedDnnOperator := dnnOperator

@[req "REQ-29502-6.1.6.2.9-016" "REQ-29502-6.1.6.2.9-017"]
def sNssai : R := shall .sNssai notN26 ["S-NSSAI of the PDU session"]

@[req "REQ-29502-6.1.6.2.9-018" "REQ-29502-6.1.6.2.9-019"]
def altSnssai : R :=
  shall .altSnssai (.and (.is .establishmentProcedure)
    (.and (.is .consumerSupportsSliceReplacement) (.is .snssaiToBeReplaced)))
    ["S-NSSAI and alternative S-NSSAI"]

@[req "REQ-29502-6.1.6.2.9-020" "REQ-29502-6.1.6.2.9-021"]
def hplmnSnssai : R :=
  shall .hplmnSnssai (.and (.is .lboWithIsmf) notN26) ["HPLMN S-NSSAI of the LBO session"]

@[req "REQ-29502-6.1.6.2.9-022" "REQ-29502-6.1.6.2.9-023"]
def vsmfId : R := shall .vsmfId (.is .hrPduSession) ["V-SMF identifier"]

@[req "REQ-29502-6.1.6.2.9-024" "REQ-29502-6.1.6.2.9-025"]
def ismfId : R := shall .ismfId (.is .ismfSession) ["I-SMF identifier"]

@[req "REQ-29502-6.1.6.2.9-026" "REQ-29502-6.1.6.2.9-027"]
def iupfId : R := shall .iupfId (.is .iupfInsertedAlone) ["I-UPF instance ID"]

@[req "REQ-29502-6.1.6.2.9-028"]
def servingNetwork : R :=
  shall .servingNetwork .always ["serving PLMN ID, with NID for SNPN"]
    (.not (.is .indirectNetworkSharing))

@[req "REQ-29502-6.1.6.2.9-029"]
def servingNetworkSharing : R :=
  holds .servingNetwork ["selected PLMN ID of the participating operator"]
    (.is .indirectNetworkSharing)

@[req "REQ-29502-6.1.6.2.9-030"]
def requestType : R :=
  shall .requestType (.and (.is .requestTypeReceivedSingleAccess) (.is .refersExisting))

@[req "REQ-29502-6.1.6.2.9-031"]
def requestTypeNotMa : R := shallNot .requestType (.is .maPduEstablishment)

@[req "REQ-29502-6.1.6.2.9-032" "REQ-29502-6.1.6.2.9-033" "REQ-29502-6.1.6.2.9-034"]
def requestTypeValue : R := permitted .requestType .always ["request type received from the AMF"]

@[req "REQ-29502-6.1.6.2.9-035" "REQ-29502-6.1.6.2.9-036"]
def epsBearerId : R := shall .epsBearerId (.is .epsPreparationN26) ["EPS bearer IDs from the MME"]

@[req "REQ-29502-6.1.6.2.9-037" "REQ-29502-6.1.6.2.9-038"]
def pgwS8cFteid : R :=
  shall .pgwS8cFteid (.is .epsPreparationN26) ["Base64 PGW S8 control plane F-TEID"]

@[req "REQ-29502-6.1.6.2.9-039" "REQ-29502-6.1.6.2.9-040"]
def vsmfPduSessionUri : R :=
  shall .vsmfPduSessionUri (.is .hrPduSession) ["PDU session callback URI in the V-SMF"]

@[req "REQ-29502-6.1.6.2.9-041" "REQ-29502-6.1.6.2.9-042"]
def ismfPduSessionUri : R :=
  shall .ismfPduSessionUri (.is .ismfSession) ["PDU session callback URI in the I-SMF"]

@[req "REQ-29502-6.1.6.2.9-043" "REQ-29502-6.1.6.2.9-044"]
def vcnTunnelInfo : R :=
  shall .vcnTunnelInfo (.and (.is .hrPduSession)
    (.and (.not (.is .n26EpsHandover)) (.not (.is .cpCiotAndNef)))) ["DL N9 tunnel of the V-UPF"]

@[req "REQ-29502-6.1.6.2.9-045" "REQ-29502-6.1.6.2.9-046"]
def icnTunnelInfo : R :=
  shall .icnTunnelInfo (.and (.is .ismfSession)
    (.and (.not (.is .n26EpsHandover)) (.not (.is .cpCiotAndNef)))) ["DL N9 tunnel of the I-UPF"]

@[req "REQ-29502-6.1.6.2.9-047" "REQ-29502-6.1.6.2.9-048"]
def n9ForwardingTunnelInfo : R :=
  shall .n9ForwardingTunnelInfo (.is .serviceRequestIsmfInsertionBufferedData)
    ["N9 tunnel of the I-UPF"]

@[req "REQ-29502-6.1.6.2.9-049" "REQ-29502-6.1.6.2.9-050"]
def additionalCnTunnelInfo : R :=
  shall .additionalCnTunnelInfo (.is .maOrUpgradeAllowedBothAccesses)
    ["additional DL N9 tunnel of the UPF"]

@[req "REQ-29502-6.1.6.2.9-051"]
def anType : R := shall .anType .always ["access network type"]

@[req "REQ-29502-6.1.6.2.9-052"]
def additionalAnTypeValue : R :=
  permitted .additionalAnType .always ["additional access network type"]

@[req "REQ-29502-6.1.6.2.9-053"]
def additionalAnType : R := shall .additionalAnType (.is .maRequestedBothAccesses)

@[req "REQ-29502-6.1.6.2.9-054"]
def ratType : R := shall .ratType (.is .ratTypeAvailable) ["RAT type used by the UE"]

@[req "REQ-29502-6.1.6.2.9-055"]
def ueLocation : R := shall .ueLocation (.is .ueLocationAvailable) ["UE location information"]

@[req "REQ-29502-6.1.6.2.9-056"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneAvailable) ["UE time zone"]

@[req "REQ-29502-6.1.6.2.9-057" "REQ-29502-6.1.6.2.9-058"]
def addUeLocation : R :=
  permitted .addUeLocation (.and (.is .anTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.9-059" "REQ-29502-6.1.6.2.9-060"]
def gpsi : R := shall .gpsi (.is .gpsiAvailable) ["user GPSI"]

@[req "REQ-29502-6.1.6.2.9-061" "REQ-29502-6.1.6.2.9-062"]
def n1SmInfoFromUe : R :=
  shall .n1SmInfoFromUe (.is .knownN1SmNotInterpreted) ["n1SmInfoFromUe binary data"]

@[req "REQ-29502-6.1.6.2.9-063" "REQ-29502-6.1.6.2.9-064"]
def unknownN1SmInfo : R :=
  shall .unknownN1SmInfo (.is .unknownN1SmReceived) ["unknownN1SmInfo binary data"]

@[req "REQ-29502-6.1.6.2.9-065"]
def supportedFeatures : R := shall .supportedFeatures (.is .featureSupported)

@[req "REQ-29502-6.1.6.2.9-066" "REQ-29502-6.1.6.2.9-067"]
def hPcfId : R := permitted .hPcfId (.is .hrPduSession) ["H-PCF identifier"]

@[req "REQ-29502-6.1.6.2.9-068" "REQ-29502-6.1.6.2.9-069"]
def pcfId : R := permitted .pcfId (.is .ismfSession) ["PCF or V-PCF identifier"]

@[req "REQ-29502-6.1.6.2.9-070" "REQ-29502-6.1.6.2.9-071"]
def pcfGroupId : R := permitted .pcfGroupId .always ["home PCF group identity"]

@[req "REQ-29502-6.1.6.2.9-072"]
def pcfSetId : R :=
  permitted .pcfSetId (.or (.has .hPcfId) (.has .pcfId)) ["NF set ID of the PCF"]

@[req "REQ-29502-6.1.6.2.9-073" "REQ-29502-6.1.6.2.9-074" "REQ-29502-6.1.6.2.9-077"]
def hoPreparationIndication : R :=
  shall .hoPreparationIndication (.is .epsPreparationOrN2WithIsmf) ["true"]
    (.is .epsPreparationOrN2WithIsmf)

/-- Whether the PGW-C/SMF switches the DL user plane of the session: not while a preparation is in
progress; then with the N9 tunnel information received in `vcnTunnelInfo` or `icnTunnelInfo`. -/
@[req "REQ-29502-6.1.6.2.9-075" "REQ-29502-6.1.6.2.9-076"]
def dlSwitchTunnel {T : Type} (preparation : Bool) (vcn icn : Option T) : Option T :=
  if preparation then none else vcn.orElse fun _ => icn

@[req "REQ-29502-6.1.6.2.9-078" "REQ-29502-6.1.6.2.9-079"]
def selMode : R :=
  shall .selMode (.is .selModeAvailable) ["VERIFIED", "UE_DNN_NOT_VERIFIED", "NW_DNN_NOT_VERIFIED"]

/-- The DNN that `selMode` describes: the selected DNN when one is present. -/
@[req "REQ-29502-6.1.6.2.9-080"]
def selModeSubject (dnnIe selectedIe : Option String) : Option String :=
  selectedIe.orElse fun _ => dnnIe

@[req "REQ-29502-6.1.6.2.9-081" "REQ-29502-6.1.6.2.9-082"]
def alwaysOnRequested : R := shall .alwaysOnRequested (.is .alwaysOnAllowed) ["true"]
  (.is .alwaysOnAllowed)

@[req "REQ-29502-6.1.6.2.9-083"]
def udmGroupId : R := permitted .udmGroupId .always ["UDM group identity"]

@[req "REQ-29502-6.1.6.2.9-084"]
def routingIndicator : R := permitted .routingIndicator .always ["routing indicator"]

@[req "REQ-29502-6.1.6.2.9-085"]
def hNwPubKeyId : R := permitted .hNwPubKeyId .always ["home network public key ID"]

@[req "REQ-29502-6.1.6.2.9-086"]
def epsInterworkingIndVsmf : R :=
  shall .epsInterworkingInd (.and (.is .hrPduSession) (.is .epsInterworkingReceivedForwardable))

@[req "REQ-29502-6.1.6.2.9-087" "REQ-29502-6.1.6.2.9-088"]
def epsInterworkingIndIsmf : R :=
  shall .epsInterworkingInd (.and (.is .ismfSession) (.is .ismfReceivedEpsInterworking))
    ["EPS interworking indication"]

@[req "REQ-29502-6.1.6.2.9-089" "REQ-29502-6.1.6.2.9-090"]
def vSmfServiceInstanceId : R :=
  permitted .vSmfServiceInstanceId .always ["serviceInstanceId of the V-SMF"]

@[req "REQ-29502-6.1.6.2.9-091" "REQ-29502-6.1.6.2.9-092"]
def iSmfServiceInstanceId : R :=
  permitted .iSmfServiceInstanceId .always ["serviceInstanceId of the I-SMF"]

@[req "REQ-29502-6.1.6.2.9-093"]
def chargingId : R := shall .chargingId (.is .hrChargingIdAssigned)

/-- The `chargingId` string is the decimal representation of a 32-bit unsigned Charging ID. -/
@[req "REQ-29502-6.1.6.2.9-094"]
def encodeChargingId (id : BitVec 32) : String := toString id.toNat

@[req "REQ-29502-6.1.6.2.9-095"]
def smfChargingId : R :=
  shall .smfChargingId (.and (.has .chargingId) (.is .scidSupportedByBoth))

@[req "REQ-29502-6.1.6.2.9-096"]
def smfChargingIdUnknownSupport : R :=
  shall .smfChargingId (.is .scidSupportUnknown)

/-- The String based Charging ID starts from the base segment carried in `chargingId`; a V-SMF that
did not know whether the H-SMF supports SCID uses it only according to the response. -/
@[req "REQ-29502-6.1.6.2.9-096" "REQ-29502-6.1.6.2.9-097"]
def chargingIdInUse (hsmfSupportsScid : Bool) (base stringBased : String) : String :=
  if hsmfSupportsScid then stringBased else base

@[req "REQ-29502-6.1.6.2.9-098" "REQ-29502-6.1.6.2.9-099"]
def oldPduSessionId : R :=
  shall .oldPduSessionId (.is .oldPduSessionIdSameSmfSsc3) ["old PDU session ID from the UE"]

@[req "REQ-29502-6.1.6.2.9-100" "REQ-29502-6.1.6.2.9-101"]
def epsBearerCtxStatus : R :=
  shall .epsBearerCtxStatus (.is .epsBearerStatusReceived)
    ["EPS bearer context status received from the AMF"]

@[req "REQ-29502-6.1.6.2.9-102" "REQ-29502-6.1.6.2.9-103"]
def amfNfId : R := shall .amfNfId (.is .amfIdReceivedNotRegulatory) ["serving AMF identifier"]

@[req "REQ-29502-6.1.6.2.9-104" "REQ-29502-6.1.6.2.9-105"]
def guami : R := shall .guami (.has .amfNfId) ["serving AMF GUAMI"]

@[req "REQ-29502-6.1.6.2.9-106" "REQ-29502-6.1.6.2.9-107"]
def maxIntegrityProtectedDataRateUl : R :=
  shall .maxIntegrityProtectedDataRateUl (.is .maxIpDataRateUlAvailable)
    ["maximum integrity protected uplink rate"]

@[req "REQ-29502-6.1.6.2.9-108" "REQ-29502-6.1.6.2.9-109"]
def maxIntegrityProtectedDataRateDl : R :=
  shall .maxIntegrityProtectedDataRateDl (.is .maxIpDataRateDlAvailable)
    ["maximum integrity protected downlink rate"]

@[req "REQ-29502-6.1.6.2.9-110" "REQ-29502-6.1.6.2.9-111"]
def cpCiotEnabled : R := shall .cpCiotEnabled (.is .cpCiotReceivedTrue) ["true"]
  (.is .cpCiotReceivedTrue)

@[req "REQ-29502-6.1.6.2.9-112" "REQ-29502-6.1.6.2.9-113" "REQ-29502-6.1.6.2.9-114"]
def cpOnlyInd : R := shall .cpOnlyInd (.is .cpOnly) ["true"] (.is .cpOnly)

@[req "REQ-29502-6.1.6.2.9-115" "REQ-29502-6.1.6.2.9-116"]
def invokeNef : R := shall .invokeNef (.is .cpCiotAndNef) ["true"] (.is .cpCiotAndNef)

@[req "REQ-29502-6.1.6.2.9-117" "REQ-29502-6.1.6.2.9-118"]
def maRequestInd : R :=
  shall .maRequestInd (.is .maRequestedByUe) ["true"] (.is .maRequestedByUe)

@[req "REQ-29502-6.1.6.2.9-119" "REQ-29502-6.1.6.2.9-120"]
def maNwUpgradeInd : R := shallNot .maNwUpgradeInd (.not (.is .maUpgradeAllowed))

@[req "REQ-29502-6.1.6.2.9-121"]
def maNwUpgradeExcluded : R := shallNot .maNwUpgradeInd maTrue

@[req "REQ-29502-6.1.6.2.9-122" "REQ-29502-6.1.6.2.9-123"]
def dnaiList : R := shall .dnaiList (.is .ismfInsertionN16a) ["DNAIs supported by the I-SMF"]

@[req "REQ-29502-6.1.6.2.9-124" "REQ-29502-6.1.6.2.9-125"]
def presenceInLadn : R := shall .presenceInLadn (.is .xnIsmfInsertionLadn) ["IN", "OUT"]

@[req "REQ-29502-6.1.6.2.9-126"]
def secondaryRatUsageInfo : R :=
  permitted .secondaryRatUsageInfo (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.9-127"]
def smallDataRateStatus : R := shall .smallDataRateStatus (.is .smallDataRateReceived)

@[req "REQ-29502-6.1.6.2.9-128"]
def apnRateStatus : R := shall .apnRateStatus (.is .apnRateReceived)

@[req "REQ-29502-6.1.6.2.9-129" "REQ-29502-6.1.6.2.9-130"]
def dlServingPlmnRateCtl : R :=
  shall .dlServingPlmnRateCtl (.is .dlRateControlWithCiot)
    ["maximum DL NAS data PDUs per deci hour"]

@[req "REQ-29502-6.1.6.2.9-131" "REQ-29502-6.1.6.2.9-132"]
def upSecurityInfo : R :=
  shall .upSecurityInfo (.is .upSecurityFromXnInsertion) ["user plane security information"]

@[req "REQ-29502-6.1.6.2.9-133" "REQ-29502-6.1.6.2.9-134"]
def vplmnQos : R := shall .vplmnQos (.is .vplmnQosRequired) ["QoS constraints of the VPLMN"]

@[req "REQ-29502-6.1.6.2.9-135" "REQ-29502-6.1.6.2.9-136"]
def oldSmContextRef : R :=
  shall .oldSmContextRef (.is .oldSmContextRefReceived) ["SM context in the old SMF"]

@[req "REQ-29502-6.1.6.2.9-137"]
def redundantPduSessionInfo : R :=
  shall .redundantPduSessionInfo (.is .rsnReceivedWithIsmf)

@[req "REQ-29502-6.1.6.2.9-138" "REQ-29502-6.1.6.2.9-139" "REQ-29502-6.1.6.2.9-140"]
def oldPduSessionRef : R :=
  shall .oldPduSessionRef (.is .oldPduSessionRefReceived)
    ["absolute URI of the PDU session in the old SMF"]

@[req "REQ-29502-6.1.6.2.9-141"]
def smPolicyNotifyInd : R :=
  shall .smPolicyNotifyInd (.and (.is .ismfSession) (.is .smPolicyNotifyReceived))

@[req "REQ-29502-6.1.6.2.9-142" "REQ-29502-6.1.6.2.9-143"]
def smPolicyNotifyValue : R := permitted .smPolicyNotifyInd .always ["true", "false"]

@[req "REQ-29502-6.1.6.2.9-144" "REQ-29502-6.1.6.2.9-145"]
def pcfUeCallbackInfo : R :=
  shall .pcfUeCallbackInfo (.and (.has .smPolicyNotifyInd) (.is .smPolicyNotifyTrue))
    ["PCF for the UE callback information"]

@[req "REQ-29502-6.1.6.2.9-146" "REQ-29502-6.1.6.2.9-147"]
def satelliteBackhaulCat : R :=
  permitted .satelliteBackhaulCat (.is .fiveGsatBackhaulReceived)
    ["satellite backhaul category received from the AMF"]

@[req "REQ-29502-6.1.6.2.9-148" "REQ-29502-6.1.6.2.9-149" "REQ-29502-6.1.6.2.9-150"]
def upipSupported : R :=
  shall .upipSupported (.and (.is .establishmentProcedure) (.is .upipEpsSupported))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.9-151" "REQ-29502-6.1.6.2.9-152"]
def upCnxState : R := shall .upCnxState (.is .serviceRequestIsmfInsertion)

@[req "REQ-29502-6.1.6.2.9-153" "REQ-29502-6.1.6.2.9-154"]
def disasterRoamingInd : R :=
  permitted .disasterRoamingInd (.is .disasterRoaming) ["true", "false"]

@[req "REQ-29502-6.1.6.2.9-155" "REQ-29502-6.1.6.2.9-156"]
def hrsboInfo : R := shall .hrsboInfo (.is .hrsboRequested) ["HR-SBO information"]

@[req "REQ-29502-6.1.6.2.9-157" "REQ-29502-6.1.6.2.9-158"]
def ecsAddrConfigInfos : R :=
  shall .ecsAddrConfigInfos (.is .ecsReceivedFromNef) ["ECS address configuration"]

@[req "REQ-29502-6.1.6.2.9-159"]
def localOffloadMgtInfo : R := shall .localOffloadMgtInfo (.is .localOffloadingApplies)

@[req "REQ-29502-6.1.6.2.9-160" "REQ-29502-6.1.6.2.9-161"]
def pduSetSupportInd : R :=
  shall .pduSetSupportInd (.is .pduSetXnInsertion) ["true", "false"]

@[req "REQ-29502-6.1.6.2.9-162" "REQ-29502-6.1.6.2.9-163"]
def ecnMarkingCongestionInfoStatus : R :=
  shall .ecnMarkingCongestionInfoStatus (.is .ecnStatusReceived)
    ["QoS flows with ECN or congestion monitoring status"]

@[req "REQ-29502-6.1.6.2.9-164" "REQ-29502-6.1.6.2.9-165"]
def qosMonitoringPdSupported : R :=
  shall .qosMonitoringPdSupported (.and (.is .qmeSupported) (.is .pdInfoAvailable))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.9-166" "REQ-29502-6.1.6.2.9-167"]
def qosMonitoringPdMethods : R :=
  should .qosMonitoringPdMethods
    (.and (.has .qosMonitoringPdSupported) (.is .pdMonitoringSupported))
    ["supported packet delay monitoring methods"]

@[req "REQ-29502-6.1.6.2.9-168" "REQ-29502-6.1.6.2.9-169"]
def qosMonitoringCongestionSupported : R :=
  shall .qosMonitoringCongestionSupported (.and (.is .qmeSupported)
    (.and (.is .emeciSupported) (.is .congestionInfoAvailable)))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.9-170" "REQ-29502-6.1.6.2.9-171"]
def availBitRateMonSupported : R :=
  shall .availBitRateMonSupported (.and (.is .avabitSupported) (.is .bitRateInfoAvailable))
    ["SUPPORTED", "NOT_SUPPORTED", "UNKNOWN"]

@[req "REQ-29502-6.1.6.2.9-172" "REQ-29502-6.1.6.2.9-173" "REQ-29502-6.1.6.2.9-174"]
def pgwChangeInd : R := shall .pgwChangeInd (.is .pgwChangeReceived) ["true"]

/-- Flags that are false (the default) outside their case, and the values that the facts name. -/
def consistency : List R :=
  [holds .unauthenticatedSupi ["false"] (.not (.is .supiUnauthenticated)),
    holds .cpCiotEnabled ["false"] (.not (.is .cpCiotReceivedTrue)),
    holds .cpOnlyInd ["false"] (.not (.is .cpOnly)),
    holds .invokeNef ["false"] (.not (.is .cpCiotAndNef)),
    holds .maRequestInd ["false"] (.not (.is .maRequestedByUe)),
    holds .alwaysOnRequested ["false"] (.not (.is .alwaysOnAllowed)),
    holds .hoPreparationIndication ["false"] (.not (.is .epsPreparationOrN2WithIsmf)),
    holds .smPolicyNotifyInd ["true"] (.is .smPolicyNotifyTrue),
    holds .smPolicyNotifyInd ["false"] (.not (.is .smPolicyNotifyTrue)),
    holds .qosMonitoringPdSupported ["SUPPORTED"] (.is .pdMonitoringSupported),
    holds .qosMonitoringPdSupported ["NOT_SUPPORTED"] (.not (.is .pdMonitoringSupported))]

/-- All rules of the table. -/
def rules : List R :=
  [supi, unauthenticatedSupi, pei, pduSessionId, dnn, dnnFullHr, selectedDnn, selectedDnnFullHr,
    sNssai, altSnssai, hplmnSnssai, vsmfId, ismfId, iupfId, servingNetwork, servingNetworkSharing,
    requestType, requestTypeNotMa, requestTypeValue, epsBearerId, pgwS8cFteid, vsmfPduSessionUri,
    ismfPduSessionUri, vcnTunnelInfo, icnTunnelInfo, n9ForwardingTunnelInfo,
    additionalCnTunnelInfo, anType, additionalAnTypeValue, additionalAnType, ratType, ueLocation,
    ueTimeZone, addUeLocation, gpsi, n1SmInfoFromUe, unknownN1SmInfo, supportedFeatures, hPcfId,
    pcfId, pcfGroupId, pcfSetId, hoPreparationIndication, selMode, alwaysOnRequested, udmGroupId,
    routingIndicator, hNwPubKeyId, epsInterworkingIndVsmf, epsInterworkingIndIsmf,
    vSmfServiceInstanceId, iSmfServiceInstanceId, chargingId, smfChargingId,
    smfChargingIdUnknownSupport, oldPduSessionId, epsBearerCtxStatus, amfNfId, guami,
    maxIntegrityProtectedDataRateUl, maxIntegrityProtectedDataRateDl, cpCiotEnabled, cpOnlyInd,
    invokeNef, maRequestInd, maNwUpgradeInd, maNwUpgradeExcluded, dnaiList, presenceInLadn,
    secondaryRatUsageInfo, smallDataRateStatus, apnRateStatus, dlServingPlmnRateCtl,
    upSecurityInfo, vplmnQos, oldSmContextRef, redundantPduSessionInfo, oldPduSessionRef,
    smPolicyNotifyInd, smPolicyNotifyValue, pcfUeCallbackInfo, satelliteBackhaulCat,
    upipSupported, upCnxState, disasterRoamingInd, hrsboInfo, ecsAddrConfigInfos,
    localOffloadMgtInfo, pduSetSupportInd, ecnMarkingCongestionInfoStatus,
    qosMonitoringPdSupported, qosMonitoringPdMethods, qosMonitoringCongestionSupported,
    availBitRateMonSupported, pgwChangeInd] ++ consistency

#guard !valid rules (ctx [.hrPduSession]) (msg [])
#guard !valid rules (ctx []) (msg [(.requestType, "request type received from the AMF"),
  (.maNwUpgradeInd, "true")])
#guard encodeChargingId (BitVec.ofNat 32 4294967295) == "4294967295"
#guard dlSwitchTunnel true (some 1) none == none

end FiveGLean.TS29502.Data.PduSessionCreate
