/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.39: `SmContext`

The complete SM context that the new I-SMF, V-SMF or SMF retrieves from the old one.
-/

namespace FiveGLean.TS29502.Data.SmContext

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContext`. -/
inductive A where
  | pduSessionId | dnn | selectedDnn | sNssai | altSnssai | hplmnSnssai | altHplmnSnssai
  | pduSessionType | gpsi | hSmfUri | smfUri | pduSessionRef | interPlmnApiRoot
  | intraPlmnApiRoot | pcfId | pcfGroupId | pcfSetId | selMode | udmGroupId | routingIndicator
  | hNwPubKeyId | sessionAmbr | qosFlowsList | hSmfInstanceId | smfInstanceId
  | pduSessionSmfSetId | pduSessionSmfServiceSetId | pduSessionSmfBinding | enablePauseCharging
  | ueIpv4Address | ueIpv6Prefix | epsPdnCnxInfo | epsBearerInfo | maxIntegrityProtectedDataRate
  | maxIntegrityProtectedDataRateDl | alwaysOnGranted | upSecurity | hSmfServiceInstanceId
  | smfServiceInstanceId | recoveryTime | forwardingInd | psaTunnelInfo | chargingId
  | smfChargingId | chargingInfo | roamingChargingProfile | nefExtBufSupportInd | ipv6Index
  | dnAaaAddress | redundantPduSessionInfo | ranTunnelInfo | addRanTunnelInfo | redRanTunnelInfo
  | addRedRanTunnelInfo | nspuSupportInd | smfBindingInfo | satelliteBackhaulCat | sscMode
  | dlsetSupportInd | n9fscSupportInd | anchorSmfOauth2Required | fullDnaiList | hrsboAuthResult
  | hDnsAddr | hPlmnAddr | vplmnOffloadingInfoList | vplmnDlAmbr | offloadIds | easInfoToRefresh
  | targetDnai | trafficInfluInfo | pendingUpdateInfoList | localOffloadingMgtAllowedInd
  | dnsAddr | psaUpfAddr | localOffloadingInfoList | priorityUserInd | qosMonitoringInfo
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | hrPduSession | ismfSession | nonRoamingFromAmf | otherDnnSelected | snssaiReplaced
  | hplmnSnssaiReplaced | gpsiAvailable | hrRoaming | apiRootsAvailable | selModeAvailable
  | smfSetIdAvailable | smfServiceSetIdAvailable | smfBindingAvailable | pauseChargingAvailable
  | ipv4Assigned | ipv6PrefixAssigned | mayMoveToEps | upIntegrityPreferredOrRequired
  | alwaysOnAvailable | recoveryTimeAvailable | bufferedAtIupf | psaTunnelAvailable
  | vsmfChange | smfChargingIdAvailable | samePlmnConsumer | chargingInfoAvailable
  | roamingProfileAvailable | nefExtendedBuffering | ipv6IndexReceivedIsmfChange
  | redundancyInfoReceived | ranUnchangedTrue | pauseChargingEnabled | nspuSupported
  | bindingAvailable | sscModeAvailable | dlsetSupported | n9fscSupported | samePlmnIsmfVsmf
  | hrsboVsmfChangeAuthorized | hrsboAddrAvailable | hPlmnAddrAvailable
  | vplmnOffloadingAvailable | vplmnDlAmbrAvailable | easInfoAvailable | trafficInfluAvailable
  | dnsAddrAvailable | psaUpfAddrAvailable | localOffloadingAvailable | offloadIdsStored
  | ismfOffloadChange
  | targetDnaiFromAf | pendingListReceived | localOffloadAllowedTrue | priorityUserReceived
  | delayMonitoringActivated
  deriving DecidableEq, Repr

abbrev R := Rule A F String

/-- A HR session, or a session with an I-SMF. -/
def hrOrIsmf : Cond A F := .or (.is .hrPduSession) (.is .ismfSession)

/-- A HR session during a V-SMF change within a PLMN, with HR-SBO authorized. -/
def hrsboChange : Cond A F := .and (.is .hrPduSession) (.is .hrsboVsmfChangeAuthorized)

/-- An I-SMF change with Local Offloading Management allowed. -/
def ismfLom : Cond A F := .and (.is .ismfSession) (.is .ismfOffloadChange)

@[req "REQ-29502-6.1.6.2.39-001"]
def pduSessionId : R := shall .pduSessionId .always ["PDU session ID"]

@[req "REQ-29502-6.1.6.2.39-002"]
def dnn : R := shall .dnn .always ["requested DNN", "requested full DNN"]

@[req "REQ-29502-6.1.6.2.39-003"]
def dnnFullHr : R := holds .dnn ["requested full DNN"] (.is .hrPduSession)

/-- A DNN without Operator Identifier belongs to the serving core network operator. -/
@[req "REQ-29502-6.1.6.2.39-003" "REQ-29502-6.1.6.2.39-004"]
def dnnOperator (hasOperatorId : Bool) (servingOperator explicit : String) : String :=
  if hasOperatorId then explicit else servingOperator

@[req "REQ-29502-6.1.6.2.39-005" "REQ-29502-6.1.6.2.39-006"]
def selectedDnn : R :=
  shall .selectedDnn (.is .otherDnnSelected) ["selected DNN", "selected full DNN"]

@[req "REQ-29502-6.1.6.2.39-007"]
def selectedDnnFullHr : R := holds .selectedDnn ["selected full DNN"] (.is .hrPduSession)

@[req "REQ-29502-6.1.6.2.39-007" "REQ-29502-6.1.6.2.39-008"]
def selectedDnnOperator := dnnOperator

@[req "REQ-29502-6.1.6.2.39-009"]
def sNssai : R := shall .sNssai .always ["S-NSSAI for the serving PLMN"]

@[req "REQ-29502-6.1.6.2.39-010" "REQ-29502-6.1.6.2.39-011"]
def altSnssai : R :=
  shall .altSnssai (.is .snssaiReplaced) ["alternative S-NSSAI for the serving PLMN"]

@[req "REQ-29502-6.1.6.2.39-012" "REQ-29502-6.1.6.2.39-013"]
def hplmnSnssai : R :=
  shall .hplmnSnssai (.or (.is .hrPduSession) (.is .nonRoamingFromAmf)) ["S-NSSAI for the HPLMN"]

@[req "REQ-29502-6.1.6.2.39-014" "REQ-29502-6.1.6.2.39-015"]
def altHplmnSnssai : R :=
  shall .altHplmnSnssai (.is .hplmnSnssaiReplaced) ["alternative S-NSSAI for the HPLMN"]

@[req "REQ-29502-6.1.6.2.39-016"]
def pduSessionType : R := shall .pduSessionType .always ["PDU session type"]

@[req "REQ-29502-6.1.6.2.39-017" "REQ-29502-6.1.6.2.39-018"]
def gpsi : R := shall .gpsi (.is .gpsiAvailable) ["user GPSI"]

@[req "REQ-29502-6.1.6.2.39-019" "REQ-29502-6.1.6.2.39-020" "REQ-29502-6.1.6.2.39-021"]
def hSmfUri : R := shall .hSmfUri (.is .hrRoaming) ["API URI of the H-SMF"]

@[req "REQ-29502-6.1.6.2.39-022" "REQ-29502-6.1.6.2.39-023" "REQ-29502-6.1.6.2.39-024"]
def smfUri : R := shall .smfUri (.is .ismfSession) ["API URI of the SMF"]

@[req "REQ-29502-6.1.6.2.39-025" "REQ-29502-6.1.6.2.39-026"]
def pduSessionRef : R := shall .pduSessionRef hrOrIsmf ["absolute URI of the PDU session"]

@[req "REQ-29502-6.1.6.2.39-027" "REQ-29502-6.1.6.2.39-028"]
def interPlmnApiRoot : R := shall .interPlmnApiRoot (.is .apiRootsAvailable) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.39-029" "REQ-29502-6.1.6.2.39-030"]
def intraPlmnApiRoot : R := shall .intraPlmnApiRoot (.is .apiRootsAvailable) ["intra-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.39-031"]
def pcfId : R := permitted .pcfId .always ["PCF identifier"]

@[req "REQ-29502-6.1.6.2.39-032" "REQ-29502-6.1.6.2.39-033"]
def pcfGroupId : R := permitted .pcfGroupId .always ["home PCF group identity"]

@[req "REQ-29502-6.1.6.2.39-034" "REQ-29502-6.1.6.2.39-035"]
def pcfSetId : R := permitted .pcfSetId (.has .pcfId) ["NF set ID of the PCF"]

@[req "REQ-29502-6.1.6.2.39-036" "REQ-29502-6.1.6.2.39-037"]
def selMode : R :=
  shall .selMode (.is .selModeAvailable) ["VERIFIED", "UE_DNN_NOT_VERIFIED", "NW_DNN_NOT_VERIFIED"]

/-- The DNN that `selMode` describes: the selected DNN when one is present. -/
@[req "REQ-29502-6.1.6.2.39-038"]
def selModeSubject (dnnIe selectedIe : Option String) : Option String :=
  selectedIe.orElse fun _ => dnnIe

@[req "REQ-29502-6.1.6.2.39-039"]
def udmGroupId : R := permitted .udmGroupId .always ["UDM group identity"]

@[req "REQ-29502-6.1.6.2.39-040"]
def routingIndicator : R := permitted .routingIndicator .always ["routing indicator"]

@[req "REQ-29502-6.1.6.2.39-041"]
def hNwPubKeyId : R := permitted .hNwPubKeyId .always ["home network public key ID"]

@[req "REQ-29502-6.1.6.2.39-042"]
def sessionAmbr : R := shall .sessionAmbr .always ["granted Session AMBR"]

@[req "REQ-29502-6.1.6.2.39-043"]
def qosFlowsList : R := shall .qosFlowsList .always ["established QoS flows with empty qosRules"]

/-- The list contains at least the flow of the default QoS rule. -/
@[req "REQ-29502-6.1.6.2.39-044"]
def includesDefaultFlow (flows : List Nat) (defaultRuleFlow : Nat) : Bool :=
  flows.contains defaultRuleFlow

/-- In the list, the `qosRules` of each flow is the empty string. -/
@[req "REQ-29502-6.1.6.2.39-045"]
def qosRulesEmpty (rules : List String) : Bool := rules.all (· == "")

@[req "REQ-29502-6.1.6.2.39-046" "REQ-29502-6.1.6.2.39-047"]
def hSmfInstanceId : R := shall .hSmfInstanceId (.is .hrPduSession) ["home SMF identifier"]

@[req "REQ-29502-6.1.6.2.39-048" "REQ-29502-6.1.6.2.39-049"]
def smfInstanceId : R := shall .smfInstanceId (.is .ismfSession) ["SMF identifier"]

@[req "REQ-29502-6.1.6.2.39-050" "REQ-29502-6.1.6.2.39-051"]
def pduSessionSmfSetId : R := shall .pduSessionSmfSetId (.is .smfSetIdAvailable) ["NF set ID"]

@[req "REQ-29502-6.1.6.2.39-052" "REQ-29502-6.1.6.2.39-053"]
def pduSessionSmfServiceSetId : R :=
  shall .pduSessionSmfServiceSetId (.is .smfServiceSetIdAvailable) ["NF service set ID"]

@[req "REQ-29502-6.1.6.2.39-054" "REQ-29502-6.1.6.2.39-055"]
def pduSessionSmfBinding : R :=
  shall .pduSessionSmfBinding (.is .smfBindingAvailable) ["SBI binding level"]

@[req "REQ-29502-6.1.6.2.39-056" "REQ-29502-6.1.6.2.39-057" "REQ-29502-6.1.6.2.39-058"]
def enablePauseCharging : R :=
  shall .enablePauseCharging (.and (.is .hrPduSession) (.is .pauseChargingAvailable))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.39-059"]
def ueIpv4Address : R := shall .ueIpv4Address (.is .ipv4Assigned)

@[req "REQ-29502-6.1.6.2.39-060"]
def ueIpv6Prefix : R := shall .ueIpv6Prefix (.is .ipv6PrefixAssigned)

@[req "REQ-29502-6.1.6.2.39-061"]
def epsPdnCnxInfo : R := shall .epsPdnCnxInfo (.is .mayMoveToEps)

@[req "REQ-29502-6.1.6.2.39-062"]
def epsBearerInfo : R := shall .epsBearerInfo (.is .mayMoveToEps)

@[req "REQ-29502-6.1.6.2.39-063" "REQ-29502-6.1.6.2.39-064"]
def maxIntegrityProtectedDataRate : R :=
  shall .maxIntegrityProtectedDataRate (.and (.has .upSecurity)
    (.is .upIntegrityPreferredOrRequired)) ["maximum integrity protected uplink rate"]

@[req "REQ-29502-6.1.6.2.39-065" "REQ-29502-6.1.6.2.39-066"]
def maxIntegrityProtectedDataRateDl : R :=
  permitted .maxIntegrityProtectedDataRateDl (.and (.has .upSecurity)
    (.is .upIntegrityPreferredOrRequired)) ["maximum integrity protected downlink rate"]

@[req "REQ-29502-6.1.6.2.39-067" "REQ-29502-6.1.6.2.39-068"]
def alwaysOnGranted : R := shall .alwaysOnGranted (.is .alwaysOnAvailable) ["true", "false"]

@[req "REQ-29502-6.1.6.2.39-069"]
def upSecurity : R := permitted .upSecurity .always ["user plane security policy"]

@[req "REQ-29502-6.1.6.2.39-070" "REQ-29502-6.1.6.2.39-071" "REQ-29502-6.1.6.2.39-072"]
def hSmfServiceInstanceId : R :=
  permitted .hSmfServiceInstanceId (.is .hrPduSession) ["serviceInstanceId of the H-SMF"]

@[req "REQ-29502-6.1.6.2.39-073" "REQ-29502-6.1.6.2.39-074" "REQ-29502-6.1.6.2.39-075"]
def smfServiceInstanceId : R :=
  permitted .smfServiceInstanceId (.is .ismfSession) ["serviceInstanceId of the SMF"]

@[req "REQ-29502-6.1.6.2.39-076" "REQ-29502-6.1.6.2.39-077"]
def recoveryTime : R :=
  permitted .recoveryTime (.is .recoveryTimeAvailable) ["UTC time of the (re)start"]

@[req "REQ-29502-6.1.6.2.39-078" "REQ-29502-6.1.6.2.39-080"]
def forwardingInd : R := shall .forwardingInd (.is .bufferedAtIupf) ["true", "false"]

/-- The SMF or I-SMF uses `forwardingInd` to say that a forwarding tunnel is needed for the
buffered downlink data. -/
@[req "REQ-29502-6.1.6.2.39-079"]
def forwardingNeeded (ind : Option Bool) : Bool := ind.getD false

@[req "REQ-29502-6.1.6.2.39-081" "REQ-29502-6.1.6.2.39-082"]
def psaTunnelInfo : R := shall .psaTunnelInfo (.is .psaTunnelAvailable) ["N9 tunnel of the PSA UPF"]

@[req "REQ-29502-6.1.6.2.39-083" "REQ-29502-6.1.6.2.39-084"]
def chargingId : R :=
  shall .chargingId (.and (.is .hrPduSession) (.is .vsmfChange)) ["decimal Charging ID"]

/-- The Charging ID is the decimal representation of a 32-bit unsigned integer. -/
@[req "REQ-29502-6.1.6.2.39-085"]
def encodeChargingId (id : BitVec 32) : String := toString id.toNat

@[req "REQ-29502-6.1.6.2.39-086" "REQ-29502-6.1.6.2.39-087"]
def smfChargingId : R :=
  shall .smfChargingId (.and (.is .hrPduSession)
    (.and (.is .vsmfChange) (.is .smfChargingIdAvailable))) ["String based Charging ID"]

@[req "REQ-29502-6.1.6.2.39-088" "REQ-29502-6.1.6.2.39-089"]
def chargingInfo : R :=
  shall .chargingInfo (.and (.is .hrPduSession)
    (.and (.is .chargingInfoAvailable) (.is .samePlmnConsumer))) ["V-CHF addresses"]

@[req "REQ-29502-6.1.6.2.39-090" "REQ-29502-6.1.6.2.39-091"]
def roamingChargingProfile : R :=
  shall .roamingChargingProfile (.and (.is .hrPduSession)
    (.and (.is .roamingProfileAvailable) (.is .samePlmnConsumer))) ["HPLMN charging profile"]

@[req "REQ-29502-6.1.6.2.39-092" "REQ-29502-6.1.6.2.39-093"]
def nefExtBufSupportInd : R :=
  shall .nefExtBufSupportInd (.is .nefExtendedBuffering) ["true"] (.is .nefExtendedBuffering)

@[req "REQ-29502-6.1.6.2.39-094"]
def ipv6Index : R := shall .ipv6Index (.is .ipv6IndexReceivedIsmfChange)

@[req "REQ-29502-6.1.6.2.39-095"]
def dnAaaAddress : R := permitted .dnAaaAddress .always ["DN-AAA address received by old I-SMF"]

@[req "REQ-29502-6.1.6.2.39-096"]
def redundantPduSessionInfo : R :=
  shall .redundantPduSessionInfo (.and (.is .ismfSession) (.is .redundancyInfoReceived))

@[req "REQ-29502-6.1.6.2.39-097" "REQ-29502-6.1.6.2.39-098"]
def ranTunnelInfo : R := shall .ranTunnelInfo (.is .ranUnchangedTrue) ["N2 tunnel of NG-RAN"]

@[req "REQ-29502-6.1.6.2.39-099" "REQ-29502-6.1.6.2.39-100"]
def addRanTunnelInfo : R :=
  shall .addRanTunnelInfo (.is .ranUnchangedTrue) ["additional N2 tunnel for split session"]

@[req "REQ-29502-6.1.6.2.39-101" "REQ-29502-6.1.6.2.39-102"]
def redRanTunnelInfo : R :=
  shall .redRanTunnelInfo (.is .ranUnchangedTrue) ["N2 tunnel for redundant QoS flows"]

@[req "REQ-29502-6.1.6.2.39-103" "REQ-29502-6.1.6.2.39-104"]
def addRedRanTunnelInfo : R :=
  shall .addRedRanTunnelInfo (.is .ranUnchangedTrue) ["N2 tunnel for redundant split flows"]

@[req "REQ-29502-6.1.6.2.39-105" "REQ-29502-6.1.6.2.39-106"]
def nspuSupportInd : R :=
  shall .nspuSupportInd (.and (.is .pauseChargingEnabled) (.is .nspuSupported)) ["true"]

@[req "REQ-29502-6.1.6.2.39-107" "REQ-29502-6.1.6.2.39-108"]
def smfBindingInfo : R := shall .smfBindingInfo (.is .bindingAvailable) ["binding header value"]

@[req "REQ-29502-6.1.6.2.39-109"]
def satelliteBackhaulCat : R :=
  permitted .satelliteBackhaulCat .always ["satellite backhaul category last signalled"]

@[req "REQ-29502-6.1.6.2.39-110" "REQ-29502-6.1.6.2.39-111" "REQ-29502-6.1.6.2.39-112"]
def sscMode : R := shall .sscMode (.is .sscModeAvailable) ["one hexadecimal character"]

/-- The SSC mode as one hexadecimal character; SSC mode 3 is "3". -/
@[req "REQ-29502-6.1.6.2.39-112" "REQ-29502-6.1.6.2.39-113"]
def encodeSscMode (mode : BitVec 3) : String := toString mode.toNat

@[req "REQ-29502-6.1.6.2.39-114" "REQ-29502-6.1.6.2.39-115"]
def dlsetSupportInd : R := shall .dlsetSupportInd (.is .dlsetSupported) ["true"]
  (.is .dlsetSupported)

@[req "REQ-29502-6.1.6.2.39-116" "REQ-29502-6.1.6.2.39-117"]
def n9fscSupportInd : R := shall .n9fscSupportInd (.is .n9fscSupported) ["true"]
  (.is .n9fscSupported)

@[req "REQ-29502-6.1.6.2.39-118" "REQ-29502-6.1.6.2.39-119"]
def anchorSmfOauth2Required : R :=
  permitted .anchorSmfOauth2Required (.is .samePlmnIsmfVsmf) ["true", "false"]

@[req "REQ-29502-6.1.6.2.39-120"]
def fullDnaiList : R := permitted .fullDnaiList .always ["full DNAI list without anchor DNAIs"]

@[req "REQ-29502-6.1.6.2.39-121" "REQ-29502-6.1.6.2.39-122"]
def hrsboAuthResult : R := shall .hrsboAuthResult hrsboChange ["true", "false"]

@[req "REQ-29502-6.1.6.2.39-123" "REQ-29502-6.1.6.2.39-124"]
def hDnsAddr : R :=
  shall .hDnsAddr (.and hrsboChange (.is .hrsboAddrAvailable)) ["HPLMN DNS server address"]

@[req "REQ-29502-6.1.6.2.39-125" "REQ-29502-6.1.6.2.39-126" "REQ-29502-6.1.6.2.39-127"]
def hPlmnAddr : R :=
  shall .hPlmnAddr (.and hrsboChange (.is .hPlmnAddrAvailable)) ["HPLMN address information"]

@[req "REQ-29502-6.1.6.2.39-128" "REQ-29502-6.1.6.2.39-129"]
def vplmnOffloadingInfoList : R :=
  shall .vplmnOffloadingInfoList (.and hrsboChange (.is .vplmnOffloadingAvailable))
    ["offloading policies unknown to the target V-SMF"]

@[req "REQ-29502-6.1.6.2.39-130" "REQ-29502-6.1.6.2.39-131"]
def vplmnDlAmbr : R :=
  shall .vplmnDlAmbr (.and hrsboChange (.is .vplmnDlAmbrAvailable)) ["offloading DL Session AMBR"]

@[req "REQ-29502-6.1.6.2.39-132"]
def offloadIdsHr : R :=
  shall .offloadIds (.and hrsboChange (.is .offloadIdsStored)) ["offload identifiers known"]

@[req "REQ-29502-6.1.6.2.39-133" "REQ-29502-6.1.6.2.39-134"]
def offloadIdsIsmf : R :=
  shall .offloadIds (.and ismfLom (.is .offloadIdsStored)) ["offload identifiers known"]

@[req "REQ-29502-6.1.6.2.39-135"]
def easInfoToRefreshHr : R :=
  shall .easInfoToRefresh (.and hrsboChange (.is .easInfoAvailable)) ["EAS information"]

@[req "REQ-29502-6.1.6.2.39-136" "REQ-29502-6.1.6.2.39-137"]
def easInfoToRefreshIsmf : R :=
  shall .easInfoToRefresh (.and ismfLom (.is .easInfoAvailable)) ["EAS information"]

@[req "REQ-29502-6.1.6.2.39-138" "REQ-29502-6.1.6.2.39-139"]
def targetDnai : R :=
  shall .targetDnai (.and (.is .hrPduSession) (.is .targetDnaiFromAf)) ["target DNAI"]

@[req "REQ-29502-6.1.6.2.39-140"]
def trafficInfluInfoHr : R :=
  shall .trafficInfluInfo (.and hrsboChange (.is .trafficInfluAvailable)) ["traffic influence"]

@[req "REQ-29502-6.1.6.2.39-141" "REQ-29502-6.1.6.2.39-142"]
def trafficInfluInfoIsmf : R :=
  shall .trafficInfluInfo (.and ismfLom (.is .trafficInfluAvailable)) ["traffic influence"]

@[req "REQ-29502-6.1.6.2.39-143"]
def pendingUpdateInfoList : R :=
  should .pendingUpdateInfoList (.is .pendingListReceived) ["information not updated in real time"]

/-- Listed information may be piggybacked later: no Update should carry only its changes. -/
@[req "REQ-29502-6.1.6.2.39-144" "REQ-29502-6.1.6.2.39-145"]
def updateShouldWait (pending changed : List String) : Bool :=
  !changed.isEmpty && changed.all fun c => pending.contains c

@[req "REQ-29502-6.1.6.2.39-146" "REQ-29502-6.1.6.2.39-147"]
def localOffloadingMgtAllowedInd : R :=
  shall .localOffloadingMgtAllowedInd ismfLom ["true", "false"]

/-- Local Offloading Management allowed, and the I-SMF supports it. -/
def ismfLomAllowed : Cond A F := .and ismfLom (.is .localOffloadAllowedTrue)

@[req "REQ-29502-6.1.6.2.39-148" "REQ-29502-6.1.6.2.39-149"]
def dnsAddr : R :=
  shall .dnsAddr (.and ismfLomAllowed (.is .dnsAddrAvailable)) ["DNS server address"]

@[req "REQ-29502-6.1.6.2.39-150" "REQ-29502-6.1.6.2.39-151"]
def psaUpfAddr : R :=
  shall .psaUpfAddr (.and ismfLomAllowed (.is .psaUpfAddrAvailable))
    ["PSA UPF address information"]

@[req "REQ-29502-6.1.6.2.39-152" "REQ-29502-6.1.6.2.39-153"]
def localOffloadingInfoList : R :=
  shall .localOffloadingInfoList (.and ismfLomAllowed (.is .localOffloadingAvailable))
    ["offloading information unknown to the target"]

@[req "REQ-29502-6.1.6.2.39-154" "REQ-29502-6.1.6.2.39-155"]
def priorityUserInd : R := shall .priorityUserInd (.is .priorityUserReceived) ["true"]

@[req "REQ-29502-6.1.6.2.39-156"]
def qosMonitoringInfo : R := shall .qosMonitoringInfo (.is .delayMonitoringActivated)

/-- All rules of the table. -/
def rules : List R :=
  [pduSessionId, dnn, dnnFullHr, selectedDnn, selectedDnnFullHr, sNssai, altSnssai, hplmnSnssai,
    altHplmnSnssai, pduSessionType, gpsi, hSmfUri, smfUri, pduSessionRef, interPlmnApiRoot,
    intraPlmnApiRoot, pcfId, pcfGroupId, pcfSetId, selMode, udmGroupId, routingIndicator,
    hNwPubKeyId, sessionAmbr, qosFlowsList, hSmfInstanceId, smfInstanceId, pduSessionSmfSetId,
    pduSessionSmfServiceSetId, pduSessionSmfBinding, enablePauseCharging, ueIpv4Address,
    ueIpv6Prefix, epsPdnCnxInfo, epsBearerInfo, maxIntegrityProtectedDataRate,
    maxIntegrityProtectedDataRateDl, alwaysOnGranted, upSecurity, hSmfServiceInstanceId,
    smfServiceInstanceId, recoveryTime, forwardingInd, psaTunnelInfo, chargingId, smfChargingId,
    chargingInfo, roamingChargingProfile, nefExtBufSupportInd, ipv6Index, dnAaaAddress,
    redundantPduSessionInfo, ranTunnelInfo, addRanTunnelInfo, redRanTunnelInfo,
    addRedRanTunnelInfo, nspuSupportInd, smfBindingInfo, satelliteBackhaulCat, sscMode,
    dlsetSupportInd, n9fscSupportInd, anchorSmfOauth2Required, fullDnaiList, hrsboAuthResult,
    hDnsAddr, hPlmnAddr, vplmnOffloadingInfoList, vplmnDlAmbr, offloadIdsHr, offloadIdsIsmf,
    easInfoToRefreshHr, easInfoToRefreshIsmf, targetDnai, trafficInfluInfoHr,
    trafficInfluInfoIsmf, pendingUpdateInfoList, localOffloadingMgtAllowedInd, dnsAddr,
    psaUpfAddr, localOffloadingInfoList, priorityUserInd, qosMonitoringInfo,
    holds .nefExtBufSupportInd ["false"] (.not (.is .nefExtendedBuffering)),
    holds .dlsetSupportInd ["false"] (.not (.is .dlsetSupported)),
    holds .n9fscSupportInd ["false"] (.not (.is .n9fscSupported))]

#guard !valid rules (ctx []) (msg [])
#guard encodeSscMode (BitVec.ofNat 3 3) == "3"
#guard qosRulesEmpty ["", ""]

end FiveGLean.TS29502.Data.SmContext
