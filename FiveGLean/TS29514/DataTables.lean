/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clause 5.6.2: attribute tables of the structured data types

One definition per data type, listing its attributes with their data type, presence condition,
cardinality and applicable feature, as printed in the specification tables.
-/

namespace FiveGLean.TS29514.DataModel

/-- Attributes of `AppSessionContext` (clause 5.6.2.2). -/
def appSessionContext : List Attr :=
  [
    attr "ascReqData" "AppSessionContextReqData" .c 0 (some 1),
    attr "ascRespData" "AppSessionContextRespData" .c 0 (some 1),
    attr "evsNotif" "EventsNotification" .o 0 (some 1)]

/-- Attributes of `AppSessionContextReqData` (clause 5.6.2.3). -/
def appSessionContextReqData : List Attr :=
  [
    attr "afAppId" "AfAppId" .o 0 (some 1),
    attr "afChargId" "ApplicationChargingId" .o 0 (some 1) "IMS_SBI",
    attr "afReqData" "AfRequestedData" .o 0 (some 1) "IMS_SBI",
    attr "afRoutReq" "AfRoutingRequirement" .c 0 (some 1) "InfluenceOnTrafficRouting",
    attr "afSfcReq" "AfSfcRequirement" .o 0 (some 1) "SFC",
    attr "afHdrReq" "AfHeaderHandlingControlInfo" .o 0 (some 1) "HeaderHandling",
    attr "aspId" "AspId" .c 0 (some 1) "SponsoredConnectivity",
    attr "bdtRefId" "BdtReferenceId" .o 0 (some 1),
    attr "dnn" "Dnn" .c 0 (some 1),
    attr "evSubsc" "EventsSubscReqData" .o 0 (some 1),
    attr "ipDomain" "string" .o 0 (some 1),
    attr "mcpttId" "string" .o 0 (some 1) "MCPTT",
    attr "mcVideoId" "string" .o 0 (some 1) "MCVideo",
    attr "medComponents" "map(MediaComponent)" .o 1 none,
    attr "mpsAction" "MpsAction" .o 0 (some 1) "MPSforDTS, MPSforMessaging",
    attr "mpsId" "string" .o 0 (some 1),
    attr "mcsId" "string" .o 0 (some 1),
    attr "preemptControlInfo" "PreemptionControlInformation" .o 0 (some 1) "MCPTT-Preemption",
    attr "resPrio" "ReservPriority" .o 0 (some 1),
    attr "servInfStatus" "ServiceInfoStatus" .o 0 (some 1) "IMS_SBI",
    attr "notifUri" "Uri" .m 1 (some 1),
    attr "servUrn" "ServiceUrn" .o 0 (some 1) "IMS_SBI",
    attr "sliceInfo" "Snssai" .o 0 (some 1),
    attr "sponId" "SponId" .c 0 (some 1) "SponsoredConnectivity",
    attr "sponStatus" "SponsoringStatus" .o 0 (some 1) "SponsoredConnectivity",
    attr "supi" "Supi" .o 0 (some 1),
    attr "gpsi" "Gpsi" .o 0 (some 1),
    attr "suppFeat" "SupportedFeatures" .m 1 (some 1),
    attr "ueIpv4" "Ipv4Addr" .c 0 (some 1),
    attr "ueIpv6" "Ipv6Addr" .c 0 (some 1),
    attr "ueMac" "MacAddr48" .c 0 (some 1),
    attr "tsnBridgeManCont" "BridgeManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContDstt" "PortManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContNwtts" "array(PortManagementContainer)" .o 1 none "TimeSensitiveNetworking",
    attr "tscNotifUri" "Uri" .o 0 (some 1) "ExposureToTSC",
    attr "tscNotifCorreId" "string" .o 0 (some 1) "ExposureToTSC",
    attr "multiModalId" "MultiModalId" .o 0 (some 1) "MultiMedia",
    attr "qosDuration" "DurationSec" .o 0 (some 1) "QoSTiming_5G",
    attr "qosInactInt" "DurationSec" .o 0 (some 1) "QoSTiming_5G"]

/-- Attributes of `AppSessionContextRespData` (clause 5.6.2.4). -/
def appSessionContextRespData : List Attr :=
  [
    attr "servAuthInfo" "ServAuthInfo" .o 0 (some 1),
    attr "directNotifReports" "array(DirectNotificationReport)" .c 1 none "EnQoSMon",
    attr "ueIds" "array(UeIdentityInfo)" .o 1 none "IMS_SBI",
    attr "suppFeat" "SupportedFeatures" .c 0 (some 1)]

/-- Attributes of `AppSessionContextUpdateData` (clause 5.6.2.5). -/
def appSessionContextUpdateData : List Attr :=
  [
    attr "afAppId" "AfAppId" .o 0 (some 1),
    attr "afRoutReq" "AfRoutingRequirementRm" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "afSfcReq" "AfSfcRequirement" .o 0 (some 1) "SFC",
    attr "afHdrReq" "AfHeaderHandlingControlInfo" .o 0 (some 1) "HeaderHandling",
    attr "aspId" "AspId" .o 0 (some 1) "SponsoredConnectivity",
    attr "bdtRefId" "BdtReferenceId" .o 0 (some 1),
    attr "evSubsc" "EventsSubscReqDataRm" .o 0 (some 1),
    attr "mcpttId" "string" .o 0 (some 1) "MCPTT",
    attr "mcVideoId" "string" .o 0 (some 1) "MCVideo",
    attr "medComponents" "map(MediaComponentRm)" .o 1 none,
    attr "mpsAction" "MpsAction" .o 0 (some 1) "MPSforDTS, MPSforMessaging",
    attr "mpsId" "string" .o 0 (some 1),
    attr "mcsId" "string" .o 0 (some 1),
    attr "preemptControlInfo" "PreemptionControlInformationRm" .o 0 (some 1) "MCPTT-Preemption",
    attr "resPrio" "ReservPriority" .o 0 (some 1),
    attr "servInfStatus" "ServiceInfoStatus" .o 0 (some 1) "IMS_SBI",
    attr "sipForkInd" "SipForkingIndication" .o 0 (some 1) "IMS_SBI",
    attr "sponId" "SponId" .o 0 (some 1) "SponsoredConnectivity",
    attr "sponStatus" "SponsoringStatus" .o 0 (some 1) "SponsoredConnectivity",
    attr "tsnBridgeManCont" "BridgeManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContDstt" "PortManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContNwtts" "array(PortManagementContainer)" .o 1 none "TimeSensitiveNetworking",
    attr "tscNotifUri" "Uri" .o 0 (some 1) "ExposureToTSC",
    attr "tscNotifCorreId" "string" .o 0 (some 1) "ExposureToTSC",
    attr "qosDuration" "DurationSecRm" .o 0 (some 1) "QoSTiming_5G",
    attr "qosInactInt" "DurationSecRm" .o 0 (some 1) "QoSTiming_5G"]

/-- Attributes of `EventsSubscReqData` (clause 5.6.2.6). -/
def eventsSubscReqData : List Attr :=
  [
    attr "events" "array(AfEventSubscription)" .m 1 none,
    attr "notifUri" "Uri" .o 0 (some 1),
    attr "reqQosMonParams" "array(RequestedQosMonitoringParameter)" .o 1 none "QoSMonitoring",
    attr "qosMon" "QosMonitoringInformation" .o 0 (some 1) "QoSMonitoring",
    attr "qosMonDatRate" "QosMonitoringInformation" .o 0 (some 1) "EnQoSMon",
    attr "pdvReqMonParams" "array(RequestedQosMonitoringParameter)" .o 1 none "EnQoSMon",
    attr "pdvMon" "QosMonitoringInformation" .o 0 (some 1) "EnQoSMon",
    attr "congestMon" "QosMonitoringInformation" .o 0 (some 1) "EnQoSMon",
    attr "rttMon" "QosMonitoringInformation" .o 0 (some 1) "EnQoSMon",
    attr "rttFlowRef" "RttFlowReference" .o 0 (some 1) "EnQoSMon",
    attr "avlBitRateMon" "QosMonitoringInformation" .o 0 (some 1) "EnQoSMon_v2",
    attr "reqAnis" "array(RequiredAccessInfo)" .c 1 none "NetLoc",
    attr "usgThres" "UsageThreshold" .o 0 (some 1) "SponsoredConnectivity",
    attr "notifCorreId" "string" .o 0 (some 1) "EnhancedSubscriptionToNotification",
    attr "afAppIds" "array(AfAppId)" .o 1 none "ApplicationDetectionEvents",
    attr "directNotifInd" "boolean" .o 0 (some 1) "ExposureToEAS EnQoSMon",
    attr "avrgWndw" "AverWindow" .o 0 (some 1) "EnQoSMon"]

/-- Attributes of `MediaComponent` (clause 5.6.2.7). -/
def mediaComponent : List Attr :=
  [
    attr "afAppId" "AfAppId" .o 0 (some 1),
    attr "afRoutReq" "AfRoutingRequirement" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "afSfcReq" "AfSfcRequirement" .o 0 (some 1) "SFC",
    attr "afHdrReq" "AfHeaderHandlingControlInfo" .o 0 (some 1) "HeaderHandling",
    attr "qosReference" "string" .o 0 (some 1) "AuthorizationWithRequiredQoS",
    attr "altSerReqs" "array(string)" .o 1 none "AuthorizationWithRequiredQoS",
    attr "altSerReqsData" "array(AlternativeServiceRequirementsData)"
      .o 1 none "AltSerReqsWithIndQoS",
    attr "disUeNotif" "boolean" .o 0 (some 1) "DisableUENotification",
    attr "contVer" "ContentVersion" .o 0 (some 1) "MediaComponentVersioning",
    attr "desMaxLatency" "Float" .o 0 (some 1) "FLUS, QoSHint",
    attr "desMaxLoss" "Float" .o 0 (some 1) "FLUS, QoSHint",
    attr "flusId" "string" .o 0 (some 1) "FLUS",
    attr "medCompN" "integer" .m 1 (some 1),
    attr "medSubComps" "map(MediaSubComponent)" .o 1 none,
    attr "medType" "MediaType" .o 0 (some 1),
    attr "marBwUl" "BitRate" .o 0 (some 1),
    attr "marBwDl" "BitRate" .o 0 (some 1),
    attr "maxPacketLossRateDl" "PacketLossRateRm" .o 0 (some 1) "CHEM",
    attr "maxPacketLossRateUl" "PacketLossRateRm" .o 0 (some 1) "CHEM",
    attr "maxSuppBwDl" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "maxSuppBwUl" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "minDesBwDl" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "minDesBwUl" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "mirBwUl" "BitRate" .o 0 (some 1),
    attr "mirBwDl" "BitRate" .o 0 (some 1),
    attr "fStatus" "FlowStatus" .o 0 (some 1),
    attr "preemptCap" "PreemptionCapability" .o 0 (some 1) "MCPTT-Preemption",
    attr "preemptVuln" "PreemptionVulnerability" .o 0 (some 1) "MCPTT-Preemption",
    attr "prioSharingInd" "PrioritySharingIndicator" .o 0 (some 1) "PrioritySharing",
    attr "resPrio" "ReservPriority" .o 0 (some 1),
    attr "rrBw" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "rsBw" "BitRate" .o 0 (some 1) "IMS_SBI",
    attr "sharingKeyDl" "Uint32" .o 0 (some 1) "ResourceSharing",
    attr "sharingKeyUl" "Uint32" .o 0 (some 1) "ResourceSharing",
    attr "codecs" "array(CodecData)" .o 1 (some 2),
    attr "tsnQos" "TsnQosContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiInputUl" "TscaiInputContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiInputDl" "TscaiInputContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiTimeDom" "Uinteger" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "capBatAdaptation" "boolean" .o 0 (some 1) "EnTSCAC",
    attr "rTLatencyInd" "boolean" .o 0 (some 1) "RTLatency",
    attr "pdb" "PacketDelBudget" .o 0 (some 1) "RTLatency",
    attr "rTLatencyIndCorreId" "RttFlowReference" .o 0 (some 1) "RTLatency",
    attr "pduSetQosDl" "PduSetQosPara" .o 0 (some 1) "PDUSetHandling",
    attr "pduSetQosUl" "PduSetQosPara" .o 0 (some 1) "PDUSetHandling",
    attr "protoDescDl" "ProtocolDescription"
      .o 0 (some 1) "PDUSetHandling PowerSaving TrafficCharChange OnPathN6MediaInfo",
    attr "protoDescUl" "ProtocolDescription" .o 0 (some 1) "PDUSetHandling",
    attr "periodUl" "DurationMilliSec" .o 0 (some 1) "PowerSaving",
    attr "periodDl" "DurationMilliSec" .o 0 (some 1) "PowerSaving",
    attr "l4sInd" "UplinkDownlinkSupport" .o 0 (some 1) "L4S",
    attr "datBurstSizeInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "timetoNextBurstInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "onPathN6SigInfo" "OnPathN6SigInfo" .o 0 (some 1) "OnPathN6MediaInfo",
    attr "expTranInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "ulBrRecInd" "boolean" .o 0 (some 1) "ExtQoSR19"]

/-- Attributes of `MediaSubComponent` (clause 5.6.2.8). -/
def mediaSubComponent : List Attr :=
  [
    attr "afSigProtocol" "AfSigProtocol" .o 0 (some 1) "ProvAFsignalFlow",
    attr "ethfDescs" "array(EthFlowDescription)" .o 1 (some 2),
    attr "fNum" "integer" .m 1 (some 1),
    attr "fDescs" "array(FlowDescription)" .o 1 (some 2),
    attr "addInfoFlowDescs" "array(AddFlowDescriptionInfo)"
      .o 1 (some 2) "AddFlowDescriptionInformation",
    attr "fStatus" "FlowStatus" .o 0 (some 1),
    attr "flowUsage" "FlowUsage" .o 0 (some 1),
    attr "marBwUl" "BitRate" .o 0 (some 1),
    attr "marBwDl" "BitRate" .o 0 (some 1),
    attr "tosTrCl" "TosTrafficClass" .o 0 (some 1),
    attr "evSubsc" "EventsSubscReqData" .o 0 (some 1) "EnQoSMon, L4S",
    attr "mpxMediaUlInfos" "array(MpxMediaInfo)" .o 1 none "MpxMedia",
    attr "mpxMediaDlInfos" "array(MpxMediaInfo)" .o 1 none "MpxMedia"]

/-- Attributes of `EventsNotification` (clause 5.6.2.9). -/
def eventsNotification : List Attr :=
  [
    attr "adReports" "array(AppDetectionReport)" .c 1 none "ApplicationDetectionEvents",
    attr "accessType" "AccessType" .c 0 (some 1),
    attr "addAccessInfo" "AdditionalAccessInfo" .o 0 (some 1) "ATSSS",
    attr "relAccessInfo" "AdditionalAccessInfo" .o 0 (some 1) "ATSSS",
    attr "anChargAddr" "AccNetChargingAddress" .o 0 (some 1) "IMS_SBI",
    attr "anChargIds" "array(AccessNetChargingIdentifier)" .c 1 none "IMS_SBI",
    attr "anGwAddr" "AnGwAddress" .o 0 (some 1),
    attr "l4sReports" "array(L4sSupport)" .c 1 none "L4S",
    attr "evSubsUri" "Uri" .m 1 (some 1),
    attr "evNotifs" "array(AfEventNotification)" .m 1 none,
    attr "failedResourcAllocReports" "array(ResourcesAllocationInfo)" .c 1 none,
    attr "succResourcAllocReports" "array(ResourcesAllocationInfo)"
      .o 1 none "AuthorizationWithRequiredQoS",
    attr "noNetLocSupp" "NetLocAccessSupport" .o 0 (some 1) "NetLoc",
    attr "outOfCredReports" "array(OutOfCreditInformation)" .c 1 none "IMS_SBI",
    attr "plmnId" "PlmnIdNid" .c 0 (some 1),
    attr "qncReports" "array(QosNotificationControlInfo)" .c 1 none,
    attr "qosMonReports" "array(QosMonitoringReport)" .c 1 none "QoSMonitoring",
    attr "qosMonDatRateReps" "array(QosMonitoringReport)" .c 1 none "EnQoSMon",
    attr "congestReports" "array(QosMonitoringReport)" .c 1 none "EnQoSMon",
    attr "pdvMonReports" "array(PdvMonitoringReport)" .c 1 none "EnQoSMon",
    attr "rttMonReports" "array(QosMonitoringReport)" .c 1 none "EnQoSMon",
    attr "qosMonCapRepos" "map(CapabilityReport)" .c 1 none "QoSMonCapRepo",
    attr "ranNasRelCauses" "array(RanNasRelCause)" .c 1 none "RAN-NAS-Cause",
    attr "ratType" "RatType" .o 0 (some 1),
    attr "satBackhaulCategory" "SatelliteBackhaulCategory" .c 0 (some 1) "SatelliteBackhaul",
    attr "ueLoc" "UserLocation" .o 0 (some 1) "NetLoc, RAN-NAS-Cause",
    attr "ueLocTime" "DateTime" .o 0 (some 1) "NetLoc",
    attr "ueTimeZone" "TimeZone" .o 0 (some 1) "NetLoc, RAN-NAS-Cause",
    attr "usgRep" "AccumulatedUsage" .c 0 (some 1) "SponsoredConnectivity",
    attr "urspEnfRep" "UrspEnforcementInfo" .c 0 (some 1) "URSPEnforcement",
    attr "sscMode" "SscMode" .o 0 (some 1) "URSPEnforcement",
    attr "ueReqDnn" "Dnn" .o 0 (some 1) "URSPEnforcement",
    attr "ueReqPduSessionType" "PduSessionType" .o 0 (some 1) "URSPEnforcement",
    attr "tsnBridgeManCont" "BridgeManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContDstt" "PortManagementContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tsnPortManContNwtts" "array(PortManagementContainer)" .o 1 none "TimeSensitiveNetworking",
    attr "ipv4AddrList" "array(Ipv4AddrMask)" .o 1 none "ExtraUEaddrReport",
    attr "ipv6PrefixList" "array(Ipv6Prefix)" .o 1 none "ExtraUEaddrReport",
    attr "batOffsetInfo" "BatOffsetInfo" .c 0 (some 1) "EnTSCAC",
    attr "ueReachStatus" "UeReachabilityStatus" .c 0 (some 1) "UEUnreachable",
    attr "retryAfter" "Uinteger" .o 0 (some 1) "UEUnreachable",
    attr "servSatId" "SatelliteId" .c 0 (some 1) "UeSatUeComm",
    attr "rateLimitRepo" "RateLimitRepo" .o 0 (some 1) "RateLimitReport",
    attr "dnaiChgType" "DnaiChangeType" .c 0 (some 1) "UeSatUeComm",
    attr "sourceDnai" "Dnai" .c 0 (some 1) "UeSatUeComm",
    attr "targetDnai" "Dnai" .c 0 (some 1) "UeSatUeComm",
    attr "sessionRecovStatus" "PcSessionRecoveryStatus" .c 0 (some 1) "CnHealthMonitor"]

/-- Attributes of `AfEventSubscription` (clause 5.6.2.10). -/
def afEventSubscription : List Attr :=
  [
    attr "event" "AfEvent" .m 1 (some 1),
    attr "notifMethod" "AfNotifMethod" .o 0 (some 1),
    attr "repPeriod" "DurationSec"
      .o 0 (some 1) "EnhancedSubscriptionToNotification PacketDelayFailureReport",
    attr "waitTime" "DurationSec" .o 0 (some 1) "EnhancedSubscriptionToNotification",
    attr "qosMonParamType" "QosMonitoringParamType" .c 0 (some 1) "EnQoSMon",
    attr "capTypes" "array(NotifCapType)" .c 1 none "QoSMonCapRepo"]

/-- Attributes of `AfEventNotification` (clause 5.6.2.11). -/
def afEventNotification : List Attr :=
  [
    attr "event" "AfEvent" .m 1 (some 1),
    attr "flows" "array(Flows)" .o 1 none,
    attr "retryAfter" "Uinteger" .o 0 (some 1) "UEUnreachable"]

/-- Attributes of `TerminationInfo` (clause 5.6.2.12). -/
def terminationInfo : List Attr :=
  [
    attr "termCause" "TerminationCause" .m 1 (some 1),
    attr "resUri" "Uri" .m 1 (some 1)]

/-- Attributes of `AfRoutingRequirement` (clause 5.6.2.13). -/
def afRoutingRequirement : List Attr :=
  [
    attr "appReloc" "boolean" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "routeToLocs" "array(RouteToLocation)" .o 1 none "InfluenceOnTrafficRouting",
    attr "spVal" "SpatialValidity" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "tempVals" "array(TemporalValidity)" .o 1 none "InfluenceOnTrafficRouting",
    attr "upPathChgSub" "UpPathChgEvent" .o 0 (some 1) "InfluenceOnTrafficRouting UeSatUeComm",
    attr "outcomeSub" "TraffRouteReqOutcomeEvent" .o 0 (some 1) "TraffRouteReqOutcome",
    attr "simConnFailSub" "SimConnFailEvent" .o 0 (some 1) "SimConnFailure",
    attr "addrPreserInd" "boolean" .o 0 (some 1) "URLLC",
    attr "simConnInd" "boolean" .o 0 (some 1) "SimultConnectivity",
    attr "simConnTerm" "DurationSec" .c 0 (some 1) "SimultConnectivity",
    attr "maxAllowedUpLat" "Uinteger" .o 0 (some 1) "AF_latency",
    attr "easIpReplaceInfos" "array(EasIpReplacementInfo)" .o 1 none "EASIPreplacement",
    attr "easRedisInd" "boolean" .o 0 (some 1) "EASDiscovery",
    attr "tfcCorreInfo" "TrafficCorrelationInfo" .o 0 (some 1) "CommonEASDNAI",
    attr "candDnaiInd" "boolean" .o 0 (some 1) "EnCommonDnai",
    attr "n6DelayInd" "boolean" .o 0 (some 1) "N6DelayMeasurement"]

/-- Attributes of `ResourcesAllocationInfo` (clause 5.6.2.14). -/
def resourcesAllocationInfo : List Attr :=
  [
    attr "mcResourcStatus" "MediaComponentResourcesStatus" .c 0 (some 1),
    attr "flows" "array(Flows)" .c 1 none,
    attr "altSerReq" "string" .o 0 (some 1) "AuthorizationWithRequiredQoS"]

/-- Attributes of `QosNotificationControlInfo` (clause 5.6.2.15). -/
def qosNotificationControlInfo : List Attr :=
  [
    attr "notifType" "QosNotifType" .m 1 (some 1),
    attr "flows" "array(Flows)" .c 1 none,
    attr "altSerReq" "string" .o 0 (some 1) "AuthorizationWithRequiredQoS",
    attr "altSerReqNotSuppInd" "boolean" .o 0 (some 1) "AltQoSProfilesSupportReport"]

/-- Attributes of `SpatialValidity` (clause 5.6.2.16). -/
def spatialValidity : List Attr :=
  [
    attr "presenceInfoList" "map(PresenceInfo)" .m 1 none "InfluenceOnTrafficRouting"]

/-- Attributes of `EthFlowDescription` (clause 5.6.2.17). -/
def ethFlowDescription : List Attr :=
  [
    attr "destMacAddr" "MacAddr48" .o 0 (some 1),
    attr "ethType" "string" .m 1 (some 1),
    attr "fDesc" "FlowDescription" .c 0 (some 1),
    attr "fDir" "FlowDirection" .o 0 (some 1),
    attr "sourceMacAddr" "MacAddr48" .o 0 (some 1),
    attr "vlanTags" "array(string)" .o 1 (some 2),
    attr "srcMacAddrEnd" "MacAddr48" .o 0 (some 1) "MacAddressRange",
    attr "destMacAddrEnd" "MacAddr48" .o 0 (some 1) "MacAddressRange"]

/-- Attributes of `AnGwAddress` (clause 5.6.2.20). -/
def anGwAddress : List Attr :=
  [
    attr "anGwIpv4Addr" "Ipv4Addr" .o 0 (some 1),
    attr "anGwIpv6Addr" "Ipv6Addr" .o 0 (some 1)]

/-- Attributes of `Flows` (clause 5.6.2.21). -/
def flows : List Attr :=
  [
    attr "contVers" "array(ContentVersion)" .c 1 none "MediaComponentVersioning",
    attr "fNums" "array(integer)" .o 1 none,
    attr "medCompN" "integer" .m 1 (some 1)]

/-- Attributes of `TemporalValidity` (clause 5.6.2.22). -/
def temporalValidity : List Attr :=
  [
    attr "startTime" "DateTime" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "stopTime" "DateTime" .o 0 (some 1) "InfluenceOnTrafficRouting"]

/-- Attributes of `AfRoutingRequirementRm` (clause 5.6.2.24). -/
def afRoutingRequirementRm : List Attr :=
  [
    attr "appReloc" "boolean" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "routeToLocs" "array(RouteToLocation)" .o 1 none "InfluenceOnTrafficRouting",
    attr "spVal" "SpatialValidityRm" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "tempVals" "array(TemporalValidity)" .o 1 none "InfluenceOnTrafficRouting",
    attr "upPathChgSub" "UpPathChgEvent" .o 0 (some 1) "InfluenceOnTrafficRouting UeSatUeComm",
    attr "simConnFailSub" "SimConnFailEvent" .o 0 (some 1) "SimConnFailure",
    attr "addrPreserInd" "boolean" .o 0 (some 1) "URLLC",
    attr "simConnInd" "boolean" .o 0 (some 1) "SimultConnectivity",
    attr "simConnTerm" "DurationSecRm" .c 0 (some 1) "SimultConnectivity",
    attr "maxAllowedUpLat" "UintegerRm" .o 0 (some 1) "AF_latency",
    attr "easIpReplaceInfos" "array(EasIpReplacementInfo)" .o 1 none "EASIPreplacement",
    attr "easRedisInd" "boolean" .o 0 (some 1) "EASDiscovery",
    attr "tfcCorreInfo" "TrafficCorrelationInfo" .o 0 (some 1) "CommonEASDNAI",
    attr "candDnaiInd" "boolean" .o 0 (some 1) "EnCommonDnai",
    attr "n6DelayInd" "boolean" .o 0 (some 1) "N6DelayMeasurement"]

/-- Attributes of `EventsSubscReqDataRm` (clause 5.6.2.25). -/
def eventsSubscReqDataRm : List Attr :=
  [
    attr "events" "array(AfEventSubscription)" .m 1 none,
    attr "notifUri" "Uri" .o 0 (some 1),
    attr "reqQosMonParams" "array(RequestedQosMonitoringParameter)" .o 1 none "QoSMonitoring",
    attr "qosMon" "QosMonitoringInformationRm" .o 0 (some 1) "QoSMonitoring",
    attr "qosMonDatRate" "QosMonitoringInformationRm" .o 0 (some 1) "EnQoSMon",
    attr "pdvReqMonParams" "array(RequestedQosMonitoringParameter)" .o 1 none "EnQoSMon",
    attr "pdvMon" "QosMonitoringInformationRm" .o 0 (some 1) "EnQoSMon",
    attr "congestMon" "QosMonitoringInformationRm" .o 0 (some 1) "EnQoSMon",
    attr "rttMon" "QosMonitoringInformationRm" .o 0 (some 1) "EnQoSMon",
    attr "rttFlowRef" "RttFlowReferenceRm" .o 0 (some 1) "EnQoSMon",
    attr "avlBitRateMon" "QosMonitoringInformationRm" .o 0 (some 1) "EnQoSMon_v2",
    attr "reqAnis" "array(RequiredAccessInfo)" .c 1 none "NetLoc",
    attr "usgThres" "UsageThresholdRm" .o 0 (some 1) "SponsoredConnectivity",
    attr "notifCorreId" "string" .o 0 (some 1) "EnhancedSubscriptionToNotification",
    attr "directNotifInd" "boolean" .c 0 (some 1) "ExposureToEAS EnQoSMon",
    attr "avrgWndw" "AverWindowRm" .o 0 (some 1) "EnQoSMon"]

/-- Attributes of `MediaComponentRm` (clause 5.6.2.26). -/
def mediaComponentRm : List Attr :=
  [
    attr "afAppId" "AfAppId" .o 0 (some 1),
    attr "afRoutReq" "AfRoutingRequirementRm" .o 0 (some 1) "InfluenceOnTrafficRouting",
    attr "afSfcReq" "AfSfcRequirement" .o 0 (some 1) "SFC",
    attr "afHdrReq" "AfHeaderHandlingControlInfo" .o 0 (some 1) "HeaderHandling",
    attr "qosReference" "string" .o 0 (some 1) "AuthorizationWithRequiredQoS",
    attr "altSerReqs" "array(string)" .o 1 none "AuthorizationWithRequiredQoS",
    attr "altSerReqsData" "array(AlternativeServiceRequirementsData)"
      .o 1 none "AltSerReqsWithIndQoS",
    attr "disUeNotif" "boolean" .o 0 (some 1) "DisableUENotification",
    attr "contVer" "ContentVersion" .o 0 (some 1) "MediaComponentVersioning",
    attr "desMaxLatency" "FloatRm" .o 0 (some 1) "FLUS, QoSHint",
    attr "desMaxLoss" "FloatRm" .o 0 (some 1) "FLUS, QoSHint",
    attr "flusId" "string" .o 0 (some 1) "FLUS",
    attr "maxPacketLossRateDl" "PacketLossRateRm" .o 0 (some 1) "CHEM",
    attr "maxPacketLossRateUl" "PacketLossRateRm" .o 0 (some 1) "CHEM",
    attr "medCompN" "integer" .m 1 (some 1),
    attr "medSubComps" "map(MediaSubComponentRm)" .o 1 none,
    attr "medType" "MediaType" .o 0 (some 1),
    attr "marBwUl" "BitRateRm" .o 0 (some 1),
    attr "marBwDl" "BitRateRm" .o 0 (some 1),
    attr "maxSuppBwDl" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "maxSuppBwUl" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "minDesBwDl" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "minDesBwUl" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "mirBwUl" "BitRateRm" .o 0 (some 1),
    attr "mirBwDl" "BitRateRm" .o 0 (some 1),
    attr "fStatus" "FlowStatus" .o 0 (some 1),
    attr "preemptCap" "PreemptionCapabilityRm" .o 0 (some 1) "MCPTT-Preemption",
    attr "preemptVuln" "PreemptionVulnerabilityRm" .o 0 (some 1) "MCPTT-Preemption",
    attr "prioSharingInd" "PrioritySharingIndicator" .o 0 (some 1) "PrioritySharing",
    attr "resPrio" "ReservPriority" .o 0 (some 1),
    attr "rrBw" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "rsBw" "BitRateRm" .o 0 (some 1) "IMS_SBI",
    attr "codecs" "array(CodecData)" .o 1 (some 2),
    attr "sharingKeyDl" "Uint32Rm" .o 0 (some 1) "ResourceSharing",
    attr "sharingKeyUl" "Uint32Rm" .o 0 (some 1) "ResourceSharing",
    attr "tsnQos" "TsnQosContainerRm" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiInputUl" "TscaiInputContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiInputDl" "TscaiInputContainer" .o 0 (some 1) "TimeSensitiveNetworking",
    attr "tscaiTimeDom" "Uinteger" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "capBatAdaptation" "boolean" .o 0 (some 1) "EnTSCAC",
    attr "rTLatencyInd" "boolean" .o 0 (some 1) "RTLatency",
    attr "pdb" "PacketDelBudgetRm" .o 0 (some 1) "RTLatency",
    attr "rTLatencyIndCorreId" "RttFlowReferenceRm" .o 0 (some 1) "RTLatency",
    attr "pduSetQosDl" "PduSetQosParaRm" .o 0 (some 1) "PDUSetHandling",
    attr "pduSetQosUl" "PduSetQosParaRm" .o 0 (some 1) "PDUSetHandling",
    attr "protoDescDl" "ProtocolDescriptionRm"
      .o 0 (some 1) "PDUSetHandling PowerSaving TrafficCharChange OnPathN6MediaInfo",
    attr "protoDescUl" "ProtocolDescriptionRm" .o 0 (some 1) "PDUSetHandling",
    attr "periodUl" "DurationMilliSecRm" .o 0 (some 1) "PowerSaving",
    attr "periodDl" "DurationMilliSecRm" .o 0 (some 1) "PowerSaving",
    attr "l4sInd" "UplinkDownlinkSupport" .o 0 (some 1) "L4S",
    attr "datBurstSizeInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "timetoNextBurstInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "onPathN6SigInfo" "OnPathN6SigInfo" .o 0 (some 1) "OnPathN6MediaInfo",
    attr "expTranInd" "boolean" .o 0 (some 1) "TrafficCharChange",
    attr "ulBrRecInd" "boolean" .o 0 (some 1) "ExtQoSR19"]

/-- Attributes of `MediaSubComponentRm` (clause 5.6.2.27). -/
def mediaSubComponentRm : List Attr :=
  [
    attr "afSigProtocol" "AfSigProtocol" .o 0 (some 1) "ProvAFsignalFlow",
    attr "ethfDescs" "array(EthFlowDescription)" .o 1 (some 2),
    attr "fNum" "integer" .m 1 (some 1),
    attr "fDescs" "array(FlowDescription)" .o 1 (some 2),
    attr "addInfoFlowDescs" "array(AddFlowDescriptionInfo)"
      .o 1 (some 2) "AddFlowDescriptionInformation",
    attr "fStatus" "FlowStatus" .o 0 (some 1),
    attr "flowUsage" "FlowUsage" .o 0 (some 1),
    attr "marBwUl" "BitRateRm" .o 0 (some 1),
    attr "marBwDl" "BitRateRm" .o 0 (some 1),
    attr "tosTrCl" "TosTrafficClassRm" .o 0 (some 1),
    attr "evSubsc" "EventsSubscReqDataRm" .o 0 (some 1) "EnQoSMon, L4S",
    attr "mpxMediaUlInfos" "array(MpxMediaInfo)" .o 1 none "MpxMedia",
    attr "mpxMediaDlInfos" "array(MpxMediaInfo)" .o 1 none "MpxMedia"]

/-- Attributes of `ExtendedProblemDetails` (clause 5.6.2.29). -/
def extendedProblemDetails : List Attr :=
  [
    attr "acceptableServInfo" "AcceptableServiceInfo" .o 0 (some 1)]

/-- Attributes of `AcceptableServiceInfo` (clause 5.6.2.30). -/
def acceptableServiceInfo : List Attr :=
  [
    attr "accBwMedComps" "map(MediaComponent)" .o 1 none,
    attr "marBwUl" "BitRate" .o 0 (some 1),
    attr "marBwDl" "BitRate" .o 0 (some 1),
    attr "mirBwUl" "BitRate" .o 0 (some 1) "AcceptableQosDetails",
    attr "mirBwDl" "BitRate" .o 0 (some 1) "AcceptableQosDetails",
    attr "tsnQos" "TsnQosContainer" .o 0 (some 1) "AcceptableQosDetails",
    attr "addAccQosCombs" "array(AcceptableServiceInfo)" .o 1 none "AcceptableQosDetails"]

/-- Attributes of `UeIdentityInfo` (clause 5.6.2.31). -/
def ueIdentityInfo : List Attr :=
  [
    attr "gpsi" "Gpsi" .o 0 (some 1),
    attr "pei" "Pei" .o 0 (some 1),
    attr "supi" "Supi" .o 0 (some 1)]

/-- Attributes of `AccessNetChargingIdentifier` (clause 5.6.2.32). -/
def accessNetChargingIdentifier : List Attr :=
  [
    attr "accNetChaIdValue" "ChargingId" .c 0 (some 1),
    attr "accNetChargIdString" "string" .c 0 (some 1) "AccNetChargId_String",
    attr "flows" "array(Flows)" .o 1 none]

/-- Attributes of `OutOfCreditInformation` (clause 5.6.2.33). -/
def outOfCreditInformation : List Attr :=
  [
    attr "finUnitAct" "FinalUnitAction" .m 1 (some 1),
    attr "flows" "array(Flows)" .o 1 none]

/-- Attributes of `QosMonitoringInformation` (clause 5.6.2.34). -/
def qosMonitoringInformation : List Attr :=
  [
    attr "repThreshDl" "integer" .o 0 (some 1),
    attr "repThreshUl" "integer" .o 0 (some 1),
    attr "repThreshRp" "integer" .o 0 (some 1),
    attr "repThreshDatRateDl" "BitRate" .o 0 (some 1) "EnQoSMon",
    attr "repThreshDatRateUl" "BitRate" .o 0 (some 1) "EnQoSMon",
    attr "conThreshDl" "Uinteger" .o 0 (some 1) "EnQoSMon",
    attr "conThreshUl" "Uinteger" .o 0 (some 1) "EnQoSMon",
    attr "avlBitrateUlThrs" "array(BitRate)" .o 1 none "EnQoSMon_v2",
    attr "avlBitrateDlThrs" "array(BitRate)" .o 1 none "EnQoSMon_v2"]

/-- Attributes of `TsnQosContainer` (clause 5.6.2.35). -/
def tsnQosContainer : List Attr :=
  [
    attr "maxTscBurstSize" "ExtMaxDataBurstVol" .o 0 (some 1),
    attr "maxTscBurstSizeSmall" "MaxDataBurstVol" .o 0 (some 1) "SmallBurstSizes",
    attr "tscPackDelay" "PacketDelBudget" .o 0 (some 1),
    attr "maxPer" "PacketErrRate" .o 0 (some 1) "ExtQoS",
    attr "tscPrioLevel" "TscPriorityLevel" .o 0 (some 1)]

/-- Attributes of `PcscfRestorationRequestData` (clause 5.6.2.36). -/
def pcscfRestorationRequestData : List Attr :=
  [
    attr "dnn" "Dnn" .o 0 (some 1),
    attr "ipDomain" "string" .o 0 (some 1),
    attr "sliceInfo" "Snssai" .o 0 (some 1),
    attr "supi" "Supi" .o 0 (some 1),
    attr "ueIpv4" "Ipv4Addr" .c 0 (some 1),
    attr "ueIpv6" "Ipv6Addr" .c 0 (some 1)]

/-- Attributes of `QosMonitoringReport` (clause 5.6.2.37). -/
def qosMonitoringReport : List Attr :=
  [
    attr "flows" "array(Flows)" .c 1 none,
    attr "ulDelays" "array(integer)" .o 1 none,
    attr "dlDelays" "array(integer)" .o 1 none,
    attr "rtDelays" "array(integer)" .o 1 none,
    attr "pdmf" "boolean" .o 0 (some 1) "PacketDelayFailureReport EnQoSMon",
    attr "ulDataRate" "BitRate" .o 0 (some 1) "EnQoSMon",
    attr "dlDataRate" "BitRate" .o 0 (some 1) "EnQoSMon",
    attr "ulConInfo" "array(integer)" .o 1 none "EnQoSMon",
    attr "dlConInfo" "array(integer)" .o 1 none "EnQoSMon"]

/-- Attributes of `TscaiInputContainer` (clause 5.6.2.39). -/
def tscaiInputContainer : List Attr :=
  [
    attr "periodicity" "Uinteger" .o 0 (some 1),
    attr "burstArrivalTime" "DateTime" .o 0 (some 1),
    attr "surTimeInNumMsg" "Uinteger" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "surTimeInTime" "Uinteger" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "periodicityRange" "PeriodicityRange" .o 0 (some 1) "EnTSCAC",
    attr "burstArrivalTimeWnd" "TimeWindow" .o 0 (some 1) "EnTSCAC"]

/-- Attributes of `PduSessionTsnBridge` (clause 5.6.2.40). -/
def pduSessionTsnBridge : List Attr :=
  [
    attr "tsnBridgeInfo" "TsnBridgeInfo" .m 1 (some 1),
    attr "tsnBridgeManCont" "BridgeManagementContainer" .o 0 (some 1),
    attr "tsnPortManContDstt" "PortManagementContainer" .o 0 (some 1),
    attr "tsnPortManContNwtts" "array(PortManagementContainer)" .o 1 none,
    attr "ueIpv4Addr" "Ipv4Addr" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "dnn" "Dnn" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "snssai" "Snssai" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "ipDomain" "string" .o 0 (some 1) "TimeSensitiveCommunication",
    attr "ueIpv6AddrPrefix" "Ipv6Prefix" .o 0 (some 1) "TimeSensitiveCommunication"]

/-- Attributes of `QosMonitoringInformationRm` (clause 5.6.2.41). -/
def qosMonitoringInformationRm : List Attr :=
  [
    attr "repThreshDl" "integer" .o 0 (some 1),
    attr "repThreshUl" "integer" .o 0 (some 1),
    attr "repThreshRp" "integer" .o 0 (some 1),
    attr "repThreshDatRateDl" "BitRateRm" .o 0 (some 1) "EnQoSMon",
    attr "repThreshDatRateUl" "BitRateRm" .o 0 (some 1) "EnQoSMon",
    attr "conThreshDl" "UintegerRm" .o 0 (some 1) "EnQoSMon",
    attr "conThreshUl" "UintegerRm" .o 0 (some 1) "EnQoSMon",
    attr "avlBitrateUlThrs" "array(BitRateRm)" .o 1 none "EnQoSMon_v2",
    attr "avlBitrateDlThrs" "array(BitRateRm)" .o 1 none "EnQoSMon_v2"]

/-- Attributes of `AppSessionContextUpdateDataPatch` (clause 5.6.2.43). -/
def appSessionContextUpdateDataPatch : List Attr :=
  [
    attr "ascReqData" "AppSessionContextUpdateData" .o 0 (some 1)]

/-- Attributes of `AppDetectionReport` (clause 5.6.2.44). -/
def appDetectionReport : List Attr :=
  [
    attr "adNotifType" "AppDetectionNotifType" .m 1 (some 1),
    attr "afAppId" "AfAppId" .m 1 (some 1)]

/-- Attributes of `PduSessionEventNotification` (clause 5.6.2.45). -/
def pduSessionEventNotification : List Attr :=
  [
    attr "evNotif" "AfEventNotification" .m 1 (some 1),
    attr "supi" "Supi" .c 0 (some 1),
    attr "ueIpv4" "Ipv4Addr" .c 0 (some 1),
    attr "ueIpv6" "Ipv6Addr" .c 0 (some 1),
    attr "ueMac" "MacAddr48" .c 0 (some 1),
    attr "status" "PduSessionStatus" .c 0 (some 1),
    attr "pcfInfo" "PcfAddressingInfo" .c 0 (some 1),
    attr "dnn" "Dnn" .c 0 (some 1),
    attr "snssai" "Snssai" .c 0 (some 1),
    attr "gpsi" "Gpsi" .o 0 (some 1)]

/-- Attributes of `PcfAddressingInfo` (clause 5.6.2.46). -/
def pcfAddressingInfo : List Attr :=
  [
    attr "pcfFqdn" "Fqdn" .c 0 (some 1),
    attr "pcfIpEndPoints" "array(IpEndPoint)" .c 1 none,
    attr "bindingInfo" "string" .o 0 (some 1)]

/-- Attributes of `AlternativeServiceRequirementsData` (clause 5.6.2.47). -/
def alternativeServiceRequirementsData : List Attr :=
  [
    attr "altQosParamSetRef" "string" .m 1 (some 1),
    attr "gbrUl" "BitRate" .o 0 (some 1),
    attr "gbrDl" "BitRate" .o 0 (some 1),
    attr "pdb" "PacketDelBudget" .o 0 (some 1),
    attr "per" "PacketErrRate" .o 0 (some 1) "ExtQoS",
    attr "averWindow" "AverWindow" .o 0 (some 1) "ExtQoSR19",
    attr "maxDataBurstVol" "MaxDataBurstVol" .o 0 (some 1) "ExtQoSR19",
    attr "pduSetQosDl" "PduSetQosParaRm" .o 0 (some 1) "ExtQoSR19",
    attr "pduSetQosUl" "PduSetQosParaRm" .o 0 (some 1) "ExtQoSR19"]

/-- Attributes of `PeriodicityRange` (clause 5.6.2.48). -/
def periodicityRange : List Attr :=
  [
    attr "lowerBound" "Uinteger" .c 0 (some 1),
    attr "upperBound" "Uinteger" .c 0 (some 1),
    attr "periodicVals" "array(Uinteger)" .c 1 none,
    attr "addPeriodicVals" "array(Uinteger)" .c 1 none]

/-- Attributes of `AfSfcRequirement` (clause 5.6.2.49). -/
def afSfcRequirement : List Attr :=
  [
    attr "sfcIdDl" "string" .c 0 (some 1),
    attr "sfcIdUl" "string" .c 0 (some 1),
    attr "spVal" "SpatialValidityRm" .o 0 (some 1),
    attr "metadata" "Metadata" .o 0 (some 1)]

/-- Attributes of `BatOffsetInfo` (clause 5.6.2.50). -/
def batOffsetInfo : List Attr :=
  [
    attr "ranBatOffsetNotif" "integer" .m 1 (some 1),
    attr "adjPeriod" "Uinteger" .o 0 (some 1),
    attr "flows" "array(Flows)" .c 1 none]

/-- Attributes of `PdvMonitoringReport` (clause 5.6.2.53). -/
def pdvMonitoringReport : List Attr :=
  [
    attr "flows" "array(Flows)" .o 1 none,
    attr "ulPdv" "integer" .o 0 (some 1),
    attr "dlPdv" "integer" .o 0 (some 1),
    attr "rtPdv" "integer" .o 0 (some 1)]

/-- Attributes of `AddFlowDescriptionInfo` (clause 5.6.2.55). -/
def addFlowDescriptionInfo : List Attr :=
  [
    attr "spi" "string" .o 0 (some 1),
    attr "flowLabel" "string" .o 0 (some 1),
    attr "flowDir" "FlowDirection" .o 0 (some 1)]

/-- Attributes of `L4sSupport` (clause 5.6.2.56). -/
def l4sSupport : List Attr :=
  [
    attr "notifType" "L4sNotifType" .m 1 (some 1),
    attr "flows" "array(Flows)" .o 1 none]

/-- Attributes of `DirectNotificationReport` (clause 5.6.2.57). -/
def directNotificationReport : List Attr :=
  [
    attr "qosMonParamType" "QosMonitoringParamType" .m 1 (some 1),
    attr "flows" "array(Flows)" .o 1 none]

/-- Attributes of `RttFlowReference` (clause 5.6.2.58). -/
def rttFlowReference : List Attr :=
  [
    attr "flowDir" "FlowDirection" .o 0 (some 1),
    attr "sharedKey" "Uint32" .m 1 (some 1)]

/-- Attributes of `CapabilityReport` (clause 5.6.2.60). -/
def capabilityReport : List Attr :=
  [
    attr "capReport" "NotifCap" .m 1 (some 1),
    attr "capType" "NotifCapType" .m 1 (some 1)]

/-- Attributes of `MpxMediaInfo` (clause 5.6.2.61). -/
def mpxMediaInfo : List Attr :=
  [
    attr "ssrcId" "Uint32" .c 0 (some 1),
    attr "payloadType" "integer" .c 0 (some 1),
    attr "identificationTag" "string" .c 0 (some 1),
    attr "rtpSdesHdrExtId" "Uinteger" .c 0 (some 1),
    attr "rtcpPacketType" "integer" .c 0 (some 1)]

/-- Attributes of `AfHeaderHandlingControlInfo` (clause 5.6.2.62). -/
def afHeaderHandlingControlInfo : List Attr :=
  [
    attr "hDetectionReference" "string" .m 1 (some 1),
    attr "hDetectionSuppInfo" "string" .o 0 (some 1),
    attr "notifUri" "UriRm" .o 0 (some 1),
    attr "notifId" "string" .o 0 (some 1),
    attr "spVal" "SpatialValidityRm" .o 0 (some 1),
    attr "tempVals" "array(TemporalValidity)" .o 1 none,
    attr "hHndlgUl" "array(HeaderHandlingActionRequest)" .o 1 none,
    attr "hHndlgDl" "array(HeaderHandlingActionRequest)" .o 1 none]

/-- Attributes of `HeaderHandlingActionRequest` (clause 5.6.2.63). -/
def headerHandlingActionRequest : List Attr :=
  [
    attr "hHndlgCtrlRef" "string" .o 0 (some 1),
    attr "hHndlgAction" "array(HeaderHandlingAction)" .o 1 none,
    attr "hInfo" "string" .o 0 (some 1),
    attr "hVal" "string" .o 0 (some 1),
    attr "hHndlgCond" "HeaderHandlingCond" .o 0 (some 1),
    attr "hHndlgRep" "HeaderHandlingReporting" .o 0 (some 1)]

/-- Attributes of `OnPathN6SigInfo` (clause 5.6.2.64). -/
def onPathN6SigInfo : List Attr :=
  [
    attr "onPathN6Method" "OnPathN6Method" .m 1 (some 1),
    attr "asProxyAddr" "IpAddr" .c 0 (some 1)]

/-- Attributes of `HeaderHandlingReporting` (clause 5.6.2.65). -/
def headerHandlingReporting : List Attr :=
  [
    attr "notifFlag" "boolean" .o 0 (some 1),
    attr "repSuggInfo" "ReportingSuggestionInformation" .o 0 (some 1),
    attr "oneTimeInd" "boolean" .o 0 (some 1)]

/-- Attributes of `RateLimitRepo` (clause 5.6.2.66). -/
def rateLimitRepo : List Attr :=
  [
    attr "rateLimitRepoUl" "array(BitRate)" .o 1 none,
    attr "rateLimitRepoDl" "array(BitRate)" .o 1 none,
    attr "flows" "array(Flows)" .o 1 none]

/-- Every structured data type of clause 5.6.2 with its attribute table. -/
def dataTypes : List (String × List Attr) :=
  [("AppSessionContext", appSessionContext),
    ("AppSessionContextReqData", appSessionContextReqData),
    ("AppSessionContextRespData", appSessionContextRespData),
    ("AppSessionContextUpdateData", appSessionContextUpdateData),
    ("EventsSubscReqData", eventsSubscReqData),
    ("MediaComponent", mediaComponent),
    ("MediaSubComponent", mediaSubComponent),
    ("EventsNotification", eventsNotification),
    ("AfEventSubscription", afEventSubscription),
    ("AfEventNotification", afEventNotification),
    ("TerminationInfo", terminationInfo),
    ("AfRoutingRequirement", afRoutingRequirement),
    ("ResourcesAllocationInfo", resourcesAllocationInfo),
    ("QosNotificationControlInfo", qosNotificationControlInfo),
    ("SpatialValidity", spatialValidity),
    ("EthFlowDescription", ethFlowDescription),
    ("AnGwAddress", anGwAddress),
    ("Flows", flows),
    ("TemporalValidity", temporalValidity),
    ("AfRoutingRequirementRm", afRoutingRequirementRm),
    ("EventsSubscReqDataRm", eventsSubscReqDataRm),
    ("MediaComponentRm", mediaComponentRm),
    ("MediaSubComponentRm", mediaSubComponentRm),
    ("ExtendedProblemDetails", extendedProblemDetails),
    ("AcceptableServiceInfo", acceptableServiceInfo),
    ("UeIdentityInfo", ueIdentityInfo),
    ("AccessNetChargingIdentifier", accessNetChargingIdentifier),
    ("OutOfCreditInformation", outOfCreditInformation),
    ("QosMonitoringInformation", qosMonitoringInformation),
    ("TsnQosContainer", tsnQosContainer),
    ("PcscfRestorationRequestData", pcscfRestorationRequestData),
    ("QosMonitoringReport", qosMonitoringReport),
    ("TscaiInputContainer", tscaiInputContainer),
    ("PduSessionTsnBridge", pduSessionTsnBridge),
    ("QosMonitoringInformationRm", qosMonitoringInformationRm),
    ("AppSessionContextUpdateDataPatch", appSessionContextUpdateDataPatch),
    ("AppDetectionReport", appDetectionReport),
    ("PduSessionEventNotification", pduSessionEventNotification),
    ("PcfAddressingInfo", pcfAddressingInfo),
    ("AlternativeServiceRequirementsData", alternativeServiceRequirementsData),
    ("PeriodicityRange", periodicityRange),
    ("AfSfcRequirement", afSfcRequirement),
    ("BatOffsetInfo", batOffsetInfo),
    ("PdvMonitoringReport", pdvMonitoringReport),
    ("AddFlowDescriptionInfo", addFlowDescriptionInfo),
    ("L4sSupport", l4sSupport),
    ("DirectNotificationReport", directNotificationReport),
    ("RttFlowReference", rttFlowReference),
    ("CapabilityReport", capabilityReport),
    ("MpxMediaInfo", mpxMediaInfo),
    ("AfHeaderHandlingControlInfo", afHeaderHandlingControlInfo),
    ("HeaderHandlingActionRequest", headerHandlingActionRequest),
    ("OnPathN6SigInfo", onPathN6SigInfo),
    ("HeaderHandlingReporting", headerHandlingReporting),
    ("RateLimitRepo", rateLimitRepo)]

end FiveGLean.TS29514.DataModel
