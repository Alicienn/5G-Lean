/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.5.13 to 4.2.5.34: TSC, QoS monitoring, fallback, detection and later
notifications
-/

namespace FiveGLean.TS29514.NotifyMore

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.5.13-001"]
def smfSendsContainers : Duty := pMay (F "tscPduSession") "receive UMIC and PMICs from the SMF"
@[req "REQ-29514-4.2.5.13-002"]
def informTscNode : Duty := pShall (All [F "updatedTscNodeInfo", F "sub:TSN_BRIDGE_INFO"])
  "inform the TSN AF or TSCTSF"
@[req "REQ-29514-4.2.5.13-003"]
def tscNotify : Duty := pShall (F "tscNodeReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.13-004"]
def tscContainers : R := shall "tsnBridgeManCont|tsnPortManContDstt|tsnPortManContNwtts"
  (All [F "tscNodeReportDue", F "containersAvailable"])
@[req "REQ-29514-4.2.5.13-005"]
def tscAck : Duty := cShall (F "tscNodeReportReceived") "acknowledge as in 4.2.5.2"
@[req "REQ-29514-4.2.5.13-006"]
def buildPortInfo : Duty := cMay (F "tscNodeReportReceived") "construct port management information"
@[req "REQ-29514-4.2.5.13-007"]
def replyPortInfo : Duty :=
  cShall (F "portInfoToSend") "trigger an Update with the port information"
@[req "REQ-29514-4.2.5.13-008"]
def replyNodeInfo : Duty := cShall (F "nodeInfoToSend") "include the UMIC in an Update"

@[req "REQ-29514-4.2.5.14-001" "REQ-29514-4.2.5.14-002"]
def monitoringEvent : R := holds "event" ["QOS_MONITORING"] (F "qosMeasurementReceived")
@[req "REQ-29514-4.2.5.14-003" "REQ-29514-4.2.5.14-004"]
def monitoringNotification : R := shall "evNotifs" (F "qosMeasurementReceived")
@[req "REQ-29514-4.2.5.14-005"]
def delayReports : R := shall "qosMonReports" (F "delayMeasured")
@[req "REQ-29514-4.2.5.14-006" "REQ-29514-4.2.5.14-007" "REQ-29514-4.2.5.14-008"]
def delayValues : R := shall "ulDelays|dlDelays|rtDelays|pdmf" (H "qosMonReports")
@[req "REQ-29514-4.2.5.14-009"]
def dataRateReports : R := shall "qosMonDatRateReps" (All [F "EnQoSMon", F "dataRateMeasured"])
@[req "REQ-29514-4.2.5.14-010"]
def dataRateFlows : R := shall "flows" (All [H "qosMonDatRateReps", N (F "allFlowsAffected")])
@[req "REQ-29514-4.2.5.14-011" "REQ-29514-4.2.5.14-012"]
def dataRates : R := shall "ulDataRate|dlDataRate" (H "qosMonDatRateReps")
@[req "REQ-29514-4.2.5.14-013"]
def congestReports : R := shall "congestReports" (All [F "EnQoSMon", F "congestionMeasured"])
@[req "REQ-29514-4.2.5.14-014"]
def congestFlows : R := shall "flows" (All [H "congestReports", N (F "allFlowsAffected")])
@[req "REQ-29514-4.2.5.14-015" "REQ-29514-4.2.5.14-016"]
def congestValues : R := shall "ulConInfo|dlConInfo" (H "congestReports")

@[req "REQ-29514-4.2.5.15-001"]
def informFallback : Duty :=
  pShall (All [F "EPSFallbackReport", F "epsFallback", F "sub:EPS_FALLBACK"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.15-002"]
def fallbackNotify : Duty := pShall (F "epsFallbackDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.15-003"]
def fallbackEvent : R := holds "event" ["EPS_FALLBACK"] (F "epsFallbackDue")
@[req "REQ-29514-4.2.5.15-004"]
def fallbackAck : Duty := cShall (F "epsFallbackReceived") "acknowledge with 204 No Content"

@[req "REQ-29514-4.2.5.16-001"]
def receiveNodeInfo : Duty := pMay (F "tscPduSessionEstablishment") "receive TSC node information"
@[req "REQ-29514-4.2.5.16-002"]
def detectNewNode : Duty := pShall (All [F "tscNodeInfoAvailable", N (F "contextBound")])
  "send a new-bridge notification"

/-- Where the PCF sends the `new-bridge` notification: the locally configured URI, or else the
  default subscription URI found in the NRF. -/
def bridgeTarget (configured registered : Option String) : Option String :=
  configured.or registered
@[req "REQ-29514-4.2.5.16-003"]
theorem configured_wins (c : String) (r : Option String) : bridgeTarget (some c) r = some c := rfl
/-- The notification goes to the `new-bridge` segment of the chosen URI. -/
@[req "REQ-29514-4.2.5.16-004"]
def newBridgeUri (configured registered : Option String) : Option String :=
  (bridgeTarget configured registered).map (· ++ "/new-bridge")
@[req "REQ-29514-4.2.5.16-005" "REQ-29514-4.2.5.16-006"]
def pduSessionTsnBridge : R := shall "tsnBridgeInfo" (F "newNodeNotification")
@[req "REQ-29514-4.2.5.16-007"]
def newNodeAck : Duty := cShall (F "newNodeNotificationReceived") "acknowledge the request"
@[req "REQ-29514-4.2.5.16-008"]
def createContextForNode : Duty := cShall (F "newNodeNotificationReceived")
  "immediately create an Individual Application Session Context"
@[req "REQ-29514-4.2.5.16-009"]
def buildPortsForNode : Duty := cMay (F "newNodeNotificationReceived")
  "construct the port management information"

@[req "REQ-29514-4.2.5.17-001"]
def informRealloc : Duty :=
  pShall (All [F "IMS_SBI", F "ReallocationOfCredit", F "creditReallocated",
  F "sub:REALLOCATION_OF_CREDIT"]) "inform the consumer"
@[req "REQ-29514-4.2.5.17-002"]
def reallocNotify : Duty := pShall (F "reallocationDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.17-003" "REQ-29514-4.2.5.17-004"]
def reallocEvent : R := holds "event" ["REALLOCATION_OF_CREDIT"] (F "reallocationDue")
@[req "REQ-29514-4.2.5.17-005"]
def reallocFlows : R := shall "flows" (F "reallocationDue")
@[req "REQ-29514-4.2.5.17-006"]
def reallocAck : Duty := cShall (F "reallocationReceived") "acknowledge as in 4.2.5.2"

/-- The outcome event of a default QoS update. -/
def qosOutcomeEvent (success : Bool) : String :=
  if success then "SUCCESSFUL_QOS_UPDATE" else "FAILED_QOS_UPDATE"
@[req "REQ-29514-4.2.5.18-001"]
def informQosSuccess : Duty := pShall (All [F "MPSforDTS", F "qosUpdateSucceeded",
  F "sub:SUCCESSFUL_QOS_UPDATE"]) "notify the consumer"
@[req "REQ-29514-4.2.5.18-002"]
def successEvent : R := holds "event" [qosOutcomeEvent true] (F "qosUpdateSucceeded")
@[req "REQ-29514-4.2.5.18-003"]
def informQosFailure : Duty := pShall (All [F "MPSforDTS", F "qosUpdateFailed",
  F "sub:FAILED_QOS_UPDATE"]) "notify the consumer"
@[req "REQ-29514-4.2.5.18-004"]
def failureEvent : R := holds "event" [qosOutcomeEvent false] (F "qosUpdateFailed")

@[req "REQ-29514-4.2.5.19-001"]
def informDetection : Duty := pShall (All [F "ApplicationDetectionEvents", F "appTrafficChange",
  F "sub:APP_DETECTION"]) "inform the consumer"
@[req "REQ-29514-4.2.5.19-002"]
def detectionNotify : Duty := pShall (F "detectionDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.19-003" "REQ-29514-4.2.5.19-004"]
def detectionEvent : R := holds "event" ["APP_DETECTION"] (F "detectionDue")
@[req "REQ-29514-4.2.5.19-005"]
def adReports : R := shall "adReports" (F "detectionDue")
@[req "REQ-29514-4.2.5.19-006"]
def adNotifType : R := holds "adNotifType" ["APP_START", "APP_STOP"] (H "adReports")
@[req "REQ-29514-4.2.5.19-007"]
def adAppId : R := shall "afAppId" (H "adReports")
@[req "REQ-29514-4.2.5.19-008"]
def detectionAck : Duty := cShall (F "detectionReceived") "acknowledge with 204 No Content"

@[req "REQ-29514-4.2.5.20-001"]
def informSatellite : Duty := pShall (All [F "backhaulChanged", F "sub:SAT_CATEGORY_CHG"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.20-002"]
def satelliteNotify : Duty := pShall (F "backhaulChangeDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.20-003"]
def satCategory : R :=
  shall "satBackhaulCategory" (All [F "SatelliteBackhaul", F "backhaulChangeDue"])
@[req "REQ-29514-4.2.5.20-004"]
def satelliteAck : Duty := cShall (F "backhaulReportReceived") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.20-005"]
def satelliteUpdate : Duty := cMay (F "backhaulReportReceived") "update the context with PATCH"

@[req "REQ-29514-4.2.5.21-001"]
def informUpFailure : Duty := pShall (All [F "RoutingReqOutcome", F "upChangeFailed",
  F "sub:UP_PATH_CHG_FAILURE"]) "inform the consumer"
@[req "REQ-29514-4.2.5.21-002"]
def upFailureNotify : Duty := pShall (F "upFailureDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.21-003"]
def upFailureEvent : R := holds "event" ["UP_PATH_CHG_FAILURE"] (F "upFailureDue")
@[req "REQ-29514-4.2.5.21-004"]
def upFailureAck : Duty := cShall (F "upFailureReceived") "acknowledge as in 4.2.5.2"

/-- The status reported to the PCF for the UE. -/
inductive PduStatus where
  | established | terminated
  deriving DecidableEq, Repr

/-- With the callback URI of the PCF for a UE, establishment and termination are reported. -/
@[req "REQ-29514-4.2.5.22-001" "REQ-29514-4.2.5.22-002" "REQ-29514-4.2.5.22-003"]
def pduEvent (hasUeCallback established terminated : Bool) : Option PduStatus :=
  if !hasUeCallback then none
  else if terminated then some .terminated
  else if established then some .established
  else none
/-- The notification goes to the `pdu-session` segment of the callback URI. -/
@[req "REQ-29514-4.2.5.22-004"]
def pduSessionUri (callback : String) : String := callback ++ "/pdu-session"
@[req "REQ-29514-4.2.5.22-005" "REQ-29514-4.2.5.22-006"]
def pduEvNotif : R := shall "evNotif" (F "pduSessionEvent") ["PDU_SESSION_STATUS"]
@[req "REQ-29514-4.2.5.22-007"]
def pduSupi : R := shall "supi" (F "pduSessionEvent")
@[req "REQ-29514-4.2.5.22-008"]
def pcfInfo : R := shall "pcfInfo" (All [F "pduSessionEvent", F "established"])
@[req "REQ-29514-4.2.5.22-009"]
def pduAck : Duty := cShall (F "pduEventAccepted") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.22-010"]
def subscribeDetection : Duty :=
  cMay (F "pduEventAccepted") "subscribe to application detection (4.2.6.9)"

theorem no_callback_no_event (e t : Bool) : pduEvent false e t = none := rfl

@[req "REQ-29514-4.2.5.23-001"]
def informExtraAddr : Duty := pShall (All [F "ExtraUEaddrReport", F "addressListChanged",
  F "sub:EXTRA_UE_ADDR"]) "inform the consumer"
@[req "REQ-29514-4.2.5.23-002"]
def currentList : Duty := pShall (F "extraAddrReportDue") "report the currently allocated list"
@[req "REQ-29514-4.2.5.23-003"]
def extraAddrNotify : Duty :=
  pShall (F "extraAddrReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.23-004"]
def extraAddrEvent : R := holds "event" ["EXTRA_UE_ADDR"] (F "extraAddrReportDue")
@[req "REQ-29514-4.2.5.23-005"]
def ipv4List : R := shall "ipv4AddrList" (All [F "extraAddrReportDue", F "ipv4RoutesChanged"])
@[req "REQ-29514-4.2.5.23-006"]
def ipv6List : R := shall "ipv6PrefixList" (All [F "extraAddrReportDue", F "ipv6Changed"])
@[req "REQ-29514-4.2.5.23-007"]
def extraAddrAck : Duty := cShall (F "extraAddrReportReceived") "acknowledge as in 4.2.5.2"

@[req "REQ-29514-4.2.5.24-001"]
def informBat : Duty := pShall (All [F "EnTSCAC", F "batOffsetReceived", F "sub:BAT_OFFSET_INFO"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.24-002"]
def batNotify : Duty := pShall (F "batReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.24-003" "REQ-29514-4.2.5.24-004"]
def batEvent : R := holds "event" ["BAT_OFFSET_INFO"] (F "batReportDue")
@[req "REQ-29514-4.2.5.24-005"]
def batOffsetInfo : R := shall "batOffsetInfo" (F "batReportDue")
@[req "REQ-29514-4.2.5.24-006"]
def ranBatOffset : R := shall "ranBatOffsetNotif" (H "batOffsetInfo")
@[req "REQ-29514-4.2.5.24-007"]
def batFlows : R := shall "flows" (All [F "batReportDue", N (F "allFlowsAffected")])
@[req "REQ-29514-4.2.5.24-008"]
def batAck : Duty := cShall (F "batReportReceived") "acknowledge as in 4.2.5.2"

@[req "REQ-29514-4.2.5.25-001"]
def informUrsp : Duty := pShall (All [F "URSPEnforcement", F "urspReportReceived",
  F "sub:URSP_ENF_INFO"]) "inform the consumer"
@[req "REQ-29514-4.2.5.25-002"]
def urspNotify : Duty := pShall (F "urspReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.25-003" "REQ-29514-4.2.5.25-004"]
def urspEvent : R := holds "event" ["URSP_ENF_INFO"] (F "urspReportDue")
@[req "REQ-29514-4.2.5.25-005"]
def urspEnfRep : R := shall "urspEnfRep" (F "urspReportDue")
@[req "REQ-29514-4.2.5.25-006"]
def urspAck : Duty := cShall (F "urspReportReceived") "acknowledge with 204 No Content"

/-- Packet delay variation computed from two consecutive delay measurements. -/
def delayVariation (d₁ d₂ : Nat) : Nat := (d₁ - d₂) + (d₂ - d₁)
@[req "REQ-29514-4.2.5.26-001"]
def pdvNotify : Duty := pShall (F "pdvReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.26-002" "REQ-29514-4.2.5.26-003"]
def pdvEvent : R := holds "event" ["PACK_DEL_VAR"] (F "pdvReportDue")
@[req "REQ-29514-4.2.5.26-004"]
def pdvFlows : R := shall "flows" (All [F "pdvReportDue", N (F "allFlowsAffected")])
@[req "REQ-29514-4.2.5.26-005" "REQ-29514-4.2.5.26-006" "REQ-29514-4.2.5.26-007"]
def pdvValues : R := shall "ulPdv|dlPdv|rtPdv" (F "pdvReportDue")

theorem delayVariation_symm (a b : Nat) : delayVariation a b = delayVariation b a := by
  unfold delayVariation; omega

@[req "REQ-29514-4.2.5.27-001"]
def l4sNotify : Duty := pMay (All [F "L4S", F "l4sRequested", F "l4sSupportChanged"])
  "notify the change of 5GS support"
@[req "REQ-29514-4.2.5.27-002"]
def l4sEvent : R := holds "event" ["L4S_SUPP"] (F "l4sReportDue")
@[req "REQ-29514-4.2.5.27-003"]
def l4sReports : R := shall "l4sReports:notifType+flows" (F "l4sReportDue")
@[req "REQ-29514-4.2.5.27-004"]
def l4sAck : Duty := cShall (F "l4sReportReceived") "acknowledge with 204 No Content"

@[req "REQ-29514-4.2.5.28-001"]
def rttNotify : Duty := pShall (F "rttReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.28-002" "REQ-29514-4.2.5.28-003"]
def rttEvent : R := holds "event" ["RT_DELAY_TWO_QOS_FLOWS"] (F "rttReportDue")
@[req "REQ-29514-4.2.5.28-004"]
def rtDelays : R := shall "rtDelays" (F "rttReportDue")

/-- The round trip delay over two QoS flows adds the two one way delays. -/
def roundTrip (ul dl : Nat) : Nat := ul + dl

@[req "REQ-29514-4.2.5.29-001"]
def implicitSubscription : Duty := cMay (F "udrSubscription") "subscribe implicitly via the UDR"
@[req "REQ-29514-4.2.5.29-002"]
def implicitNotify : Duty := pShall (F "udrEventOccurred") "notify as in 4.2.5.2 with differences"
/-- The request URI is the callback URI stored in the UDR. -/
@[req "REQ-29514-4.2.5.29-003"]
def implicitNotifyUri (udrNotifUri : String) : String := udrNotifUri
/-- The `appSessionId` of `evSubsUri` is the notification correlation identifier of the UDR data. -/
@[req "REQ-29514-4.2.5.29-004"]
def implicitSessionId (notifCorreId : String) : String := notifCorreId

@[req "REQ-29514-4.2.5.30-001"]
def capRepos : R := shall "qosMonCapRepos" (F "monCapabilityChanged")
@[req "REQ-29514-4.2.5.30-002"]
def capEntry : R := shall "capReport+capType" (H "qosMonCapRepos")

@[req "REQ-29514-4.2.5.31-001"]
def releasedContext : Duty :=
  pShall (All [F "ReleasedUEaddrReport", F "contextReleasedFromPduSession"])
  "send a termination notification"

@[req "REQ-29514-4.2.5.32-001"]
def informRate : Duty := pShall (All [F "RateLimitReport", F "rateLimitChanged",
  F "sub:RATE_LIMIT_INFO_REPO"]) "inform the consumer"
@[req "REQ-29514-4.2.5.32-002"]
def rateNotify : Duty := pShall (F "rateReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.32-003"]
def rateRepo : R := shall "rateLimitRepoUl|rateLimitRepoDl" (F "rateReportDue")
@[req "REQ-29514-4.2.5.32-004"]
def rateAck : Duty := cShall (F "rateReportReceived") "acknowledge as in 4.2.5.2"
@[req "REQ-29514-4.2.5.32-005"]
def informUpPath : Duty :=
  pShall (All [F "UeSatUeComm", F "upPathEventDetected", F "sub:UP_PATH_CHANGE"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.32-006" "REQ-29514-4.2.5.32-007"]
def upPathNotify : Duty := pShall (F "upPathReportDue") "send EventsNotification as in 4.2.5.2"

/-- The value of `sessionRecovStatus`: the SMF's answer, or NOT_FOUND when it does not answer or
  answers 404. -/
def recoveryStatus (answer : Option String) (notFound : Bool) : String :=
  if notFound then "NOT_FOUND" else answer.getD "NOT_FOUND"
@[req "REQ-29514-4.2.5.34-001" "REQ-29514-4.2.5.34-002"]
def sessionRecovStatus : R := shall "sessionRecovStatus" (F "healthStatusReceived")
@[req "REQ-29514-4.2.5.34-003"]
def recovNotFound : R := holds "sessionRecovStatus" ["NOT_FOUND"] (F "smfNoAnswer")
@[req "REQ-29514-4.2.5.34-004"]
def smfFailureTermination : Duty := pMay (All [F "SmfFailureDetection", F "smfNoAnswer"])
  "send TerminationInfo SMF_FAILURE"
@[req "REQ-29514-4.2.5.34-005"]
def healthEvent : R := holds "event" ["CN_HEALTH_MONITOR"] (F "healthStatusReceived")
/-- Health information is reported once per request. -/
@[req "REQ-29514-4.2.5.34-006"]
def mayReportHealth (pendingRequest : Bool) : Bool := pendingRequest
@[req "REQ-29514-4.2.5.34-007"]
def healthDelete : Duty :=
  cShall (F "healthNotified") "delete the Individual Application Session Context"

#guard recoveryStatus none false == "NOT_FOUND"
#guard bridgeTarget none (some "u") == some "u"

/-- All duties of this block. -/
def duties : List Duty :=
  [smfSendsContainers, informTscNode, tscNotify, tscAck, buildPortInfo, replyPortInfo,
    replyNodeInfo, informFallback, fallbackNotify, fallbackAck, receiveNodeInfo, detectNewNode,
    newNodeAck, createContextForNode, buildPortsForNode, informRealloc, reallocNotify, reallocAck,
    informQosSuccess, informQosFailure, informDetection, detectionNotify, detectionAck,
    informSatellite, satelliteNotify, satelliteAck, satelliteUpdate, informUpFailure,
    upFailureNotify, upFailureAck, pduAck, subscribeDetection, informExtraAddr, currentList,
    extraAddrNotify, extraAddrAck, informBat, batNotify, batAck, informUrsp, urspNotify, urspAck,
    pdvNotify, l4sNotify, l4sAck, rttNotify, implicitSubscription, implicitNotify, releasedContext,
    informRate, rateNotify, rateAck, informUpPath, upPathNotify, smfFailureTermination,
    healthDelete]
/-- All rules of this block. -/
def rules : List R :=
  [tscContainers, monitoringEvent, monitoringNotification, delayReports, delayValues,
    dataRateReports, dataRateFlows, dataRates, congestReports, congestFlows, congestValues,
    fallbackEvent, pduSessionTsnBridge, reallocEvent, reallocFlows, successEvent, failureEvent,
    detectionEvent, adReports, adNotifType, adAppId, satCategory, upFailureEvent, pduEvNotif,
    pduSupi, pcfInfo, extraAddrEvent, ipv4List, ipv6List, batEvent, batOffsetInfo, ranBatOffset,
    batFlows, urspEvent, urspEnfRep, pdvEvent, pdvFlows, pdvValues, l4sEvent, l4sReports, rttEvent,
    rtDelays, capRepos, capEntry, rateRepo, sessionRecovStatus, recovNotFound, healthEvent]
end FiveGLean.TS29514.NotifyMore

