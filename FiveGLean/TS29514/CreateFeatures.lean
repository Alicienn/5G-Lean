/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.2.3 to 4.2.2.10: gate control, background data transfer, sponsored
connectivity, subscriptions, traffic routing and service function chaining at session creation
-/

namespace FiveGLean.TS29514.GateControl

open FiveGLean.Spec FiveGLean.TS29514

/-- Gate state requested with `fStatus`. -/
inductive FlowStatus where
  | enabledUplink | enabledDownlink | enabled | disabled | removed
  deriving DecidableEq, Repr

/-- IP flows of a subcomponent with `flowUsage` RTCP are enabled in both directions, whatever the
  component says. -/
@[req "REQ-29514-4.2.2.3-002"]
def effectiveStatus (rtcp : Bool) (requested : FlowStatus) : FlowStatus :=
  if rtcp then .enabled else requested

theorem rtcp_always_enabled (s : FlowStatus) : effectiveStatus true s = .enabled := rfl
theorem non_rtcp_unchanged (s : FlowStatus) : effectiveStatus false s = s := rfl

@[req "REQ-29514-4.2.2.3-001"]
def sendFStatus : Duty := cShall (F "flowsToGate") "set fStatus in medComponents or medSubComps"
@[req "REQ-29514-4.2.2.3-003"]
def setGate : Duty := pShall (H "fStatus") "set gate status of active PCC rules"
@[req "REQ-29514-4.2.2.3-004"]
def replyAsCreate : Duty := pShall (H "fStatus") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [sendFStatus, setGate, replyAsCreate]
end FiveGLean.TS29514.GateControl

namespace FiveGLean.TS29514.BackgroundDataTransfer

open FiveGLean.Spec FiveGLean.TS29514

/-- Values of `servAuthInfo` produced by the transfer policy check. -/
inductive TransferPolicyInfo where
  | unknown | expired | notYetOccurred
  deriving DecidableEq, Repr

/-- The transfer policy as retrieved by the PCF: its time window. -/
structure TimeWindow where
  start : Nat
  stop : Nat

/-- `servAuthInfo` for a `bdtRefId`: `TP_NOT_KNOWN`, `TP_EXPIRED`, `TP_NOT_YET_OCURRED` or
  nothing. -/
@[req "REQ-29514-4.2.2.4-002" "REQ-29514-4.2.2.4-003" "REQ-29514-4.2.2.4-004"]
def servAuthInfo (policy : Option TimeWindow) (now : Nat) : Option TransferPolicyInfo :=
  match policy with
  | none => some .unknown
  | some w => if w.stop < now then some .expired
    else if now < w.start then some .notYetOccurred else none

/-- Inside the window no information is returned. -/
theorem servAuthInfo_in_window (w : TimeWindow) (now : Nat) (h1 : w.start ≤ now)
    (h2 : now ≤ w.stop) : servAuthInfo (some w) now = none := by
  simp [servAuthInfo, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]

@[req "REQ-29514-4.2.2.4-001"]
def bdtRefId : R := permitted "bdtRefId" T
@[req "REQ-29514-4.2.2.4-005"]
def replyAsCreate : Duty := pShall (H "bdtRefId") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [replyAsCreate]
/-- All rules of this block. -/
def rules : List R :=
  [bdtRefId]
end FiveGLean.TS29514.BackgroundDataTransfer

namespace FiveGLean.TS29514.Sponsored

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.5-001"]
def aspId : R := shall "aspId" (F "sponsoredConnectivity")
@[req "REQ-29514-4.2.2.5-001"]
def sponId : R := shall "sponId" (F "sponsoredConnectivity")
@[req "REQ-29514-4.2.2.5-002"]
def sponStatus : R := permitted "sponStatus" T ["SPONSOR_DISABLED", "SPONSOR_ENABLED"]
@[req "REQ-29514-4.2.2.5-003"]
def subscribeUsage : Duty := cMay (F "sponsoredConnectivity") "subscribe to usage threshold reached"
@[req "REQ-29514-4.2.2.5-004" "REQ-29514-4.2.2.5-005"]
def usageEvent : Duty := cShall (F "usageMonitoring") "add AfEventSubscription USAGE_REPORT"
@[req "REQ-29514-4.2.2.5-006" "REQ-29514-4.2.2.5-007"
  "REQ-29514-4.2.2.5-008" "REQ-29514-4.2.2.5-009"]
def usageThreshold : R := shall "usgThres:volumeOrTime" (F "usageMonitoring")

/-- Outcome of the sponsored connectivity checks of the PCF. -/
inductive Verdict where
  | accept
  | rejectUnauthorized
  | rejectNotAuthorized
  deriving DecidableEq, Repr

/-- The inputs of the sponsored connectivity decision. -/
structure Case where
  consumerInVplmn : Bool
  roamingAllowsSponsored : Bool
  roamingHomeRouted : Bool
  roaming : Bool
  smfSupportsSponsored : Bool
  sponsoredReportingLevel : Bool
  policyRequiresValidation : Bool
  authorizationSucceeds : Bool

/-- The PCF's answer to a request that enables sponsored data connectivity. -/
@[req "REQ-29514-4.2.2.5-010" "REQ-29514-4.2.2.5-011" "REQ-29514-4.2.2.5-012"]
def verdict (c : Case) : Verdict :=
  if c.roaming && (c.consumerInVplmn || (c.roamingHomeRouted && !c.roamingAllowsSponsored)) then
    .rejectUnauthorized
  else if !c.smfSupportsSponsored && c.sponsoredReportingLevel then .rejectNotAuthorized
  else if c.policyRequiresValidation && !c.authorizationSucceeds then .rejectUnauthorized
  else .accept

/-- The PCF validates the sponsored connectivity data only when its policy requires it, and a
  failed authorization is rejected with `UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY`. -/
@[req "REQ-29514-4.2.2.5-013" "REQ-29514-4.2.2.5-014" "REQ-29514-4.2.2.5-015"]
def validationNeeded (c : Case) : Bool :=
  (c.smfSupportsSponsored || !c.sponsoredReportingLevel) && c.policyRequiresValidation

@[req "REQ-29514-4.2.2.5-016"]
def replyAsCreate : Duty := pShall (F "sponsoredConnectivity") "reply as in 4.2.2.2"

/-- A visited PCF never accepts sponsored connectivity for a roaming UE. -/
theorem vplmn_rejects (c : Case) (hr : c.roaming = true) (hv : c.consumerInVplmn = true) :
    verdict c = .rejectUnauthorized := by
  simp [verdict, hr, hv]

/-- A failed authorization is never accepted. -/
theorem failed_validation_rejected (c : Case) (h1 : c.policyRequiresValidation = true)
    (h2 : c.authorizationSucceeds = false) : verdict c ≠ .accept := by
  unfold verdict
  split
  · decide
  · split
    · decide
    · simp [h1, h2]

/-- All duties of this block. -/
def duties : List Duty :=
  [subscribeUsage, usageEvent, replyAsCreate]
/-- All rules of this block. -/
def rules : List R :=
  [aspId, sponId, sponStatus, usageThreshold]
end FiveGLean.TS29514.Sponsored

namespace FiveGLean.TS29514.Subscriptions

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.6-001"]
def qosNotifEvent : R := holds "event" ["QOS_NOTIF"] (F "subscribeQosNotif")
@[req "REQ-29514-4.2.2.6-002"]
def qosReply : Duty := pShall (F "subscribeQosNotif") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.6-003"]
def qosNotifRule : Duty :=
  pShall (F "subscribeQosNotif") "set QoS notification control in PCC rules"
@[req "REQ-29514-4.2.2.7-001"]
def deactivationEvent : R :=
  holds "event" ["FAILED_RESOURCES_ALLOCATION"] (F "subscribeDeactivation")
@[req "REQ-29514-4.2.2.7-002"]
def deactivationReply : Duty := pShall (F "subscribeDeactivation") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.7-003"]
def deactivationRule : Duty :=
  pShall (F "subscribeDeactivation") "set flow deactivation in PCC rules"

@[req "REQ-29514-4.2.2.10-001"]
def allocationEvent : R := holds "event" ["SUCCESSFUL_RESOURCES_ALLOCATION",
  "FAILED_RESOURCES_ALLOCATION", "UE_TEMPORARILY_UNAVAILABLE"] (F "subscribeAllocation")
@[req "REQ-29514-4.2.2.10-002"]
def allocationReply : Duty := pShall (F "subscribeAllocation") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.10-003"]
def allocationRule : Duty := pShall (F "subscribeAllocation") "set allocation outcome in PCC rules"

/-- All duties of this block. -/
def duties : List Duty :=
  [qosReply, qosNotifRule, deactivationReply, deactivationRule, allocationReply, allocationRule]
/-- All rules of this block. -/
def rules : List R :=
  [qosNotifEvent, deactivationEvent, allocationEvent]
end FiveGLean.TS29514.Subscriptions

namespace FiveGLean.TS29514.TrafficRouting

open FiveGLean.Spec FiveGLean.TS29514

/-- The level at which a requirement block is given. -/
def effectiveReq {α : Type} (session component : Option α) : Option α := component.or session

@[req "REQ-29514-4.2.2.8-001"]
def afRoutReq : R := permitted "afRoutReq" (F "influenceOnTrafficRouting")
/-- `afRoutReq` of the media component takes precedence over the session level one. -/
@[req "REQ-29514-4.2.2.8-002"]
def effectiveRouting (session component : Option String) : Option String :=
  effectiveReq session component
@[req "REQ-29514-4.2.2.8-003"]
def afSfcReq : R := permitted "afSfcReq" (F "influenceN6Lan")
/-- `afSfcReq` of the media component takes precedence. -/
@[req "REQ-29514-4.2.2.8-004"]
def effectiveSfc (session component : Option String) : Option String :=
  effectiveReq session component
@[req "REQ-29514-4.2.2.8-005"]
def afHdrReq : R := permitted "afHdrReq" (F "influenceHeaderHandling")
/-- `afHdrReq` of the media component takes precedence. -/
@[req "REQ-29514-4.2.2.8-006"]
def effectiveHdr (session component : Option String) : Option String :=
  effectiveReq session component
@[req "REQ-29514-4.2.2.8-007"]
def headerReport : Duty :=
  cShall (F "wantsHeaderHandlingReport") "set notifFlag, notifUri and notifId"
@[req "REQ-29514-4.2.2.8-008"]
def combineWithService : Duty :=
  cMay T "send routing, SFC and header requirements with service info"
@[req "REQ-29514-4.2.2.8-009"]
def influenceToDnai : Duty :=
  cMay T "influence N6-LAN steering, routing or header handling to a DNAI"
@[req "REQ-29514-4.2.2.8-010" "REQ-29514-4.2.2.8-011"]
def sfcId : R := shall "sfcIdDl|sfcIdUl" (All [F "SFC", F "influenceN6Lan"])
@[req "REQ-29514-4.2.2.8-012" "REQ-29514-4.2.2.8-013"]
def spVal : R := permitted "spVal" (All [F "SFC", F "influenceN6Lan"])
@[req "REQ-29514-4.2.2.8-014"]
def spatialPraId : R := shall "praId" (F "presenceAreaListed")
@[req "REQ-29514-4.2.2.8-015"]
def metadataTransparent : Duty := pShall (H "metadata") "send metadata transparently to UPF via SMF"
@[req "REQ-29514-4.2.2.8-016" "REQ-29514-4.2.2.8-017"]
def routeToLocs : R :=
  shall "routeToLocs" (All [F "InfluenceOnTrafficRouting", F "influenceRouting"])
@[req "REQ-29514-4.2.2.8-018" "REQ-29514-4.2.2.8-019"]
def routeDnai : R := shall "dnai" (F "routeListed")
@[req "REQ-29514-4.2.2.8-020"]
def routeProfile : R := shall "routeProfId|routeInfo" (F "routeListed")
@[req "REQ-29514-4.2.2.8-021" "REQ-29514-4.2.2.8-022"]
def appReloc : R := permitted "appReloc" (F "influenceRouting")
@[req "REQ-29514-4.2.2.8-023"]
def temporalValidity : R := permitted "startTime+stopTime" (F "influenceRouting")
@[req "REQ-29514-4.2.2.8-024"]
def routeSpVal : R := permitted "spVal" (F "influenceRouting")
@[req "REQ-29514-4.2.2.8-025"]
def routePraId : R := shall "praId" (F "presenceAreaListed")
@[req "REQ-29514-4.2.2.8-026"]
def addrPreserInd : R := permitted "addrPreserInd" (F "URLLC")
@[req "REQ-29514-4.2.2.8-027"]
def simConnInd : R := permitted "simConnInd" (F "SimultConnectivity")
@[req "REQ-29514-4.2.2.8-028"]
def easIpReplaceInfos : R := permitted "easIpReplaceInfos" (F "EASIPreplacement")
@[req "REQ-29514-4.2.2.8-029"]
def easRedisInd : R := permitted "easRedisInd" (F "EASDiscovery")
@[req "REQ-29514-4.2.2.8-030"]
def maxAllowedUpLat : R := permitted "maxAllowedUpLat" (F "AF_latency")
@[req "REQ-29514-4.2.2.8-031" "REQ-29514-4.2.2.8-032"]
def hDetectionReference : R := shall "hDetectionReference"
  (All [F "HeaderHandling", F "influenceHeaderHandling"])
@[req "REQ-29514-4.2.2.8-033" "REQ-29514-4.2.2.8-034"]
def hDetectionSupp : R := permitted "hDetectionSuppInfo" (F "influenceHeaderHandling")
@[req "REQ-29514-4.2.2.8-035"]
def hHandling : R := permitted "hHndlgUl|hHndlgDl" (F "influenceHeaderHandling")
@[req "REQ-29514-4.2.2.8-036"]
def hTempVals : R := shall "tempVals" (F "headerTimeValidity")
@[req "REQ-29514-4.2.2.8-037"]
def hSpVal : R := shall "spVal" (F "headerSpatialValidity")
@[req "REQ-29514-4.2.2.8-038"]
def hPraId : R := shall "praId" (F "headerPresenceAreaListed")
@[req "REQ-29514-4.2.2.8-039"]
def hNotif : R := shall "notifUri+notifId" (F "wantsHeaderHandlingReport")
@[req "REQ-29514-4.2.2.8-040"]
def subscribeUpPath : Duty := cMay (Any [F "InfluenceOnTrafficRouting", F "UeSatUeComm"])
  "subscribe to UP path management events"
@[req "REQ-29514-4.2.2.8-041" "REQ-29514-4.2.2.8-042"]
def dnaiChgType : R := shall "dnaiChgType" (H "upPathChgSub") ["EARLY", "LATE", "EARLY_LATE"]
@[req "REQ-29514-4.2.2.8-043"]
def upPathNotificationUri : R := shall "notificationUri" (H "upPathChgSub")
@[req "REQ-29514-4.2.2.8-044"]
def upPathCorreId : R := shall "notifCorreId" (H "upPathChgSub")
@[req "REQ-29514-4.2.2.8-045"]
def consumerInfoHeader : Duty :=
  cMay (H "upPathChgSub") "indicate features in 3gpp-Sbi-Consumer-Info"
@[req "REQ-29514-4.2.2.8-046"]
def afAckInd : R := permitted "afAckInd" (Any [F "URLLC", F "UeSatUeComm"])
@[req "REQ-29514-4.2.2.8-047"]
def routReqNotAuthorized : R := holds "servAuthInfo" ["ROUT_REQ_NOT_AUTHORIZED"]
  (All [F "RoutingReqOutcome", F "influenceNotAllowed"])
@[req "REQ-29514-4.2.2.8-048"]
def upPathFailureSub : Duty := cMay (All [F "RoutingReqOutcome", F "influenceRouting"])
  "subscribe to UP_PATH_CHG_FAILURE"
@[req "REQ-29514-4.2.2.8-049"]
def outcomeSubscription : Duty :=
  cMay (F "TraffRouteReqOutcome") "subscribe to routing installation outcome"
@[req "REQ-29514-4.2.2.8-050" "REQ-29514-4.2.2.8-051"]
def outcomeNotificationUri : R := shall "notificationUri" (H "outcomeSub")
@[req "REQ-29514-4.2.2.8-052"]
def outcomeCorreId : R := shall "notifCorreId" (H "outcomeSub")
@[req "REQ-29514-4.2.2.8-053"]
def simConnSubscription : Duty :=
  cMay (F "SimConnFailure") "subscribe to simultaneous connectivity failure"
@[req "REQ-29514-4.2.2.8-054" "REQ-29514-4.2.2.8-055"]
def simConnUri : R := shall "notificationUri" (H "simConnFailSub")
@[req "REQ-29514-4.2.2.8-056"]
def simConnCorreId : R := shall "notifCorreId" (H "simConnFailSub")
@[req "REQ-29514-4.2.2.8-057"]
def routingReply : Duty := pShall (H "afRoutReq") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.8-058"]
def storeRequirements : Duty := pShall (Any [H "afRoutReq", H "afSfcReq", H "afHdrReq"])
  "store routing, steering and header requirements"
@[req "REQ-29514-4.2.2.8-059"]
def routingRuleCheck : Duty := pShall (Any [H "afRoutReq", H "afSfcReq"])
  "check whether PCC traffic steering rules are required"
@[req "REQ-29514-4.2.2.8-060"]
def sfcHdrRuleCheck : Duty := pShall (Any [F "SFC", F "HeaderHandling"])
  "check whether PCC rules are required for SFC or header handling"
@[req "REQ-29514-4.2.2.8-061"]
def routingProvisioning : Duty :=
  pShall (F "pccRulesRequired") "provision PCC rules to SMF per TS 29.512"

/-- All duties of this block. -/
def duties : List Duty :=
  [headerReport, combineWithService, influenceToDnai, metadataTransparent, subscribeUpPath,
    consumerInfoHeader, upPathFailureSub, outcomeSubscription, simConnSubscription, routingReply,
    storeRequirements, routingRuleCheck, sfcHdrRuleCheck, routingProvisioning]
/-- All rules of this block. -/
def rules : List R :=
  [afRoutReq, afSfcReq, afHdrReq, sfcId, spVal, spatialPraId, routeToLocs, routeDnai,
    routeProfile, appReloc, temporalValidity, routeSpVal, routePraId, addrPreserInd, simConnInd,
    easIpReplaceInfos, easRedisInd, maxAllowedUpLat, hDetectionReference, hDetectionSupp, hHandling,
    hTempVals, hSpVal, hPraId, hNotif, dnaiChgType, upPathNotificationUri, upPathCorreId, afAckInd,
    routReqNotAuthorized, outcomeNotificationUri, outcomeCorreId, simConnUri, simConnCorreId]
end FiveGLean.TS29514.TrafficRouting

