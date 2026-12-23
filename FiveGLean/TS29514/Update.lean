/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clause 4.2.3: Npcf_PolicyAuthorization_Update

`merge` models the JSON Merge Patch (IETF RFC 7396) behaviour of the attributes of the patch, and
`Subscriptions` the replacement of event subscriptions.
-/

namespace FiveGLean.TS29514.Update

open FiveGLean.Spec FiveGLean.TS29514

/-- What a patch says about one attribute. -/
inductive Change (α : Type) where
  | keep
  | remove
  | set (v : α)
  deriving DecidableEq, Repr

/-- Apply a patch to an attribute. -/
def merge {α : Type} (old : Option α) : Change α → Option α
  | .keep => old
  | .remove => none
  | .set v => some v

/-- The value that a patch gives to an attribute, if it gives one. -/
def Change.value {α : Type} : Change α → Option α
  | .set v => some v
  | _ => none

/-- The event subscriptions of a session: event names and their additional information. -/
abbrev Subscriptions := List (String × Option Nat)

@[req "REQ-29514-4.2.3.2-001"]
def invokeUpdate : Duty := cMay T "PATCH the Individual Application Session Context at any time"
@[req "REQ-29514-4.2.3.2-002"]
def patchEncoding : Duty := cShall T "encode AppSessionContextUpdateDataPatch as JSON Merge Patch"
@[req "REQ-29514-4.2.3.2-003" "REQ-29514-4.2.3.2-004"]
def updatedMedComponents : R := permitted "medComponents" T
@[req "REQ-29514-4.2.3.2-005"]
def updatedRequiredQos : Duty :=
  cMay (F "AuthorizationWithRequiredQoS") "update required QoS information"
@[req "REQ-29514-4.2.3.2-006"]
def updatedAfAppId : R := permitted "afAppId" T
@[req "REQ-29514-4.2.3.2-007"]
def updatedTsc : Duty := cMay (Any [F "TimeSensitiveNetworking", F "TimeSensitiveCommunication"])
  "provide TSC node related information"
@[req "REQ-29514-4.2.3.2-008"]
def updatedPduSet : Duty := cMay (F "PDUSetHandling") "update PDU set handling data"
@[req "REQ-29514-4.2.3.2-009"]
def updatedPower : Duty :=
  cMay (F "PowerSaving") "update traffic periodicity and protocol description"
@[req "REQ-29514-4.2.3.2-010"]
def manageSubscription : Duty := cMay T "create, modify or remove event subscriptions with PATCH"
@[req "REQ-29514-4.2.3.2-011"]
def newSubscriptionUri : R := shall "notifUri" (F "createSubscription")

/-- A new `evSubsc` replaces the complete list of subscribed events, with its additional
  information. -/
@[req "REQ-29514-4.2.3.2-012" "REQ-29514-4.2.3.2-013" "REQ-29514-4.2.3.2-014"]
def updateSubscriptions (old : Subscriptions) : Change Subscriptions → Subscriptions
  | .keep => old
  | .remove => []
  | .set l => l
/-- Setting `evSubsc` to null removes the subscription information. -/
@[req "REQ-29514-4.2.3.2-015"]
def removeSubscriptions (old : Subscriptions) : Subscriptions := updateSubscriptions old .remove

theorem update_replaces (old new : Subscriptions) : updateSubscriptions old (.set new) = new := rfl
theorem remove_empties (old : Subscriptions) : removeSubscriptions old = [] := rfl

/-- The `evSubsc` of one media component is patched in the same way as the session level one. -/
@[req "REQ-29514-4.2.3.2-016" "REQ-29514-4.2.3.2-019" "REQ-29514-4.2.3.2-020"]
def updateComponentSubscriptions (old : Option Subscriptions) (c : Change Subscriptions) :
    Option Subscriptions :=
  merge old c

/-- A modification must not leave an event subscribed both in a media subcomponent and in the
  application session context. -/
@[req "REQ-29514-4.2.3.2-017" "REQ-29514-4.2.3.2-018"]
def noSimultaneous (session component : Subscriptions) : Bool :=
  component.all fun e => session.all fun s => s.1 != e.1

theorem noSimultaneous_sound {s c : Subscriptions} (h : noSimultaneous s c = true)
    {e : String × Option Nat} (he : e ∈ c) : ∀ x ∈ s, x.1 ≠ e.1 := by
  intro x hx
  have := List.all_eq_true.mp (List.all_eq_true.mp h e he) x hx
  simpa using this

/-- A one time event applies when requested: asking for it again recreates the subscription. -/
@[req "REQ-29514-4.2.3.2-021" "REQ-29514-4.2.3.2-022"]
def firesNow (oneTime presentInPatch alreadyActive : Bool) : Bool :=
  presentInPatch && (oneTime || !alreadyActive)

theorem one_time_recreated (a : Bool) : firesNow true true a = true := by
  simp [firesNow]

@[req "REQ-29514-4.2.3.2-023"]
def updateError : Duty :=
  pShall (Any [F "internalError", F "requestError"]) "send HTTP error response"
@[req "REQ-29514-4.2.3.2-024"]
def redirect : Duty := pShall (All [F "ES3XX", F "redirectNeeded"]) "send HTTP redirect response"
@[req "REQ-29514-4.2.3.2-025"]
def updatePolicy : Duty :=
  pShall (N (Any [F "internalError", F "requestError", F "redirectNeeded"]))
  "process service information per operator policy"
@[req "REQ-29514-4.2.3.2-026" "REQ-29514-4.2.3.2-027"]
def notAuthorized : Reject := rej 403 "REQUESTED_SERVICE_NOT_AUTHORIZED" (F "serviceInfoRejected")
@[req "REQ-29514-4.2.3.2-028"]
def updateAcceptableInfo : Duty := pMay (F "serviceInfoRejected") "include acceptableServInfo"
@[req "REQ-29514-4.2.3.2-029"]
def networkFailure : Reject := rej 403 "TEMPORARY_NETWORK_FAILURE"
  (Any [F "temporaryNetworkFailure", All [F "SmfFailureDetection", F "smfFailed"]])
@[req "REQ-29514-4.2.3.2-030"]
def temporarilyNotAuthorized : Reject := mayRej 403 "REQUESTED_SERVICE_TEMPORARILY_NOT_AUTHORIZED"
  (F "temporaryCongestion")
@[req "REQ-29514-4.2.3.2-031"]
def retryAfter : Duty := pMay (F "temporaryCongestion") "include Retry-After header"
/-- The same service information is not sent again before the Retry-After interval elapsed. -/
@[req "REQ-29514-4.2.3.2-032"]
def maySend (now rejectedAt retryAfter : Nat) (sameInfo : Bool) : Bool :=
  !sameInfo || decide (rejectedAt + retryAfter ≤ now)
@[req "REQ-29514-4.2.3.2-033"]
def invalidServiceInfo : Reject := rej 400 "INVALID_SERVICE_INFORMATION" (F "serviceInfoInvalid")
@[req "REQ-29514-4.2.3.2-034"]
def filterRestrictions : Reject := rej 400 "FILTER_RESTRICTIONS" (F "filterRestrictionsViolated")
@[req "REQ-29514-4.2.3.2-035"]
def duplicatedAfSession : Reject := rej 400 "DUPLICATED_AF_SESSION" (F "afChargIdInUse")
@[req "REQ-29514-4.2.3.2-036"]
def qosNotSupportedInPlmn : Reject := mayRej 403 "REQUEST_QOS_NOT_SUPPORTED_IN_PLMN"
  (All [F "VPLMNErrorRep", F "requiredQosUnsupportedInPlmn"])
@[req "REQ-29514-4.2.3.2-037"]
def reflectiveQos : Reject := rej 403 "REFLECTIVE_QOS_NOT_SUPPORTED_IN_UE"
  (All [F "TrafficCharChange", F "expeditedWithReflectiveQos", N (F "ueSupportsReflectiveQos")])
@[req "REQ-29514-4.2.3.2-038"]
def mpxNotSupported : Reject := mayRej 403 "MPX_MEDIA_NOT_SUPPORTED_IN_UE"
  (All [F "MpxMedia", F "uplinkMediaFlows", N (F "ueSupportsMpx")])
@[req "REQ-29514-4.2.3.2-039"]
def updateUlBitrate : Duty := cMay (F "ExtQoSR19") "update RAN UL bitrate recommendation"
@[req "REQ-29514-4.2.3.2-040"]
def storeUpdate : Duty := pShall (F "updateAccepted") "update the service information"
@[req "REQ-29514-4.2.3.2-041"]
def updateRules : Duty := pMay (F "updateAccepted") "create, modify or delete PCC rules"
@[req "REQ-29514-4.2.3.2-042"]
def updateSmfSubscription : Duty :=
  pMay (F "subscriptionReceived") "create or modify the SMF subscription"
@[req "REQ-29514-4.2.3.2-043"]
def updateResponse : Duty := pShall (F "updateAccepted") "reply, optionally with the representation"
@[req "REQ-29514-4.2.3.2-044"]
def evsPlmn : Duty := pShall (All [F "sub:PLMN_CHG", F "plmnIdKnown"]) "report PLMN_CHG with plmnId"
@[req "REQ-29514-4.2.3.2-044"]
def evsAccess : Duty := pShall (All [F "sub:ACCESS_TYPE_CHANGE", F "accessTypeKnown"])
  "report ACCESS_TYPE_CHANGE"
@[req "REQ-29514-4.2.3.2-045"]
def evsCharging : Duty := pShall (All [F "IMS_SBI", F "sub:CHARGING_CORRELATION"])
  "report CHARGING_CORRELATION"
@[req "REQ-29514-4.2.3.2-045"]
def evsReach : Duty := pShall (All [F "UEUnreachable", F "sub:UE_REACH_STATUS_CH"])
  "report UE_REACH_STATUS_CH with ueReachStatus"
@[req "REQ-29514-4.2.3.2-046"]
def updateOrdering : Duty := pShould (F "pccRulesRequired") "reply before or with PCC provisioning"
@[req "REQ-29514-4.2.3.2-047"]
def unknownContext : Reject :=
  rej 404 "APPLICATION_SESSION_CONTEXT_NOT_FOUND" (N (F "contextExists"))

@[req "REQ-29514-4.2.3.3-001" "REQ-29514-4.2.3.3-002"]
def gateFStatus : R := permitted "fStatus" (F "gateControlUpdate")
/-- IP flows of a subcomponent with `flowUsage` RTCP stay enabled in both directions. -/
@[req "REQ-29514-4.2.3.3-003"]
def rtcpEnabled (rtcp requestedEnabled : Bool) : Bool := rtcp || requestedEnabled
@[req "REQ-29514-4.2.3.3-004"]
def updateGate : Duty := pShall (H "fStatus") "set gate status of active PCC rules"
@[req "REQ-29514-4.2.3.3-005"]
def gateReply : Duty := pShall (H "fStatus") "reply as in 4.2.3.2"

theorem rtcp_always_enabled (r : Bool) : rtcpEnabled true r = true := rfl

@[req "REQ-29514-4.2.3.4-001"]
def newBdtRefId : R := permitted "bdtRefId" T
/-- `servAuthInfo` for a new `bdtRefId`, from the transfer policy window if it can be retrieved. -/
@[req "REQ-29514-4.2.3.4-002" "REQ-29514-4.2.3.4-003" "REQ-29514-4.2.3.4-004"]
def bdtInfo (window : Option (Nat × Nat)) (now : Nat) : Option String :=
  match window with
  | none => some "TP_NOT_KNOWN"
  | some (start, stop) =>
    if stop < now then some "TP_EXPIRED"
    else if now < start then some "TP_NOT_YET_OCURRED" else none
@[req "REQ-29514-4.2.3.4-005"]
def bdtReply : Duty := pShall (H "bdtRefId") "reply as in 4.2.3.2"

#guard bdtInfo none 0 == some "TP_NOT_KNOWN"
#guard bdtInfo (some (5, 9)) 7 == none

@[req "REQ-29514-4.2.3.5-001" "REQ-29514-4.2.3.5-002"]
def sponsorIds : R := permitted "aspId+sponId" (F "sponsoredUpdate")
/-- Enabling sets `sponStatus` to SPONSOR_ENABLED, disabling to SPONSOR_DISABLED. -/
@[req "REQ-29514-4.2.3.5-003" "REQ-29514-4.2.3.5-004"]
def sponStatusFor (enable : Bool) : String :=
  if enable then "SPONSOR_ENABLED" else "SPONSOR_DISABLED"
@[req "REQ-29514-4.2.3.5-005" "REQ-29514-4.2.3.5-006" "REQ-29514-4.2.3.5-007"]
def updatedUsage : R := permitted "usgThres+events:USAGE_REPORT" (F "usageMonitoring")
/-- The answer to an update that enables sponsored data connectivity. -/
@[req "REQ-29514-4.2.3.5-008" "REQ-29514-4.2.3.5-009" "REQ-29514-4.2.3.5-010"]
def sponsoredRejection
    (vplmnConsumer roaming homeRouted allowed smfSupports sponsoredLevel : Bool) :
    Option String :=
  if roaming && (vplmnConsumer || (homeRouted && !allowed)) then
    some "UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY"
  else if !smfSupports && sponsoredLevel then some "REQUESTED_SERVICE_NOT_AUTHORIZED"
  else none
/-- When the policy requires it, the PCF validates the sponsored data; a failure is rejected. -/
@[req "REQ-29514-4.2.3.5-011" "REQ-29514-4.2.3.5-012" "REQ-29514-4.2.3.5-013"]
def validationRejection (required authorized : Bool) : Option String :=
  if required && !authorized then some "UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY" else none
@[req "REQ-29514-4.2.3.5-014"]
def sponsoredReply : Duty := pShall (F "sponsoredUpdate") "reply as in 4.2.3.2"

theorem validation_failure_rejected :
    validationRejection true false = some "UNAUTHORIZED_SPONSORED_DATA_CONNECTIVITY" := rfl

@[req "REQ-29514-4.2.3.6-001"]
def qosNotifPatch : Duty := cShall (F "modifyQosNotif") "PATCH the Events Subscription sub-resource"
/-- Subscribing adds the event, unsubscribing leaves it out of the new list. -/
@[req "REQ-29514-4.2.3.6-002"]
def toggleEvent (event : String) (subscribe : Bool) (old : Subscriptions) : Subscriptions :=
  let rest := old.filter fun e => e.1 != event
  if subscribe then (event, none) :: rest else rest
@[req "REQ-29514-4.2.3.6-003"]
def qosNotifUpdateRule : Duty :=
  pShall (F "modifyQosNotif") "set QoS notification control in PCC rules"
@[req "REQ-29514-4.2.3.6-004"]
def qosNotifReply : Duty := pShall (F "modifyQosNotif") "reply as in 4.2.3.2"

theorem toggle_off_removes (e : String) (old : Subscriptions) :
    ∀ x ∈ toggleEvent e false old, x.1 ≠ e := by
  intro x hx
  simp [toggleEvent] at hx
  exact hx.2

@[req "REQ-29514-4.2.3.7-001"]
def deactivationPatch : Duty :=
  cShall (F "modifyDeactivation") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.7-002"]
def deactivationEvent : R :=
  holds "event" ["FAILED_RESOURCES_ALLOCATION"] (F "subscribeDeactivation")
@[req "REQ-29514-4.2.3.7-003"]
def deactivationReply : Duty := pShall (F "modifyDeactivation") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.7-004"]
def deactivationRule : Duty := pShall (F "modifyDeactivation") "set flow deactivation in PCC rules"

@[req "REQ-29514-4.2.3.8-001"]
def modifySimultaneous : Duty :=
  cMay (F "SimultConnectivity") "modify simultaneous connectivity indications"
@[req "REQ-29514-4.2.3.8-002"]
def modifyAddressPreservation : Duty :=
  cMay (F "URLLC") "modify the IP address preservation indication"
@[req "REQ-29514-4.2.3.8-003"]
def modifyEasReplacement : Duty :=
  cMay (F "EASIPreplacement") "modify EAS IP replacement information"
@[req "REQ-29514-4.2.3.8-004"]
def usePatch : Duty := cShall (F "trafficRoutingUpdate") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.8-005"]
def updatedRoutReq : R := shall "afRoutReq" (F "modifyRouting")
@[req "REQ-29514-4.2.3.8-006"]
def updatedSimConn : R := permitted "simConnInd|simConnTerm|simConnFailSub" (F "modifySimultaneous")
@[req "REQ-29514-4.2.3.8-007"]
def updatedAddrPreser : R := shall "addrPreserInd" (F "modifyAddressPreservation")
@[req "REQ-29514-4.2.3.8-008"]
def updatedEasIp : R := shall "easIpReplaceInfos" (F "modifyEasReplacement")
@[req "REQ-29514-4.2.3.8-009"]
def updatedLatency : R := shall "maxAllowedUpLat" (F "modifyUpLatency")
@[req "REQ-29514-4.2.3.8-010"]
def updatedCorrelation : R := shall "tfcCorreInfo" (F "modifyTrafficCorrelation")
@[req "REQ-29514-4.2.3.8-011"]
def updatedCandDnai : R := shall "candDnaiInd" (F "modifyCandidateDnai")
@[req "REQ-29514-4.2.3.8-012"]
def updatedEasRedis : R := shall "easRedisInd" (F "newEasRediscovery")
@[req "REQ-29514-4.2.3.8-013"]
def updatedN6Delay : R := shall "n6DelayInd" (F "modifyN6Delay")
@[req "REQ-29514-4.2.3.8-014"]
def updatedSfc : R := shall "afSfcReq" (F "modifySfc")
@[req "REQ-29514-4.2.3.8-015"]
def updatedHdr : R := shall "afHdrReq" (F "modifyHeaderHandling")
@[req "REQ-29514-4.2.3.8-016"]
def updatedHdrNotif : R := shall "notifUri+notifId" (All [F "wantsHeaderHandlingReport",
  N (F "notifAlreadyGiven")])
@[req "REQ-29514-4.2.3.8-017"]
def updatedUpPath : R := shall "upPathChgSub" (F "modifyUpPathSubscription")
@[req "REQ-29514-4.2.3.8-018"]
def updatedRoutNotAuthorized : R := holds "servAuthInfo" ["ROUT_REQ_NOT_AUTHORIZED"]
  (All [F "RoutingReqOutcome", F "influenceNotAllowed"])
/-- The `UP_PATH_CHG_FAILURE` subscription is on exactly when the new list contains the event. -/
@[req "REQ-29514-4.2.3.8-019"]
def upPathFailureSubscribed (events : List String) : Bool := events.contains "UP_PATH_CHG_FAILURE"
@[req "REQ-29514-4.2.3.8-020"]
def routingReply : Duty := pShall (F "trafficRoutingUpdate") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.8-021"]
def storeRouting : Duty := pShall (Any [H "afRoutReq", H "afSfcReq", H "afHdrReq"])
  "store routing, steering and header requirements"
@[req "REQ-29514-4.2.3.8-022"]
def routingCheck : Duty := pShall (Any [H "afRoutReq", H "afSfcReq", H "afHdrReq"])
  "check whether PCC rules must be created or modified"
@[req "REQ-29514-4.2.3.8-023"]
def routingProvision : Duty :=
  pShall (F "pccRulesRequired") "provision PCC rules to SMF per TS 29.512"

@[req "REQ-29514-4.2.3.10-001"]
def allocationPatch : Duty :=
  cShall (F "modifyAllocationSub") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.10-002"]
def allocationEvents : R := holds "event" ["SUCCESSFUL_RESOURCES_ALLOCATION",
  "FAILED_RESOURCES_ALLOCATION", "UE_TEMPORARILY_UNAVAILABLE"] (F "modifyAllocationSub")

/-- All duties of this block. -/
def duties : List Duty :=
  [invokeUpdate, patchEncoding, updatedRequiredQos, updatedTsc, updatedPduSet, updatedPower,
    manageSubscription, updateError, redirect, updatePolicy, updateAcceptableInfo, retryAfter,
    updateUlBitrate, storeUpdate, updateRules, updateSmfSubscription, updateResponse, evsPlmn,
    evsAccess, evsCharging, evsReach, updateOrdering, updateGate, gateReply, bdtReply,
    sponsoredReply, qosNotifPatch, qosNotifUpdateRule, qosNotifReply, deactivationPatch,
    deactivationReply, deactivationRule, modifySimultaneous, modifyAddressPreservation,
    modifyEasReplacement, usePatch, routingReply, storeRouting, routingCheck, routingProvision,
    allocationPatch]
/-- All rules of this block. -/
def rules : List R :=
  [updatedMedComponents, updatedAfAppId, newSubscriptionUri, gateFStatus, newBdtRefId, sponsorIds,
    updatedUsage, deactivationEvent, updatedRoutReq, updatedSimConn, updatedAddrPreser,
    updatedEasIp, updatedLatency, updatedCorrelation, updatedCandDnai, updatedEasRedis,
    updatedN6Delay, updatedSfc, updatedHdr, updatedHdrNotif, updatedUpPath,
    updatedRoutNotAuthorized, allocationEvents]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [notAuthorized, networkFailure, temporarilyNotAuthorized, invalidServiceInfo,
    filterRestrictions, duplicatedAfSession, qosNotSupportedInPlmn, reflectiveQos, mpxNotSupported,
    unknownContext]
end FiveGLean.TS29514.Update

