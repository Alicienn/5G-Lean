/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.6 and 4.2.7: Npcf_PolicyAuthorization_Subscribe and Unsubscribe

`Store` models the "Events Subscription" sub-resources of the application session contexts and
their PUT, POST and DELETE operations.
-/

namespace FiveGLean.TS29514.Subscribe

open FiveGLean.Spec FiveGLean.TS29514

/-- A subscription: the events and the notification URI. -/
structure Subscription where
  events : List String
  notifUri : String
  deriving DecidableEq, Repr

/-- The sub-resources, by `appSessionId`; `none` means the session has no subscription. -/
abbrev Store := Nat → Option Subscription

/-- The answer of the PCF to a subscription operation. -/
inductive Response where
  | created (location : String)
  | noContent
  | ok
  | error (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- Set or remove the subscription of one session. -/
def Store.set (s : Store) (id : Nat) (v : Option Subscription) : Store :=
  fun i => if i = id then v else s i

/-- The URI of the sub-resource. -/
def subscriptionUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/npcf-policyauthorization/v1/app-sessions/" ++ toString id ++ "/events-subscription"

/-- PUT: create (201 with Location) or modify (204, or 200 when already met events are
  reported). -/
def put (s : Store) (apiRoot : String) (id : Nat) (sub : Subscription) (alreadyMet : Bool) :
    Store × Response :=
  match s id with
  | none => (s.set id (some sub), .created (subscriptionUri apiRoot id))
  | some _ => (s.set id (some sub), if alreadyMet then .ok else .noContent)

/-- DELETE: remove the sub-resource; 404 when there is none. -/
def unsubscribe (s : Store) (id : Nat) : Store × Response :=
  match s id with
  | none => (s, .error 404 "SUBSCRIPTION_NOT_FOUND")
  | some _ => (s.set id none, .noContent)

theorem put_stores (s : Store) (r : String) (id : Nat) (sub : Subscription) (m : Bool) :
    (put s r id sub m).1 id = some sub := by
  unfold put
  cases s id <;> simp [Store.set]

theorem put_frame (s : Store) (r : String) (id j : Nat) (sub : Subscription) (m : Bool)
    (h : j ≠ id) : (put s r id sub m).1 j = s j := by
  unfold put
  cases s id <;> simp [Store.set, h]

theorem unsubscribe_removes (s : Store) (id : Nat) : (unsubscribe s id).1 id = none := by
  unfold unsubscribe
  cases h : s id <;> simp [Store.set, h]

/-- The service operations with which a subscription can be created. -/
@[req "REQ-29514-4.2.6.1-001" "REQ-29514-4.2.6.1-002"
  "REQ-29514-4.2.6.1-003" "REQ-29514-4.2.6.1-004"]
def creatingOperations : List String :=
  ["Npcf_PolicyAuthorization_Create", "Npcf_PolicyAuthorization_Update",
    "Npcf_PolicyAuthorization_Subscribe"]

@[req "REQ-29514-4.2.6.2-001"]
def invokeSubscribe : Duty :=
  cShall (F "subscribeExistingContext") "PUT the Events Subscription resource"
@[req "REQ-29514-4.2.6.2-002" "REQ-29514-4.2.6.2-003" "REQ-29514-4.2.6.2-004"]
def subscriptionData : R := shall "events+notifUri" (F "subscribeExistingContext")
@[req "REQ-29514-4.2.6.2-005"]
def decideSubscribe : Duty :=
  pShall (F "subscribeReceived") "decide whether the request is accepted"
@[req "REQ-29514-4.2.6.2-006"]
def subscribeReject : Duty := pShall (F "subscribeRejected") "indicate the cause as in 5.7"
@[req "REQ-29514-4.2.6.2-007"]
def subscribeRedirect : Duty :=
  pShall (All [F "ES3XX", F "redirectNeeded"]) "send HTTP redirect response"
@[req "REQ-29514-4.2.6.2-008"]
def createSubResource : Duty := pShall (F "subscriptionCreationAccepted") "create the sub-resource"
@[req "REQ-29514-4.2.6.2-009" "REQ-29514-4.2.6.2-010" "REQ-29514-4.2.6.2-011"]
def createdResponse : Duty := pShall (F "subscriptionCreated")
  "201 Created with Location and EventsSubscPutData"
@[req "REQ-29514-4.2.6.2-012"]
def alreadyMetOnCreate : Duty :=
  pMay (F "eventsAlreadyMet") "include EventsNotification in the response"
@[req "REQ-29514-4.2.6.2-013"]
def modifySubResource : Duty :=
  pShall (F "subscriptionModificationAccepted") "modify the sub-resource"
@[req "REQ-29514-4.2.6.2-014" "REQ-29514-4.2.6.2-015"]
def modifyResponse : Duty :=
  pShall (F "subscriptionModified") "204 No Content, or 200 OK with the resource"
@[req "REQ-29514-4.2.6.2-016"]
def alreadyMetEvents : R := shall "evNotifs" (All [F "eventsAlreadyMet", F "infoRequestedFromSmf"])
@[req "REQ-29514-4.2.6.2-017"]
def smfSubscription : Duty :=
  pMay (F "subscriptionReceived") "create or modify the SMF subscription"

@[req "REQ-29514-4.2.6.3-001"]
def subscribeOnly : Duty := cMay T "subscribe without providing service information"
@[req "REQ-29514-4.2.6.3-002"]
def postSubscribe : Duty := cShall (All [F "newSession", N (F "needsPccControl")])
  "invoke Npcf_PolicyAuthorization_Subscribe with POST app-sessions"
@[req "REQ-29514-4.2.6.3-003" "REQ-29514-4.2.6.3-004"]
def ueAddress : R := shall "ueMac|ueIpv4|ueIpv6" (F "subscriptionOnlyCreate")
@[req "REQ-29514-4.2.6.3-005"]
def notifUri : R := shall "notifUri" (F "subscriptionOnlyCreate")
@[req "REQ-29514-4.2.6.3-006" "REQ-29514-4.2.6.3-007"]
def evSubsc : R := shall "evSubsc" (F "subscriptionOnlyCreate")
@[req "REQ-29514-4.2.6.3-008"]
def bindingInfo : R := permitted "dnn|supi" (F "availableForBinding")
@[req "REQ-29514-4.2.6.3-009"]
def postError : Duty :=
  pShall (Any [F "internalError", F "requestError"]) "send HTTP error response"
@[req "REQ-29514-4.2.6.3-010"]
def postBinding : Duty :=
  pShall (N (Any [F "internalError", F "requestError"])) "apply session binding"
@[req "REQ-29514-4.2.6.3-011"]
def bindingFailed : Reject := rej 500 "PDU_SESSION_NOT_AVAILABLE" (F "bindingFailed")
@[req "REQ-29514-4.2.6.3-012"]
def postSmfSubscription : Duty :=
  pMay (F "subscriptionReceived") "subscribe to PDU session events at SMF"
@[req "REQ-29514-4.2.6.3-013" "REQ-29514-4.2.6.3-014"
  "REQ-29514-4.2.6.3-015" "REQ-29514-4.2.6.3-016"]
def postCreated : Duty :=
  pShall (F "subscriptionCreated") "201 Created with Location and AppSessionContext"
@[req "REQ-29514-4.2.6.3-017"]
def postLocation : Duty :=
  pShall (F "subscriptionCreated") "Location is the events subscription URI"
@[req "REQ-29514-4.2.6.3-018"]
def postRepresentation : Duty :=
  pShall (F "subscriptionCreated") "represent context and sub-resource"
@[req "REQ-29514-4.2.6.3-019"]
def postPlmnAccess : Duty := pShall (All [F "eventsAlreadyMet", F "infoRequestedFromSmf"])
  "report PLMN_CHG and ACCESS_TYPE_CHANGE in evsNotif"
@[req "REQ-29514-4.2.6.3-020"]
def postCharging : Duty := pShall (All [F "IMS_SBI", F "sub:CHARGING_CORRELATION"])
  "report CHARGING_CORRELATION in evsNotif"

@[req "REQ-29514-4.2.6.4-001"]
def usageSubscription : R := shall "events+usgThres" (F "subscribeUsage")
@[req "REQ-29514-4.2.6.4-002"]
def usageEvent : R := holds "event" ["USAGE_REPORT"] (F "subscribeUsage")
@[req "REQ-29514-4.2.6.4-003"]
def usageThresholds : R := shall "usgThres" (F "subscribeUsage")
@[req "REQ-29514-4.2.6.4-004"]
def usageReply : Duty := pShall (F "subscribeUsage") "reply as in 4.2.6.2"

@[req "REQ-29514-4.2.6.6-001" "REQ-29514-4.2.6.6-002"]
def aniEvent : R := holds "event" ["ANI_REPORT"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.6.6-003"]
def aniMethod : R := holds "notifMethod" ["ONE_TIME"] (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.6.6-004"]
def reqAnis : R := shall "reqAnis" (F "requestAccessNetworkInfo")
@[req "REQ-29514-4.2.6.6-005"]
def noNetLocSupp : R :=
  shall "noNetLocSupp" (All [F "requestAccessNetworkInfo", F "smfLacksNetLoc"])
  ["ANR_NOT_SUPPORTED"]
@[req "REQ-29514-4.2.6.6-006"]
def configureSmfAni : Duty := pShall (All [F "requestAccessNetworkInfo", N (F "smfLacksNetLoc")])
  "configure the SMF to provide access information"
@[req "REQ-29514-4.2.6.6-007"]
def aniSmfFailed : Reject := rej 403 "TEMPORARY_NETWORK_FAILURE"
  (All [F "SmfFailureDetection", F "smfFailed", F "requestAccessNetworkInfo"])
@[req "REQ-29514-4.2.6.6-008"]
def aniReply : Duty := pShall (F "requestAccessNetworkInfo") "reply as in 4.2.6.3 or 4.2.6.2"

@[req "REQ-29514-4.2.6.7-001"]
def signallingContext : Duty := cShall (F "subscribeSignallingPath")
  "create an Individual Application Session Context for the AF signalling"
@[req "REQ-29514-4.2.6.7-002" "REQ-29514-4.2.6.7-003"]
def signallingAddress : R := shall "ueIpv4|ueIpv6" (F "subscribeSignallingPath")
@[req "REQ-29514-4.2.6.7-004"]
def signallingEvent : R :=
  holds "event" ["FAILED_RESOURCES_ALLOCATION"] (F "subscribeSignallingPath")
@[req "REQ-29514-4.2.6.7-005"]
def signallingCompN : R := holds "medCompN" ["0"] (F "subscribeSignallingPath")
@[req "REQ-29514-4.2.6.7-006"]
def signallingUsage : R := holds "flowUsage" ["AF_SIGNALLING"] (F "subscribeSignallingPath")
/-- With `fNum` 0 the other attributes of the component and subcomponent are not used. -/
@[req "REQ-29514-4.2.6.7-007"]
def otherAttributesUsed (fNum : Nat) : Bool := fNum != 0
@[req "REQ-29514-4.2.6.7-008"]
def signallingBind : Duty :=
  pShall (F "subscribeSignallingPath") "bind the session and reply as in 4.2.6.3"
@[req "REQ-29514-4.2.6.7-009"]
def signallingRulesEarly : Duty := pShould (F "signallingFlowsKnown")
  "provision signalling PCC rules to the SMF at an earlier stage"
@[req "REQ-29514-4.2.6.7-010"]
def signallingRulesInstall : Duty :=
  pMay (All [F "subscribeSignallingPath", N (F "signallingRulesExist")])
  "install the signalling PCC rules"
@[req "REQ-29514-4.2.6.7-011"]
def signallingCancel : Duty :=
  cMay (F "contextOnlyForSignallingPath") "delete the context to cancel"

@[req "REQ-29514-4.2.6.8-001"]
def monitoringSubscription : R := shall "events" (F "subscribeMonitoring")
@[req "REQ-29514-4.2.6.8-002"]
def monitoringCreate : Duty := cShall (F "createMonitoring") "apply the provisions of 4.2.2.23.1"
/-- The attributes omitted when a monitoring subscription is removed with PUT. -/
structure MonitoringRemoval where
  eventDetection : Bool
  hadDirectNotif : Bool
  hadAveragingWindow : Bool
/-- Removing packet delay monitoring omits the entry, the thresholds of event detection, the
  requested parameters and the direct notification indication. -/
@[req "REQ-29514-4.2.6.8-003" "REQ-29514-4.2.6.8-004"
  "REQ-29514-4.2.6.8-005" "REQ-29514-4.2.6.8-006"]
def omittedOnRemoval (r : MonitoringRemoval) : List String :=
  "events:QOS_MONITORING" :: "reqQosMonParams" ::
    (if r.eventDetection then ["qosMon", "qosMonDatRate", "congestMon", "avlBitRateMon"] else []) ++
    (if r.hadDirectNotif then ["directNotifInd"] else [])
/-- With EnQoSMon the averaging window is omitted too. -/
@[req "REQ-29514-4.2.6.8-007" "REQ-29514-4.2.6.8-008" "REQ-29514-4.2.6.8-009"]
def omittedOnEnhancedRemoval (r : MonitoringRemoval) : List String :=
  omittedOnRemoval r ++ (if r.hadAveragingWindow then ["avrgWndw"] else [])
@[req "REQ-29514-4.2.6.8-010"]
def keepOtherEvents : Duty :=
  cShall (F "modifyMonitoring") "keep the other event information unchanged"
@[req "REQ-29514-4.2.6.8-011"]
def monitoringRule : Duty :=
  pShall (F "modifyMonitoring") "set QoS monitoring subscription in PCC rules"
@[req "REQ-29514-4.2.6.8-012"]
def monitoringReply : Duty := pShall (F "modifyMonitoring") "reply as in 4.2.6.2"

theorem averaging_window_only_enhanced (e d : Bool) :
    "avrgWndw" ∉ omittedOnRemoval ⟨e, d, true⟩ := by
  cases e <;> cases d <;> decide

@[req "REQ-29514-4.2.6.9-001"]
def appDetectionSubsc : R := shall "evSubsc" (F "subscribeAppDetection")
@[req "REQ-29514-4.2.6.9-002"]
def appDetectionReply : Duty := pShall (F "subscribeAppDetection") "reply as in 4.2.6.3 and 4.2.6.2"
@[req "REQ-29514-4.2.6.9-003"]
def appDetectionRule : Duty :=
  pShall (F "subscribeAppDetection") "set Application Detection in PCC rules"
@[req "REQ-29514-4.2.6.10-001"]
def satSubscription : R := holds "event" ["SAT_CATEGORY_CHG"] (F "subscribeSatCategory")
@[req "REQ-29514-4.2.6.10-002"]
def satKeepOthers : Duty :=
  cShall (F "subscribeSatCategory") "keep the other event information unchanged"
@[req "REQ-29514-4.2.6.10-003"]
def satRule : Duty := pShall (F "subscribeSatCategory") "subscribe to satellite backhaul changes"
@[req "REQ-29514-4.2.6.10-004"]
def satReply : Duty := pShall (F "subscribeSatCategory") "reply as in 4.2.6.2 or 4.2.6.3"
@[req "REQ-29514-4.2.6.10-005"]
def satReport : R :=
  shall "satBackhaulCategory" (All [F "subscribeSatCategory", F "satInfoSubscribed"])
@[req "REQ-29514-4.2.6.11-001"]
def tscNodeSubscription : R := holds "event" ["TSN_BRIDGE_INFO"] (F "subscribeTscNode")
@[req "REQ-29514-4.2.6.11-002"]
def tscKeepOthers : Duty :=
  cShall (F "subscribeTscNode") "keep the other event information unchanged"
@[req "REQ-29514-4.2.6.11-003"]
def tscContainersSub : Duty :=
  pShall (F "subscribeTscNode") "subscribe to management information reports"
@[req "REQ-29514-4.2.6.11-004"]
def tscReply : Duty := pShall (F "subscribeTscNode") "reply as in 4.2.6.2 or 4.2.6.3"
@[req "REQ-29514-4.2.6.11-005"]
def tscReport : R := shall "tsnBridgeManCont|tsnPortManContDstt|tsnPortManContNwtts"
  (All [F "subscribeTscNode", F "storedUpdatedContainers"])
@[req "REQ-29514-4.2.6.11-006"]
def tscSubscribeIfNew : Duty := pShall (All [F "subscribeTscNode", N (F "alreadySubscribed")])
  "subscribe to the management information of the PDU session"
@[req "REQ-29514-4.2.6.12-001"]
def addrCurrent : R := shall "ipv4AddrList|ipv6PrefixList" (F "extraAddrReport")
@[req "REQ-29514-4.2.6.12-002"]
def addrSubscription : R := holds "event" ["EXTRA_UE_ADDR"] (F "subscribeExtraAddr")
@[req "REQ-29514-4.2.6.12-003"]
def addrKeepOthers : Duty :=
  cShall (F "subscribeExtraAddr") "keep the other event information unchanged"
@[req "REQ-29514-4.2.6.12-004"]
def addrReply : Duty := pShall (F "subscribeExtraAddr") "reply as in 4.2.6.3 and 4.2.6.2"
@[req "REQ-29514-4.2.6.12-005" "REQ-29514-4.2.6.12-006"]
def ipv4AddrList : R := shall "ipv4AddrList" (All [F "subscribeExtraAddr", F "ipv4FramedRoutes"])
@[req "REQ-29514-4.2.6.12-007"]
def ipv6PrefixList : R := shall "ipv6PrefixList"
  (All [F "subscribeExtraAddr", Any [F "ipv6FramedRoutes", F "ipv6PrefixesKept"]])
@[req "REQ-29514-4.2.6.12-008"]
def addrSmfSubscription : Duty :=
  pShall (F "subscribeExtraAddr") "subscribe to UE IP address reports"
@[req "REQ-29514-4.2.6.14-001"]
def urspSubscribe : Duty := cMay T "subscribe to URSP rule enforcement without service information"
/-- URSP subscriptions use POST at the initial subscription and PUT on modification. -/
@[req "REQ-29514-4.2.6.14-002" "REQ-29514-4.2.6.14-003"]
def urspMethod (initial : Bool) : String := if initial then "POST" else "PUT"
@[req "REQ-29514-4.2.6.14-004" "REQ-29514-4.2.6.14-005"]
def urspEvent : R := holds "event" ["URSP_ENF_INFO"] (F "subscribeUrsp")
/-- Removing the subscription sends the event list without `URSP_ENF_INFO`. -/
@[req "REQ-29514-4.2.6.14-006"]
def urspRemoval (events : List String) : List String := events.filter (· != "URSP_ENF_INFO")
@[req "REQ-29514-4.2.6.14-007"]
def urspReply : Duty := pShall (F "subscribeUrsp") "reply and include urspEnfRep when available"
@[req "REQ-29514-4.2.6.15-001"]
def capSubscription : R := shall "capTypes" (F "subscribeMonCapability")
/-- Deleting the report subscription omits the `QOS_MON_CAP_REPO` entry. -/
@[req "REQ-29514-4.2.6.15-002"]
def capRemoval (events : List String) : List String := events.filter (· != "QOS_MON_CAP_REPO")
@[req "REQ-29514-4.2.6.15-003"]
def capReply : Duty := pShall (F "subscribeMonCapability") "reply as in 4.2.6.2"

theorem urspRemoval_removes (l : List String) : "URSP_ENF_INFO" ∉ urspRemoval l := by
  simp [urspRemoval]

/-- The service operations with which subscriptions can be removed. -/
@[req "REQ-29514-4.2.7.1-001" "REQ-29514-4.2.7.1-002"
  "REQ-29514-4.2.7.1-003" "REQ-29514-4.2.7.1-004"]
def removingOperations : List String :=
  ["Npcf_PolicyAuthorization_Unsubscribe", "Npcf_PolicyAuthorization_Update",
    "Npcf_PolicyAuthorization_Delete"]

@[req "REQ-29514-4.2.7.2-001"]
def invokeUnsubscribe : Duty :=
  cShall (F "unsubscribeAll") "DELETE the Events Subscription sub-resource"
@[req "REQ-29514-4.2.7.2-002"]
def decideUnsubscribe : Duty :=
  pShall (F "unsubscribeReceived") "decide whether the request is accepted"
/-- An accepted DELETE removes the sub-resource and answers 204. -/
@[req "REQ-29514-4.2.7.2-003"]
def acceptedUnsubscribe (s : Store) (id : Nat) : Store × Response := unsubscribe s id
@[req "REQ-29514-4.2.7.2-004"]
def smfUnsubscribe : Duty := pMay (F "unsubscribeAccepted") "delete the SMF event subscription"
@[req "REQ-29514-4.2.7.2-005"]
def unsubscribeReject : Duty := pShall (F "unsubscribeRejected") "indicate the cause as in 5.7"

theorem unsubscribe_twice (s : Store) (id : Nat) :
    (unsubscribe (unsubscribe s id).1 id).2 = .error 404 "SUBSCRIPTION_NOT_FOUND" := by
  have h := unsubscribe_removes s id
  generalize (unsubscribe s id).1 = t at h ⊢
  unfold unsubscribe
  rw [h]

/-- All duties of this block. -/
def duties : List Duty :=
  [invokeSubscribe, decideSubscribe, subscribeReject, subscribeRedirect, createSubResource,
    createdResponse, alreadyMetOnCreate, modifySubResource, modifyResponse, smfSubscription,
    subscribeOnly, postSubscribe, postError, postBinding, postSmfSubscription, postCreated,
    postLocation, postRepresentation, postPlmnAccess, postCharging, usageReply, configureSmfAni,
    aniReply, signallingContext, signallingBind, signallingRulesEarly, signallingRulesInstall,
    signallingCancel, monitoringCreate, keepOtherEvents, monitoringRule, monitoringReply,
    appDetectionReply, appDetectionRule, satKeepOthers, satRule, satReply, tscKeepOthers,
    tscContainersSub, tscReply, tscSubscribeIfNew, addrKeepOthers, addrReply, addrSmfSubscription,
    urspSubscribe, urspReply, capReply, invokeUnsubscribe, decideUnsubscribe, smfUnsubscribe,
    unsubscribeReject]
/-- All rules of this block. -/
def rules : List R :=
  [subscriptionData, alreadyMetEvents, ueAddress, notifUri, evSubsc, bindingInfo,
    usageSubscription, usageEvent, usageThresholds, aniEvent, aniMethod, reqAnis, noNetLocSupp,
    signallingAddress, signallingEvent, signallingCompN, signallingUsage, monitoringSubscription,
    appDetectionSubsc, satSubscription, satReport, tscNodeSubscription, tscReport, addrCurrent,
    addrSubscription, ipv4AddrList, ipv6PrefixList, urspEvent, capSubscription]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [bindingFailed, aniSmfFailed]
end FiveGLean.TS29514.Subscribe

