/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.3.30 to 4.2.3.50: required QoS and later features at session update
-/

namespace FiveGLean.TS29514.UpdateNew

open FiveGLean.Spec FiveGLean.TS29514

/-- Subscribing adds the event to the new list, unsubscribing leaves it out; when nothing is left
  `evSubsc` is set to null (`none`). -/
def newEventList (event : String) (subscribe : Bool) (old : List String) : Option (List String) :=
  let rest := old.filter (· != event)
  let l := if subscribe then event :: rest else rest
  if l.isEmpty then none else some l

theorem subscribed_listed (e : String) (old : List String) :
    ∃ l, newEventList e true old = some l ∧ e ∈ l := by
  simp [newEventList]

theorem unsubscribed_absent {e : String} {old l : List String}
    (h : newEventList e false old = some l) : e ∉ l := by
  simp only [newEventList, Bool.false_eq_true, ite_false] at h
  split at h
  · exact absurd h (by simp)
  · cases h; simp

@[req "REQ-29514-4.2.3.30-001"]
def qosPatch : Duty := cShall (F "modifyRequiredQos") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.30-002" "REQ-29514-4.2.3.30-003"]
def newQosReference : R := permitted "qosReference" (F "AuthorizationWithRequiredQoS")
@[req "REQ-29514-4.2.3.30-004"]
def newAltSerReqs : R := permitted "altSerReqs" (F "AuthorizationWithRequiredQoS")
@[req "REQ-29514-4.2.3.30-005" "REQ-29514-4.2.3.30-006"]
def newAltSerReqsData : R := permitted "altSerReqsData"
  (All [F "AltSerReqsWithIndQoS", F "individualQos"])
@[req "REQ-29514-4.2.3.30-007"]
def newDisUeNotif : R := permitted "disUeNotif" (F "DisableUENotification")
@[req "REQ-29514-4.2.3.30-008"]
def alternativeSubscriptions : Duty := cShall (Any [H "altSerReqs", H "altSerReqsData"])
  "subscribe to resource allocation and QoS notification control if not already done"
@[req "REQ-29514-4.2.3.30-009"]
def qosRules : Duty := pMay (F "requiredQosUpdated") "modify the PCC rules"
@[req "REQ-29514-4.2.3.30-010"]
def qosReply : Duty := pShall (F "requiredQosUpdated") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.31-001"]
def qosHint : R := permitted "desMaxLatency|desMaxLoss" (F "QoSHint")
@[req "REQ-29514-4.2.3.32-001"]
def reallocationPatch : Duty :=
  cShall (F "modifyReallocation") "PATCH the Events Subscription sub-resource"
/-- The new event list for Reallocation of Credit. -/
@[req "REQ-29514-4.2.3.32-002"]
def reallocationList (subscribe : Bool) (old : List String) : Option (List String) :=
  newEventList "REALLOCATION_OF_CREDIT" subscribe old
@[req "REQ-29514-4.2.3.32-003"]
def reallocationRule : Duty :=
  pShall (F "modifyReallocation") "set reallocation notification in PCC rules"
@[req "REQ-29514-4.2.3.32-004"]
def reallocationReply : Duty := pShall (F "modifyReallocation") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.33-001"]
def satPatch : Duty := cShall (F "modifySatCategory") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.33-002"]
def satEvent : R := holds "event" ["SAT_CATEGORY_CHG"] (F "modifySatCategory")
@[req "REQ-29514-4.2.3.33-003"]
def satSubscription : Duty :=
  pShall (F "modifySatCategory") "subscribe to satellite backhaul changes"
@[req "REQ-29514-4.2.3.33-004"]
def satReply : Duty := pShall (F "modifySatCategory") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.33-005"]
def satBackhaulCategory : R := shall "satBackhaulCategory"
  (All [F "modifySatCategory", F "satInfoSubscribed"])
@[req "REQ-29514-4.2.3.34-001"]
def tscPatch : Duty := cShall (F "modifyTscNode") "use HTTP PATCH"
/-- The new event list for TSC user plane node events. -/
@[req "REQ-29514-4.2.3.34-002" "REQ-29514-4.2.3.34-003"]
def tscNodeList (subscribe : Bool) (old : List String) : Option (List String) :=
  newEventList "TSN_BRIDGE_INFO" subscribe old
@[req "REQ-29514-4.2.3.34-004"]
def tscReply : Duty := pShall (F "modifyTscNode") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.34-005"]
def tscNotif : Duty := pShall (All [F "subscribedTscNode", F "storedUpdatedContainers"])
  "report unreported containers in evsNotif"
@[req "REQ-29514-4.2.3.34-006"]
def tscSubscription : Duty :=
  pShall (F "modifyTscNode") "modify the containers subscription if applicable"
@[req "REQ-29514-4.2.3.35-001"]
def addrPatch : Duty := cShall (F "modifyExtraAddr") "use HTTP PATCH"
/-- The new event list for extra UE addresses. -/
@[req "REQ-29514-4.2.3.35-002" "REQ-29514-4.2.3.35-003"]
def extraAddrList (subscribe : Bool) (old : List String) : Option (List String) :=
  newEventList "EXTRA_UE_ADDR" subscribe old
@[req "REQ-29514-4.2.3.35-004"]
def addrReply : Duty := pShall (F "modifyExtraAddr") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.35-005" "REQ-29514-4.2.3.35-006"]
def ipv4AddrList : R := shall "ipv4AddrList" (All [F "subscribedExtraAddr", F "ipv4FramedRoutes"])
@[req "REQ-29514-4.2.3.35-007"]
def ipv6PrefixList : R := shall "ipv6PrefixList"
  (All [F "subscribedExtraAddr", Any [F "ipv6FramedRoutes", F "ipv6PrefixesKept"]])
@[req "REQ-29514-4.2.3.35-008"]
def addrSubscription : Duty := pShall (F "modifyExtraAddr") "subscribe to UE IP address reports"
@[req "REQ-29514-4.2.3.36-001"]
def multiModalPatch : Duty := cShall (F "modifyMultiModal") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.36-002" "REQ-29514-4.2.3.36-003"]
def modifiedFlow : R := permitted "medComponents+evSubsc" (F "modifyMultiModal")
/-- Setting the entry of a media component number to null removes the media flow. -/
@[req "REQ-29514-4.2.3.36-004"]
def removeFlow (flows : List Nat) (medCompN : Nat) : List Nat := flows.filter (· != medCompN)
@[req "REQ-29514-4.2.3.37-001"]
def rtUpdate : Duty := cMay (F "RTLatency") "update or delete round trip latency requirements"
@[req "REQ-29514-4.2.3.37-002"]
def rtRules : Duty :=
  pMay (F "rtLatencyUpdated") "provision or modify PCC rules (TS 29.512 4.2.6.2.22)"
@[req "REQ-29514-4.2.3.38-001"]
def pduSetUpdate : Duty := cMay (F "PDUSetHandling") "update PDU Set handling data"
@[req "REQ-29514-4.2.3.38-002" "REQ-29514-4.2.3.38-003"
  "REQ-29514-4.2.3.38-004" "REQ-29514-4.2.3.38-005"]
def newPduSet : R := permitted "pduSetQos|protoDesc|altSerReqsData" (F "PDUSetHandling")
@[req "REQ-29514-4.2.3.38-006" "REQ-29514-4.2.3.38-007"]
def modifiedPduSet : R := permitted "pduSetQosDl|pduSetQosUl|protoDescDl|protoDescUl"
  (F "PDUSetHandling")
/-- `pduSetErrRate` and `pduSetDelayBudget` are deleted together. -/
@[req "REQ-29514-4.2.3.38-008"]
def deletionConsistent (deleteErrRate deleteBudget : Bool) : Bool := deleteErrRate == deleteBudget
@[req "REQ-29514-4.2.3.38-009"]
def pduSetReply : Duty := pShall (F "pduSetUpdate") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.38-010"]
def pduSetRules : Duty := pShall (F "pduSetUpdate") "set PDU Set handling parameters in PCC rules"

#guard !deletionConsistent true false

@[req "REQ-29514-4.2.3.39-001"]
def batPatch : Duty := cShall (F "modifyBatOffset") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.39-002"]
def batEvent : R := holds "event" ["BAT_OFFSET_INFO"] (F "modifyBatOffset")
@[req "REQ-29514-4.2.3.39-003"]
def batRule : Duty := pShall (F "modifyBatOffset") "set BAT offset notification in PCC rules"
@[req "REQ-29514-4.2.3.40-001"]
def pdvSubsc : R := permitted "evSubsc" (F "modifyPdv")
@[req "REQ-29514-4.2.3.40-002"]
def pdvCreate : Duty := cShall (F "createPdv") "behave as in 4.2.2.41"
/-- Removing PDV monitoring: no `PACK_DEL_VAR` entry and `pdvMon` nulled if it was given. -/
@[req "REQ-29514-4.2.3.40-003"]
def pdvRemovalNulls (hadPdvMon : Bool) : List String := if hadPdvMon then ["pdvMon"] else []
@[req "REQ-29514-4.2.3.40-004"]
def pdvModify : Duty :=
  cShall (F "modifyPdvParams") "replace pdvMon and event reporting information"
@[req "REQ-29514-4.2.3.40-005"]
def pdvComponents : R := shall "medComponents" (F "perFlowPdvUpdate")
@[req "REQ-29514-4.2.3.40-006"]
def pdvFlows : R := shall "medSubComps+evSubsc" (F "perFlowPdvUpdate")
@[req "REQ-29514-4.2.3.40-007"]
def pdvDerive : Duty :=
  pShall (F "modifyPdv") "modify the QoS Monitoring subscription for the PCC rules"
@[req "REQ-29514-4.2.3.40-008"]
def pdvReply : Duty := pShall (F "modifyPdv") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.41-001"]
def powerUpdate : Duty :=
  cMay (F "PowerSaving") "provide periodicity and or DL protocol description"
@[req "REQ-29514-4.2.3.41-002"]
def powerPatch : Duty := cShall (F "modifyPowerInfo") "use HTTP PATCH with traffic information"
/-- Removal is expressed by null values of `periodUl`, `periodDl` and `protoDescDl`. -/
@[req "REQ-29514-4.2.3.41-003"]
def powerRemovalNulls (ul dl proto : Bool) : List String :=
  (if ul then ["periodUl"] else []) ++ (if dl then ["periodDl"] else []) ++
    (if proto then ["protoDescDl"] else [])
@[req "REQ-29514-4.2.3.41-004"]
def powerPolicies : Duty :=
  pShall (F "modifyPowerInfo") "update periodicity and burst end policies at SMF"
@[req "REQ-29514-4.2.3.42-001"]
def l4sInd : R := permitted "l4sInd" (All [F "L4S", F "newMediaComponent"]) ["UL", "DL", "UL_DL"]
@[req "REQ-29514-4.2.3.42-002"]
def l4sSubscribe : Duty :=
  cShall (All [H "l4sInd", N (F "l4sAlreadySubscribed")]) "subscribe to L4S_SUPP"
@[req "REQ-29514-4.2.3.42-003"]
def l4sSmf : Duty := pMay (H "l4sInd") "indicate ECN marking for L4S to the SMF"
@[req "REQ-29514-4.2.3.43-001"]
def rttSubsc : R := permitted "evSubsc" (F "modifyRtt")
@[req "REQ-29514-4.2.3.43-002"]
def rttCreate : Duty := cShall (F "createRtt") "behave as in 4.2.2.44"
/-- The new event list without `RT_DELAY_TWO_QOS_FLOWS`. -/
@[req "REQ-29514-4.2.3.43-003"]
def rttRemovalList (old : List String) : Option (List String) :=
  newEventList "RT_DELAY_TWO_QOS_FLOWS" false old
@[req "REQ-29514-4.2.3.43-004"]
def rttModify : Duty :=
  cShall (F "modifyRttParams") "replace round trip delay and reporting information"
@[req "REQ-29514-4.2.3.43-005"]
def rttDerive : Duty :=
  pShall (F "modifyRtt") "modify the QoS Monitoring subscription for the PCC rules"
@[req "REQ-29514-4.2.3.43-006"]
def rttReply : Duty := pShall (F "modifyRtt") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.44-001"]
def timingUpdate : Duty := cShall (F "QoSTiming_5G") "indicate the period when the QoS applies"
@[req "REQ-29514-4.2.3.44-002"]
def timingPatch : R := permitted "qosDuration|qosInactInt" (F "QoSTiming_5G")
@[req "REQ-29514-4.2.3.44-003"]
def timingResources : Duty := pShall (F "timingUpdated") "allocate and release PCC rule resources"
/-- The capability report subscription is added or deleted through the event list. -/
@[req "REQ-29514-4.2.3.45-001"]
def capReportList (subscribe : Bool) (old : List String) : Option (List String) :=
  newEventList "QOS_MON_CAP_REPO" subscribe old
@[req "REQ-29514-4.2.3.46-001"]
def mpxInfos : R := permitted "mpxMediaUlInfos|mpxMediaDlInfos" (F "MpxMedia")
@[req "REQ-29514-4.2.3.46-002"]
def mpxUnsupported : R := permitted "servAuthInfo" (All [F "MpxMedia", N (F "ueSupportsMpx")])
  ["MPX_MEDIA_NOT_SUPPORTED_IN_UE"]
@[req "REQ-29514-4.2.3.46-003"]
def mpxPolicies : Duty := pShall (F "mpxUpdated") "update the multiplexed media policies at the SMF"
@[req "REQ-29514-4.2.3.47-001"]
def burstSize : R := permitted "datBurstSizeInd+protoDescDl" (F "TrafficCharChange")
@[req "REQ-29514-4.2.3.47-002"]
def ttnb : R := permitted "timetoNextBurstInd+protoDescDl" (F "TrafficCharChange")
@[req "REQ-29514-4.2.3.47-003"]
def expedited : R := permitted "expTranInd|protoDescDl" (F "TrafficCharChange")
@[req "REQ-29514-4.2.3.47-004"]
def trafficReply : Duty := pShall (F "trafficCharUpdated") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.3.48-001"]
def onPathUpdate : R := permitted "onPathN6SigInfo+protoDescDl" (F "OnPathN6MediaInfo")
@[req "REQ-29514-4.2.3.48-002"]
def onPathReply : Duty := pShall (F "onPathUpdated") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.3.49-001"]
def ratePatch : Duty := cShall (F "modifyRateLimit") "use HTTP PATCH"
/-- The new event list for Data Rate Limitation reports. -/
@[req "REQ-29514-4.2.3.49-002" "REQ-29514-4.2.3.49-003"]
def rateLimitList (subscribe : Bool) (old : List String) : Option (List String) :=
  newEventList "RATE_LIMIT_INFO_REPO" subscribe old
@[req "REQ-29514-4.2.3.49-004"]
def rateReply : Duty := pShall (F "modifyRateLimit") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.49-005"]
def rateRepo : R := shall "rateLimitRepoUl|rateLimitRepoDl"
  (All [F "subscribedRateLimit", F "authorizedBitrateKnown"])
@[req "REQ-29514-4.2.3.50-001"]
def ulBrRec : R := permitted "ulBrRecInd" (F "ExtQoSR19")
@[req "REQ-29514-4.2.3.50-002"]
def ulBrReply : Duty := pShall (F "ulBrRecUpdated") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [qosPatch, alternativeSubscriptions, qosRules, qosReply, reallocationPatch, reallocationRule,
    reallocationReply, satPatch, satSubscription, satReply, tscPatch, tscReply, tscNotif,
    tscSubscription, addrPatch, addrReply, addrSubscription, multiModalPatch, rtUpdate, rtRules,
    pduSetUpdate, pduSetReply, pduSetRules, batPatch, batRule, pdvCreate, pdvModify, pdvDerive,
    pdvReply, powerUpdate, powerPatch, powerPolicies, l4sSubscribe, l4sSmf, rttCreate, rttModify,
    rttDerive, rttReply, timingUpdate, timingResources, mpxPolicies, trafficReply, onPathReply,
    ratePatch, rateReply, ulBrReply]
/-- All rules of this block. -/
def rules : List R :=
  [newQosReference, newAltSerReqs, newAltSerReqsData, newDisUeNotif, qosHint, satEvent,
    satBackhaulCategory, ipv4AddrList, ipv6PrefixList, modifiedFlow, newPduSet, modifiedPduSet,
    batEvent, pdvSubsc, pdvComponents, pdvFlows, l4sInd, rttSubsc, timingPatch, mpxInfos,
    mpxUnsupported, burstSize, ttnb, expedited, onPathUpdate, rateRepo, ulBrRec]
end FiveGLean.TS29514.UpdateNew

