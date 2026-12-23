/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.3.23 to 4.2.3.25: QoS monitoring and TSC at session update
-/

namespace FiveGLean.TS29514.UpdateQos

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.3.23.1-001"]
def monitoringPatch : Duty :=
  cShall (F "modifyMonitoring") "PATCH the Events Subscription sub-resource"
@[req "REQ-29514-4.2.3.23.1-002"]
def monitoringSubsc : R := shall "evSubsc" (F "modifyMonitoring")
@[req "REQ-29514-4.2.3.23.1-003"]
def newEntry : R := holds "event" ["QOS_MONITORING"] (F "createDelayMonitoring")
@[req "REQ-29514-4.2.3.23.1-004"]
def newQosMon : R := shall "qosMon" (All [F "createDelayMonitoring", F "eventDetection"])
@[req "REQ-29514-4.2.3.23.1-005"]
def newMonParams : R := shall "reqQosMonParams" (F "createDelayMonitoring")
@[req "REQ-29514-4.2.3.23.1-006"]
def newCorreId : R := permitted "notifCorreId" (F "createDelayMonitoring")
@[req "REQ-29514-4.2.3.23.1-007"]
def newDirect : R := permitted "directNotifInd" (All [F "createDelayMonitoring", F "ExposureToEAS"])
  ["true"]
@[req "REQ-29514-4.2.3.23.1-008" "REQ-29514-4.2.3.23.1-009"]
def enhancedEntry : R := shall "qosMonParamType" (All [F "EnQoSMon", F "createMonitoring"])
@[req "REQ-29514-4.2.3.23.1-010" "REQ-29514-4.2.3.23.1-011"]
def enhancedParams : R := shall "reqQosMonParams" (All [F "EnQoSMon", F "createMonitoring"])

/-- The attributes of the patch that must be set to null when a monitoring subscription is
  removed. -/
structure Removal where
  method : String
  hadDirectNotif : Bool
  hadAveragingWindow : Bool

/-- Removing packet delay monitoring: the event entry is left out, `qosMon` is nulled for event
  detection and `directNotifInd` if it had been given. -/
@[req "REQ-29514-4.2.3.23.1-012" "REQ-29514-4.2.3.23.1-013" "REQ-29514-4.2.3.23.1-014"]
def nulledOnRemoval (r : Removal) : List String :=
  (if r.method == "EVENT_DETECTION" then ["qosMon"] else []) ++
    (if r.hadDirectNotif then ["directNotifInd"] else [])

/-- With EnQoSMon the monitoring of other parameters is nulled in the same way, including the
  averaging window. -/
@[req "REQ-29514-4.2.3.23.1-015" "REQ-29514-4.2.3.23.1-016" "REQ-29514-4.2.3.23.1-017"]
def nulledOnEnhancedRemoval (r : Removal) : List String :=
  (if r.method == "EVENT_DETECTION" then
    ["qosMon", "qosMonDatRate", "congestMon", "avlBitRateMon"] else []) ++
    (if r.hadDirectNotif then ["directNotifInd"] else []) ++
    (if r.hadAveragingWindow then ["avrgWndw"] else [])

@[req "REQ-29514-4.2.3.23.1-018"]
def monitoringRule : Duty :=
  pShall (F "modifyMonitoring") "set QoS monitoring subscription in PCC rules"
@[req "REQ-29514-4.2.3.23.1-019"]
def monitoringReply : Duty := pShall (F "modifyMonitoring") "reply as in 4.2.3.2"

#guard nulledOnRemoval ⟨"PERIODIC", false, false⟩ == []
#guard nulledOnRemoval ⟨"EVENT_DETECTION", true, false⟩ == ["qosMon", "directNotifInd"]

@[req "REQ-29514-4.2.3.23.2-001"]
def perFlowUpdate : Duty :=
  cMay (F "EnQoSMon") "update per service data flow monitoring subscriptions"
@[req "REQ-29514-4.2.3.23.2-002"]
def perFlowSubsc : R := shall "evSubsc" (F "perFlowMonitoringUpdate")
@[req "REQ-29514-4.2.3.23.2-003"]
def perFlowRule : Duty :=
  pShall (F "perFlowMonitoringUpdate") "set QoS monitoring subscription in PCC rules"
@[req "REQ-29514-4.2.3.23.2-004"]
def perFlowReply : Duty := pShall (F "perFlowMonitoringUpdate") "reply as in 4.2.3.2"

@[req "REQ-29514-4.2.3.24-001"]
def tscaiUpdate : Duty := cMay (F "TimeSensitiveNetworking") "update TSCAI input and TSC QoS data"
@[req "REQ-29514-4.2.3.24-002"]
def tscaiPatch : Duty := cShall (F "tscUpdate") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.24-003"]
def newTscStream : R := permitted "tsnQos+tscaiInputUl+tscaiInputDl" (F "newTscStream")
@[req "REQ-29514-4.2.3.24-004"]
def updatedTsc : R := permitted "tscaiInputUl|tscaiInputDl|tsnQos" (F "existingTscStream")
/-- Removing the media component entry of a stream deletes its TSC information. -/
@[req "REQ-29514-4.2.3.24-005"]
def removeStream (components : List Nat) (removed : Nat) : List Nat :=
  components.filter (· != removed)
@[req "REQ-29514-4.2.3.24-006"]
def updatedQosReference : R := permitted "qosReference|altSerReqs"
  (All [F "TimeSensitiveCommunication", F "AuthorizationWithRequiredQoS"])
@[req "REQ-29514-4.2.3.24-007"]
def updatedIndividualQos : R := permitted "tsnQos|altSerReqsData"
  (All [F "TimeSensitiveCommunication", F "AltSerReqsWithIndQoS"])
@[req "REQ-29514-4.2.3.24-008"]
def batUpdate : R := holds "event" ["BAT_OFFSET_INFO"] (All [F "EnTSCAC", F "wantsBatOffset"])
@[req "REQ-29514-4.2.3.24-009"]
def tscReply : Duty := pShall (F "tscUpdate") "reply as in 4.2.3.2"
@[req "REQ-29514-4.2.3.24-010"]
def tscRuleCheck : Duty :=
  pShall (F "tscUpdate") "check whether PCC rules must be modified or removed"
@[req "REQ-29514-4.2.3.24-011"]
def tscProvision : Duty := pShall (F "pccRulesRequired") "provision PCC rules to SMF per TS 29.512"

theorem removeStream_removes (l : List Nat) (n : Nat) : n ∉ removeStream l n := by
  simp [removeStream]

@[req "REQ-29514-4.2.3.25-001"]
def manageAnyTime : Duty := cMay (F "tscPduSession") "provision or update management information"
@[req "REQ-29514-4.2.3.25-002"]
def sendManagement : Duty :=
  cMay (Any [F "TimeSensitiveNetworking", F "TimeSensitiveCommunication"])
  "provide UMIC and PMICs with an Update"
@[req "REQ-29514-4.2.3.25-003"]
def managementPatch : Duty := cShall (F "modifyManagement") "use HTTP PATCH"
@[req "REQ-29514-4.2.3.25-004"]
def managementData : R := permitted "ascReqData" (F "modifyManagement")
@[req "REQ-29514-4.2.3.25-005"]
def pmic : R := permitted "tsnPortManContDstt|tsnPortManContNwtts" (F "modifyManagement")
@[req "REQ-29514-4.2.3.25-006"]
def umic : R := permitted "tsnBridgeManCont" (F "modifyManagement")
@[req "REQ-29514-4.2.3.25-007"]
def forwardManagement : Duty :=
  pShall (F "modifyManagement") "provide the containers for the PDU session"

/-- All duties of this block. -/
def duties : List Duty :=
  [monitoringPatch, monitoringRule, monitoringReply, perFlowUpdate, perFlowRule, perFlowReply,
    tscaiUpdate, tscaiPatch, tscReply, tscRuleCheck, tscProvision, manageAnyTime, sendManagement,
    managementPatch, forwardManagement]
/-- All rules of this block. -/
def rules : List R :=
  [monitoringSubsc, newEntry, newQosMon, newMonParams, newCorreId, newDirect, enhancedEntry,
    enhancedParams, perFlowSubsc, newTscStream, updatedTsc, updatedQosReference,
    updatedIndividualQos, batUpdate, managementData, pmic, umic]
end FiveGLean.TS29514.UpdateQos

