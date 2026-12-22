/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Calls

/-!
# TS 29.513 clause 5.4: policy decisions based on NWDAF analytics
-/

namespace FiveGLean.TS29513.Flows

open FiveGLean.Spec

@[req "REQ-29513-5.4.1-001"]
def mayUseAnalytics (operatorEnabled : Bool) : Bool := operatorEnabled

/-- The PCF may take the NWDAF instances given by the AMF (PCF for the UE) or the SMF (PCF for
the PDU session) when "EneNA" is supported, and else discovers them when they do not cover the
analytics it needs. -/
@[req "REQ-29513-5.4.2-001" "REQ-29513-5.4.2-002" "REQ-29513-5.4.2-003"]
def nwdafFor (eneNa : Bool) (provided : List (String × List String)) (needed : String)
    (discover : String → Option String) : Option String :=
  match if eneNa then provided.find? (·.2.contains needed) else none with
  | some (id, _) => some id
  | none => discover needed

/-- The analytics the PCF uses. -/
inductive Analytics where
  | sliceLoadLevel | serviceExperience | qosPolicyAssist | networkPerformance
  | abnormalBehaviour | ueMobility | ueCommunication | userDataCongestion | dispersion
  | dnPerformance | smCongestion | wlanPerformance | redundantTransmission | pduSessionTraffic
  deriving DecidableEq, Repr

/-- The "event" attribute of the subscription. -/
def Analytics.event : Analytics → String
  | .sliceLoadLevel => "SLICE_LOAD_LEVEL"
  | .serviceExperience => "SERVICE_EXPERIENCE"
  | .qosPolicyAssist => "QOS_POLICY_ASSIST"
  | .networkPerformance => "NETWORK_PERFORMANCE"
  | .abnormalBehaviour => "ABNORMAL_BEHAVIOUR"
  | .ueMobility => "UE_MOBILITY"
  | .ueCommunication => "UE_COMMUNICATION"
  | .userDataCongestion => "USER_DATA_CONGESTION"
  | .dispersion => "DISPERSION"
  | .dnPerformance => "DN_PERFORMANCE"
  | .smCongestion => "SM_CONGESTION"
  | .wlanPerformance => "WLAN_PERFORMANCE"
  | .redundantTransmission => "RED_TRANS_EXP"
  | .pduSessionTraffic => "PDU_SESSION_TRAFFIC"

/-- The NWDAF feature that each analytics needs. -/
def Analytics.feature : Analytics → Option String
  | .sliceLoadLevel => none
  | .serviceExperience => some "ServiceExperience"
  | .qosPolicyAssist => some "QoSPolicyAssist"
  | .networkPerformance => some "NetworkPerformance"
  | .abnormalBehaviour => some "AbnormalBehaviour"
  | .ueMobility => some "UeMobility"
  | .ueCommunication => some "UeCommunication"
  | .userDataCongestion => some "UserDataCongestion"
  | .dispersion => some "Dispersion"
  | .dnPerformance => some "DnPerformance"
  | .smCongestion => some "SMCCE"
  | .wlanPerformance => some "WlanPerformance"
  | .redundantTransmission => some "RedundantTransmissionExp"
  | .pduSessionTraffic => some "PduSesTraffic"

/-- The attribute names that the subscription carries: the required ones and the optional ones
of the text. The first component of each pair lists alternatives, of which one is needed. -/
def Analytics.required : Analytics → List (List String)
  | .sliceLoadLevel => [["event"], ["snssais"], ["notificationMethod"]]
  | .serviceExperience => [["event"], ["tgtUe"], ["appIds"]]
  | .qosPolicyAssist => [["event"], ["tgtUe"], ["appIds", "fDescs"], ["qosPolAssistReqs"]]
  | .networkPerformance => [["event"], ["tgtUe"], ["networkArea"]]
  | .abnormalBehaviour => [["event"], ["tgtUe"], ["exptAnaType", "excepRequs"]]
  | .ueMobility => [["event"], ["tgtUe"], ["networkArea"]]
  | .ueCommunication => [["event"], ["tgtUe"]]
  | .userDataCongestion => [["event"], ["tgtUe"]]
  | .dispersion => [["event"], ["tgtUe"], ["disperReqs"]]
  | .dnPerformance => [["event"], ["tgtUe"]]
  | .smCongestion => [["event"], ["tgtUe"], ["dnns", "snssais"]]
  | .wlanPerformance => [["event"], ["tgtUe"]]
  | .redundantTransmission => [["event"], ["tgtUe"]]
  | .pduSessionTraffic => [["event"], ["tgtUe"], ["pduSesTrafReqs"], ["dnns", "snssais"]]

def Analytics.optional : Analytics → List String
  | .serviceExperience => ["ratFreqs"]
  | .qosPolicyAssist => ["networkArea", "fineGranAreas", "dnns", "nsiIdInfos", "dnais"]
  | .userDataCongestion => ["networkArea", "congThresholds", "maxTopAppUlNbr", "maxTopAppDlNbr"]
  | .ueCommunication | .dnPerformance => ["appIds"]
  | .dispersion => ["networkArea", "snssais"]
  | .wlanPerformance => ["networkArea", "ssIds", "bssIds"]
  | .redundantTransmission => ["networkArea", "dnns", "redTransReqs"]
  | .pduSessionTraffic => ["networkArea", "listOfAnaSubsets"]
  | _ => []

/-- A subscription request: its event and the attributes present. -/
structure Subscription where
  event : String
  attributes : List String
  deriving DecidableEq, Repr

/-- A subscription is well formed when it carries the event, every required attribute (one of
the alternatives) and nothing else. -/
def Analytics.wellFormed (a : Analytics) (s : Subscription) : Bool :=
  s.event == a.event &&
  a.required.all (fun alts => alts.any s.attributes.contains) &&
  s.attributes.all fun x => a.required.any (·.contains x) || a.optional.contains x

/-- The minimal subscription the PCF sends, using the first alternative of each. -/
def Analytics.minimal (a : Analytics) : Subscription :=
  ⟨a.event, a.required.filterMap List.head?⟩

theorem Analytics.minimal_wellFormed (a : Analytics) : a.wellFormed a.minimal = true := by
  cases a <;> decide

/-- The PCF subscribes as an NF service consumer of the NWDAF, with the NWDAF feature when the
analytics needs one. -/
@[req "REQ-29513-5.4.3-001" "REQ-29513-5.4.3-002"]
def subscribeAnalytics (nwdafFeatures : List String) (a : Analytics) : Option Subscription :=
  if a.feature.all (supports nwdafFeatures) then some a.minimal else none

@[req "REQ-29513-5.4.3-003" "REQ-29513-5.4.3-004" "REQ-29513-5.4.3-005"
  "REQ-29513-5.4.3-006"]
def subscribeSliceAndExperience (features : List String) : List (Option Subscription) :=
  [Analytics.sliceLoadLevel, .serviceExperience, .qosPolicyAssist].map
    (subscribeAnalytics features)

/-- A requested QoE restricts the answer to parameter sets that reach it. -/
@[req "REQ-29513-5.4.3-007"]
def filterByQoe (requested : Option Nat) (predicted : List (String × Nat)) :
    List (String × Nat) :=
  predicted.filter fun p => requested.all (· ≤ p.2)

@[req "REQ-29513-5.4.3-008" "REQ-29513-5.4.3-009" "REQ-29513-5.4.3-013"
  "REQ-29513-5.4.3-014"]
def subscribeBehaviourAndUe (features : List String) : List (Option Subscription) :=
  [Analytics.networkPerformance, .abnormalBehaviour, .ueMobility, .ueCommunication].map
    (subscribeAnalytics features)

@[req "REQ-29513-5.4.3-015" "REQ-29513-5.4.3-016" "REQ-29513-5.4.3-017"
  "REQ-29513-5.4.3-018"]
def subscribeCongestionAndDispersion (features : List String) : List (Option Subscription) :=
  [Analytics.userDataCongestion, .dispersion].map (subscribeAnalytics features)

/-- For the average data rate of a slice the dispersion type is "DVDA", with the slice and
"anyUe". -/
@[req "REQ-29513-5.4.3-019"]
def dispersionForSliceRate (snssai : String) : List (String × String) :=
  [("disperType", "DVDA"), ("snssais", snssai), ("tgtUe", "anyUe")]

@[req "REQ-29513-5.4.3-020" "REQ-29513-5.4.3-021" "REQ-29513-5.4.3-022"
  "REQ-29513-5.4.3-023"]
def subscribeDnSmWlan (features : List String) : List (Option Subscription) :=
  [Analytics.dnPerformance, .smCongestion, .wlanPerformance].map (subscribeAnalytics features)

@[req "REQ-29513-5.4.3-024" "REQ-29513-5.4.3-025" "REQ-29513-5.4.3-026"
  "REQ-29513-5.4.3-027"]
def subscribeRedundancyAndTraffic (features : List String) : List (Option Subscription) :=
  [Analytics.redundantTransmission, .pduSessionTraffic].map (subscribeAnalytics features)

/-- Immediate information is requested with Nnwdaf_AnalyticsInfo_Request, with the same
information in the "event-id", "event-filter" and "ana-req" query parameters. -/
structure InfoRequest where
  operation : String
  query : List (String × List String)
  deriving DecidableEq, Repr

@[req "REQ-29513-5.4.3-028" "REQ-29513-5.4.3-029"]
def immediateRequest (a : Analytics) : InfoRequest :=
  ⟨"Nnwdaf_AnalyticsInfo_Request",
    [("event-id", [a.event]), ("event-filter", a.minimal.attributes),
      ("ana-req", a.optional)]⟩

/-- The PCF retrieves analytics on these triggers. -/
inductive Trigger where
  | afOrNef | amAssociation | uePolicyAssociation | smAssociation | subscriptionChange
  | analyticsReceived
  deriving DecidableEq, Repr

@[req "REQ-29513-5.4.3-031" "REQ-29513-5.4.3-032" "REQ-29513-5.4.3-033"
  "REQ-29513-5.4.3-034"]
def triggers : List Trigger := [.afOrNef, .amAssociation, .uePolicyAssociation]

@[req "REQ-29513-5.4.3-035" "REQ-29513-5.4.3-036" "REQ-29513-5.4.3-037"]
def moreTriggers : List Trigger := [.smAssociation, .subscriptionChange, .analyticsReceived]

/-- The NWDAF behaves as TS 29.520 describes, whatever the request. -/
@[req "REQ-29513-5.4.3-030"]
def nwdafHandles (request : InfoRequest ⊕ Subscription) : String :=
  match request with
  | .inl _ => "TS 29.520 AnalyticsInfo"
  | .inr _ => "TS 29.520 EventsSubscription"

/-! ### Restricted status on abnormal behaviour -/

/-- On abnormal behaviour events the PCF may store a restricted status in the UDR, and remove
it on policy, network conditions or later reports; it learns the status by subscribing to
policy data changes. -/
@[req "REQ-29513-5.4.3-010" "REQ-29513-5.4.3-011"]
def restrictedStatus (stored abnormal cleared : Bool) : Bool :=
  if cleared then false else stored || abnormal

theorem restrictedStatus_cleared (s a : Bool) : restrictedStatus s a true = false := rfl

@[req "REQ-29513-5.4.3-012"]
def subscribePolicyData : Call :=
  ⟨.pcf, .udr, "Nudr_DataRepository_Subscribe", .post, "PolicyDataSubscriptions"⟩

end FiveGLean.TS29513.Flows
