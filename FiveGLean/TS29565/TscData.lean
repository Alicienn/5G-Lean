/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.Authorization
import FiveGLean.TS29514.Update

/-!
# TS 29.565 clause 6.2.6: data model of Ntsctsf_QoSandTSCAssistance

`TscAppSessionContextData`, the events subscription and the event notifications, with their
presence conditions.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29500 (FeatureSet)
open FiveGLean.TS29571 (Gpsi Dnn Snssai)
open FiveGLean.TS29514.Update (Change)

/-- `TscEvent` (clause 6.2.6.3.3). -/
inductive TscEvent where
  | failedResourcesAllocation
  | successfulResourcesAllocation
  | qosGuaranteed
  | qosNotGuaranteed
  | qosMonitoring
  | usageReport
  | batOffsetInfo
  | qosMonCapRepo
  deriving DecidableEq, Repr

/-- The wire value of an event. -/
@[req "REQ-29565-6.2.6.3.3-001"]
def TscEvent.name : TscEvent → String
  | .failedResourcesAllocation => "FAILED_RESOURCES_ALLOCATION"
  | .successfulResourcesAllocation => "SUCCESSFUL_RESOURCES_ALLOCATION"
  | .qosGuaranteed => "QOS_GUARANTEED"
  | .qosNotGuaranteed => "QOS_NOT_GUARANTEED"
  | .qosMonitoring => "QOS_MONITORING"
  | .usageReport => "USAGE_REPORT"
  | .batOffsetInfo => "BAT_OFFSET_INFO"
  | .qosMonCapRepo => "QOS_MON_CAP_REPO"

/-- All the events. -/
def TscEvent.all : List TscEvent :=
  [.failedResourcesAllocation, .successfulResourcesAllocation, .qosGuaranteed,
    .qosNotGuaranteed, .qosMonitoring, .usageReport, .batOffsetInfo, .qosMonCapRepo]

theorem TscEvent.mem_all (e : TscEvent) : e ∈ TscEvent.all := by cases e <;> decide

theorem TscEvent.name_injective {a b : TscEvent} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The IP address of the UE. -/
inductive UeIp where
  | v4 (addr : String)
  | v6 (addr : String)
  deriving DecidableEq, Repr

/-- One `TscaiInput` (TS 29.122). -/
structure TscaiInput where
  periodicity : Option Nat := none
  burstArrivalTime : Option Time := none
  burstArrivalTimeWnd : Option (Nat × Nat) := none
  periodicityRange : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- `TscQosRequirement` (TS 29.122), the attributes that the service uses. -/
structure TscQosReq where
  reqGbrDl : Option Nat := none
  reqGbrUl : Option Nat := none
  reqMbrDl : Option Nat := none
  reqMbrUl : Option Nat := none
  maxTscBurstSize : Option Nat := none
  maxTscBurstSizeSmall : Option Nat := none
  req5Gsdelay : Option Nat := none
  reqPer : Option String := none
  priority : Option Nat := none
  tscaiInputUl : Option TscaiInput := none
  tscaiInputDl : Option TscaiInput := none
  tscaiTimeDom : Option Nat := none
  capBatAdaptation : Option Bool := none
  deriving DecidableEq, Repr

/-- `QosMonitoringInformation` report frequencies. -/
inductive RepFreq where
  | eventTriggered
  | periodic
  | sessionRelease
  deriving DecidableEq, Repr

/-- `QosMonitoringInformation` (TS 29.122). -/
structure QosMonInfo where
  reqQosMonParams : List String := []
  repFreqs : List RepFreq := []
  waitTime : Option Nat := none
  deriving DecidableEq, Repr

/-- `UsageThreshold`: time and volume. -/
structure UsageThreshold where
  duration : Option Nat := none
  totalVolume : Option Nat := none
  deriving DecidableEq, Repr

/-- `EventsSubscReqData` (clause 6.2.6.2.3). -/
structure EventsSubsc where
  events : List TscEvent
  notifUri : String
  qosMon : Option QosMonInfo := none
  /-- QoS monitoring capability report types. -/
  capTypes : List String := []
  usgThres : Option UsageThreshold := none
  notifCorreId : String
  deriving DecidableEq, Repr

/-- `qosMon`, `capTypes` and `usgThres` are present when their event is subscribed. -/
@[req "REQ-29565-6.2.6.2.3-001" "REQ-29565-6.2.6.2.3-002" "REQ-29565-6.2.6.2.3-003"]
def EventsSubsc.presenceOk (s : EventsSubsc) : Bool :=
  (!s.events.contains .qosMonitoring || s.qosMon.isSome) &&
  (!s.events.contains .qosMonCapRepo || !s.capTypes.isEmpty) &&
  (!s.events.contains .usageReport || s.usgThres.isSome)

/-- QoS monitoring information requests at least one parameter and one frequency, and a minimum
waiting time when reports are event triggered. -/
@[req "REQ-29565-5.3.2.2.6-002" "REQ-29565-5.3.2.2.6-003" "REQ-29565-5.3.2.2.6-004"
  "REQ-29565-5.3.2.2.6-005"]
def QosMonInfo.valid (q : QosMonInfo) : Bool :=
  !q.reqQosMonParams.isEmpty && !q.repFreqs.isEmpty &&
  (!q.repFreqs.contains .eventTriggered || q.waitTime.isSome)

theorem QosMonInfo.valid_waitTime {q : QosMonInfo} (h : q.valid = true)
    (he : .eventTriggered ∈ q.repFreqs) : q.waitTime.isSome = true := by
  simp only [QosMonInfo.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h' | h'
  · simp at h'
    exact absurd he h'
  · exact h'

/-- The events subscription carries its URI, correlation identifier and events, and the
information of the subscribed events. -/
@[req "REQ-29565-5.3.2.2.2-017" "REQ-29565-5.3.2.2.2-018" "REQ-29565-5.3.2.2.2-019"
  "REQ-29565-5.3.2.2.2-020"]
def EventsSubsc.valid (s : EventsSubsc) : Bool :=
  !s.events.isEmpty && !s.notifUri.isEmpty && !s.notifCorreId.isEmpty && s.presenceOk &&
    s.qosMon.all (·.valid)

/-- The usage threshold and the QoS monitoring information accompany their events. -/
@[req "REQ-29565-5.3.2.2.2-021" "REQ-29565-5.3.2.2.2-022"]
theorem EventsSubsc.valid_presence {s : EventsSubsc} (h : s.valid = true) :
    (.usageReport ∈ s.events → s.usgThres.isSome = true) ∧
      (.qosMonitoring ∈ s.events → s.qosMon.isSome = true) := by
  simp only [EventsSubsc.valid, EventsSubsc.presenceOk, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨_, ⟨⟨hq, _⟩, hu⟩⟩, _⟩ := h
  constructor
  · intro he
    rcases hu with h' | h'
    · rw [List.contains_iff_mem.mpr he] at h'
      cases h'
    · exact h'
  · intro he
    rcases hq with h' | h'
    · rw [List.contains_iff_mem.mpr he] at h'
      cases h'
    · exact h'

/-- `TemporalInValidity` (clause 6.2.6.2.9): the request does not apply in this interval. -/
structure TemporalInvalidity where
  startTime : Time
  stopTime : Time
  deriving DecidableEq, Repr

/-- The NF consumer's request applies outside the temporal invalidity interval. -/
@[req "REQ-29565-6.2.6.1-001"]
def inForce (inv : Option TemporalInvalidity) (now : Time) : Bool :=
  inv.all fun i => now < i.startTime || i.stopTime ≤ now

theorem not_inForce_inside {i : TemporalInvalidity} {now : Time} (h1 : i.startTime ≤ now)
    (h2 : now < i.stopTime) : inForce (some i) now = false := by
  simp [inForce, h1, h2]

/-- `SponsoringStatus`. -/
inductive SponsoringStatus where
  | enabled
  | disabled
  deriving DecidableEq, Repr

/-- `TscAppSessionContextData` (clause 6.2.6.2.2). -/
structure TscReq where
  ueIpAddr : Option UeIp := none
  ipDomain : Option String := none
  ueMac : Option String := none
  ueId : Option Gpsi := none
  externalGroupId : Option ExternalGroupId := none
  dnn : Option Dnn := none
  snssai : Option Snssai := none
  notifUri : String := ""
  appId : Option String := none
  flowInfo : List Nat := []
  enEthFlowInfo : List Nat := []
  ethFlowInfo : List String := []
  afId : String := ""
  tscQosReq : Option TscQosReq := none
  qosReference : Option String := none
  altQosReferences : List String := []
  altQosReqs : List String := []
  sponId : Option String := none
  aspId : Option String := none
  sponStatus : Option SponsoringStatus := none
  evSubsc : Option EventsSubsc := none
  tempInValidity : Option TemporalInvalidity := none
  suppFeat : Option FeatureSet := none
  deriving DecidableEq, Repr

/-- The request targets UEs that are not identified by their address ("GMEC"). -/
def TscReq.groupTargeted (r : TscReq) : Bool := r.ueId.isSome || r.externalGroupId.isSome

/-- The attributes of an individual QoS parameter set: when one is provided the QoS reference is
ignored. -/
def TscQosReq.individual (q : TscQosReq) : Bool :=
  q.reqGbrDl.isSome || q.reqGbrUl.isSome || q.reqMbrDl.isSome || q.reqMbrUl.isSome ||
  q.maxTscBurstSize.isSome || q.maxTscBurstSizeSmall.isSome || q.req5Gsdelay.isSome ||
  q.reqPer.isSome || q.priority.isSome

/-- The QoS reference that the TSCTSF takes into account: none when an individual QoS parameter
set or alternative requirements are provided. -/
@[req "REQ-29565-5.3.2.2.2-009" "REQ-29565-5.3.2.2.2-044"]
def TscReq.effectiveQosReference (r : TscReq) : Option String :=
  if r.tscQosReq.any (·.individual) || !r.altQosReqs.isEmpty then none else r.qosReference

theorem effectiveQosReference_individual {r : TscReq} {q : TscQosReq}
    (hq : r.tscQosReq = some q) (hi : q.individual = true) : r.effectiveQosReference = none := by
  simp [TscReq.effectiveQosReference, hq, hi]

/-- The alternative QoS is given either by references or by parameter sets, never both. -/
def TscReq.alternativesOk (r : TscReq) : Bool :=
  r.altQosReferences.isEmpty || r.altQosReqs.isEmpty

/-- An ordered list of alternative QoS references accompanies a QoS reference, a list of
alternative parameter sets accompanies an individual parameter set. -/
@[req "REQ-29565-5.3.2.2.2-015"]
def TscReq.alternativesMatch (r : TscReq) : Bool :=
  r.alternativesOk && (r.altQosReferences.isEmpty || r.qosReference.isSome) &&
  (r.altQosReqs.isEmpty || r.tscQosReq.any (·.individual))

/-- The UE is identified by its IP address or by its MAC address, or, with "GMEC", by its GPSI or
its group identifier. -/
@[req "REQ-29565-5.3.2.2.2-005" "REQ-29565-5.3.2.2.2-006" "REQ-29565-5.3.2.2.2-007"
  "REQ-29565-5.3.2.2.2-008"]
def TscReq.targetOk (r : TscReq) (gmec : Bool) : Bool :=
  if gmec && r.groupTargeted then
    (r.ueId.isSome != r.externalGroupId.isSome) && r.ueIpAddr.isNone && r.ueMac.isNone
  else
    !r.groupTargeted && (r.ueIpAddr.isSome != r.ueMac.isSome) &&
    (r.ueIpAddr.isNone || !r.flowInfo.isEmpty || r.appId.isSome) &&
    (r.ueMac.isNone || !r.ethFlowInfo.isEmpty || !r.enEthFlowInfo.isEmpty || r.appId.isSome) &&
    (r.enEthFlowInfo.isEmpty || r.ethFlowInfo.isEmpty)

theorem targetOk_gmec_no_address {r : TscReq} {g : Bool} (h : r.targetOk g = true)
    (hg : r.groupTargeted = true) : g = true ∧ r.ueIpAddr = none ∧ r.ueMac = none := by
  unfold TscReq.targetOk at h
  cases g
  · simp [hg] at h
  · simp only [hg, Bool.and_self, ite_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨rfl, h.1.2, h.2⟩

/-- `ipDomain` accompanies only an IPv4 address. -/
@[req "REQ-29565-6.2.6.2.2-001" "REQ-29565-5.3.2.2.2-013"]
def TscReq.ipDomainOk (r : TscReq) : Bool :=
  r.ipDomain.isNone || (match r.ueIpAddr with | some (.v4 _) => true | _ => false)

/-- Sponsored connectivity carries the application service provider identity and the sponsor. -/
@[req "REQ-29565-6.2.6.2.2-002"]
def TscReq.sponsorOk (r : TscReq) : Bool := r.sponId.isNone || r.aspId.isSome

/-- `suppFeat` is only present when features have to be negotiated. -/
@[req "REQ-29565-6.2.6.2.2-003"]
def tscSuppFeat (requested : Option FeatureSet) (supported : FeatureSet) : Option FeatureSet :=
  requested.map fun f => TS29500.negotiate f supported

/-- The DNN and the S-NSSAI are optional; the AF identifier is mandatory. -/
@[req "REQ-29565-5.3.2.2.2-003" "REQ-29565-5.3.2.2.2-004" "REQ-29565-5.3.2.2.2-010"
  "REQ-29565-5.3.2.2.2-011"]
def TscReq.afOk (r : TscReq) : Bool := !r.afId.isEmpty

/-- The notification URI for termination requests is mandatory, the S-NSSAI optional. -/
@[req "REQ-29565-5.3.2.2.2-012" "REQ-29565-5.3.2.2.2-045"]
def TscReq.notifOk (r : TscReq) : Bool := !r.notifUri.isEmpty

/-- A valid creation request. -/
def TscReq.valid (r : TscReq) (gmec : Bool) : Bool :=
  r.afOk && r.notifOk && r.targetOk gmec && r.alternativesOk && r.ipDomainOk && r.sponsorOk &&
    r.evSubsc.all (·.valid)

/-- `EventsSubscReqData` of a modification, inside a JSON Merge Patch: absent attributes are kept.
`qosMon` and `usgThres` are nullable, and `null` differs from absent. -/
structure EventsSubscRm where
  events : List TscEvent
  notifUri : Option String := none
  qosMon : Change QosMonInfo := .keep
  capTypes : Option (List String) := none
  usgThres : Change UsageThreshold := .keep
  notifCorreId : Option String := none
  deriving DecidableEq, Repr

/-- The information accompanying a modified subscription may be present for its event. -/
@[req "REQ-29565-6.2.6.2.5-001" "REQ-29565-6.2.6.2.5-002" "REQ-29565-6.2.6.2.5-003"]
def EventsSubscRm.presenceOk (s : EventsSubscRm) : Bool :=
  (s.qosMon.value.isNone || s.events.contains .qosMonitoring) &&
  (s.capTypes.isNone || s.events.contains .qosMonCapRepo) &&
  (s.usgThres.value.isNone || s.events.contains .usageReport)

/-- The simple data types of the API. -/
@[req "REQ-29565-6.2.6.3.2-001"]
def tscSimpleTypes : List String := []

end FiveGLean.TS29565
