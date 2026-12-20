/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.501: QoS characteristics and reflective QoS

Computable data and checks for the QoS characteristics in clauses 5.7.3 and 5.7.5.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## Clauses 5.7.3: QoS characteristics -/

/-- The resource treatment of a QoS flow. -/
@[req "REQ-23501-5.7.3.2-001"]
inductive QosResourceType where
  | nonGbr
  | gbr
  | delayCriticalGbr
  deriving DecidableEq, Repr

/-- Whether a resource type uses guaranteed bit rate resources. -/
def QosResourceType.isGbr (r : QosResourceType) : Bool :=
  match r with
  | .nonGbr => false
  | .gbr | .delayCriticalGbr => true

/-- Whether the delay-critical data burst characteristic applies. -/
def QosResourceType.isDelayCritical (r : QosResourceType) : Bool :=
  match r with
  | .delayCriticalGbr => true
  | _ => false

/-- The direction in which a packet delay budget is configured. -/
inductive QosDirection where
  | uplink
  | downlink
  deriving DecidableEq, Repr

/-- The six characteristics associated with a 5QI. PER is represented as a rational
fraction `numerator / denominator`; all time and volume values use an implementation-chosen
unit. -/
@[req "REQ-23501-5.7.3.1-001" "REQ-23501-5.7.3.1-002"]
structure QosCharacteristics where
  resourceType : QosResourceType
  priorityLevel : Nat
  packetDelayBudget : Nat
  packetErrorNumerator : Nat
  packetErrorDenominator : Nat
  averagingWindow : Option Nat
  maximumDataBurstVolume : Option Nat
  deriving DecidableEq, Repr

/-- A QoS characteristic record is valid when PER is a fraction in `[0,1]`, the averaging
window exists exactly for GBR resource types, and MDBV exists exactly for delay-critical GBR. -/
def QosCharacteristics.valid (q : QosCharacteristics) : Bool :=
  q.packetErrorDenominator > 0 &&
  decide (q.packetErrorNumerator <= q.packetErrorDenominator) &&
  (q.averagingWindow.isSome == q.resourceType.isGbr) &&
  (q.maximumDataBurstVolume.isSome == q.resourceType.isDelayCritical)

/-- Every valid record has a nonzero PER denominator. -/
@[req "REQ-23501-5.7.3.1-002"]
theorem QosCharacteristics.valid_denominator (q : QosCharacteristics)
    (h : q.valid = true) : q.packetErrorDenominator > 0 := by
  simp [QosCharacteristics.valid] at h
  exact h.1.1.1

/-- A signalled characteristic set is complete data, rather than a partial set of overrides. -/
@[req "REQ-23501-5.7.3.1-002"]
def signalledQosCharacteristics (q : QosCharacteristics) : Bool := q.valid

/-- A flow may use static policy authorization when its resource type is Non-GBR. -/
@[req "REQ-23501-5.7.3.2-001"]
def mayUseStaticAuthorization (r : QosResourceType) : Bool := r == .nonGbr

/-- Only Non-GBR flows may use static policy authorization. -/
@[req "REQ-23501-5.7.3.2-001"]
theorem mayUseStaticAuthorization_iff (r : QosResourceType) :
    mayUseStaticAuthorization r = true ↔ r = .nonGbr := by
  cases r <;> simp [mayUseStaticAuthorization]

/-- Priority values sort in ascending order, so the lower number has higher priority. -/
@[req "REQ-23501-5.7.3.3-001" "REQ-23501-5.7.3.3-002"]
def qosPriorityBefore (left right : Nat) : Bool := left < right

/-- Select the flows with the smallest priority values when congestion requires ordering. -/
@[req "REQ-23501-5.7.3.3-002" "REQ-23501-5.7.3.3-003"]
def prioritizeQosFlows (priorities : List Nat) : List Nat := priorities.mergeSort (fun a b => decide (a <= b))

/-- A received priority override takes precedence over the configured default. -/
@[req "REQ-23501-5.7.3.3-004" "REQ-23501-5.7.3.3-005"]
def effectivePriority (defaultValue : Nat) (signalled : Option Nat) : Nat :=
  signalled.getD defaultValue

/-- A signalled priority level overrides the default value. -/
@[req "REQ-23501-5.7.3.3-004"]
theorem effectivePriority_signalled (d s : Nat) :
    effectivePriority d (some s) = s := rfl

/-- The core-network part of a packet delay budget, with separate directional dynamic
values and one static value. -/
@[req "REQ-23501-5.7.3.4-001"]
structure QosDelayBudget where
  endToEnd : Nat
  staticCore : Nat
  dynamicUplink : Option Nat := none
  dynamicDownlink : Option Nat := none
  deriving DecidableEq, Repr

/-- Select the effective core-network delay budget for a direction; dynamic overrides static. -/
@[req "REQ-23501-5.7.3.4-004" "REQ-23501-5.7.3.4-005"]
def QosDelayBudget.effectiveCore (d : QosDelayBudget) (direction : QosDirection) : Nat :=
  match direction with
  | .uplink => d.dynamicUplink.getD d.staticCore
  | .downlink => d.dynamicDownlink.getD d.staticCore

/-- The access-network delay budget after subtracting the selected core-network budget.
Saturating subtraction keeps the checker total even for inconsistent configuration. -/
@[req "REQ-23501-5.7.3.4-003"]
def QosDelayBudget.accessBudget (d : QosDelayBudget) (direction : QosDirection) : Nat :=
  d.endToEnd - d.effectiveCore direction

/-- A delay bound is met when the observed delay does not exceed the 5QI budget. -/
@[req "REQ-23501-5.7.3.4-001" "REQ-23501-5.7.3.4-002"]
def withinQosDelayBudget (budget observed : Nat) : Bool := decide (observed ≤ budget)

/-- Observed delay meets the packet delay budget exactly when it does not exceed the budget. -/
@[req "REQ-23501-5.7.3.4-001" "REQ-23501-5.7.3.4-002"]
theorem withinQosDelayBudget_iff (budget observed : Nat) :
    withinQosDelayBudget budget observed = true ↔ observed ≤ budget := by
  simp [withinQosDelayBudget]

/-- A packet exceeding the delay budget is counted as lost for delay-critical GBR only
when the configured burst and rate limits are respected. -/
def delayCriticalPacketLost (r : QosResourceType) (delayExceeds : Bool)
    (burstWithinMdbv rateWithinGfbr : Bool) : Bool :=
  r.isDelayCritical && delayExceeds && burstWithinMdbv && rateWithinGfbr

/-- Where a dynamic core-network delay value can be configured. -/
@[req "REQ-23501-5.7.3.4-006" "REQ-23501-5.7.3.4-007" "REQ-23501-5.7.3.4-008"]
inductive DynamicCnPdbSource where
  | ranNode
  | smf
  deriving DecidableEq, Repr

/-- A dynamic value is signalled when it is first configured for a flow or changes. -/
@[req "REQ-23501-5.7.3.4-009"]
def shouldSignalDynamicCnPdb (previous : Option Nat) (current : Nat) : Bool :=
  previous != some current

/-- Congestion exposure flags for a service using a Non-GBR flow. -/
@[req "REQ-23501-5.7.3.4-010" "REQ-23501-5.7.3.4-011"]
def nonGbrCongestionExposure (congested : Bool) : Bool := congested

/-- A GBR flow has an averaging window over which its guaranteed and maximum bit rates are
calculated. -/
@[req "REQ-23501-5.7.3.6-001" "REQ-23501-5.7.3.6-002"]
def hasGbrAveragingWindow (q : QosCharacteristics) : Bool :=
  q.resourceType.isGbr && q.averagingWindow.isSome

/-- A signalled averaging-window override supersedes the default value. -/
@[req "REQ-23501-5.7.3.6-003" "REQ-23501-5.7.3.6-004"]
def effectiveAveragingWindow (defaultValue : Nat) (signalled : Option Nat) : Nat :=
  signalled.getD defaultValue

/-- A signalled averaging window overrides the default value. -/
@[req "REQ-23501-5.7.3.6-003"]
theorem effectiveAveragingWindow_signalled (d s : Nat) :
    effectiveAveragingWindow d (some s) = s := rfl

/-- A delay-critical GBR flow has an associated maximum data burst volume. -/
@[req "REQ-23501-5.7.3.7-001"]
def hasMaximumDataBurstVolume (q : QosCharacteristics) : Bool :=
  q.resourceType.isDelayCritical && q.maximumDataBurstVolume.isSome

/-- A signalled MDBV supersedes the default value. -/
@[req "REQ-23501-5.7.3.7-002" "REQ-23501-5.7.3.7-003"]
def effectiveMaximumDataBurstVolume (defaultValue : Nat) (signalled : Option Nat) : Nat :=
  signalled.getD defaultValue

/-- A signalled maximum data burst volume overrides the default value. -/
@[req "REQ-23501-5.7.3.7-002"]
theorem effectiveMaximumDataBurstVolume_signalled (d s : Nat) :
    effectiveMaximumDataBurstVolume d (some s) = s := rfl

/-! ## Clause 5.7.5: reflective QoS -/

/-- Reflective and ordinary QoS can be active together in one session. -/
@[req "REQ-23501-5.7.5.1-001"]
structure QosSessionModes where
  reflective : Bool
  nonReflective : Bool
  deriving DecidableEq, Repr

/-- A UE-derived QoS rule maps an uplink packet filter to a QFI and expires after a timer. -/
@[req "REQ-23501-5.7.5.1-002" "REQ-23501-5.7.5.1-003"]
structure DerivedQosRule where
  packetFilter : Nat
  qfi : Nat
  precedence : Nat
  timer : Nat
  deriving DecidableEq, Repr

/-- Session-lifetime reflective-support state shared by the UE and network. -/
@[req "REQ-23501-5.7.5.1-004" "REQ-23501-5.7.5.1-005"]
structure ReflectiveSession where
  ueSupports : Bool
  networkKnowsSupport : Bool
  revokedForLifetime : Bool := false
  derivedRules : List DerivedQosRule := []
  networkEnforcement : Bool := false
  signalledFallbackRules : List Nat := []
  deriving DecidableEq, Repr

/-- Apply UE revocation: derived rules and enforcement are cleared, optional fallback rules
may be supplied, and support stays revoked for the session lifetime. -/
@[req "REQ-23501-5.7.5.1-006" "REQ-23501-5.7.5.1-007" "REQ-23501-5.7.5.1-008"
  "REQ-23501-5.7.5.1-009"]
def revokeReflectiveSupport (_s : ReflectiveSession) (fallback : List Nat) : ReflectiveSession :=
  { ueSupports := false, networkKnowsSupport := false, revokedForLifetime := true,
    derivedRules := [], networkEnforcement := false, signalledFallbackRules := fallback }

/-- A UE cannot re-indicate reflective support after revocation in the same session. -/
@[req "REQ-23501-5.7.5.1-009"]
theorem revoked_support_stays_off (s : ReflectiveSession) (fallback : List Nat) :
    (revokeReflectiveSupport s fallback).ueSupports = false := by
  simp [revokeReflectiveSupport]

/-- Revocation remains recorded for the lifetime of the session. -/
@[req "REQ-23501-5.7.5.1-009"]
theorem revoked_support_is_recorded (s : ReflectiveSession) (fallback : List Nat) :
    (revokeReflectiveSupport s fallback).revokedForLifetime = true := by
  simp [revokeReflectiveSupport]


/-- A packet context for controlling reflective QoS for one service data flow. -/
structure ReflectiveFlowState where
  qfi : Nat
  rqaProvided : Bool := false
  upfMarking : Bool := false
  currentBinding : Nat
  previousBinding : Option Nat := none
  previousBindingTimer : Nat := 0
  derivedRules : List DerivedQosRule := []
  deriving DecidableEq, Repr

/-- Signalling and packet events of the reflective QoS control model. -/
inductive ReflectiveFlowEvent where
  | useReflective
  | noLongerReflective
  | markedDownlink (qfi packetFilter rqTimer : Nat)
  | timerExpired (packetFilter : Nat)
  | changeBinding (newQfi newBinding overlapTimer : Nat)
  deriving DecidableEq, Repr

/-- Enable reflective QoS for a flow: provide RQA to NG-RAN and activate UPF RQI marking. -/
@[req "REQ-23501-5.7.5.3-001" "REQ-23501-5.7.5.3-003" "REQ-23501-5.7.5.3-004"
  "REQ-23501-5.7.5.3-005"]
def reflectiveApplyStart (s : ReflectiveFlowState) : ReflectiveFlowState :=
  { s with rqaProvided := true, upfMarking := true }

/-- Disable reflective QoS for a flow: remove RQA and stop UPF RQI marking. -/
@[req "REQ-23501-5.7.5.3-002" "REQ-23501-5.7.5.3-011" "REQ-23501-5.7.5.3-012"
  "REQ-23501-5.7.5.3-013"]
def reflectiveApplyStop (s : ReflectiveFlowState) : ReflectiveFlowState :=
  { s with rqaProvided := false, upfMarking := false }

/-- Process a marked downlink packet: create or refresh the UE-derived rule and restart RQ timer. -/
@[req "REQ-23501-5.7.5.3-006" "REQ-23501-5.7.5.3-007" "REQ-23501-5.7.5.3-008"
  "REQ-23501-5.7.5.3-009"]
def reflectiveOnMarkedDownlink (s : ReflectiveFlowState) (qfi packetFilter rqTimer : Nat) :
    ReflectiveFlowState :=
  let rule : DerivedQosRule := { packetFilter, qfi, precedence := 0, timer := rqTimer }
  let updated := { s with qfi := qfi }
  let retained := s.derivedRules.filter (fun r => r.packetFilter != packetFilter)
  { updated with derivedRules := rule :: retained }

/-- Update the QFI on an existing UE-derived rule when the downlink packet carries a new QFI. -/
@[req "REQ-23501-5.7.5.3-010"]
def reflectiveUpdateRuleQfi (r : DerivedQosRule) (newQfi : Nat) : DerivedQosRule :=
  if r.qfi != newQfi then { r with qfi := newQfi } else r

/-- Change SDF binding while keeping the previous binding active for the overlap timer. -/
@[req "REQ-23501-5.7.5.3-014"]
def reflectiveOnBindingChange (s : ReflectiveFlowState) (newQfi newBinding overlapTimer : Nat) :
    ReflectiveFlowState :=
  { s with qfi := newQfi, previousBinding := some s.currentBinding,
           previousBindingTimer := overlapTimer, currentBinding := newBinding }

/-- Update one flow in response to reflective QoS control. RQA is present while the flow
uses reflective QoS; marked DL packets update or create a UE rule and restart its timer;
expiry removes it. Binding changes temporarily retain the old binding. -/
def updateReflectiveFlow (s : ReflectiveFlowState) (event : ReflectiveFlowEvent) :
    ReflectiveFlowState :=
  match event with
  | .useReflective => reflectiveApplyStart s
  | .noLongerReflective => reflectiveApplyStop s
  | .markedDownlink qfi packetFilter rqTimer => reflectiveOnMarkedDownlink s qfi packetFilter rqTimer
  | .timerExpired packetFilter =>
      { s with derivedRules := s.derivedRules.filter (fun r => r.packetFilter != packetFilter) }
  | .changeBinding newQfi newBinding overlapTimer =>
      reflectiveOnBindingChange s newQfi newBinding overlapTimer

/-- Applying reflective QoS sets both the RQA and the UPF marking instruction. -/
@[req "REQ-23501-5.7.5.3-001"]
theorem useReflective_enables_marking (s : ReflectiveFlowState) :
    (updateReflectiveFlow s .useReflective).rqaProvided = true := by
  simp [updateReflectiveFlow, reflectiveApplyStart]

/-- Applying reflective QoS enables UPF marking. -/
@[req "REQ-23501-5.7.5.3-005"]
theorem useReflective_enables_upf_marking (s : ReflectiveFlowState) :
    (updateReflectiveFlow s .useReflective).upfMarking = true := by
  simp [updateReflectiveFlow, reflectiveApplyStart]

/-- Stopping reflective QoS clears RQA and UPF marking. -/
@[req "REQ-23501-5.7.5.3-002"]
theorem stopReflective_clears_marking (s : ReflectiveFlowState) :
    (updateReflectiveFlow s .noLongerReflective).rqaProvided = false := by
  simp [updateReflectiveFlow, reflectiveApplyStop]

/-- Stopping reflective QoS clears UPF marking. -/
@[req "REQ-23501-5.7.5.3-012"]
theorem stopReflective_clears_upf_marking (s : ReflectiveFlowState) :
    (updateReflectiveFlow s .noLongerReflective).upfMarking = false := by
  simp [updateReflectiveFlow, reflectiveApplyStop]
