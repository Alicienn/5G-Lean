/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Disaster

/-!
# TS 23.501: Personal IoT Networks, QoS monitoring, AI/ML assistance and
subscription based routing (clauses 5.44 to 5.48)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.44: Personal IoT Networks -/

/-- A PEGC is a UE with PIN subscription that registers; each PIN has its own
(DNN, S-NSSAI) combination and the PEGC may serve several PINs. -/
@[req "REQ-23501-5.44.1-001" "REQ-23501-5.44.1-002" "REQ-23501-5.44.1-003"
  "REQ-23501-5.44.1-004"]
structure Pegc where
  id : Nat
  pins : List (Nat × (Nat × Nat))
  deriving DecidableEq, Repr

/-- An AF for PIN manages the PIN at application layer and reaches 5GC through
the NEF. -/
@[req "REQ-23501-5.44.1-005" "REQ-23501-5.44.1-006"]
def afViaNef (requestsCore : Bool) : Option String := if requestsCore then some "NEF" else none

/-- Sessions may be shared by PINs not needing isolation; isolated PINs use
different combinations. -/
@[req "REQ-23501-5.44.3.1-001" "REQ-23501-5.44.3.1-002" "REQ-23501-5.44.3.1-003"
  "REQ-23501-5.44.3.1-004"]
def mayShareSession (isolationRequired : Bool) (a b : Nat × Nat) : Bool := !isolationRequired && a == b

@[req "REQ-23501-5.44.3.1-005"]
def validCombinations (p : Pegc) (isolated : Bool) : Bool :=
  !isolated || (p.pins.map (·.2)).Nodup

/-- Sessions of one PIN from different PEGCs at one UPF are switched locally. -/
@[req "REQ-23501-5.44.3.1-006" "REQ-23501-5.44.3.2-001" "REQ-23501-5.44.3.2-002"]
def localSwitchForPin (upfs : List Nat) : Bool := upfs.all (· == upfs.headD 0)

/-- N3QAI may be given per flow so the PEGC reserves non-3GPP resources. -/
@[req "REQ-23501-5.44.3.3-001" "REQ-23501-5.44.3.3-002"]
def n3qai (provided : Bool) (dnnSnssai : Nat) (table : List (Nat × Nat)) : Option Nat :=
  if provided then table.lookup dnnSnssai else none

/-- The non-3GPP delay budget is added to the dynamic CN PDB, again after the
dynamic value changes. -/
@[req "REQ-23501-5.44.3.4-001" "REQ-23501-5.44.3.4-002" "REQ-23501-5.44.3.4-003"
  "REQ-23501-5.44.3.4-004"]
def cnPdbWithNon3Gpp (dynamicCnPdb : Nat) (non3GppBudget : Option Nat) : Nat :=
  dynamicCnPdb + non3GppBudget.getD 0

@[req "REQ-23501-5.44.3.4-005"]
theorem cnPdbWithNon3Gpp_reapplied (d b) : cnPdbWithNon3Gpp d (some b) = d + b := rfl

/-- Several PEGCs of a PIN form a group managed like a 5G VN group, listed with an
External Group ID for URSP guidance and QoS requests. -/
@[req "REQ-23501-5.44.4-001" "REQ-23501-5.44.4-002"]
structure PinGroup where
  externalGroupId : Nat
  pegcs : List Nat
  deriving DecidableEq, Repr

/-! ## Clause 5.45: QoS monitoring -/

/-- The monitoring parameters of AF requests and PCC policy. -/
@[req "REQ-23501-5.45.1-001" "REQ-23501-5.45.1-002" "REQ-23501-5.45.1-003"
  "REQ-23501-5.45.1-004"]
inductive Monitored where
  | packetDelay
  | congestion
  | dataRate
  | delayVariation
  | roundTripAcrossFlows
  | availableBitrate
  deriving DecidableEq, Repr

@[req "REQ-23501-5.45.1-005" "REQ-23501-5.45.1-006" "REQ-23501-5.45.1-007"
  "REQ-23501-5.45.1-012"]
def policyParameters : List Monitored := [.packetDelay, .congestion, .dataRate, .availableBitrate]

/-- A QoS requirement such as round trip latency may also trigger monitoring; the
PCF builds the policy from the AF request or local reasons and the SMF may have
NG-RAN measure. -/
@[req "REQ-23501-5.45.1-008" "REQ-23501-5.45.1-009" "REQ-23501-5.45.1-010"
  "REQ-23501-5.45.1-011"]
def triggersMonitoring (afRequest latencyRequirement pcfLocal : Bool) : Bool :=
  afRequest || latencyRequirement || pcfLocal

@[req "REQ-23501-5.45.1-013" "REQ-23501-5.45.1-014" "REQ-23501-5.45.1-015"
  "REQ-23501-5.45.1-016"]
def monitoredInRan (p : List Monitored) : List Monitored :=
  p.filter fun m => m = .packetDelay || m = .congestion || m = .availableBitrate

/-- The AMF tells the SMF whether every NG-RAN node of an area supports a
monitoring feature, and the SMF informs the PCF of changes. -/
@[req "REQ-23501-5.45.1-017" "REQ-23501-5.45.1-018" "REQ-23501-5.45.1-019"]
def areaSupports (nodes : List Bool) : Bool := nodes.all id

theorem areaSupports_each (n) (h : areaSupports n = true) (x) (hx : x ∈ n) : x = true := by
  unfold areaSupports at h
  rw [List.all_eq_true] at h
  exact h x hx

/-- The PCF derives delay variation and cross flow round trip delay from delay
results. -/
@[req "REQ-23501-5.45.2-001"]
def crossFlowRoundTrip (ulDelay dlDelay : Nat) : Nat := ulDelay + dlDelay

/-- Congestion percentages come from NG-RAN to the UPF, which exposes them; for
one flow either L4S marking or congestion monitoring is requested. -/
@[req "REQ-23501-5.45.3-001" "REQ-23501-5.45.3-002" "REQ-23501-5.45.3-003"
  "REQ-23501-5.45.4-001"]
def exclusiveCongestionRequest (l4sMarking congestionMonitoring : Bool) : Bool :=
  !(l4sMarking && congestionMonitoring)

/-- Available bitrate is reported only on change, both directions when both have
thresholds, and after handover by a supporting target. -/
@[req "REQ-23501-5.45.6-001" "REQ-23501-5.45.6-002"]
def report (thresholdUl thresholdDl : Bool) (last now : Nat × Nat) :
    Option (Option Nat × Option Nat) :=
  if last = now then none
  else if thresholdUl && thresholdDl then some (some now.1, some now.2)
  else some (if last.1 ≠ now.1 then some now.1 else none,
    if last.2 ≠ now.2 then some now.2 else none)

theorem report_only_on_change (a b n) : report a b n n = none := by simp [report]

theorem report_both (l n) (h : l ≠ n) : report true true l n = some (some n.1, some n.2) := by
  simp [report, h]

@[req "REQ-23501-5.45.6-003" "REQ-23501-5.45.6-004"]
def monitorAfterHandover (targetSupports configured : Bool) : Bool := targetSupports && configured

/-! ## Clause 5.46: assistance to AI/ML operations -/

/-- Events and requests the AF may use, after authorization. -/
@[req "REQ-23501-5.46.1-001" "REQ-23501-5.46.1-002" "REQ-23501-5.46.1-003"
  "REQ-23501-5.46.1-015"]
inductive AimlAssistance where
  | sessionInactivityTime
  | trafficVolume
  | plannedDataTransfer
  | qosForList
  | qosMonitoring
  | analytics
  | expectedUeBehaviour
  | memberSelection
  deriving DecidableEq, Repr

@[req "REQ-23501-5.46.1-004" "REQ-23501-5.46.1-007" "REQ-23501-5.46.1-008"
  "REQ-23501-5.46.1-009"]
def request (authorised : Bool) (a : AimlAssistance) : Option AimlAssistance :=
  if authorised then some a else none

@[req "REQ-23501-5.46.1-012" "REQ-23501-5.46.1-013" "REQ-23501-5.46.1-014"]
def analyticsFor (a : AimlAssistance) : Bool := a == .analytics || a == .expectedUeBehaviour

/-- The AF's member list comes from the NEF's candidates or its own choice, and
QoS follows list updates. -/
@[req "REQ-23501-5.46.1-005" "REQ-23501-5.46.1-006" "REQ-23501-5.46.1-010"
  "REQ-23501-5.46.1-011"]
def updateQos (old new : List Nat) : List Nat × List Nat :=
  (old.filter (!new.contains ·), new.filter (!old.contains ·))

theorem updateQos_release (o n x) (h : x ∈ (updateQos o n).1) : x ∈ o ∧ x ∉ n := by
  simp only [updateQos, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h

/-- The NEF's Member UE selection assistance: candidates among the targets that
pass the filtering criteria, with counts of the excluded. -/
@[req "REQ-23501-5.46.2-001" "REQ-23501-5.46.2-002" "REQ-23501-5.46.2-003"
  "REQ-23501-5.46.2-004"]
def candidates (targets : List Nat) (criteria : List (Nat → Bool)) : List Nat :=
  targets.filter fun u => criteria.all fun c => c u

@[req "REQ-23501-5.46.2-005" "REQ-23501-5.46.2-006" "REQ-23501-5.46.2-007"]
def excludedCounts (targets : List Nat) (criteria : List (Nat → Bool)) : List Nat :=
  criteria.map fun c => (targets.filter fun u => !c u).length

theorem candidates_pass (t cs u) (h : u ∈ candidates t cs) : u ∈ t ∧ ∀ c ∈ cs, c u = true := by
  simp only [candidates, List.mem_filter, List.all_eq_true] at h
  exact h

/-! ## Clause 5.48: subscription based routing to a target core network -/

/-- Routing applies to all of a UE's signalling and traffic, or only to sessions
for some DNNs, slices, SUPI ranges or subscriptions. -/
@[req "REQ-23501-5.48.1-001"]
def routeToTarget (allTraffic : Bool) (dnns : List Nat) (dnn : Nat) : Bool :=
  allTraffic || dnns.contains dnn

end FiveGLean.TS23501.Operations
