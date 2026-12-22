/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Atsss.Session

/-!
# TS 23.501: access performance measurements (clause 5.32.5)

The Performance Measurement Function (PMF) in the UPF, the addressing of PMF
messages, measurements per QoS Flow, access reports, UE assistance and
suspension of duplication.
-/

namespace FiveGLean.TS23501.Atsss

open FiveGLean.Spec

/-- Measurement Assistance Information: PMF address and, per access, the UDP
ports or MAC addresses; a port per QoS Flow and access when per-flow
measurements apply. -/
@[req "REQ-23501-5.32.5.1-001" "REQ-23501-5.32.5.1-002" "REQ-23501-5.32.5.1-003"
  "REQ-23501-5.32.5.1-006"]
structure MeasurementInfo where
  pmfAddress : Nat
  /-- Port or MAC address for the default QoS Flow. -/
  defaultPort : Leg → Nat
  /-- QoS Flows that may be measured, with their ports per access. -/
  perFlow : List (Nat × (Leg → Nat)) := []
  accessReports : Bool := false
  uad : Bool := false

/-- Per-flow measurements need the UE capability and the SMF's decision. -/
@[req "REQ-23501-5.32.5.1-012" "REQ-23501-5.32.5.1-013"]
def perFlowApplies (ueCapability smfPolicy : Bool) : Bool := ueCapability && smfPolicy

/-- The QoS Flow a PMF message for flow `q` travels on: the flow itself only
when it is listed, otherwise the flow of the default QoS rule. -/
@[req "REQ-23501-5.32.5.1-019" "REQ-23501-5.32.5.1-020" "REQ-23501-5.32.5.1-021"
  "REQ-23501-5.32.5.1-022"]
def pmfFlow (i : MeasurementInfo) (defaultQfi q : Nat) : Nat :=
  if (i.perFlow.map (·.1)).contains q then q else defaultQfi

@[req "REQ-23501-5.32.5.1-004" "REQ-23501-5.32.5.1-005" "REQ-23501-5.32.5.1-007"
  "REQ-23501-5.32.5.1-008"]
theorem pmfFlow_unlisted (i d q) (h : (i.perFlow.map (·.1)).contains q = false) :
    pmfFlow i d q = d := by
  simp only [pmfFlow, h, Bool.false_eq_true, ite_false]

/-- The destination port of a PMF message for flow `q` over access `l`; the UPF
uses the same value as source port. -/
@[req "REQ-23501-5.32.5.1-034" "REQ-23501-5.32.5.1-035" "REQ-23501-5.32.5.1-038"
  "REQ-23501-5.32.5.1-039"]
def pmfPort (i : MeasurementInfo) (q : Nat) (l : Leg) : Nat :=
  match i.perFlow.lookup q with
  | some p => p l
  | none => i.defaultPort l

/-- MAC PMF addresses follow the same selection. -/
@[req "REQ-23501-5.32.5.1-041" "REQ-23501-5.32.5.1-042"]
abbrev pmfMac := pmfPort

/-- The source of a UE PMF message: the MA PDU Session address and a port chosen
once for the lifetime of the session, which the UE reports to the UPF. -/
@[req "REQ-23501-5.32.5.1-033" "REQ-23501-5.32.5.1-036" "REQ-23501-5.32.5.1-037"
  "REQ-23501-5.32.5.1-040"]
structure UeSource where
  address : Nat
  port : Nat
  deriving DecidableEq, Repr

/-- The UE also reports its MAC address for Ethernet sessions. -/
@[req "REQ-23501-5.32.5.1-043"]
def registerUe (learnt : List UeSource) (u : UeSource) : List UeSource := u :: learnt

/-- The UPF allocates a distinct port per QoS Flow and access. -/
@[req "REQ-23501-5.32.5.1-025"]
def allocatePorts (base : Nat) (flows : List Nat) : List (Nat × (Leg → Nat)) :=
  flows.zipIdx.map fun (q, k) =>
    (q, fun l => base + 2 * k + if l = .threeGpp then 0 else 1)

theorem allocatePorts_flows (base flows) : (allocatePorts base flows).map (·.1) = flows := by
  simp only [allocatePorts, List.map_map]
  exact List.zipIdx_map_fst 0 flows

/-- Rules for a listed flow carry packet filters with its port or MAC, so that
both ends can route PMF messages onto it. -/
@[req "REQ-23501-5.32.5.1-009" "REQ-23501-5.32.5.1-014" "REQ-23501-5.32.5.1-015"
  "REQ-23501-5.32.5.1-024"]
def flowFilters (i : MeasurementInfo) : List (Nat × Nat × Nat) :=
  i.perFlow.map fun (q, p) => (q, p .threeGpp, p .non3Gpp)

/-- RTT and packet loss are estimated for an SDF on either its target flow or
the default flow; a listed flow may be measured, answered and reused. -/
@[req "REQ-23501-5.32.5.1-010" "REQ-23501-5.32.5.1-011" "REQ-23501-5.32.5.1-016"
  "REQ-23501-5.32.5.1-017"]
def measurable (i : MeasurementInfo) (q : Nat) : Bool := (i.perFlow.map (·.1)).contains q

/-- The SMF may update the flow list, and a measurement of one flow may be
reused for another. -/
@[req "REQ-23501-5.32.5.1-018" "REQ-23501-5.32.5.1-023"]
def MeasurementInfo.updateFlows (i : MeasurementInfo) (f : List (Nat × (Leg → Nat))) :
    MeasurementInfo := { i with perFlow := f }

/-- PMF-UAD is sent only with the UE-assistance indicator. -/
@[req "REQ-23501-5.32.5.1-026"]
def maySendUad (ueAssistanceIndicator : Bool) : Bool := ueAssistanceIndicator

/-- The kinds of PMF messages and the flows they may use. -/
inductive PmfKind where
  | access
  | performance
  deriving DecidableEq, Repr

@[req "REQ-23501-5.32.5.1-027" "REQ-23501-5.32.5.1-028" "REQ-23501-5.32.5.1-032"]
def pmfMessageFlow (i : MeasurementInfo) (defaultQfi target : Nat) : PmfKind → Nat
  | .access => defaultQfi
  | .performance => pmfFlow i defaultQfi target

/-- ATSSS rules and MAR rules are not applied to PMF messages. -/
@[req "REQ-23501-5.32.5.1-029"]
def rulesApplyTo (pmf : Bool) : Bool := !pmf

/-- With only MPTCP or MPQUIC, RTT and loss come from those layers, not PMF; the
network may still ask for access reports. -/
@[req "REQ-23501-5.32.5.1-030" "REQ-23501-5.32.5.1-031"]
def usesPmfRtt (atsssLl : Bool) : Bool := atsssLl

/-- PMF messages are not sent on an access without user plane, or after the SMF
said to stop. -/
@[req "REQ-23501-5.32.5.2-001" "REQ-23501-5.32.5.2-005"]
def upfSendsOn (upAvailable stopped : Bool) : Bool := upAvailable && !stopped

/-- A loss threshold in a rule may lead to PLR estimation on both accesses, for
the target or the default flow. -/
@[req "REQ-23501-5.32.5.2-002" "REQ-23501-5.32.5.2-003" "REQ-23501-5.32.5.2-004"]
def measuresPlr (lossThreshold : Option Nat) : Bool := lossThreshold.isSome

/-- A PMF Access Report and its acknowledgement. -/
structure AccessReport where
  leg : Leg
  available : Bool
  deriving DecidableEq, Repr

/-- The UE reports a change of availability when the network asked for it; the
UPF acknowledges. -/
@[req "REQ-23501-5.32.5.3-001" "REQ-23501-5.32.5.3-002" "REQ-23501-5.32.5.3-003"
  "REQ-23501-5.32.5.3-004"]
def reportAvailability (i : MeasurementInfo) (leg : Leg) (old new : Bool) : Option AccessReport :=
  if i.accessReports && old != new then some ⟨leg, new⟩ else none

theorem report_requires_request (i l o n r) (h : reportAvailability i l o n = some r) :
    i.accessReports = true ∧ r.available = n := by
  unfold reportAvailability at h
  split at h
  · rename_i c
    cases h
    simp only [Bool.and_eq_true] at c
    exact ⟨c.1, rfl⟩
  · cases h

@[req "REQ-23501-5.32.5.3-005"]
def acknowledge (r : AccessReport) : AccessReport := r

/-! ## Clause 5.32.5.5: UE assistance -/

/-- Uplink split chosen by the UE, percentage over 3GPP access. -/
structure Split where
  threeGpp : Fin 101
  deriving DecidableEq, Repr

def Split.non3Gpp (s : Split) : Nat := 100 - s.threeGpp.val

theorem Split.total (s : Split) : s.threeGpp.val + s.non3Gpp = 100 := by
  have := s.threeGpp.isLt
  unfold Split.non3Gpp
  omega

/-- The downlink split for traffic allowed to use UE assistance; a PMF-UAD
carries the UE's percentages, a PMF-UAT ends it. -/
@[req "REQ-23501-5.32.5.5-001" "REQ-23501-5.32.5.5-002" "REQ-23501-5.32.5.5-003"
  "REQ-23501-5.32.5.5-004"]
def effectiveSplit (ruleSplit : Split) (uad : Option Split) (allowsAssistance terminated : Bool) :
    Split :=
  if allowsAssistance && !terminated then uad.getD ruleSplit else ruleSplit

theorem effectiveSplit_terminated (r u a) : effectiveSplit r u a true = r := by
  simp [effectiveSplit]

theorem effectiveSplit_not_allowed (r u t) : effectiveSplit r u false t = r := by
  simp [effectiveSplit]

/-! ## Clause 5.32.5.6: suspension of duplication -/

inductive TrafficKind where
  | gbr
  | nonGbr
  deriving DecidableEq, Repr

/-- The kinds whose duplication the UPF has suspended. -/
@[req "REQ-23501-5.32.5.6-001" "REQ-23501-5.32.5.6-002"]
def suspend (s : List TrafficKind) : Option TrafficKind → List TrafficKind
  | some k => k :: s
  | none => [.gbr, .nonGbr]

@[req "REQ-23501-5.32.5.6-003" "REQ-23501-5.32.5.6-004"]
def resume (s : List TrafficKind) : Option TrafficKind → List TrafficKind
  | some k => s.filter (· != k)
  | none => []

def duplicates (s : List TrafficKind) (k : TrafficKind) : Bool := !s.contains k

theorem suspended_not_duplicated (s k) : duplicates (suspend s (some k)) k = false := by
  simp [duplicates, suspend]

theorem resumed_duplicates (s k) : duplicates (resume s (some k)) k = true := by
  simp [duplicates, resume]

end FiveGLean.TS23501.Atsss
