/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Mro

/-!
# TS 36.300 clauses 22.4.1, 22.4.3 and 22.4.4: load balancing, RACH optimisation and energy
saving
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Load reporting (22.4.1.2) -/

inductive Rat where | eutran | utran | geran | ehrpd | nr
  deriving DecidableEq, Repr

/-- The cell capacity class maps the capacities of cells of different RATs on one scale. -/
structure CellCapacity where
  rat : Rat
  capacityClass : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.1.2.1-001" "REQ-36300-22.4.1.2.2-001"]
def relativeCapacity (c : CellCapacity) : Nat := c.capacityClass

theorem same_scale (a b : CellCapacity) (h : a.capacityClass = b.capacityClass) :
    relativeCapacity a = relativeCapacity b := h

/-- Load information goes in its own procedure, not with active mode mobility, used rarely and
with lower priority than UE signalling. -/
structure LoadProcedure where
  dedicated : Bool := true
  priority : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.1.2.2-002"]
def loadReportingProcedure (ueSignallingPriority : Nat) : LoadProcedure :=
  { priority := ueSignallingPriority + 1 }

theorem load_below_ue_signalling (p : Nat) : p < (loadReportingProcedure p).priority := by
  simp [loadReportingProcedure]

/-- Load related information of an NR cell (EN-DC) and of inter-system balancing. -/
inductive LoadItem where
  | radioResourceUsage | tnlCapacity | capacityClass | capacityValue | rrcConnections
  | activeUes | radioResourceStatus
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.1.2.3-001" "REQ-36300-22.4.1.2.3-002" "REQ-36300-22.4.1.2.3-003"
  "REQ-36300-22.4.1.2.3-004"]
def enDcLoadItems : List LoadItem :=
  [.radioResourceUsage, .tnlCapacity, .capacityClass, .capacityValue]

@[req "REQ-36300-22.4.1.2.3-005"]
def availableCapacity (offered used : Nat) : Nat := offered - used

@[req "REQ-36300-22.4.1.2.4-001" "REQ-36300-22.4.1.2.4-002" "REQ-36300-22.4.1.2.4-003"
  "REQ-36300-22.4.1.2.4-004"]
def interSystemLoadItems : List LoadItem :=
  [.capacityClass, .capacityValue, .rrcConnections]

@[req "REQ-36300-22.4.1.2.4-005" "REQ-36300-22.4.1.2.4-006"]
def interSystemActivityItems : List LoadItem := [.activeUes, .radioResourceStatus]

theorem inter_system_covers : (interSystemLoadItems ++ interSystemActivityItems).Nodup := by
  decide

/-! ## Load balancing actions (22.4.1.3, 22.4.1.4) -/

inductive HandoverCause where | radio | load | energySaving
  deriving DecidableEq, Repr

structure LoadHandover where
  cell : Nat
  cause : HandoverCause
  deriving DecidableEq, Repr

/-- The source cell may hand over because of load; such a preparation is told apart so that the
target can apply its own admission control. -/
@[req "REQ-36300-22.4.1.3-001" "REQ-36300-22.4.1.3-002"]
def loadHandover (load threshold target : Nat) : Option LoadHandover :=
  if threshold < load then some ⟨target, .load⟩ else none

theorem load_handover_marked (l t c : Nat) (h : LoadHandover) (hh : loadHandover l t c = some h) :
    h.cause = .load := by
  unfold loadHandover at hh
  split at hh
  · simp only [Option.some.injEq] at hh
    subst hh
    rfl
  · simp at hh

/-- After changing the handover settings the reselection configuration may follow; a refusal can
carry the allowed delta range, which the source takes into account before making the change. -/
inductive MobilityChangeReply where
  | acknowledge
  | failure (allowedRange : Option (Int × Int))
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.1.4-001"]
def reselectionFollows (reselectionOffset handoverChange : Int) : Int :=
  reselectionOffset + handoverChange

@[req "REQ-36300-22.4.1.4-002" "REQ-36300-22.4.1.4-003"]
def applyMobilityChange (current wanted : Int) : MobilityChangeReply → Int
  | .acknowledge => wanted
  | .failure (some (lo, hi)) => if lo ≤ wanted - current ∧ wanted - current ≤ hi then wanted
    else current
  | .failure none => current

theorem refused_change_outside (c w lo hi : Int) (h : ¬(lo ≤ w - c ∧ w - c ≤ hi)) :
    applyMobilityChange c w (.failure (some (lo, hi))) = c := by
  simp [applyMobilityChange, h]

/-! ## RACH optimisation and coverage (22.4.3) -/

/-- What a polled UE reports after random access. -/
structure RachReport where
  preambles : Nat
  contentionResolutionFailed : Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.3.2.1-001" "REQ-36300-22.4.3.2.1-002" "REQ-36300-22.4.3.2.1-003"]
def rachReport (polled : Bool) (preambles : Nat) (failed : Bool) : Option RachReport :=
  if polled then some ⟨preambles, failed⟩ else none

theorem polled_reports (n : Nat) (f : Bool) : rachReport true n f = some ⟨n, f⟩ := rfl

/-- In EN-DC the eNB may fetch the NR RA report and forward it to the en-gNB. -/
@[req "REQ-36300-22.4.3.2.2-001"]
def forwardNrRaReport (report : Option (List Nat)) (engNb : Nat) : Option (Nat × List Nat) :=
  report.map fun r => (engNb, r)

/-! ## Energy saving (22.4.4) -/

/-- Basic coverage, under which capacity booster cells can be switched off, can be given by
E-UTRAN, UTRAN or GERAN cells. -/
@[req "REQ-36300-22.4.4.1-001"]
def basicCoverageRats : List Rat := [.eutran, .utran, .geran]

theorem nr_not_basic_coverage : Rat.nr ∉ basicCoverageRats := by decide

structure BoosterCell where
  owner : Nat
  dormant : Bool
  /-- Time until which the owner may keep UEs away, from a request. -/
  holdUntil : Nat := 0
  deriving DecidableEq, Repr

inductive Switch where | byEnb | byOm
  deriving DecidableEq, Repr

/-- The switch off and on decisions may be made by the eNB or by O&M. -/
@[req "REQ-36300-22.4.4.2.1-001" "REQ-36300-22.4.4.2.1-007"]
def BoosterCell.switch (c : BoosterCell) (_who : Switch) (on_ : Bool) : BoosterCell :=
  { c with dormant := !on_ }

/-- Before switching off the eNB may hand UEs over, with a cause that tells the target. -/
@[req "REQ-36300-22.4.4.2.1-002"]
def offload (ues : List Nat) : List (Nat × HandoverCause) := ues.map fun u => (u, .energySaving)

theorem offload_marked (l : List Nat) : ∀ p ∈ offload l, p.2 = .energySaving := by
  intro p hp
  simp only [offload, List.mem_map] at hp
  obtain ⟨_, _, rfl⟩ := hp
  rfl

/-- The eNBs of the non-boosting cells may ask over X2 to switch a booster on again; a GERAN or
UTRAN node may ask through MME Direct Information Transfer. -/
inductive ReactivationPath where | x2 | mmeDirectInformationTransfer
  deriving DecidableEq, Repr

@[req "REQ-36300-22.4.4.2.1-003" "REQ-36300-22.4.4.2.1-004"]
def reactivationPath (basicCoverage : Rat) : ReactivationPath :=
  match basicCoverage with
  | .utran | .geran => .mmeDirectInformationTransfer
  | _ => .x2

/-- With a minimum time before switching off in the request, the eNB may, during it, keep idle
UEs from camping and incoming handovers away. -/
@[req "REQ-36300-22.4.4.2.1-005"]
def admitsWhileHeld (now holdUntil : Nat) (holding : Bool) : Bool :=
  !(holding && decide (now < holdUntil))

/-- The owner of a dormant cell normally obeys a reactivation request and may delay or withhold
indications when a minimum activation time is included. -/
@[req "REQ-36300-22.4.4.2.1-006" "REQ-36300-22.4.4.2.1-008"]
def onReactivationRequest (c : BoosterCell) (obey : Bool) (minimumTime now : Nat) :
    BoosterCell × Bool :=
  if obey then ({ c with dormant := false, holdUntil := now + minimumTime }, minimumTime == 0)
  else (c, false)

theorem obeyed_request_wakes (c : BoosterCell) (m n : Nat) :
    (onReactivationRequest c true m n).1.dormant = false := rfl

/-- The en-gNB may switch NR cells off on its own, offload them with dual connectivity
procedures and a cause, and the MeNB may ask over X2 to reactivate them; the owner of the
dormant cell normally obeys, and O&M may decide too. -/
@[req "REQ-36300-22.4.4.2.2-001" "REQ-36300-22.4.4.2.2-002"]
def enGnbSwitchOff (served : List Nat) : List (Nat × HandoverCause) := offload served

@[req "REQ-36300-22.4.4.2.2-003" "REQ-36300-22.4.4.2.2-004" "REQ-36300-22.4.4.2.2-005"]
def nrCellWakes (menbRequests obeys omDecides : Bool) : Bool := (menbRequests && obeys) || omDecides

/-- An eNB giving basic coverage may request the reactivation of an NR cell on its own or a
neighbour's load and receive the reply; O&M may decide too. -/
@[req "REQ-36300-22.4.4.2.3-001" "REQ-36300-22.4.4.2.3-002"]
def requestNrReactivation (ownLoad neighbourLoad threshold : Nat) : Bool :=
  decide (threshold < ownLoad) || decide (threshold < neighbourLoad)

/-- Operators can configure the energy saving: autonomous switch off and reactivation requests
towards eNB and gNB cells, and more. -/
structure EnergySavingConfig where
  enabled : Bool
  autonomousSwitchOff : Bool
  reactivatableEnbCells : List Nat
  reactivatableGnbCells : List Nat
  other : List (Nat × Nat) := []
  deriving Repr

@[req "REQ-36300-22.4.4.3-001" "REQ-36300-22.4.4.3-002" "REQ-36300-22.4.4.3-003"]
def EnergySavingConfig.maySwitchOff (c : EnergySavingConfig) : Bool :=
  c.enabled && c.autonomousSwitchOff

@[req "REQ-36300-22.4.4.3-004" "REQ-36300-22.4.4.3-005" "REQ-36300-22.4.4.3-006"]
def EnergySavingConfig.mayRequest (c : EnergySavingConfig) (cell : Nat) : Bool :=
  c.enabled && (c.reactivatableEnbCells.contains cell || c.reactivatableGnbCells.contains cell)

theorem disabled_nothing (c : EnergySavingConfig) (h : c.enabled = false) (n : Nat) :
    c.maySwitchOff = false ∧ c.mayRequest n = false := by
  simp [EnergySavingConfig.maySwitchOff, EnergySavingConfig.mayRequest, h]

end FiveGLean.TS36300
