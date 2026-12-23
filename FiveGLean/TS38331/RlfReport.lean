/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.10.5: contents of the radio link failure report

The fields of `VarRLF-Report` beyond the serving cell measurements: neighbour
results, conditional handover and LTM information, the failure type with the
previous cell and elapsed times, and the random access and radio link
monitoring details.
-/

namespace FiveGLean.TS38331.RlfReport

open FiveGLean.Spec

/-! ## Neighbour measurements -/

structure Neighbour where
  pci : Nat
  rsrp : Option Int := none
  rsrq : Option Int := none
  sinr : Option Int := none
  deriving Repr, DecidableEq

/-- The sorting quantity: RSRP if available, then RSRQ, then SINR. -/
def key (cells : List Neighbour) (c : Neighbour) : Int :=
  if cells.any (·.rsrp.isSome) then c.rsrp.getD (-1000)
  else if cells.any (·.rsrq.isSome) then c.rsrq.getD (-1000)
  else c.sinr.getD (-1000)

/-- Best cells first, without the source PCell and, for CHO with candidate
SCGs, the source PSCell. -/
@[req "REQ-38331-5.3.10.5-013" "REQ-38331-5.3.10.5-028"]
def bestNeighbours (excluded : List Nat) (cells : List Neighbour) : List Neighbour :=
  (cells.filter fun c => !excluded.contains c.pci).mergeSort fun a b => key cells b ≤ key cells a

theorem source_cells_excluded (ex : List Nat) (cs : List Neighbour) :
    ∀ c ∈ bestNeighbours ex cs, c.pci ∉ ex := by
  intro c h
  have m := List.mem_mergeSort.mp h
  simpa using (List.mem_filter.mp m).2

/-- Without measurements, NTN conditional handover candidates are still
listed by identity. -/
@[req "REQ-38331-5.3.10.5-014"]
def unmeasuredCandidates (ntnSupport : Bool) (candidates : List Nat) : List Neighbour :=
  if ntnSupport then candidates.map fun p => { pci := p } else []

/-- Ordered by the best L1-RSRP of each LTM candidate. -/
@[req "REQ-38331-5.3.10.5-027"]
def l1Neighbours (cells : List (Nat × List Int)) : List (Nat × List Int) :=
  cells.mergeSort fun a b => (b.2.max?.getD (-1000)) ≤ (a.2.max?.getD (-1000))

/-! ## Conditional handover execution conditions -/

structure Condition where
  event : String
  fulfilledAt : Option Nat := none
  deriving Repr, DecidableEq

structure ChoResult where
  config : List String
  firstTriggered : Option String := none
  timeBetween : Option Nat := none
  distance2 : Option Nat := none
  deriving Repr, DecidableEq

/-- The fulfilled condition that was first in time. -/
def earliest (conds : List Condition) : Option (String × Nat) :=
  (conds.filterMap fun c => c.fulfilledAt.map fun t => (c.event, t))
    |>.mergeSort (fun a b => a.2 ≤ b.2) |>.head?

@[req "REQ-38331-5.3.10.5-015" "REQ-38331-5.3.10.5-016" "REQ-38331-5.3.10.5-017"
  "REQ-38331-5.3.10.5-018"]
def choResult (conds : List Condition) (distance : Option Nat) : ChoResult :=
  { config := conds.map (·.event),
    firstTriggered := (earliest conds).map (·.1),
    timeBetween :=
      match conds.filterMap (·.fulfilledAt) with
      | [a, b] => some (max a b - min a b)
      | _ => none,
    distance2 := if conds.any (·.event == "condEventD2") then distance else none }

@[req "REQ-38331-5.3.10.5-019"]
def distanceFromReference1 (d2Configured : Bool) (distance : Nat) : Option Nat :=
  if d2Configured then some distance else none

theorem no_fulfilled_condition_no_trigger (c : List Condition)
    (h : ∀ x ∈ c, x.fulfilledAt = none) : (choResult c none).firstTriggered = none := by
  have e : (c.filterMap fun c => c.fulfilledAt.map fun t => (c.event, t)) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    simp [h x hx]
  simp [choResult, earliest, e]

/-! ## CHO with candidate SCG -/

structure ScgCondition where
  choAt : Option Nat := none
  cpacAt : Option Nat := none
  deriving Repr, DecidableEq

inductive First where
  | cho
  | cpac
  | neither
  deriving Repr, DecidableEq

structure ScgInfo where
  first : Option First := none
  betweenFulfilments : Option Nat := none
  lastToFailure : Option Nat := none
  deriving Repr, DecidableEq

/-- Which of the two conditions was fulfilled first, and how long before the
other one or before the failure. -/
@[req "REQ-38331-5.3.10.5-020" "REQ-38331-5.3.10.5-021" "REQ-38331-5.3.10.5-022"
  "REQ-38331-5.3.10.5-023"]
def scgInfo (failure : Nat) (c : ScgCondition) : ScgInfo :=
  match c.choAt, c.cpacAt with
  | some a, some b =>
    { first := some (if a ≤ b then .cho else .cpac), betweenFulfilments := some (max a b - min a b) }
  | some a, none => { first := some .cho, lastToFailure := some (failure - a) }
  | none, some b => { first := some .cpac, lastToFailure := some (failure - b) }
  | none, none => {}

theorem both_or_failure_time (f : Nat) (c : ScgCondition) :
    (scgInfo f c).betweenFulfilments = none ∨ (scgInfo f c).lastToFailure = none := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [scgInfo]

structure CellId where
  global : Option Nat := none
  tac : Option Nat := none
  pci : Nat
  frequency : Nat
  deriving Repr, DecidableEq

inductive Identity where
  | cgi (global : Nat) (tac : Option Nat)
  | physical (pci frequency : Nat)
  deriving Repr, DecidableEq

/-- The global identity where known, else the physical one. -/
@[req "REQ-38331-5.3.10.5-024" "REQ-38331-5.3.10.5-025"]
def identify (c : CellId) : Identity :=
  match c.global with
  | some g => .cgi g c.tac
  | none => .physical c.pci c.frequency

@[req "REQ-38331-5.3.10.5-026"]
def fulfilledWhenChoOnly (laterChoOnly : Bool) (choFulfilled cpacFulfilled : Bool) :
    Option First :=
  if !laterChoOnly then none
  else if choFulfilled then some .cho
  else if cpacFulfilled then some .cpac else some .neither

/-! ## Failure type, previous cell and times -/

@[req "REQ-38331-5.3.10.5-029"]
def reportedCRnti (handoverFailure : Bool) (source current : Nat) : Nat :=
  if handoverFailure then source else current

inductive LastHo where
  | daps
  | cho
  | ltm
  | choWithCandidateScg
  deriving Repr, DecidableEq

structure History where
  daps : Bool := false
  cho : Bool := false
  ltm : Bool := false
  choScg : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-037" "REQ-38331-5.3.10.5-038" "REQ-38331-5.3.10.5-039"]
def lastHoType (h : History) : Option LastHo :=
  if h.cho then some .cho else if h.ltm then some .ltm
  else if h.choScg then some .choWithCandidateScg else none

@[req "REQ-38331-5.3.10.5-052" "REQ-38331-5.3.10.5-053" "REQ-38331-5.3.10.5-054"
  "REQ-38331-5.3.10.5-055"]
def lastHoTypeAtRlf (h : History) : Option LastHo :=
  if h.daps then some .daps else lastHoType h

theorem daps_first_at_rlf (h : History) (d : h.daps = true) : lastHoTypeAtRlf h = some .daps := by
  simp [lastHoTypeAtRlf, d]

structure Daps where
  configured : Bool := false
  sourceRlfAt : Option Nat := none
  executedAt : Nat := 0
  sourceCause : String := ""
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-030" "REQ-38331-5.3.10.5-031" "REQ-38331-5.3.10.5-032"
  "REQ-38331-5.3.10.5-033"]
def handoverFailureDaps (d : Daps) : List (String × String) :=
  ("connectionFailureType", "hof") ::
    (if d.configured then
      ("lastHO-Type", "daps") ::
        (d.sourceRlfAt.elim [] fun t =>
          [("timeConnSourceDAPS-Failure", toString (t - d.executedAt)),
            ("rlf-Cause", d.sourceCause)])
    else [])

structure Cho where
  available : Bool := false
  executedTowardsTarget : Bool := false
  executionAt : Nat := 0
  targetConfigAt : Nat := 0
  lastConfigAt : Nat := 0
  candidates : List Nat := []
  measured : List Nat := []
  deriving Repr, DecidableEq

/-- Time between receiving the relevant conditional configuration and executing
the handover that failed. -/
@[req "REQ-38331-5.3.10.5-034" "REQ-38331-5.3.10.5-035"]
def timeSinceChoReconfig (c : Cho) : Nat :=
  c.executionAt - (if c.executedTowardsTarget then c.targetConfigAt else c.lastConfigAt)

/-- Candidates not already among the measured neighbours. -/
@[req "REQ-38331-5.3.10.5-036" "REQ-38331-5.3.10.5-060"]
def choCandidates (c : Cho) : List Nat := c.candidates.filter fun p => !c.measured.contains p

theorem candidates_not_repeated (c : Cho) : ∀ p ∈ choCandidates c, p ∉ c.measured := by
  intro p h
  simpa using (List.mem_filter.mp h).2

structure HofCells where
  target : CellId
  previous : CellId
  appliedAt : Nat
  failedAt : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-040" "REQ-38331-5.3.10.5-041" "REQ-38331-5.3.10.5-042"
  "REQ-38331-5.3.10.5-043"]
def handoverFailure (h : HofCells) : String × Identity × Identity × Nat :=
  ("hof", identify h.target, identify h.previous, h.failedAt - h.appliedAt)

structure Mobility where
  toEutra : Bool := false
  target : CellId
  previous : CellId
  initiatedAt : Nat := 0
  failedAt : Nat := 0
  voiceFallback : Bool := false
  deriving Repr, DecidableEq

structure MobilityReport where
  eutraFailedPCell : Option Identity
  previous : Identity
  timeConnFailure : Nat
  voiceFallbackHo : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-044" "REQ-38331-5.3.10.5-045" "REQ-38331-5.3.10.5-046"
  "REQ-38331-5.3.10.5-047"]
def mobilityFailure (m : Mobility) : MobilityReport :=
  { eutraFailedPCell := if m.toEutra then some (identify m.target) else none,
    previous := identify m.previous, timeConnFailure := m.failedAt - m.initiatedAt,
    voiceFallbackHo := m.voiceFallback }

structure Rlf where
  cause : String
  cell : CellId
  /-- The previous cell and time of the last reconfiguration with sync, if the
  failing cell was its target. -/
  lastSync : Option (CellId × Nat) := none
  /-- T316 or T311 ran before entering the cell. -/
  recoveredInto : Bool := false
  fromEutra : Bool := false
  failedAt : Nat := 0
  deriving Repr, DecidableEq

structure RlfFields where
  cause : String
  failedPCell : Identity
  previous : Option Identity := none
  timeConnFailure : Option Nat := none
  eutraPrevious : Bool := false
  deriving Repr, DecidableEq

/-- The previous cell is reported only when the failing cell was reached
directly by the last handover. -/
@[req "REQ-38331-5.3.10.5-048" "REQ-38331-5.3.10.5-049" "REQ-38331-5.3.10.5-050"
  "REQ-38331-5.3.10.5-051"]
def radioLinkFailure (r : Rlf) : RlfFields :=
  match r.lastSync with
  | some (prev, t) =>
    if r.recoveredInto then { cause := r.cause, failedPCell := identify r.cell }
    else
      { cause := r.cause, failedPCell := identify r.cell, previous := some (identify prev),
        timeConnFailure := some (r.failedAt - t), eutraPrevious := r.fromEutra }
  | none => { cause := r.cause, failedPCell := identify r.cell }

@[req "REQ-38331-5.3.10.5-056" "REQ-38331-5.3.10.5-057" "REQ-38331-5.3.10.5-058"]
theorem previous_cell_reached_directly (r : Rlf) (prev : CellId) (t : Nat)
    (h : r.lastSync = some (prev, t)) (k : r.recoveredInto = false) :
    (radioLinkFailure r).previous = some (identify prev) ∧
      (radioLinkFailure r).timeConnFailure = some (r.failedAt - t) ∧
      (radioLinkFailure r).eutraPrevious = r.fromEutra := by
  simp [radioLinkFailure, h, k]

theorem recovered_cell_has_no_previous (r : Rlf) (h : r.recoveredInto = true) :
    (radioLinkFailure r).previous = none := by
  unfold radioLinkFailure
  split
  · simp [h]
  · rfl

@[req "REQ-38331-5.3.10.5-059"]
def timeSinceChoAtRlf (failedAt lastConfigAt : Nat) : Nat := failedAt - lastConfigAt

/-! ## Random access, LBT and monitoring details -/

structure Details where
  cause : String
  handover : Bool := false
  randomAccessTriggered : Bool := false
  duringRandomAccess : Bool := false
  intraRat : Bool := true
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.10.5-061"]
def includesRaInfo (d : Details) : Bool :=
  if d.handover then d.intraRat && d.randomAccessTriggered
  else d.cause == "randomAccessProblem" || d.cause == "beamFailureRecoveryFailure"
    || (d.cause == "lbtFailure" && d.duringRandomAccess)

@[req "REQ-38331-5.3.10.5-062"]
def includesLbtBwp (d : Details) : Bool :=
  !d.handover && d.cause == "lbtFailure" && !d.duringRandomAccess

@[req "REQ-38331-5.3.10.5-063"]
def includesRlmConfig (cause : String) : Bool :=
  cause == "t310-Expiry" || cause == "t312-Expiry"

/-- An LBT failure is described either by the random access or by the BWP. -/
theorem lbt_described_once (d : Details) (h : d.handover = false) (c : d.cause = "lbtFailure") :
    includesRaInfo d = !includesLbtBwp d := by
  obtain ⟨cause, ho, t, ra, i⟩ := d
  simp only at h c
  subst h c
  cases ra <;> simp [includesRaInfo, includesLbtBwp]

/-! ## Examples -/

#guard identify { pci := 3, frequency := 640000 } = .physical 3 640000
#guard scgInfo 100 { choAt := some 40 } = { first := some .cho, lastToFailure := some 60 }
#guard lastHoTypeAtRlf { ltm := true } = some .ltm
#guard includesRlmConfig "t310-Expiry" = true

end FiveGLean.TS38331.RlfReport
