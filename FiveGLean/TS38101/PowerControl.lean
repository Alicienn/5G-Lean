/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.TimeMask

/-!
# TS 38.101-1 clause 6.3.4: output power control accuracy

The absolute, relative and aggregate tolerances of Tables 6.3.4.2-1, 6.3.4.3-1
and 6.3.4.4-1, the carrier aggregation measurement conditions (6.3A.4) and the
sidelink rules (6.3E.4). Power levels and steps are integers in tenths of dB.
-/

namespace FiveGLean.TS38101

/-! ## Tolerance tables -/

/-- Table 6.3.4.2-1: absolute power tolerance (normal conditions). -/
def absoluteTolerance : Db := 90

/-- The kinds of transitions of Table 6.3.4.3-1. -/
inductive Transition
  | puschPucch
  | srs
  | prach
  deriving DecidableEq, Repr, Inhabited

/-- Table 6.3.4.3-1: the relative power tolerance for a power step `|ΔP|`. -/
def relativeTolerance (step : Nat) : Transition → Db
  | .puschPucch =>
    if step < 20 then 20 else if step < 30 then 25 else if step < 40 then 30
    else if step < 100 then 35 else if step < 150 then 40 else 50
  | .srs =>
    if step < 20 then 25 else if step < 30 then 35 else if step < 40 then 45
    else if step < 100 then 55 else if step < 150 then 70 else 80
  | .prach =>
    if step < 20 then 20 else if step < 30 then 25 else if step < 40 then 30
    else if step < 100 then 35 else if step < 150 then 40 else 50

/-- A larger power step never tightens the tolerance. -/
theorem relativeTolerance_mono (t : Transition) {a b : Nat} (h : a ≤ b) :
    relativeTolerance a t ≤ relativeTolerance b t := by
  cases t <;> simp only [relativeTolerance] <;> (repeat' split) <;> omega

/-- SRS transitions are never tighter than PUSCH and PUCCH ones. -/
theorem relativeTolerance_srs_ge (s : Nat) :
    relativeTolerance s .puschPucch ≤ relativeTolerance s .srs := by
  simp only [relativeTolerance]
  (repeat' split) <;> omega

/-- The measured change of power is within the tolerance of the commanded
step. -/
def relativeWithin (t : Transition) (commanded measured : Db) : Bool :=
  decide ((measured - commanded).natAbs ≤ (relativeTolerance commanded.natAbs t).toNat)

theorem relativeWithin_exact (t : Transition) (p : Db) : relativeWithin t p p = true := by
  simp [relativeWithin]

/-- A power sweep passes when every step is in tolerance except at most two of
them, whose deviation stays within 6 dB. -/
def sweepPasses (t : Transition) (steps : List (Db × Db)) : Bool :=
  let out := steps.filter fun s => !relativeWithin t s.1 s.2
  decide (out.length ≤ 2) && out.all fun s => decide ((s.2 - s.1).natAbs ≤ 60)

theorem sweepPasses_of_all_within (t : Transition) (steps : List (Db × Db))
    (h : ∀ s ∈ steps, relativeWithin t s.1 s.2 = true) : sweepPasses t steps = true := by
  have hf : steps.filter (fun s => !relativeWithin t s.1 s.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    simp [h s hs]
  simp [sweepPasses, hf]

/-- Table 6.3.4.4-1: aggregate power tolerance within 21 ms, PUCCH and PUSCH. -/
def aggregateTolerance (pucch : Bool) : Db := if pucch then 25 else 35

/-- The tolerance of the absolute power applies to the first sub-frame after a
gap longer than 20 ms (40 ms for the sidelink); shorter gaps take the relative
tolerance. -/
def absoluteApplies (sidelink : Bool) (gapMs : Nat) : Bool :=
  decide ((if sidelink then 40 else 20) < gapMs)

theorem absoluteApplies_sidelink_later (g : Nat) (h : absoluteApplies true g = true) :
    absoluteApplies false g = true := by
  simp_all [absoluteApplies]
  omega

/-! ## Sums over antenna connectors -/

/-- With several transmit connectors the tolerance applies to the sum of the
output powers (UL MIMO, sidelink MIMO and Tx diversity, ATG). -/
@[req "REQ-38101-1-6.3E.4.1-001"]
def sumPower (L : Linear) (perConnector : List Db) : Nat := L.sum perConnector

theorem sumPower_ge_each (L : Linear) (l : List Db) (x : Db) (hx : x ∈ l) :
    L.lin x ≤ sumPower L l := lin_le_sum L hx

/-! ## Uplink carrier aggregation (clause 6.3A.4) -/

/-- The conditions under which the CA power control requirements apply to the
two assigned carriers. -/
structure CaPowerControl where
  refPower : Db × Db
  targetPower : Db × Db
  minPower : Db
  pumax : Db
  totalPower : Db
  /-- Average power per resource block of each carrier in the reference
  sub-frame. -/
  psd : Db × Db
  deriving Repr

/-- Both carriers exceed the minimum output power in the reference and target
sub-frames, the total stays below `P_UMAX` and the power spectral densities are
aligned. -/
@[req "REQ-38101-1-6.3A.4.1.2.1-001" "REQ-38101-1-6.3A.4.2.2.1-001"
  "REQ-38101-1-6.3A.4.1.3-001" "REQ-38101-1-6.3A.4.2.3-001"]
def CaPowerControl.applies (c : CaPowerControl) : Bool :=
  decide (c.minPower < c.refPower.1) && decide (c.minPower < c.refPower.2) &&
  decide (c.minPower < c.targetPower.1) && decide (c.minPower < c.targetPower.2) &&
  decide (c.totalPower ≤ c.pumax) && decide (c.psd.1 = c.psd.2)

theorem CaPowerControl.applies_aligned (c : CaPowerControl) (h : c.applies = true) :
    c.psd.1 = c.psd.2 := by
  simp only [CaPowerControl.applies, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The source of a power step: a TPC command or an uplink scheduling grant in a
DCI format. -/
inductive StepSource
  | tpcCommand
  | ulGrant
  | other
  deriving DecidableEq, Repr

/-- PUSCH, PUCCH and SRS power steps are set by a TPC command or a grant. -/
@[req "REQ-38101-1-6.3A.4.1.2.1-002" "REQ-38101-1-6.3A.4.2.2.1-002"]
def validStepSource (s : StepSource) : Bool := decide (s ≠ .other)

/-! ## Sidelink (clause 6.3E.4) -/

/-- SL intra-band CA: power control applies per component carrier. -/
@[req "REQ-38101-1-6.3E.4.1A-001"]
def slCaSweepPasses (t : Transition) (carriers : List (List (Db × Db))) : Bool :=
  carriers.all (sweepPasses t)

/-- The relative slot power of a V2X UE in co-channel coexistence with LTE
sidelink: the target slot is not stronger than the reference slot, and it is
within the relaxation of the sidelink MPR table. -/
def slCoexistenceSlotOk (reference target relaxation : Db) : Bool :=
  decide (target ≤ reference) && decide (reference - target ≤ relaxation)

theorem slCoexistence_no_boost (r t x : Db) (h : slCoexistenceSlotOk r t x = true) : t ≤ r := by
  simp only [slCoexistenceSlotOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- NR V2X transmissions take the relative power tolerance of the uplink. -/
@[req "REQ-38101-1-6.3E.4.2-001"]
def slRelativeClause : String := "6.3.4.2"

end FiveGLean.TS38101
