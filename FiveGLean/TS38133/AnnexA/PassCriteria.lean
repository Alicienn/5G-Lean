/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Pass criteria of the RRM test cases (TS 38.133 annex A)

A test case states a minimum rate of correct events over repeated runs and delay bounds, measured
from the start of a time period. These types hold those numbers and decide whether an observation
passes.
-/

namespace FiveGLean.TS38133.AnnexA

/-- What the rate of correct outcomes is counted over. -/
inductive Subject where
  | events
  | handovers
  | cellReselections
  | rrcReestablishments
  | timingAdvanceAdjustments
  | cellSwitches
  | redirectionToNr
  | redirectionToEutran
  | pscellAdditions
  | satelliteSwitches
  | conditionalHandovers
  | transmitTiming
  deriving DecidableEq, Repr

/-- The event whose delay is bounded. -/
inductive Event where
  | a2Report
  | a3Report
  | a6Report
  | prachToCell2
  | prachToCell3
  | reselectAlreadyDetected
  | reselectLowerPriority
  | reselectHigherPriority
  | reselectNewlyDetectable
  deriving DecidableEq, Repr

/-- A minimum rate of correct outcomes, in percent. -/
structure Rate where
  subject : Subject
  percent : Nat
  deriving DecidableEq, Repr

/-- A delay the observed event must stay strictly below. -/
structure Delay where
  event : Event
  /-- bound in milliseconds -/
  limitMs : Nat
  /-- test number the sentence restricts itself to, when it names one -/
  test : Option Nat := none
  /-- the sentence restricts itself to per-UE measurement gaps -/
  perUeGap : Bool := false
  deriving DecidableEq, Repr

/-- `correct` outcomes out of `total` meet the rate. -/
def Rate.passes (r : Rate) (correct total : Nat) : Bool :=
  decide (r.percent * total ≤ 100 * correct)

/-- The observed delay is below the bound. -/
def Delay.passes (d : Delay) (observedMs : Nat) : Bool :=
  decide (observedMs < d.limitMs)

/-- More correct outcomes never turn a pass into a fail. -/
theorem Rate.passes_mono (r : Rate) {c c' total : Nat} (h : c ≤ c')
    (hp : r.passes c total = true) : r.passes c' total = true := by
  simp only [Rate.passes, decide_eq_true_eq] at hp ⊢; omega

/-- All runs correct passes every rate of at most one hundred percent. -/
theorem Rate.passes_all (r : Rate) (total : Nat) (h : r.percent ≤ 100) :
    r.passes total total = true := by
  simp only [Rate.passes, decide_eq_true_eq]; exact Nat.mul_le_mul_right total h

/-- A faster observation still passes a delay bound. -/
theorem Delay.passes_mono (d : Delay) {t t' : Nat} (h : t' ≤ t) (hp : d.passes t = true) :
    d.passes t' = true := by
  simp only [Delay.passes, decide_eq_true_eq] at hp ⊢; omega

/-- A rate is well formed when it is a percentage that requires at least one correct outcome. -/
def Rate.valid (r : Rate) : Bool :=
  decide (0 < r.percent ∧ r.percent ≤ 100)

end FiveGLean.TS38133.AnnexA
