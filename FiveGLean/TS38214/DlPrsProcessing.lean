/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1.6.5: DL PRS processing duration and measurement reports

The duration `K` of DL PRS symbols within a processing window (types 1 and 2), the subsets of
resources reported with angle measurements and the timing error group associations.
-/

namespace FiveGLean.TS38214.DlPrsProcessing

/-! ### Processing duration -/

/-- Type 1, symbol level buffering: the sum over the slots with potential DL PRS of the length of
the smallest symbol aligned interval that covers them, `(start, end)` in one time unit. -/
@[req "REQ-38214-5.1.6.5-144"]
def durationType1 (intervals : List (Nat × Nat)) : Nat :=
  (intervals.map fun i => i.2 - i.1).sum

/-- Type 2, slot level buffering: `|S| / 2^μ` milliseconds, given as the number of slots and the
number of slots per millisecond. -/
def durationType2 (mu : Nat) (slots : List Nat) : Nat × Nat := (slots.eraseDups.length, 2 ^ mu)

/-- With intervals no longer than a slot, type 1 is at most the number of slots times the slot
length, the type 2 duration when each slot is listed once. -/
theorem durationType1_le (l : List (Nat × Nat)) (slotLength : Nat)
    (h : ∀ i ∈ l, i.2 - i.1 ≤ slotLength) : durationType1 l ≤ l.length * slotLength := by
  unfold durationType1
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    omega

/-- With `reducedDL-PRS-ProcessingSamples` a measurement uses `N_sample ∈ {1, 2}` samples,
otherwise 4, the same for all frequency layers. -/
@[req "REQ-38214-5.1.6.5-110"]
def samples (reduced : Option Nat) : Option Nat :=
  match reduced with
  | none => some 4
  | some n => if n = 1 ∨ n = 2 then some n else none

/-! ### Reported resources -/

/-- With `dl-PRS-ResourcePrioritySubset` the additional angle measurements are taken from the
subset associated with the reported resource. -/
@[req "REQ-38214-5.1.6.5-096" "REQ-38214-5.1.6.5-097"]
def additionalMeasurementsValid (subset reported additional : List Nat)
    (main : Nat) : Bool :=
  (additional.isEmpty || reported.contains main) && additional.all subset.contains

theorem additionalMeasurements_subset (s r a : List Nat) (m : Nat)
    (h : additionalMeasurementsValid s r a m = true) : ∀ x ∈ a, x ∈ s := by
  intro x hx
  simp only [additionalMeasurementsValid, Bool.and_eq_true] at h
  simpa using List.all_eq_true.mp h.2 x hx

/-- A differential value refers to the main result. -/
@[req "REQ-38214-5.1.6.5-094"]
def differential (main value : Int) : Int := value - main

/-! ### Timing error groups -/

/-- A UE Rx-Tx time difference is associated with one RxTx TEG, or with an Rx TEG and a Tx
TEG. -/
inductive Association where
  | rxTx (id : Nat)
  | rxAndTx (rx tx : Nat)
  deriving DecidableEq, Repr

/-- The requested association is reported with every measurement. -/
@[req "REQ-38214-5.1.6.5-155" "REQ-38214-5.1.6.5-162"]
def associationsComplete {α : Type} (requested : Bool) (measurements : List (α × Option Nat)) :
    Bool :=
  !requested || measurements.all fun m => m.2.isSome

/-- The same for the Rx TEG and Tx TEG of a UE Rx-Tx time difference. -/
@[req "REQ-38214-5.1.6.5-165"]
def rxAndTxAssociationsComplete {α : Type} (requested : Bool)
    (measurements : List (α × Option (Nat × Nat))) : Bool :=
  !requested || measurements.all fun m => m.2.isSome

theorem associationsComplete_not_requested {α : Type} (l : List (α × Option Nat)) :
    associationsComplete false l = true := rfl

/-- In inactive and idle state PRS outside the initial BWP may have another subcarrier spacing
and cyclic prefix. -/
@[req "REQ-38214-5.1.6.5-175"]
def numerologyAllowed (outsideInitialBwp sameNumerology : Bool) : Bool :=
  outsideInitialBwp || sameNumerology

/-! ### Tests -/

example : durationType1 [(0, 4), (10, 12)] = 6 := by decide
example : durationType2 1 [3, 4, 4] = (2, 2) := by decide
example : samples (some 3) = none := by decide
example : additionalMeasurementsValid [1, 2, 3] [7] [2] 7 = true := by decide

end FiveGLean.TS38214.DlPrsProcessing
