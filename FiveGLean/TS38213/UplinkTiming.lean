/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 4.2: transmission timing adjustments

Timing values are in units of `T_c`; `mu` is the SCS configuration.
-/

namespace FiveGLean.TS38213.UplinkTiming

/-- Granularity of a timing advance command: `16 · 64 T_c / 2^mu`. -/
@[req "REQ-38213-4.2-013"]
def taStep (mu : Nat) : Nat := 16 * 64 / 2 ^ mu

/-- A command in a random access response or absolute timing advance MAC CE (or an LTM
command) gives `N_TA` directly; `T_A` is between 0 and 3846. -/
@[req "REQ-38213-4.2-015"]
def taAbsolute (mu tA : Nat) : Option Nat := if tA ≤ 3846 then some (tA * taStep mu) else none

/-- Other commands adjust `N_TA` by `(T_A - 31)` steps, `T_A` between 0 and 63. -/
@[req "REQ-38213-4.2-016"]
def taAdjust (mu : Nat) (nOld : Int) (tA : Nat) : Option Int :=
  if tA ≤ 63 then some (nOld + ((tA : Int) - 31) * taStep mu) else none

/-- A command of value 31 leaves the timing unchanged. -/
theorem taAdjust_neutral (mu : Nat) (n : Int) : taAdjust mu n 31 = some n := by
  simp [taAdjust]

/-- A larger command advances the uplink more. -/
@[req "REQ-38213-4.2-019"]
theorem taAdjust_monotone (mu : Nat) (n : Int) (a b : Nat) (x y : Int)
    (ha : taAdjust mu n a = some x) (hb : taAdjust mu n b = some y) (h : a ≤ b) : x ≤ y := by
  unfold taAdjust at ha hb
  split at ha <;> split at hb <;> simp at ha hb
  subst ha hb
  have h' : (a : Int) - 31 ≤ (b : Int) - 31 := by omega
  have := Int.mul_le_mul_of_nonneg_right h' (Int.natCast_nonneg (taStep mu))
  omega

/-- The step halves with each doubling of the SCS, down to `mu = 6`. -/
theorem taStep_values : (List.range 7).map taStep = [1024, 512, 256, 128, 64, 32, 16] := by
  decide

/-- With several active UL BWPs in the TAG, the command is relative to the largest SCS. -/
@[req "REQ-38213-4.2-017"]
def referenceMu (activeMus : List Nat) : Nat := activeMus.foldl max 0

/-- `N_{T,1} + N_{T,2} + N_{TA,max}` is given in microseconds; `k` is the number of slots
`ceil(N_slot^{subframe,mu} (N_T1 + N_T2 + N_TAmax + 0.5 ms) / 1 ms)`. -/
@[req "REQ-38213-4.2-020" "REQ-38213-4.2-023"]
def kSlots (mu durationUs : Nat) : Nat := (2 ^ mu * (durationUs + 500) + 999) / 1000

/-- The adjustment of a command received in uplink slot `n` applies from slot
`n + k + 1 + 2^mu · K_offset`, with `K_offset = K_cell - K_UE`. -/
@[req "REQ-38213-4.2-020" "REQ-38213-4.2-024"]
def applySlot (n mu durationUs kCell kUe : Nat) : Nat :=
  n + kSlots mu durationUs + 1 + 2 ^ mu * (kCell - kUe)

/-- The application slot is after the command slot. -/
theorem applySlot_later (n mu d a b : Nat) : n < applySlot n mu d a b := by
  unfold applySlot; omega

/-- With PUSCH repetitions in an OCC group over the slots `first` to `last`, a timing
change that would fall inside the group after its first repetition waits for the slot
after it. -/
@[req "REQ-38213-4.2-021"]
def occApplySlot (slot first last : Nat) : Nat :=
  if first < slot ∧ slot ≤ last then last + 1 else slot

theorem occApplySlot_outside (s f l : Nat) :
    ¬ (f < occApplySlot s f l ∧ occApplySlot s f l ≤ l) := by
  unfold occApplySlot
  split <;> omega

/-- The default `N_1` value assumed for `mu = 0`. -/
@[req "REQ-38213-4.2-022"]
def n10 : Nat := 14

/-- Only the latter of two adjacent overlapping slots of one TAG is shortened, by the
overlap. -/
@[req "REQ-38213-4.2-032"]
def overlapSlots (formerEnd latterStart latterEnd : Nat) : Nat × Nat :=
  (max latterStart formerEnd, latterEnd)

theorem overlapSlots_disjoint (e s t : Nat) : e ≤ (overlapSlots e s t).1 := by
  simp [overlapSlots]; omega

/-- A UE does not change `N_TA` inside an actual time domain window of a PUSCH or PUCCH
transmission. -/
@[req "REQ-38213-4.2-033"]
def adjustmentAllowed (windowFirst windowLast slot : Nat) : Bool :=
  !(windowFirst ≤ slot && slot ≤ windowLast)

/-- Common timing pre-compensation: twice `Delay_common(t)` for `dt = t - t_epoch`, from
`ta-Common`, `ta-CommonDrift` and `ta-CommonDriftVariant`. -/
@[req "REQ-38213-4.2-040"]
def twiceDelayCommon (common drift variant dt : Int) : Int :=
  common + drift * dt + variant * dt * dt

theorem twiceDelayCommon_epoch (c d v : Int) : twiceDelayCommon c d v 0 = c := by
  simp [twiceDelayCommon]

end FiveGLean.TS38213.UplinkTiming
