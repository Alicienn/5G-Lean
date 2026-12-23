/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.213: types shared by the physical layer procedures

Frame structure types, subframe indexing and the quasi co-location parameters that several
clauses of TS 36.213 use. Time is counted in absolute subframe numbers: subframe `n + k` is
the `k`-th subframe after subframe `n`.
-/

namespace FiveGLean.TS36213

/-- The three frame structure types of TS 36.211: FDD (1), TDD (2) and LAA (3). -/
inductive FrameStructure where
  | type1
  | type2
  | type3
deriving DecidableEq, Repr

/-- The five quasi co-location parameters of TS 36.211. -/
inductive QclParam where
  | delaySpread
  | dopplerSpread
  | dopplerShift
  | averageGain
  | averageDelay
deriving DecidableEq, Repr

/-- The number of slots in one subframe. -/
def slotsPerSubframe : Nat := 2

/-- The number of subslots in one subframe (subslot-TTI operation). -/
def subslotsPerSubframe : Nat := 6

/-- The first subframe whose boundary is not earlier than slot (or subslot) `x`, when a
subframe holds `u` slots (or subslots). -/
def firstSubframeFrom (u x : Nat) : Nat := (x + u - 1) / u

/-- The boundary of `firstSubframeFrom u x` is not earlier than `x`. -/
theorem le_firstSubframeFrom (u x : Nat) (hu : 0 < u) : x ≤ u * firstSubframeFrom u x := by
  unfold firstSubframeFrom
  have h1 := Nat.div_add_mod (x + u - 1) u
  have h2 := Nat.mod_lt (x + u - 1) hu
  omega

/-- No earlier subframe boundary is late enough: the previous one is before `x`. -/
theorem firstSubframeFrom_least (u x m : Nat) (hu : 0 < u) (hm : x ≤ u * m) :
    firstSubframeFrom u x ≤ m := by
  unfold firstSubframeFrom
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hu, Nat.succ_mul, Nat.mul_comm m u]
  omega

end FiveGLean.TS36213
