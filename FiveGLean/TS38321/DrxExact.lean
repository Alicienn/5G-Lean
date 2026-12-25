/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Drx
import Mathlib.Data.Rat.Floor

/-!
# TS 38.321 clause 5.7: non-integer DRX cycles are computed without rounding

A module of its own, so that the rational floor lemmas of Mathlib are not imported by every module
that uses DRX.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-- The mathematical modulus `x mod t` on rationals: no rounding takes place. -/
def ratMod (x t : Rat) : Rat := x - t * (⌊x / t⌋ : Int)

/-- The integer test `modFloorEq` decides `floor(x mod (num/den)) = target` of exact rationals. -/
theorem modFloorEq_iff (x : Int) (num den target : Nat) (hn : 0 < num) (hd : 0 < den) :
    modFloorEq x num den target = true ↔ ⌊ratMod (x : Rat) ((num : Rat) / den)⌋ = (target : Int) := by
  have hn' : (num : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd' : (den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : Rat) < den := Nat.cast_pos.mpr hd
  have hq : ⌊(x : Rat) / ((num : Rat) / den)⌋ = (x * den) / (num : Int) := by
    have h : (x : Rat) / ((num : Rat) / den) = ((x * den : Int) : Rat) / (num : Rat) := by
      push_cast
      field_simp
    rw [h, Rat.floor_intCast_div_natCast]
  have hr : ratMod (x : Rat) ((num : Rat) / den)
      = (((x * den) % (num : Int) : Int) : Rat) / (den : Rat) := by
    unfold ratMod
    rw [hq, Int.emod_def]
    push_cast
    field_simp
  rw [hr, Int.floor_eq_iff, le_div_iff₀ hdpos, div_lt_iff₀ hdpos]
  simp only [modFloorEq, decide_eq_true_eq]
  norm_cast

/-- No rounding error is generated with a non-integer DRX cycle of `num/den` ms: both cycle start
tests give the result of the formulas of clause 5.7 computed on exact rationals, for
`drx-NonIntegerShortCycle` and for `drx-NonIntegerLongCycle` as the divisor. -/
@[req "REQ-38321-5.7-013"]
theorem nonIntStart_exact (num den startOffset counter sfn sub : Nat) (hn : 0 < num)
    (hd : 0 < den) :
    (shortStartNonInt num den startOffset counter sfn sub = true ↔
      ⌊ratMod ((((counter * 10240 + subframeCount sfn sub : Nat) : Int) - startOffset : Int) : Rat)
        ((num : Rat) / den)⌋ = 0) ∧
    (longStartNonInt num den startOffset counter sfn sub = true ↔
      ⌊ratMod ((((counter * 10240 + subframeCount sfn sub : Nat) : Int)) : Rat)
        ((num : Rat) / den)⌋ = (startOffset : Int)) :=
  ⟨modFloorEq_iff _ num den 0 hn hd, modFloorEq_iff _ num den startOffset hn hd⟩

end FiveGLean.TS38321
