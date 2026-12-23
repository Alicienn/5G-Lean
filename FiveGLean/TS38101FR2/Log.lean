/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Types

/-!
# Exact comparisons with decimal logarithms

Several formulas of TS 38.101-2 contain `10 log10(x)` or `20 log10(x)`. A
comparison `x/10 ≤ (k/100) * log10(num/den)` (with `x` in tenths of dB) is
equivalent to `10^x * den^k ≤ num^k`, which only needs natural numbers. So the
formulas are evaluated exactly, without any approximation of a logarithm.
-/

namespace FiveGLean.TS38101FR2

/-- `leLog10 x num den k` decides `x ≤ k * log10 (num / den)`, for positive
`num` and `den`. With `k = 100`, `x` is in tenths of dB and the right hand side
is `10 log10 (num / den)`. -/
def leLog10 (x : Int) (num den k : Nat) : Bool :=
  decide (10 ^ x.toNat * den ^ k ≤ num ^ k * 10 ^ (-x).toNat)

/-- `10 log10 (num / den) ≤ x` where `x` is in tenths of dB. -/
def tenLogLe (num den : Nat) (x : Int) : Bool :=
  decide (num ^ 100 * 10 ^ (-x).toNat ≤ 10 ^ x.toNat * den ^ 100)

/-- A smaller value stays below the logarithm. -/
theorem leLog10_antitone {x y : Int} {num den k : Nat} (h : x ≤ y)
    (hy : leLog10 y num den k = true) : leLog10 x num den k = true := by
  have hy' : 10 ^ y.toNat * den ^ k ≤ num ^ k * 10 ^ (-y).toNat := of_decide_eq_true hy
  refine decide_eq_true ?_
  have key : y.toNat + (-x).toNat = x.toNat + (-y).toNat + (y - x).toNat := by omega
  have hpos : 0 < 10 ^ (-y).toNat * 10 ^ (y - x).toNat := Nat.mul_pos (Nat.pow_pos (by decide))
    (Nat.pow_pos (by decide))
  have h1 := Nat.mul_le_mul_right (10 ^ (-x).toNat) hy'
  have h2 : 10 ^ x.toNat * den ^ k * (10 ^ (-y).toNat * 10 ^ (y - x).toNat) =
      10 ^ y.toNat * den ^ k * 10 ^ (-x).toNat := by
    have e : 10 ^ x.toNat * (10 ^ (-y).toNat * 10 ^ (y - x).toNat) =
        10 ^ y.toNat * 10 ^ (-x).toNat := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, key]
      congr 1
      omega
    calc 10 ^ x.toNat * den ^ k * (10 ^ (-y).toNat * 10 ^ (y - x).toNat)
        = 10 ^ x.toNat * (10 ^ (-y).toNat * 10 ^ (y - x).toNat) * den ^ k := by
          rw [Nat.mul_right_comm]
      _ = 10 ^ y.toNat * 10 ^ (-x).toNat * den ^ k := by rw [e]
      _ = 10 ^ y.toNat * den ^ k * 10 ^ (-x).toNat := by rw [Nat.mul_right_comm]
  have h3 : num ^ k * 10 ^ (-y).toNat * 10 ^ (-x).toNat ≤
      num ^ k * 10 ^ (-x).toNat * (10 ^ (-y).toNat * 10 ^ (y - x).toNat) := by
    rw [Nat.mul_right_comm]
    refine Nat.mul_le_mul_left _ ?_
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact Nat.le_of_mul_le_mul_right (h2 ▸ Nat.le_trans h1 h3) hpos

end FiveGLean.TS38101FR2
