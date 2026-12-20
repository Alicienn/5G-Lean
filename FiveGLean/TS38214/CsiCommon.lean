/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# TS 38.214 clause 5.2: common helpers for CSI payload sizes

The number of bits of a PMI or beam report field with `n` distinct values is
`⌈log₂ n⌉` (TS 38.212 clause 6.3.1.1.2; TS 38.214 only fixes the value ranges).
-/

namespace FiveGLean.TS38214.Csi

/-- `⌈log₂ n⌉` (0 for `n ≤ 1`): the number of bits of a field with `n` values. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `n` distinct values fit in `ceilLog2 n` bits. -/
theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split
  · rename_i h; simp; omega
  · rename_i h
    have := Nat.lt_log2_self (n := n - 1)
    simp only [Nat.pow_succ] at this ⊢
    omega

/-- One bit less is not enough: `ceilLog2` is minimal. -/
theorem ceilLog2_minimal (n : Nat) (h : 2 ≤ n) : 2 ^ (ceilLog2 n - 1) < n := by
  unfold ceilLog2
  have hn : ¬ n ≤ 1 := by omega
  simp only [hn, ↓reduceIte, Nat.add_sub_cancel]
  have := Nat.log2_self_le (n := n - 1) (by omega)
  omega

/-- Monotone in the number of values. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split <;> split <;> try omega
  have h1 := Nat.log2_self_le (n := a - 1) (by omega)
  have h2 := (Nat.le_log2 (n := b - 1) (k := (a - 1).log2) (by omega)).2 (by omega)
  omega

#guard ceilLog2 0 == 0
#guard ceilLog2 1 == 0
#guard ceilLog2 2 == 1
#guard ceilLog2 3 == 2
#guard ceilLog2 4 == 2
#guard ceilLog2 5 == 3
#guard ceilLog2 16 == 4
#guard ceilLog2 17 == 5

end FiveGLean.TS38214.Csi
