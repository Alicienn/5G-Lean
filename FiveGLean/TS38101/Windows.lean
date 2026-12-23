/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Pcmax

/-!
# Measured maximum output power windows and their tolerance tables

Every clause of 6.2 bounds the measured power `P_UMAX` by
`P_CMAX_L - MAX{T_L, T_LOW(P_CMAX_L)} ≤ P_UMAX ≤ P_CMAX_H + T_HIGH(P_CMAX_H)`,
with its own table of `T_LOW` and `T_HIGH`. `windowWithin` is that rule for any
such table.

The tables are transcribed as printed. Two of them are malformed, which the
theorems `slConcurrentTolerance_gap` and `atgMimoTolerance_gap` make explicit
(AMB-3810104).
-/

namespace FiveGLean.TS38101

/-- `T_LOW(P_CMAX_L)` and `T_HIGH(P_CMAX_H)` of a tolerance table, with
`tl = 0` for the clauses without a `T_L`; `false` when the table has no row for
one of the bounds. -/
def windowWithin (t : List ToleranceRow) (low high tl pumax : Db) : Bool :=
  match toleranceRow t low, toleranceRow t high with
  | some a, some b => decide (low - max tl a.low ≤ pumax) && decide (pumax ≤ high + b.high)
  | _, _ => false

/-- A table with non-negative tolerances accepts every measurement between the
bounds it covers. -/
theorem windowWithin_of_between (t : List ToleranceRow)
    (ht : ∀ r ∈ t, 0 ≤ r.low ∧ 0 ≤ r.high) (low high tl pumax : Db)
    (hl : (toleranceRow t low).isSome) (hh : (toleranceRow t high).isSome)
    (h1 : low ≤ pumax) (h2 : pumax ≤ high) : windowWithin t low high tl pumax = true := by
  unfold windowWithin
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hh
  have h3 := (ht a (List.mem_of_find?_eq_some ha)).1
  have h4 := (ht b (List.mem_of_find?_eq_some hb)).2
  rw [ha, hb]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega⟩

/-- A range of values is covered by exactly one row when each of its tenths is. -/
theorem unique_of_range (t : List ToleranceRow) (lo : Db) (n : Nat)
    (h : ((List.range n).all fun k => (t.filter (·.contains (lo + (k : Int)))).length == 1)
      = true) (p : Db) (h1 : lo ≤ p) (h2 : p < lo + n) :
    (t.filter (·.contains p)).length = 1 := by
  have := List.all_eq_true.mp h (p - lo).toNat (List.mem_range.mpr (by omega))
  have e : lo + (((p - lo).toNat : Nat) : Int) = p := by omega
  rw [e] at this
  exact beq_iff_eq.mp this

/-- UL MIMO with 2Tx: every P_CMAX from -40 to 29 dBm is in exactly one row. -/
theorem mimoTolerance2Tx_unique (p : Db) (h1 : -400 ≤ p) (h2 : p ≤ 290) :
    (mimoTolerance2Tx.filter (·.contains p)).length = 1 :=
  unique_of_range _ (-400) 691 (by decide +kernel) p h1 (by omega)

/-- UL MIMO with 3Tx. -/
theorem mimoTolerance3Tx_unique (p : Db) (h1 : -400 ≤ p) (h2 : p ≤ 290) :
    (mimoTolerance3Tx.filter (·.contains p)).length = 1 :=
  unique_of_range _ (-400) 691 (by decide +kernel) p h1 (by omega)

/-- UL MIMO with 4Tx. -/
theorem mimoTolerance4Tx_unique (p : Db) (h1 : -400 ≤ p) (h2 : p ≤ 290) :
    (mimoTolerance4Tx.filter (·.contains p)).length = 1 :=
  unique_of_range _ (-400) 691 (by decide +kernel) p h1 (by omega)

/-- The Tx diversity tables (6.2G.4) repeat the UL MIMO ones. -/
theorem txdTolerance_eq_mimo :
    txdTolerance2Tx = mimoTolerance2Tx ∧ txdTolerance4Tx = mimoTolerance4Tx := by
  exact ⟨rfl, rfl⟩

-- see AMB-3810104
/-- Table 6.2E.4.3-2 prints `26 ≤ P_CMAX < 23`, an empty range: no row covers
P_CMAX above 23 dBm and up to 26 dBm. -/
theorem slConcurrentTolerance_gap (p : Db) (h1 : 230 < p) (h2 : p ≤ 260) :
    toleranceRow slConcurrentTolerance p = none := by
  have hall : ∀ k ∈ List.range 30,
      toleranceRow slConcurrentTolerance (231 + (k : Int)) = none := by decide
  have := hall (p - 231).toNat (List.mem_range.mpr (by omega))
  have e : (231 : Int) + (((p - 231).toNat : Nat) : Int) = p := by omega
  rwa [e] at this

-- see AMB-3810104
/-- Table 6.2J.2D-1 prints `18 ≤ P_CMAX < 13`, an empty range: no row covers
P_CMAX from 8 dBm up to, not including, 13 dBm. -/
theorem atgMimoTolerance_gap (p : Db) (h1 : 80 ≤ p) (h2 : p < 130) :
    toleranceRow atgMimoTolerance p = none := by
  have hall : ∀ k ∈ List.range 50,
      toleranceRow atgMimoTolerance (80 + (k : Int)) = none := by decide
  have := hall (p - 80).toNat (List.mem_range.mpr (by omega))
  have e : (80 : Int) + (((p - 80).toNat : Nat) : Int) = p := by omega
  rwa [e] at this

end FiveGLean.TS38101
