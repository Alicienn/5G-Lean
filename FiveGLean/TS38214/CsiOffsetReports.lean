/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.2.1.4.5 and 5.2.1.4.9 to 5.2.1.4.11: TDCP and `cjtc` reports

The quantisation tables of the TDCP amplitudes and phases, and of the delay, frequency and
phase offsets between CSI-RS resources.
-/

namespace FiveGLean.TS38214.CsiOffsetReports

/-! ### TDCP (clause 5.2.1.4.5) -/

/-- Table 5.2.1.4.5-1, `k_i` from 0 to 3: `a_i = 1 / (d √2^r)` as `(d, r)`. -/
@[req "REQ-38214-5.2.1.4.5-010" "REQ-38214-5.2.1.4.5-011" "REQ-38214-5.2.1.4.5-012"
  "REQ-38214-5.2.1.4.5-013"]
def tdcpRows0 : List (Nat × Nat) := [(256, 0), (128, 1), (128, 0), (64, 1)]

/-- Table 5.2.1.4.5-1, `k_i` from 4 to 7. -/
@[req "REQ-38214-5.2.1.4.5-016" "REQ-38214-5.2.1.4.5-017" "REQ-38214-5.2.1.4.5-018"
  "REQ-38214-5.2.1.4.5-019"]
def tdcpRows1 : List (Nat × Nat) := [(64, 0), (32, 1), (32, 0), (16, 1)]

/-- Table 5.2.1.4.5-1, `k_i` from 8 to 11. -/
@[req "REQ-38214-5.2.1.4.5-022" "REQ-38214-5.2.1.4.5-023" "REQ-38214-5.2.1.4.5-024"
  "REQ-38214-5.2.1.4.5-025"]
def tdcpRows2 : List (Nat × Nat) := [(16, 0), (8, 1), (8, 0), (4, 1)]

/-- Table 5.2.1.4.5-1, `k_i` from 12 to 15. -/
@[req "REQ-38214-5.2.1.4.5-028" "REQ-38214-5.2.1.4.5-029" "REQ-38214-5.2.1.4.5-030"
  "REQ-38214-5.2.1.4.5-031"]
def tdcpRows3 : List (Nat × Nat) := [(4, 0), (2, 1), (2, 0), (1, 1)]

/-- The whole table, indexed by `k_i`. -/
def tdcpTable : List (Nat × Nat) := tdcpRows0 ++ tdcpRows1 ++ tdcpRows2 ++ tdcpRows3

/-- Every entry is `a_i² = 2^-(16 - k_i)`. -/
theorem tdcpTable_sq : ∀ k : Fin 16,
    (tdcpTable.getD k.val (1, 0)).1 ^ 2 * 2 ^ (tdcpTable.getD k.val (1, 0)).2
      = 2 ^ (16 - k.val) := by decide

/-- The value `a_i` of the table. -/
noncomputable def tdcpA (k : Fin 16) : ℝ :=
  1 / ((tdcpTable.getD k.val (1, 0)).1 * Real.sqrt 2 ^ (tdcpTable.getD k.val (1, 0)).2)

/-- The reported TDCP amplitude of the index `k_i ∈ {0, …, 15}` is `1 - a_i`. -/
@[req "REQ-38214-5.2.1.4.5-005" "REQ-38214-5.2.1.4.5-006"]
noncomputable def tdcpAmplitude (k : Fin 16) : ℝ := 1 - tdcpA k

/-- The amplitudes of the `Y ≥ 1` configured delays, indicated by `k_TDCP = [k_1 … k_Y]`, one
index per delay. -/
@[req "REQ-38214-5.2.1.4.5-001"]
noncomputable def tdcpAmplitudes (kTdcp : List (Fin 16)) : List ℝ := kTdcp.map tdcpAmplitude

/-- The square of `a_i` is `2^-(16 - k_i)`. -/
theorem tdcpA_sq (k : Fin 16) : tdcpA k ^ 2 = 1 / 2 ^ (16 - k.val) := by
  have h := tdcpTable_sq k
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold tdcpA
  rw [div_pow, one_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, h2]
  congr 1
  exact_mod_cast h

/-- The phases are reported for `Y > 1` delays when `phaseReporting` is configured, one per
delay. -/
@[req "REQ-38214-5.2.1.4.5-032" "REQ-38214-5.2.1.4.5-034"]
def tdcpPhaseCount (y : Nat) (phaseReporting : Bool) : Nat :=
  if 1 < y ∧ phaseReporting = true then y else 0

/-- The TDCP phase `e^{j 2π c_i / 16}` of the index `c_i ∈ {0, …, 15}`. -/
@[req "REQ-38214-5.2.1.4.5-036" "REQ-38214-5.2.1.4.5-037"]
noncomputable def tdcpPhase (c : Fin 16) : ℂ :=
  Complex.exp ((2 * Real.pi * c.val / 16 : ℝ) * Complex.I)

/-- A phase has unit modulus. -/
theorem norm_tdcpPhase (c : Fin 16) : ‖tdcpPhase c‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-! ### Delay offset (clause 5.2.1.4.9) -/

/-- `A_D` is half the cyclic prefix or the whole of it, and `M_D` is 32, 64, 128 or 256. -/
def delayConfigValid (cp a : ℚ) (m : Nat) : Bool :=
  (a == cp / 2 || a == cp) && [32, 64, 128, 256].contains m

/-- The lower end `δ_i = i A_D / (M_D - 1)` of interval `i`, `none` standing for
`δ_{M_D} = ∞`. -/
@[req "REQ-38214-5.2.1.4.9-010"]
def delayBound (a : ℚ) (m i : Nat) : Option ℚ :=
  if i < m then some (i * a / (m - 1 : Nat)) else none

/-- The mapping of a configured delay offset report: with `A_D ∈ {CP/2, CP}` and
`M_D ∈ {32, 64, 128, 256}`, the bound `δ_i` (`none` is infinity, so `δ_M = ∞`). -/
@[req "REQ-38214-5.2.1.4.9-011"]
def delayMapping (cp a : ℚ) (m i : Nat) : Option (Option ℚ) :=
  if delayConfigValid cp a m then some (delayBound a m i) else none

/-- The reported index of a delay offset `d ≥ 0`: the interval `[δ_i, δ_{i+1})` holding
it. -/
@[req "REQ-38214-5.2.1.4.9-001" "REQ-38214-5.2.1.4.9-007"]
def delayIndex (a : ℚ) (m : Nat) (d : ℚ) : Nat :=
  min ⌊d * (m - 1 : Nat) / a⌋₊ (m - 1)

theorem delayIndex_lt (a : ℚ) (m : Nat) (d : ℚ) (hm : 0 < m) : delayIndex a m d < m := by
  unfold delayIndex
  omega

/-- The offset is not below the lower end of its interval. -/
theorem delayBound_le (a : ℚ) (m : Nat) (d : ℚ) (ha : 0 < a) (hm : 1 < m) (hd : 0 ≤ d) :
    (delayIndex a m d : ℚ) * a / (m - 1 : Nat) ≤ d := by
  have hm' : (0 : ℚ) < (m - 1 : Nat) := by exact_mod_cast (show 0 < m - 1 by omega)
  rw [div_le_iff₀ hm']
  have h1 : (delayIndex a m d : ℚ) ≤ (⌊d * (m - 1 : Nat) / a⌋₊ : ℚ) := by
    exact_mod_cast Nat.min_le_left _ _
  have h2 : (⌊d * (m - 1 : Nat) / a⌋₊ : ℚ) ≤ d * (m - 1 : Nat) / a :=
    Nat.floor_le (by positivity)
  have h3 := le_trans h1 h2
  rwa [le_div_iff₀ ha] at h3

/-- The index `M_D - 1`, the interval `[A_D, ∞)`, is exactly the out of range offsets. -/
@[req "REQ-38214-5.2.1.4.9-012"]
theorem delayIndex_outOfRange (a : ℚ) (m : Nat) (d : ℚ) (ha : 0 < a) (hm : 1 < m) :
    delayIndex a m d = m - 1 ↔ a ≤ d := by
  have hm' : (0 : ℚ) < (m - 1 : Nat) := by exact_mod_cast (show 0 < m - 1 by omega)
  unfold delayIndex
  rw [min_eq_right_iff, Nat.le_floor_iff' (by omega), le_div_iff₀ ha, mul_comm d]
  exact mul_le_mul_iff_right₀ hm'

/-! ### Frequency offset (clause 5.2.1.4.10) -/

/-- The index `k_n` of a set is one of `0, …, M_FO - 1`. -/
@[req "REQ-38214-5.2.1.4.10-007"]
def frequencyIndexValid (m k : Nat) : Bool := decide (k < m)

/-- `A_FO` is 0.1 or 0.2 ppm and `M_FO` is 16, 32 or 256. -/
@[req "REQ-38214-5.2.1.4.10-014"]
def frequencyConfigValid (aPpm : ℚ) (m : Nat) : Bool :=
  (aPpm == 1 / 10 || aPpm == 1 / 5) && [16, 32, 256].contains m

/-- The frequency offset of index `k`: `k A_FO / (M_FO - 1)` up to `M_FO - 2`, and
`invalid` (`none`) for `M_FO - 1`. -/
@[req "REQ-38214-5.2.1.4.10-001" "REQ-38214-5.2.1.4.10-011" "REQ-38214-5.2.1.4.10-012"]
def frequencyOffset (a : ℚ) (m k : Nat) : Option ℚ :=
  if k < m - 1 then some (k * a / (m - 1 : Nat)) else none

/-- A valid frequency offset is below `A_FO`. -/
theorem frequencyOffset_lt (a : ℚ) (m k : Nat) (v : ℚ) (ha : 0 < a)
    (h : frequencyOffset a m k = some v) : v < a := by
  unfold frequencyOffset at h
  split at h
  · rename_i hk
    cases h
    have hm' : (0 : ℚ) < (m - 1 : Nat) := by exact_mod_cast (show 0 < m - 1 by omega)
    rw [div_lt_iff₀ hm', mul_comm a]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) ha
  · cases h

/-! ### Phase offset (clause 5.2.1.4.11) -/

/-- `M_Φ` is 16 or 32. -/
@[req "REQ-38214-5.2.1.4.11-027"]
def phaseConfigValid (m : Nat) : Bool := m == 16 || m == 32

/-- The phase offset of index `p` as a fraction of a turn: `p / (M_Φ - 1)` up to
`M_Φ - 2`, and `invalid` (`none`) for `M_Φ - 1`; the same mapping applies to the wideband
value and to each subband value. -/
@[req "REQ-38214-5.2.1.4.11-018" "REQ-38214-5.2.1.4.11-019" "REQ-38214-5.2.1.4.11-024"
  "REQ-38214-5.2.1.4.11-025"]
def phaseTurns (m p : Nat) : Option ℚ :=
  if p < m - 1 then some (p / (m - 1 : Nat)) else none

theorem phaseTurns_lt_one (m p : Nat) (v : ℚ) (h : phaseTurns m p = some v) : v < 1 := by
  unfold phaseTurns at h
  split at h
  · rename_i hp
    cases h
    have hm' : (0 : ℚ) < (m - 1 : Nat) := by exact_mod_cast (show 0 < m - 1 by omega)
    rw [div_lt_one hm']
    exact_mod_cast hp
  · cases h

/-- The number of reported phase values: one per resource other than the reference with
`wideband`, else one per resource and configured subband. -/
@[req "REQ-38214-5.2.1.4.11-001" "REQ-38214-5.2.1.4.11-008"]
def phaseReportCount (nTrp nSubbands : Nat) (wideband : Bool) : Nat :=
  if wideband then nTrp - 1 else (nTrp - 1) * nSubbands

/-- The position of `p_{n,s}` in the report: resources first, subbands within. -/
@[req "REQ-38214-5.2.1.4.11-011"]
def phasePosition (nSubbands n s : Nat) : Nat := n * nSubbands + s

theorem phasePosition_lt (nTrp nSubbands n s : Nat) (hn : n < nTrp - 1) (hs : s < nSubbands) :
    phasePosition nSubbands n s < phaseReportCount nTrp nSubbands false := by
  have h : (n + 1) * nSubbands ≤ (nTrp - 1) * nSubbands := Nat.mul_le_mul_right _ hn
  rw [Nat.add_mul] at h
  unfold phasePosition phaseReportCount
  simp only [Bool.false_eq_true, ite_false]
  omega

/-! ### Tests -/

#guard tdcpTable.length == 16
#guard delayIndex 4 33 (1 / 8) == 1
#guard delayIndex 4 33 100 == 32
#guard frequencyOffset (1 / 5) 16 15 == none
#guard phaseTurns 16 5 == some (1 / 3)
#guard phaseReportCount 4 3 false == 9

end FiveGLean.TS38214.CsiOffsetReports
