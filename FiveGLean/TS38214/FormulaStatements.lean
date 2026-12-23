/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Cast.Order.Field
import FiveGLean.Core.Spec
import FiveGLean.TS38214.Alloc
import FiveGLean.TS38214.Tbs
import FiveGLean.TS38214.PdschLimits
import FiveGLean.TS38214.PuschTbs
import FiveGLean.TS38214.PuschTdra
import FiveGLean.TS38214.PuschFdra
import FiveGLean.TS38214.PuschTiming
import FiveGLean.TS38214.Sidelink.Alloc
import FiveGLean.TS38214.Sidelink.Pool

/-!
# TS 38.214: the written form of formulas computed elsewhere

The models compute these quantities through shared encoders. Each theorem here states the
formula as the specification writes it.
-/

namespace FiveGLean.TS38214.FormulaStatements

open FiveGLean.TS38214 FiveGLean.TS38214.Sidelink

/-! ### Start and length encodings -/

/-- `SLIV = 14 · (14 - L + 1) + (14 - 1 - S)` when `L - 1 > 7`. -/
@[req "REQ-38214-5.1.2.1-016" "REQ-38214-6.1.2.1-024"]
theorem sliv_high (s l : Nat) (h : 7 < l - 1) :
    sliv s l = 14 * (14 - l + 1) + (14 - 1 - s) ∧ puschSliv s l = sliv s l := by
  refine ⟨?_, rfl⟩
  unfold sliv slEncode
  exact ite_eq_right (by omega)

/-- `RIV = N (L - 1) + RB_start` when `L - 1 ≤ ⌊N / 2⌋`. -/
@[req "REQ-38214-6.1.2.2.2-006"]
theorem riv_low (n s l : Nat) (h : l - 1 ≤ n / 2) : riv n s l = n * (l - 1) + s := by
  unfold riv slEncode
  exact ite_eq_left h

/-- `RIV = N (N - L + 1) + (N - 1 - RB_start)` otherwise; with `M` interlaces the same
form gives `M (M - L + 1) + (M - 1 - m0)`. -/
@[req "REQ-38214-5.1.2.2.2-010" "REQ-38214-6.1.2.2.2-009" "REQ-38214-6.1.2.2.3-016"]
theorem riv_high (n s l : Nat) (h : n / 2 < l - 1) :
    riv n s l = n * (n - l + 1) + (n - 1 - s) := by
  unfold riv slEncode
  exact ite_eq_right (by omega)

/-- From `M (M + 1) / 2` on, the interlace indication is a row of
Table 6.1.2.2.3-1: a start and a set of offsets. -/
@[req "REQ-38214-6.1.2.2.3-017"]
theorem interlacesOfRiv_extra (m v : Nat) (h : m * (m + 1) / 2 ≤ v) :
    interlacesOfRiv m v =
      (interlaceExtraRows[v - m * (m + 1) / 2]?).map fun r => r.2.map (r.1 + ·) := by
  unfold interlacesOfRiv
  exact ite_eq_right (by omega)

/-- Table 6.1.2.1-1, mapping type B: `S + L` lies in `{1, …, 14}` (`{1, …, 12}` with
extended cyclic prefix) for repetition type A and in `{1, …, 27}` (`{1, …, 23}`) for type
B. -/
@[req "REQ-38214-6.1.2.1-042" "REQ-38214-6.1.2.1-043"]
theorem puschSlValid_typeB_sum (extendedCp repTypeB : Bool) (s l : Nat)
    (h : puschSlValid extendedCp true repTypeB s l = true) :
    1 ≤ s + l ∧ s + l ≤
      (if repTypeB then (if extendedCp then 23 else 27)
        else (if extendedCp then 12 else 14)) := by
  cases extendedCp <;> cases repTypeB <;>
    simp [puschSlValid] at h ⊢ <;> omega

/-! ### Transport block size -/

/-- With one code block, `TBS = 8 ⌈(N'_info + 24) / 8⌉ - 24`. -/
@[req "REQ-38214-5.1.3.2-072"]
theorem tbsLarge_one (r np : Nat) (h : tbsBlocks r np = 1) :
    tbsLarge r np = 8 * cdiv (np + 24) 8 - 24 := by
  simp [tbsLarge, h]

/-! ### Frequency hopping in SBFD symbols -/

/-- Even hops start at `RB_start`. -/
@[req "REQ-38214-6.3.3-014"]
theorem sbfdHopStart_even (a n s o i : Nat) (h : i % 2 = 0) : sbfdHopStart a n s o i = s := by
  simp [sbfdHopStart, h]

/-- Odd hops start at `RB_ULSBstart + (RB_start - RB_ULSBstart + RB_offset) mod
N_ULSB`. -/
@[req "REQ-38214-6.3.3-004" "REQ-38214-6.3.3-009" "REQ-38214-6.3.3-015"
  "REQ-38214-6.3.3-022"]
theorem sbfdHopStart_odd (a n s o i : Nat) (h : i % 2 = 1) :
    sbfdHopStart a n s o i = a + (s - a + o) % n := by
  simp [sbfdHopStart, h]

/-! ### Sidelink -/

/-- With two resources, `FRIV = n_1 + Σ_{i=1}^{L-1} (N + 1 - i)`. -/
@[req "REQ-38214-8.1.5-030"]
theorem frivEncode2_sum (n l n1 : Nat) :
    frivEncode2 n l n1 = n1 + blockSum (fun i => n + 1 - i) 1 (l - 1) := by
  unfold frivEncode2
  rw [Nat.add_comm]
  rfl

/-- With three resources,
`FRIV = n_1 + n_2 (N + 1 - L) + Σ_{i=1}^{L-1} (N + 1 - i)²`. -/
@[req "REQ-38214-8.1.5-033"]
theorem frivEncode3_sum (n l n1 n2 : Nat) :
    frivEncode3 n l n1 n2 =
      n1 + n2 * (n + 1 - l) + blockSum (fun i => (n + 1 - i) * (n + 1 - i)) 1 (l - 1) := by
  unfold frivEncode3
  rw [Nat.add_comm]
  rfl

/-- `P' = ⌈T'_max / 10240 ms · P_rsvp⌉` with `P_rsvp` in milliseconds. -/
@[req "REQ-38214-8.1.7-003"]
theorem periodInLogicalSlots_ceil (tMax p : Nat) :
    periodInLogicalSlots tMax p = ⌈((tMax * p : Nat) : ℚ) / (10240 : Nat)⌉₊ := by
  symm
  have h10 : (0 : ℚ) < (10240 : Nat) := by norm_num
  have h1 : tMax * p ≤ periodInLogicalSlots tMax p * 10240 := by
    unfold periodInLogicalSlots; omega
  have h2 : periodInLogicalSlots tMax p * 10240 < tMax * p + 10240 := by
    unfold periodInLogicalSlots; omega
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ h10]
    exact_mod_cast h1
  · refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := 10240) ?_)
    have h3 : ((tMax * p : Nat) : ℚ) ≤
        (⌈((tMax * p : Nat) : ℚ) / (10240 : Nat)⌉₊ : ℚ) * (10240 : Nat) :=
      (div_le_iff₀ h10).mp (Nat.le_ceil _)
    have h4 : tMax * p ≤ ⌈((tMax * p : Nat) : ℚ) / (10240 : Nat)⌉₊ * 10240 := by
      exact_mod_cast h3
    omega

/-! ### Data rate and limited buffer conditions -/

private theorem rate_iff (s l k r : Nat) (hl : 0 < l) (hk : 0 < k) :
    (s : ℚ) / (l * ((1 / 1000) / k)) ≤ r * 1000000 ↔ s * k ≤ r * 1000 * l := by
  have hl' : (0 : ℚ) < l := by exact_mod_cast hl
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have e : (s : ℚ) / (l * ((1 / 1000) / k)) = (s * k) * 1000 / l := by
    field_simp
  rw [e, div_le_iff₀ hl']
  have e2 : (r : ℚ) * 1000000 * l = (r * 1000 * l) * 1000 := by ring
  rw [e2, mul_le_mul_iff_left₀ (by norm_num : (0 : ℚ) < 1000)]
  exact_mod_cast Iff.rfl

/-- `Σ_m V_m / (L · T_s) ≤ DataRateCC` for the PDSCH, with `T_s = 10^-3 / (2^μ · 14)` seconds
and the rate in Mbit/s. -/
@[req "REQ-38214-5.1.3-046"]
theorem withinCellRate_formula (mu l r : Nat) (b : List Nat) (hl : 0 < l) :
    PdschLimits.withinCellRate mu l b r = true ↔
      (b.sum : ℚ) / (l * ((1 / 1000) / ((2 ^ mu * 14 : Nat) : ℚ))) ≤ r * 1000000 := by
  rw [rate_iff _ _ _ _ hl (by positivity)]
  simp [PdschLimits.withinCellRate]

/-- The same condition for the PUSCH, with `N_symb^slot` symbols per slot. -/
@[req "REQ-38214-6.1.4-023"]
theorem puschSingleRateOk_formula (tbs : List PuschTbBlocks) (l mu n r : Nat) (hl : 0 < l)
    (hn : 0 < n) :
    puschSingleRateOk tbs l mu n r = true ↔
      (((tbs.map puschVbits).sum : Nat) : ℚ) / (l * ((1 / 1000) / ((2 ^ mu * n : Nat) : ℚ)))
        ≤ r * 1000000 := by
  rw [rate_iff _ _ _ _ hl (by positivity)]
  simp [puschSingleRateOk, Nat.mul_assoc]

/-- `2^max(0,μ-μ') · Σ_i ⌊C'_i/L_i⌋ x_i F_i > ⌈X/4⌉ · TBS_LBRM / R_LBRM` with `R_LBRM = 2/3`
(`⌈X/4⌉` is `(X + 3) / 4`). -/
@[req "REQ-38214-5.1.3-010"]
theorem overLbrmLimit_formula (mu muWide x tbsLbrm : Nat) (tbs : List PdschLimits.WindowTb) :
    PdschLimits.overLbrmLimit mu muWide x tbsLbrm tbs = true ↔
      (((x + 3) / 4 : Nat) : ℚ) * tbsLbrm / (2 / 3) <
        2 ^ (mu - muWide) *
          (((tbs.map fun t => t.codeBlocks / t.symbols * t.inWindow * t.bufferPerBlock).sum
            : Nat) : ℚ) := by
  simp only [PdschLimits.overLbrmLimit, decide_eq_true_eq]
  generalize (x + 3) / 4 = c
  generalize (tbs.map fun t => t.codeBlocks / t.symbols * t.inWindow * t.bufferPerBlock).sum = u
  rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 2 / 3),
    ← mul_lt_mul_iff_left₀ (by norm_num : (0 : ℚ) < 3)]
  have e : (2 : ℚ) ^ (mu - muWide) * u * (2 / 3) * 3 = 2 ^ (mu - muWide) * u * 2 := by ring
  rw [e]
  exact_mod_cast Iff.rfl

end FiveGLean.TS38214.FormulaStatements
