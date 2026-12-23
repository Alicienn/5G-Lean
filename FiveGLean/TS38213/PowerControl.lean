/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 7.1.1, 7.2.1 and 7.3.1: uplink power control

PUSCH, PUCCH and SRS transmit power, the TPC command tables and the closed
loop adjustment state (accumulation and absolute modes).

All powers are integers in milli-dB (mdBm for absolute power), so the model is
executable and exact. `10·log₁₀ x` is computed by an integer algorithm
(`tenLog10`), correct within 2 mdB. The path loss term `α · PL` uses `α` in
percent (`α ∈ {0, 40, 50, 60, 70, 80, 90, 100}`) and rounds towards −∞.
The formulas are those of the equations of the clause; the parameter selection is in
`PuschParams.lean`, `PathLossRs.lean` and `PucchSrsPower.lean`, the closed loop states in
`ClosedLoop.lean`.
-/

namespace FiveGLean.TS38213

/-! ### Fixed point `10 log₁₀` -/

/-- `10·log₁₀ x` in milli-dB for `x ≥ 1`: the integer part of `log₂ x` plus 20
fractional bits obtained by repeated squaring, times `10·log₁₀ 2`. -/
def tenLog10 (x : Nat) : Int :=
  if x = 0 then 0 else
  let k := Nat.log2 x
  let sc : Nat := 2 ^ 40
  -- mantissa in [1, 2) scaled by 2^40
  let y0 := x * sc / 2 ^ k
  let rec frac : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | n + 1, y, acc =>
      let y2 := y * y / sc
      if y2 ≥ 2 * sc then frac n (y2 / 2) (2 * acc + 1) else frac n y2 (2 * acc)
  let f := frac 20 y0 0
  let l := k * 2 ^ 20 + f
  ((l * 3010299957 / (2 ^ 20 * 1000000) : Nat) : Int)

/-! ### TPC commands -/

/-- Table 7.1.1-1 (accumulated column): accumulated `δ` in dB (PUSCH). -/
def tpcAccumulated : Nat → Option Int
  | 0 => some (-1) | 1 => some 0 | 2 => some 1 | 3 => some 3 | _ => none

/-- Table 7.2.1-1: accumulated `δ` in dB (PUCCH); the same values as the accumulated column of
Table 7.1.1-1. -/
@[req "REQ-38213-7.2.1-107" "REQ-38213-7.2.1-108" "REQ-38213-7.2.1-109" "REQ-38213-7.2.1-110"]
def tpcAccumulatedPucch : Nat → Option Int
  | 0 => some (-1) | 1 => some 0 | 2 => some 1 | 3 => some 3 | _ => none

/-- The PUCCH table 7.2.1-1 is the accumulated column of Table 7.1.1-1. -/
theorem tpcAccumulatedPucch_eq : tpcAccumulatedPucch = tpcAccumulated := by
  funext n
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => rfl

/-- Table 7.1.1-1 (absolute column): absolute `δ` in dB (PUSCH). -/
@[req "REQ-38213-7.1.1-205"]
def tpcAbsolute : Nat → Option Int
  | 0 => some (-4) | 1 => some (-1) | 2 => some 1 | 3 => some 4 | _ => none

/-- The rows of Table 7.1.1-1, accumulated and absolute columns. -/
@[req "REQ-38213-7.1.1-217" "REQ-38213-7.1.1-218" "REQ-38213-7.1.1-219" "REQ-38213-7.1.1-220"]
theorem tpc_rows :
    (tpcAccumulated 0 = some (-1) ∧ tpcAbsolute 0 = some (-4)) ∧
      (tpcAccumulated 1 = some 0 ∧ tpcAbsolute 1 = some (-1)) ∧
      (tpcAccumulated 2 = some 1 ∧ tpcAbsolute 2 = some 1) ∧
      (tpcAccumulated 3 = some 3 ∧ tpcAbsolute 3 = some 4) := by
  decide

/-- Closed loop adjustment state update for one transmission occasion, in
milli-dB. In accumulation mode `δ` is added unless the UE has reached maximum
power and `δ ≥ 0`, or minimum power and `δ ≤ 0`; in absolute mode the state is
`δ`. `delta` is the sum of the TPC commands received in the window. -/
@[req "REQ-38213-7.1.1-193" "REQ-38213-7.1.1-194" "REQ-38213-7.1.1-204"]
def adjState (accumulate : Bool) (f delta : Int) (atMax atMin : Bool) : Int :=
  if accumulate then
    if (atMax && decide (0 ≤ delta)) || (atMin && decide (delta ≤ 0)) then f else f + delta
  else delta

/-- An accumulated state that has hit the power ceiling never grows. -/
theorem adjState_atMax_le (f delta : Int) (h : 0 ≤ delta) :
    adjState true f delta true false = f := by
  simp [adjState, h]

/-- An accumulated state at the power floor never decreases. -/
theorem adjState_atMin_ge (f delta : Int) (h : delta ≤ 0) :
    adjState true f delta false true = f := by
  simp [adjState, h]

/-- Without saturation the accumulated state is the running sum. -/
theorem adjState_acc (f delta : Int) : adjState true f delta false false = f + delta := by
  simp [adjState]

/-- The initial value after a reset or a random access response (`f = 0`). -/
def adjReset : Int := 0

/-! ### Transmit power -/

/-- Pathloss term `α · PL` with `α` in percent, milli-dB. -/
def alphaPl (alphaPct plMilli : Int) : Int := alphaPct * plMilli / 100

/-- `10 log₁₀(2^μ · M_RB)` in milli-dB for a bandwidth of `m` resource blocks. -/
def bwTerm (mu m : Nat) : Int := tenLog10 (2 ^ mu * m)

/-- Parameters of the PUSCH power formula (milli-dB / mdBm). -/
structure PuschPower where
  pcmax : Int
  p0 : Int
  mu : Nat
  mRb : Nat
  alphaPct : Int
  pl : Int
  deltaTf : Int
  f : Int

/-- Clause 7.1.1: `P_PUSCH = min(P_CMAX, P_0 + 10 log₁₀(2^μ M_RB) + α PL + Δ_TF + f)`. -/
@[req "REQ-38213-7.1.1-007" "REQ-38213-7.1.1-008" "REQ-38213-7.1.1-010"]
def puschPower (p : PuschPower) : Int :=
  min p.pcmax (p.p0 + bwTerm p.mu p.mRb + alphaPl p.alphaPct p.pl + p.deltaTf + p.f)

/-- Parameters of the PUCCH power formula. -/
structure PucchPower where
  pcmax : Int
  p0 : Int
  mu : Nat
  mRb : Nat
  pl : Int
  deltaF : Int
  deltaTf : Int
  g : Int

/-- Clause 7.2.1: `P_PUCCH = min(P_CMAX, P_0 + 10 log₁₀(2^μ M_RB) + PL + Δ_F + Δ_TF + g)`. -/
@[req "REQ-38213-7.2.1-007" "REQ-38213-7.2.1-008" "REQ-38213-7.2.1-010"]
def pucchPower (p : PucchPower) : Int :=
  min p.pcmax (p.p0 + bwTerm p.mu p.mRb + p.pl + p.deltaF + p.deltaTf + p.g)

/-- Parameters of the SRS power formula. -/
structure SrsPower where
  pcmax : Int
  p0 : Int
  mu : Nat
  mSrs : Nat
  alphaPct : Int
  pl : Int
  h : Int

/-- Clause 7.3.1: `P_SRS = min(P_CMAX, P_0 + 10 log₁₀(2^μ M_SRS) + α PL + h)`. -/
@[req "REQ-38213-7.3.1-001" "REQ-38213-7.3.1-002" "REQ-38213-7.3.1-004"]
def srsPower (p : SrsPower) : Int :=
  min p.pcmax (p.p0 + bwTerm p.mu p.mSrs + alphaPl p.alphaPct p.pl + p.h)

/-- The transmit power never exceeds the configured maximum output power. -/
theorem puschPower_le (p : PuschPower) : puschPower p ≤ p.pcmax := Int.min_le_left _ _

theorem pucchPower_le (p : PucchPower) : pucchPower p ≤ p.pcmax := Int.min_le_left _ _

theorem srsPower_le (p : SrsPower) : srsPower p ≤ p.pcmax := Int.min_le_left _ _

/-- A larger pathloss never lowers the PUSCH power: a UE farther from the gNB does not
transmit less (for `α ≥ 0`). -/
theorem puschPower_mono_pl (p : PuschPower) (pl : Int) (hα : 0 ≤ p.alphaPct) (h : p.pl ≤ pl) :
    puschPower p ≤ puschPower { p with pl := pl } := by
  have := Int.ediv_le_ediv (c := 100) (by decide) (Int.mul_le_mul_of_nonneg_left h hα)
  simp only [puschPower, alphaPl]
  omega

theorem srsPower_mono_pl (p : SrsPower) (pl : Int) (hα : 0 ≤ p.alphaPct) (h : p.pl ≤ pl) :
    srsPower p ≤ srsPower { p with pl := pl } := by
  have := Int.ediv_le_ediv (c := 100) (by decide) (Int.mul_le_mul_of_nonneg_left h hα)
  simp only [srsPower, alphaPl]
  omega

/-- PUCCH compensates the whole pathloss. -/
theorem pucchPower_mono_pl (p : PucchPower) (pl : Int) (h : p.pl ≤ pl) :
    pucchPower p ≤ pucchPower { p with pl := pl } := by
  simp only [pucchPower]
  omega

/-- A transmission is power limited when the formula exceeds `P_CMAX`. -/
def powerLimited (formula pcmax : Int) : Bool := decide (pcmax ≤ formula)

end FiveGLean.TS38213
