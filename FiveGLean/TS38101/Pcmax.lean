/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Data.Tolerance
import FiveGLean.TS38101.Relaxation
import FiveGLean.TS38101.DefaultClass

/-!
# TS 38.101-1 clause 6.2.4: configured maximum output power

The UE chooses P_CMAX,f,c within `[P_CMAX_L, P_CMAX_H]`, and the measured power
P_UMAX must lie within a tolerance window around these bounds. All values are in
tenths of dB or dBm.

* `pcmaxLow_le_high`: the bounds are consistent.
* `pcmaxLow_antitone_*`: more MPR, A-MPR or P-MPR never raises the lower bound.
* `pcmaxTolerance_unique`: the tolerance table gives exactly one row for every
  P_CMAX between -40 and 33 dBm.
-/

namespace FiveGLean.TS38101

/-- The parameters of the P_CMAX equations for one serving cell. `pEmax` is
`p-Max` or `additionalPmax` if configured, `pPowerClass` the nominal power of
Table 6.2.1-1, `dPClass` ∆P_PowerClass, `dPBoost` ∆P_PowerBoost, `dTib`, `dTc`
and `dTrxSrs` the relaxations ∆T_IB,c, ∆T_C,c and ∆T_RxSRS, and `pmpr` P-MPR_c. -/
structure PcmaxInput where
  pEmax : Option Db
  pPowerClass : Db
  dPClass : Db := 0
  dPBoost : Db := 0
  mpr : Db := 0
  dMpr : Db := 0
  aMpr : Db := 0
  dTib : Db := 0
  dTc : Db := 0
  dTrxSrs : Db := 0
  pmpr : Db := 0
  deriving DecidableEq, Repr

/-- Minimum of an optional P-Max limit and a value. -/
def capped (limit : Option Db) (v : Db) : Db :=
  match limit with
  | some l => min l v
  | none => v

/-- The total reduction subtracted from the power class in the lower bound:
`MAX(MAX(MPR + ∆MPR, A-MPR) + ∆T_IB + ∆T_C + ∆T_RxSRS, P-MPR)`. -/
def PcmaxInput.reduction (i : PcmaxInput) : Db :=
  max (max (i.mpr + i.dMpr) i.aMpr + i.dTib + i.dTc + i.dTrxSrs) i.pmpr

/-- `P_PowerClass - ∆P_PowerClass + ∆P_PowerBoost`. -/
def PcmaxInput.classPower (i : PcmaxInput) : Db := i.pPowerClass - i.dPClass + i.dPBoost

/-- `P_CMAX_L,f,c`. -/
def PcmaxInput.low (i : PcmaxInput) : Db :=
  capped (i.pEmax.map (· - i.dTc)) (i.classPower - i.reduction)

/-- `P_CMAX_H,f,c`. -/
def PcmaxInput.high (i : PcmaxInput) : Db := capped i.pEmax i.classPower

/-- The lower bound never exceeds the upper one when ∆T_C and P-MPR are not
negative. -/
theorem pcmaxLow_le_high (i : PcmaxInput) (hc : 0 ≤ i.dTc) (hp : 0 ≤ i.pmpr) :
    i.low ≤ i.high := by
  have hr : 0 ≤ i.reduction := by
    unfold PcmaxInput.reduction
    omega
  unfold PcmaxInput.low PcmaxInput.high capped
  cases i.pEmax with
  | none => simp only [Option.map_none]; omega
  | some e => simp only [Option.map_some]; omega

theorem pcmaxLow_antitone_reduction (i j : PcmaxInput) (he : i.pEmax = j.pEmax)
    (hc : i.dTc = j.dTc) (hk : i.classPower = j.classPower) (h : i.reduction ≤ j.reduction) :
    j.low ≤ i.low := by
  unfold PcmaxInput.low capped
  rw [← he, ← hc, ← hk]
  cases i.pEmax with
  | none => simp only [Option.map_none]; omega
  | some e => simp only [Option.map_some]; omega

theorem pcmaxLow_antitone_mpr (i : PcmaxInput) {m m' : Db} (h : m ≤ m') :
    ({ i with mpr := m' } : PcmaxInput).low ≤ ({ i with mpr := m } : PcmaxInput).low :=
  pcmaxLow_antitone_reduction _ _ rfl rfl rfl (by simp only [PcmaxInput.reduction]; omega)

theorem pcmaxLow_antitone_aMpr (i : PcmaxInput) {m m' : Db} (h : m ≤ m') :
    ({ i with aMpr := m' } : PcmaxInput).low ≤ ({ i with aMpr := m } : PcmaxInput).low :=
  pcmaxLow_antitone_reduction _ _ rfl rfl rfl (by simp only [PcmaxInput.reduction]; omega)

/-! ## Power management (P-MPR) -/

/-- The only two reasons for which a UE may apply P-MPR: electromagnetic energy
absorption requirements together with unwanted emissions or self-desense under
simultaneous transmission on several RATs, or absorption requirements met with
proximity detection. -/
inductive PmprCause
  | absorptionAndMultiRat
  | absorptionWithProximity
  deriving DecidableEq, Repr

/-- The P-MPR a UE applies: its own value when one of the causes holds, and 0
otherwise and in conducted conformance testing. -/
@[req "REQ-38101-1-6.2.4-004" "REQ-38101-1-6.2.4-005"]
def appliedPmpr (cause : Option PmprCause) (conductedTest : Bool) (wanted : Db) : Db :=
  if conductedTest then 0 else
    match cause with
    | some _ => wanted
    | none => 0

/-- In conformance testing the configured power bounds do not depend on the
UE's power management value. -/
theorem pcmax_conformance_pmpr (i : PcmaxInput) (c : Option PmprCause) (x y : Db) :
    ({ i with pmpr := appliedPmpr c true x } : PcmaxInput).low =
      ({ i with pmpr := appliedPmpr c true y } : PcmaxInput).low := rfl

/-! ## Tolerance and the measured maximum output power -/

/-- The row of a tolerance table containing `p`. -/
def toleranceRow (t : List ToleranceRow) (p : Db) : Option ToleranceRow := t.find? (·.contains p)

/-- `T(P_CMAX)` of Table 6.2.4-1; `none` outside the table. -/
def tolerance (p : Db) : Option Db := (toleranceRow pcmaxTolerance p).map (·.low)

/-- Every P_CMAX between -40 and 33 dBm lies in exactly one row of the table. -/
theorem pcmaxTolerance_unique (p : Db) (h1 : -400 ≤ p) (h2 : p ≤ 330) :
    (pcmaxTolerance.filter (·.contains p)).length = 1 := by
  have hall : ∀ n ∈ List.range 731,
      (pcmaxTolerance.filter (·.contains ((n : Int) - 400))).length = 1 := by decide +kernel
  have := hall (p + 400).toNat (List.mem_range.mpr (by omega))
  have e : (((p + 400).toNat : Nat) : Int) - 400 = p := by omega
  rwa [e] at this

/-- The measured maximum output power window
`P_CMAX_L - MAX{T_L, T(P_CMAX_L)} ≤ P_UMAX ≤ P_CMAX_H + T(P_CMAX_H)`, where
`tl` is the lower tolerance of the band in Table 6.2.1-1. Outside the tolerance
table the window is undefined. -/
@[req "REQ-38101-1-6.2.4-007"]
def pumaxWithin (i : PcmaxInput) (tl pumax : Db) : Bool :=
  match tolerance i.low, tolerance i.high with
  | some tLow, some tHigh =>
    decide (i.low - max tl tLow ≤ pumax) && decide (pumax ≤ i.high + tHigh)
  | _, _ => false

/-- The lower tolerance `T_L,c` of a band entry, relaxed by 1.5 dB when the
allocation lies within 4 MHz of a band edge for a band with table note 3, and by
0.3 dB for the bands with note 4. -/
def lowerTolerance (e : PowerEntry) (nearBandEdge : Bool) : Db :=
  e.tolDown + (if e.notes.contains 3 && nearBandEdge then 15 else 0) +
    (if e.notes.contains 4 then 3 else 0)

/-- ∆T_C,c is 1.5 dB exactly when table note 3 applies. -/
def deltaTc (e : PowerEntry) (nearBandEdge : Bool) : Db :=
  if e.notes.contains 3 && nearBandEdge then 15 else 0

/-- A UE transmitting exactly at its upper bound is inside the window, whenever
the window is defined. -/
theorem pumaxWithin_high (i : PcmaxInput) (tl : Db) (hc : 0 ≤ i.dTc) (hp : 0 ≤ i.pmpr)
    (tLow tHigh : Db) (hl : tolerance i.low = some tLow) (hh : tolerance i.high = some tHigh)
    (h0 : 0 ≤ tLow) (h1 : 0 ≤ tHigh) : pumaxWithin i tl i.high = true := by
  have := pcmaxLow_le_high i hc hp
  simp only [pumaxWithin, hl, hh, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## Power boosting ∆P_PowerBoost -/

/-- The conditions of clause 6.2.4 for ∆P_PowerBoost. `symbolsUlPercent` is the
uplink share of the evaluation period. -/
structure BoostInput where
  supported : Bool
  configured : Bool
  pEmaxRoom : Bool
  cls : PowerClass
  tddBand : Bool
  dPClass : Db
  dftSPi2OrQpsk : Bool
  innerRegion : Bool
  duty : DutyInput
  deriving Repr

/-- Uplink share is below 90 % of the class 2 duty cycle limit. -/
def pc2BoostDutyOk (d : DutyInput) : Bool :=
  match d.capPc2, d.capMpe with
  | none, none => decide (10 * d.ulPercent < 9 * 50)
  | some c, none => decide (10 * d.ulPercent < 9 * c)
  | none, some m => decide (10 * d.ulPercent < 9 * (2 * m))
  | some c, some m => decide (10 * d.ulPercent < 9 * c) && decide (10 * d.ulPercent < 9 * (2 * m))

/-- ∆P_PowerBoost: 1 dB for power class 3, 0.5 dB for power class 2 when every
condition holds, 0 otherwise. -/
def deltaPBoost (b : BoostInput) : Db :=
  if !(b.supported && b.configured && b.pEmaxRoom && b.dPClass == 0 && b.dftSPi2OrQpsk &&
      b.innerRegion) then 0
  else
    match b.cls with
    | .pc3 => if b.duty.ulPercent < 80 then 10 else 0
    | .pc2 => if b.tddBand && pc2BoostDutyOk b.duty then 5 else 0
    | _ => 0

/-- The boost is at most 1 dB and applies only to power classes 2 and 3 with no
power class fallback. -/
theorem deltaPBoost_spec (b : BoostInput) :
    (deltaPBoost b = 0 ∨ deltaPBoost b = 5 ∨ deltaPBoost b = 10) ∧
      (deltaPBoost b ≠ 0 → b.dPClass = 0 ∧ (b.cls = .pc2 ∨ b.cls = .pc3)) := by
  unfold deltaPBoost
  by_cases hd : b.dPClass = 0
  · repeat' split
    all_goals simp_all
  · have : (b.dPClass == 0) = false := by simpa using hd
    simp [this]

end FiveGLean.TS38101
