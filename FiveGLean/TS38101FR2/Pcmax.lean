/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Log
import FiveGLean.TS38101.CaPower

/-!
# TS 38.101-2 clauses 6.2.4, 6.2.5 and 6.2A.4: configured maximum output power

The UE configures its maximum output power; the specification bounds the peak
EIRP that results. The lower bound is the power class minimum lowered by the
allowed reductions and by a tolerance that grows with them. All values are in
tenths of dB. Sums of powers use a parametric monotone conversion to linear
units, shared with TS 38.101-1.
-/

namespace FiveGLean.TS38101FR2

open FiveGLean.TS38101 (Linear)

/-- Tolerance `T(∆P)` of the measured power (Tables 6.2.4-1 and 6.2.4-2; the
FR2-2 values are bracketed but equal). -/
def tolerance (dp : Db) : Db :=
  if dp ≤ 0 then 0
  else if dp ≤ 20 then 15
  else if dp ≤ 30 then 20
  else if dp ≤ 40 then 30
  else if dp ≤ 50 then 40
  else if dp ≤ 100 then 50
  else if dp ≤ 150 then 70
  else 80

/-- A larger reduction never has a smaller tolerance. -/
theorem tolerance_mono (a b : Int) (h : a ≤ b) : tolerance a ≤ tolerance b := by
  unfold tolerance
  repeat' split
  all_goals omega

theorem tolerance_nonneg (a : Int) : 0 ≤ tolerance a := by
  unfold tolerance
  repeat' split
  all_goals omega

/-- The parameters of the configured power of one carrier. -/
structure PcmaxInput where
  /-- Minimum peak EIRP of the power class. -/
  powerClass : Db
  /-- `∆P_IBE`. -/
  deltaPibe : Db
  mpr : Db
  ampr : Db
  /-- Peak EIRP relaxation `∆MB_P` (or `∆T_IB,P` in inter-band CA). -/
  deltaMb : Db
  /-- Power management reduction `P-MPR`. -/
  pmpr : Db
  eirpMax : Db
  trpMax : Db
  deriving Repr

/-- Lower bound of the measured peak EIRP. -/
def PcmaxInput.low (i : PcmaxInput) : Db :=
  i.powerClass + i.deltaPibe - max (max i.mpr i.ampr + i.deltaMb) i.pmpr -
    max (tolerance (max i.mpr i.ampr)) (tolerance i.pmpr)

/-- The configured power is set such that the measured peak EIRP `pumax` stays
between the lower bound and the maximum EIRP, and the total radiated power
`ptmax` within the maximum TRP. -/
@[req "REQ-38101-2-6.2.4-001"]
def withinPcmax (i : PcmaxInput) (pumax ptmax : Db) : Bool :=
  decide (i.low ≤ pumax ∧ pumax ≤ i.eirpMax ∧ ptmax ≤ i.trpMax)

/-- More reduction (MPR, A-MPR, P-MPR) lowers the lower bound, never raises it. -/
theorem PcmaxInput.low_antitone (i j : PcmaxInput) (h1 : i.powerClass = j.powerClass)
    (h2 : i.deltaPibe = j.deltaPibe) (h3 : i.deltaMb = j.deltaMb)
    (hm : i.mpr ≤ j.mpr) (ha : i.ampr ≤ j.ampr) (hp : i.pmpr ≤ j.pmpr) :
    j.low ≤ i.low := by
  unfold PcmaxInput.low
  have t1 := tolerance_mono (max i.mpr i.ampr) (max j.mpr j.ampr) (by omega)
  have t2 := tolerance_mono i.pmpr j.pmpr hp
  rw [h1, h2, h3]
  omega

/-- A measurement accepted for some reductions is still accepted when the UE may
reduce more. -/
theorem withinPcmax_mono (i j : PcmaxInput) (pumax ptmax : Int)
    (h1 : i.powerClass = j.powerClass) (h2 : i.deltaPibe = j.deltaPibe)
    (h3 : i.deltaMb = j.deltaMb) (h4 : i.eirpMax = j.eirpMax) (h5 : i.trpMax = j.trpMax)
    (hm : i.mpr ≤ j.mpr) (ha : i.ampr ≤ j.ampr) (hp : i.pmpr ≤ j.pmpr)
    (h : withinPcmax i pumax ptmax = true) : withinPcmax j pumax ptmax = true := by
  unfold withinPcmax at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  have := PcmaxInput.low_antitone i j h1 h2 h3 hm ha hp
  omega

/-- `∆P_IBE` is 1 dB only for a UE declaring `mpr-PowerBoost-FR2-r16`, configured
to use it, transmitting QPSK without MPR under `NS_200`. -/
def deltaPibe (declares configured qpsk ns200 : Bool) (mpr : Db) : Db :=
  if declares && configured && qpsk && ns200 && decide (mpr = 0) then 10 else 0

/-! ## Power management reduction -/

/-- Why a UE applies `P-MPR` (clause 6.2.4). -/
inductive PmprReason
  /-- Power density exposure limits, or unwanted emissions with simultaneous
  transmission on several radio access technologies. -/
  | exposureOrCoexistence
  /-- Exposure limits detected by proximity detection. -/
  | proximity
  /-- The uplink share exceeds the reported `maxUplinkDutyCycle-FR2`. -/
  | dutyCycleExceeded
  deriving DecidableEq, Repr

/-- `P-MPR` is applied only for the described cases. -/
@[req "REQ-38101-2-6.2.4-002"]
def pmprPermitted (reason : Option PmprReason) (pmpr : Db) : Bool :=
  decide (pmpr = 0) || reason.isSome

theorem pmprPermitted_without_reason (pmpr : Int) :
    pmprPermitted none pmpr = true ↔ pmpr = 0 := by simp [pmprPermitted]

/-- In conformance testing `P-MPR` is 0 dB, except when testing the uplink gap for
transmit power management. -/
@[req "REQ-38101-2-6.2.4-003"]
def conformancePmprOk (ulGapTest : Bool) (pmpr : Db) : Bool :=
  ulGapTest || decide (pmpr = 0)

/-! ## Uplink gap for power management (6.2.5) -/

/-- The peak EIRP gained with the gap configured and activated is at least
`max((EIRP_meas_peak − 23) + 10 log10(Z / 20), 3)` dB. -/
@[req "REQ-38101-2-6.2.5-001"]
def ulGapGainOk (gapOn gapOff eirpPeak : Db) (z : Nat) : Bool :=
  decide (30 ≤ gapOn - gapOff) && tenLogLe z 20 (gapOn - gapOff - (eirpPeak - 230))

/-- A longer uplink share asks for a larger gain: whatever passes for `z₂` passes
for any smaller `z₁`. -/
theorem ulGapGainOk_antitone (on off peak : Int) (z1 z2 : Nat) (h : z1 ≤ z2)
    (hz : ulGapGainOk on off peak z2 = true) : ulGapGainOk on off peak z1 = true := by
  unfold ulGapGainOk tenLogLe at hz ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
  refine ⟨hz.1, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)) hz.2

/-- The power with the gap is measured outside the gap symbols. -/
@[req "REQ-38101-2-6.2.5-002"]
def measuredOutsideGap (measured gap : List Nat) : Bool :=
  measured.all fun s => !gap.contains s

/-- The measurement lasts at least 4 seconds (in milliseconds). -/
@[req "REQ-38101-2-6.2.5-003"]
def ulGapPeriodOk (ms : Nat) : Bool := decide (4000 ≤ ms)

/-- The duty cycle `Z` used in the test: 20 when `maxUplinkDutyCycle-FR2` is below
20 or not reported, otherwise larger than it. -/
@[req "REQ-38101-2-6.2.5-004"]
def zSettingOk (maxDuty : Option Nat) (z : Nat) : Bool :=
  match maxDuty with
  | none => z == 20
  | some d => if d < 20 then z == 20 else decide (d < z)

/-- With the gap configured and activated, the reported `P-MPR` is below 3 dB. -/
@[req "REQ-38101-2-6.2.5-005"]
def reportedPmprOk (gapActive : Bool) (pmpr : Db) : Bool :=
  !gapActive || decide (pmpr < 30)

/-- Without the gap, at a duty cycle `z` above `maxUplinkDutyCycle-FR2`, the UE
sets the P bit of the power headroom report. -/
@[req "REQ-38101-2-6.2.5-006"]
def pBitOk (gapActive phrConfigured : Bool) (z maxDuty : Nat) (pBit : Bool) : Bool :=
  !(!gapActive && phrConfigured && decide (maxDuty < z)) || pBit

/-! ## Uplink gap in carrier aggregation (6.2A.5) -/

/-- The gain requirement holds in carrier aggregation with the peak EIRP of
clause 6.2A.1. -/
@[req "REQ-38101-2-6.2A.5-001"]
def caUlGapGainOk (gapOn gapOff eirpPeak : Db) (z : Nat) : Bool :=
  ulGapGainOk gapOn gapOff eirpPeak z

@[req "REQ-38101-2-6.2A.5-002"]
def caMeasuredOutsideGap (measured gap : List Nat) : Bool := measuredOutsideGap measured gap

@[req "REQ-38101-2-6.2A.5-003"]
def caUlGapPeriodOk (ms : Nat) : Bool := ulGapPeriodOk ms

/-- The duty cycle setting of the CA test is that of the single carrier test, all
carriers sharing the beam direction. -/
@[req "REQ-38101-2-6.2A.5-004"]
def caZSettingOk (maxDuty : Option Nat) (z : Nat) (ccBeams : List Nat) : Bool :=
  zSettingOk maxDuty z && ccBeams.all fun a => ccBeams.all (· == a)

@[req "REQ-38101-2-6.2A.5-005"]
def caReportedPmprOk (gapActive : Bool) (pmpr : Db) : Bool := reportedPmprOk gapActive pmpr

/-- In carrier aggregation the P bit is set without a gap whenever the power
headroom report is configured; no duty cycle condition is stated. -/
@[req "REQ-38101-2-6.2A.5-006"]
def caPBitOk (gapActive phrConfigured pBit : Bool) : Bool :=
  !(!gapActive && phrConfigured) || pBit

/-! ## Carrier aggregation (6.2A.4) -/

/-- Lower bound of the total peak EIRP of intra-band uplink CA: as for one carrier
without `∆P_IBE`. -/
def PcmaxInput.caLow (i : PcmaxInput) : Db := { i with deltaPibe := 0 }.low

/-- Intra-band uplink CA: the total of the linear powers of the carriers (same
power spectral density in each resource block) stays between the converted lower
bound and maximum EIRP, and the total radiated power within the maximum TRP. -/
@[req "REQ-38101-2-6.2A.4.1-001"]
def withinCaPcmax (L : Linear) (i : PcmaxInput) (pumax ptmax : List Db) : Bool :=
  decide (L.lin i.caLow ≤ L.sum pumax ∧ L.sum pumax ≤ L.lin i.eirpMax ∧
    L.sum ptmax ≤ L.lin i.trpMax)

/-- Adding carriers never lowers the total power. -/
theorem withinCaPcmax_sum_mono (L : Linear) (pumax extra : List Db) :
    L.sum pumax ≤ L.sum (pumax ++ extra) := by
  simp [Linear.sum]

/-- Inter-band uplink CA: each band meets the single carrier bounds, with
`∆T_IB,P,n` in place of the multiband relaxation. -/
@[req "REQ-38101-2-6.2A.4.2-001"]
def withinInterBandPcmax (bands : List (PcmaxInput × Db × Db)) : Bool :=
  bands.all fun b => withinPcmax b.1 b.2.1 b.2.2

/-! ## Simultaneous transmission in several directions (6.2K.4) -/

/-- `∆MPR_STxMP`: 3 dB (bracketed) when two TCI states are indicated for
simultaneous transmission. -/
def deltaStxMp (twoTciStates : Bool) : Db := if twoTciStates then 30 else 0

/-- Lower bound of the peak EIRP of one TCI state. -/
def PcmaxInput.stxLow (i : PcmaxInput) (twoTciStates : Bool) (deltaT : Db) : Db :=
  i.powerClass + i.deltaPibe -
    max (max i.mpr i.ampr + deltaStxMp twoTciStates + i.deltaMb) i.pmpr -
    max (tolerance (max i.mpr i.ampr + deltaStxMp twoTciStates)) (tolerance i.pmpr) - deltaT

/-- Each TCI state is within its bounds, the peak EIRP aggregated over the states
in one direction is below the maximum, and so is the total radiated power. -/
@[req "REQ-38101-2-6.2K.4-001"]
def withinStxPcmax (i : PcmaxInput) (twoTciStates : Bool) (deltaT : Db)
    (perState : List Db) (aggregated ptmax : Db) : Bool :=
  (perState.all fun p => decide (i.stxLow twoTciStates deltaT ≤ p ∧ p ≤ i.eirpMax)) &&
    decide (aggregated ≤ i.eirpMax ∧ ptmax ≤ i.trpMax)

/-- With a single TCI state and no `∆T`, the bound is that of one carrier. -/
theorem stxLow_single (i : PcmaxInput) : i.stxLow false 0 = i.low := by
  simp [PcmaxInput.stxLow, PcmaxInput.low, deltaStxMp]

end FiveGLean.TS38101FR2
