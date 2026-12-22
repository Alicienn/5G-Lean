/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.TxTiming

/-!
# TS 38.133 clauses 7.1.2.1 to 7.1.2.4: gradual and one shot timing adjustment

Gradual adjustment (baseline, RedCap, satellite, ATG), the one shot adjustment at a TCI state
switch for FR2 power class 6, and the autonomous TA adjustment at cell reselection in
RRC_INACTIVE for positioning SRS.

Errors and adjustments are in `T_c`; limits are in hundredths of `64 T_c`. An adjustment trace is
a list of `(time in ms, signed adjustment in T_c)`. For satellite access and ATG the trace holds
the adjustments apart from the changes of `N_TA,adj` due to position updates.
-/

namespace FiveGLean.TS38133.TxAdjust

open FiveGLean.TS38133.TxTiming
open FiveGLean.TS38211.Frame

/-- Limits of one adjustment category: maximum step `T_q`, minimum aggregate rate `T_p` per
second (both in hundredths of `64 T_c`), and the window of the maximum aggregate rate in ms. -/
structure Limits where
  tq : Nat
  tp : Nat
  windowMs : Nat := 200
  /-- Factor applied to `T_q` in the maximum aggregate rate. -/
  aggFactor : Nat := 1
  deriving DecidableEq, Repr

/-- Table 7.1.2.1-1. `highSpeedPc6` selects `K = 4.5` instead of `2.5` in FR2-1. The maximum rate
window is 200 ms up to 120 kHz and 100 ms from 480 kHz. -/
@[req "REQ-38133-7.1.2.1-007"]
def limitsBase (fr : Fr) (ulScs : Nat) (highSpeedPc6 : Bool) : Option Limits :=
  match fr, ulScs with
  | .fr1, 15 | .fr1, 30 | .fr1, 60 => some { tq := 550, tp := 550 }
  | .fr2_1, 60 | .fr2_1, 120 => some { tq := if highSpeedPc6 then 450 else 250, tp := 250 }
  | .fr2_2, 120 => some { tq := 250, tp := 250 }
  | .fr2_2, 480 | .fr2_2, 960 => some { tq := 80, tp := 80, windowMs := 100 }
  | _, _ => none

/-- Table 7.1A.2.1-1 (RedCap): FR1 and FR2, always a 200 ms window. -/
@[req "REQ-38133-7.1A.2.1-005"]
def limitsRedCap (fr : Fr) (ulScs : Nat) : Option Limits :=
  if fr = .fr2_2 then none else limitsBase fr ulScs false

/-- Table 7.1C.2.1-1. A mobile FR2-NTN UE may aggregate `3 * T_q` per 200 ms, a fixed or FR1-NTN
UE only `T_q`. -/
@[req "REQ-38133-7.1C.2.1-006" "REQ-38133-7.1C.2.1-007"]
def limitsNtn (band : NtnBand) (ulScs : Nat) (mobileVsat : Bool) : Option Limits :=
  match band, ulScs with
  | .fr1Ntn, 15 | .fr1Ntn, 30 => some { tq := 550, tp := 550 }
  | .fr2Ntn, 60 | .fr2Ntn, 120 =>
    some { tq := 250, tp := 250, aggFactor := if mobileVsat then 3 else 1 }
  | _, _ => none

/-- RedCap with satellite access uses the FR1-NTN limits. -/
@[req "REQ-38133-7.1E.2.1-001"]
def limitsRedCapNtn (ulScs : Nat) : Option Limits := limitsNtn .fr1Ntn ulScs false

/-- Table 7.1D.2.1-1 (ATG, FR1 only). -/
@[req "REQ-38133-7.1D.2.1-005"]
def limitsAtg (ulScs : Nat) : Option Limits :=
  if ulScs = 15 ∨ ulScs = 30 then some { tq := 950, tp := 950 } else none

/-- Largest magnitude of one adjustment, in `T_c` (rounded down). -/
def maxStepTc (l : Limits) : Nat := l.tq * kappa / 100

/-- One autonomous adjustment of the error `errTc` (UE timing minus reference timing): nothing when
the error is within `T_e`, otherwise a move towards the reference of at most `T_q`. -/
@[req "REQ-38133-7.1.2.1-002" "REQ-38133-7.1C.2.1-001"]
def adjustStep (l : Limits) (te : Nat) (errTc : Int) : Int :=
  if within errTc te then errTc
  else if 0 ≤ errTc then errTc - min errTc (maxStepTc l)
  else errTc - max errTc (-(maxStepTc l : Int))

/-- The reference timing of the adjustment is `(N_TA + N_TA,offset + adjustments) * T_c` before the
downlink timing of the reference cell; the error is measured against it. -/
@[req "REQ-38133-7.1.2.1-003" "REQ-38133-7.1A.2.1-001" "REQ-38133-7.1C.2.1-002"
  "REQ-38133-7.1D.2.1-001"]
def timingErrorTc (actualTc dlTc nTA off adjCommon adjUe : Int) : Int :=
  actualTc - ulTimingTc dlTc nTA off adjCommon adjUe

/-- One adjustment never moves the timing by more than `T_q`. -/
theorem adjustStep_bounded (l : Limits) (te : Nat) (e : Int) :
    (e - adjustStep l te e).natAbs ≤ maxStepTc l := by
  unfold adjustStep
  split
  · simp
  · split <;> omega

/-- One adjustment never increases the magnitude of the error. -/
theorem adjustStep_le (l : Limits) (te : Nat) (e : Int) :
    (adjustStep l te e).natAbs ≤ e.natAbs := by
  unfold adjustStep
  split
  · omega
  · split <;> omega

/-- While the error exceeds `T_e` and `T_q` is not zero, each step strictly reduces it. -/
theorem adjustStep_lt (l : Limits) (te : Nat) (e : Int) (h : within e te = false)
    (hq : 0 < maxStepTc l) : (adjustStep l te e).natAbs < e.natAbs := by
  have he : e ≠ 0 := by
    intro h0; subst h0; simp [within] at h
  unfold adjustStep
  simp only [h]
  split
  · next h' => exact absurd h' (by decide)
  · split <;> omega

/-- Total magnitude of the adjustments of a trace in the window `[startMs, startMs + widthMs)`. -/
def adjustedIn (trace : List (Nat × Int)) (startMs widthMs : Nat) : Nat :=
  ((trace.filter fun a => startMs ≤ a.1 && a.1 < startMs + widthMs).map fun a => a.2.natAbs).sum

/-- Rule 1: the magnitude of every single adjustment is at most `T_q`. -/
@[req "REQ-38133-7.1.2.1-005" "REQ-38133-7.1A.2.1-003" "REQ-38133-7.1C.2.1-004"
  "REQ-38133-7.1D.2.1-003"]
def stepsOk (l : Limits) (trace : List (Nat × Int)) : Bool :=
  trace.all fun a => within a.2 l.tq

/-- Rule 2: within a second that starts with an error exceeding `T_e` by `excessTc`, the aggregate
adjustment is at least `T_p` (or the excess, when that is smaller). -/
@[req "REQ-38133-7.1.2.1-006" "REQ-38133-7.1A.2.1-004" "REQ-38133-7.1C.2.1-005"
  "REQ-38133-7.1D.2.1-004"]
def minRateOk (l : Limits) (trace : List (Nat × Int)) (startMs excessTc : Nat) : Bool :=
  min (l.tp * kappa / 100) excessTc ≤ adjustedIn trace startMs 1000

/-- Rule 3: in any window the aggregate adjustment is at most `T_q` (times the mobile VSAT factor).
It is enough to check the windows that start at an adjustment. -/
def maxRateOk (l : Limits) (trace : List (Nat × Int)) : Bool :=
  trace.all fun a => adjustedIn trace a.1 l.windowMs * 100 ≤ l.aggFactor * l.tq * kappa

/-- All adjustments of a UE uplink follow the three rules. -/
@[req "REQ-38133-7.1.2.1-004" "REQ-38133-7.1A.2.1-002" "REQ-38133-7.1C.2.1-003"
  "REQ-38133-7.1D.2.1-002"]
def adjustmentRulesOk (l : Limits) (trace : List (Nat × Int)) (startMs excessTc : Nat) : Bool :=
  stepsOk l trace && minRateOk l trace startMs excessTc && maxRateOk l trace

/-- The rules apply to each TAG separately, whether or not the reference cell is subject to CCA
(the model has no CCA input). -/
@[req "REQ-38133-7.1.2.1-008" "REQ-38133-7.1.2.1-001"]
def adjustmentRulesOkPerTag (tags : List (Limits × List (Nat × Int) × Nat × Nat)) : Bool :=
  tags.all fun t => adjustmentRulesOk t.1 t.2.1 t.2.2.1 t.2.2.2

#guard adjustStep { tq := 550, tp := 550 } 1200 1000 = 648
#guard adjustStep { tq := 550, tp := 550 } 1200 (-1000) = -648
#guard adjustStep { tq := 550, tp := 550 } 1200 500 = 500
#guard stepsOk { tq := 550, tp := 550 } [(0, 352), (100, -352)]
#guard !maxRateOk { tq := 550, tp := 550 } [(0, 352), (100, -352)]
#guard maxRateOk { tq := 550, tp := 550 } [(0, 352), (200, -352)]

/-! ## One shot adjustment at a TCI state switch (7.1.2.3) -/

/-- Inputs of the FR2 power class 6 rule with `highSpeedLargeOneStepUL-TimingFR2-r17` enabled. -/
structure TciSwitch where
  supportsInd : Bool
  /-- The cross-RRH TCI state indicator of the MAC CE, when present. -/
  crossRrhIndicator : Option Bool
  tOld : Int
  tNew : Int
  /-- Cyclic prefix length in `T_c`. -/
  cp : Nat
  targetInActiveList : Bool

/-- Outcome: keep the gradual adjustment of 7.1.2.1, or jump by twice the downlink timing change
with a given error limit around the new timing. -/
inductive TciOutcome
  | gradual
  | oneShot (ulTc : Int) (limit : Nat)
  deriving DecidableEq, Repr

/-- `T_new - (N_TA + N_TA,offset) + 2 (T_old - T_new)`. -/
def oneShotTiming (s : TciSwitch) (nTA off : Int) : Int :=
  s.tNew - (nTA + off) + 2 * (s.tOld - s.tNew)

/-- The first uplink transmission after the switch. `te` is the `T_e` of 7.1.2; `7 * 64 T_c`
replaces it when the target state is not in the active TCI state list. -/
@[req "REQ-38133-7.1.2.3-001" "REQ-38133-7.1.2.3-002" "REQ-38133-7.1.2.3-003"
  "REQ-38133-7.1.2.3-004"]
def tciSwitchTiming (s : TciSwitch) (nTA off : Int) (te : Nat) : TciOutcome :=
  let jump := TciOutcome.oneShot (oneShotTiming s nTA off) (if s.targetInActiveList then te else 700)
  match s.supportsInd, s.crossRrhIndicator with
  | true, some true => jump
  | true, some false => .gradual
  | _, _ => if (s.tOld - s.tNew).natAbs * 4 ≤ s.cp then .gradual else jump

/-! ## Autonomous TA adjustment for positioning SRS in RRC_INACTIVE (7.1.2.4) -/

/-- The reference cell for positioning SRS is the current camping cell; the uplink goes out
`(N_TA + N_TA,offset) * T_c` before its first detected path. -/
@[req "REQ-38133-7.1.2.4-001" "REQ-38133-7.1.2.4-002" "REQ-38133-7.1A.2.2-001"]
def srsPosTimingTc (campingDlTc nTA off : Int) : Int := ulTimingTc campingDlTc nTA off 0 0

/-- After reselection inside the validity area: if the DL timing changed by at least `CP/4`,
`TA = max(TA_old + 2 (T_new - T_old), 0)`, otherwise the TA is kept and the timing follows the
new cell gradually. -/
@[req "REQ-38133-7.1.2.4-003" "REQ-38133-7.1.2.4-005"]
def autonomousTa (taOld tOld tNew : Int) (cp : Nat) : Int :=
  if cp ≤ (tNew - tOld).natAbs * 4 then max (taOld + 2 * (tNew - tOld)) 0 else taOld

/-- The error after the autonomous adjustment is within `T_e`. -/
@[req "REQ-38133-7.1.2.4-004"]
def autonomousTaAccurate (actualTaTc taOld tOld tNew : Int) (cp te : Nat) : Bool :=
  within (actualTaTc - autonomousTa taOld tOld tNew cp) te

theorem autonomousTa_nonneg (taOld tOld tNew : Int) (cp : Nat) (h : 0 ≤ taOld) :
    0 ≤ autonomousTa taOld tOld tNew cp := by
  unfold autonomousTa; split <;> omega

end FiveGLean.TS38133.TxAdjust
