/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clauses 7.1 to 7.3: UE transmit timing, timer accuracy, timing advance

Times are in units of the basic time unit `T_s` of TS 36.211; where a table gives half units
the values here are in half `T_s`.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- Downlink channel bandwidth in MHz (1.4 MHz is written `mhz1_4`). -/
inductive Bandwidth where
  | mhz1_4
  | mhz3
  | mhz5
  | mhz10
  | mhz15
  | mhz20
  deriving Repr, DecidableEq

/-- Table 7.1.2-1: initial transmit timing error limit `T_e` in `T_s`. -/
def te : Bandwidth → Nat
  | .mhz1_4 => 24
  | _ => 12

/-- Tables 7.1.2-2 and 7.1.2-3: maximum autonomous adjustment step `T_q`, in half `T_s`.
`highSpeed` is `highSpeedEnhMeasFlag2-r16`, whose table applies only with a PCell alone.
The legacy table has no row above 10 MHz, so `none` there (AMB-3613304). -/
def tqHalfTs (highSpeed : Bool) : Bandwidth → Option Nat
  | .mhz1_4 => some 35
  | .mhz3 => some 19
  | .mhz5 => some 11
  | .mhz10 => some (if highSpeed then 11 else 7)
  | .mhz15 => if highSpeed then some 11 else none
  | .mhz20 => if highSpeed then some 11 else none

/-- One autonomous adjustment step: its magnitude is at most `T_q`. -/
@[req "REQ-36133-7.1.2-008"]
def stepAllowed (tqHalf stepHalf : Nat) : Bool := stepHalf ≤ tqHalf

/-- Adjustment rate: at least `7·T_s` per second while an adjustment is needed (half `T_s`
over `ms` milliseconds). -/
@[req "REQ-36133-7.1.2-009"]
def meetsMinimumRate (totalHalf ms : Nat) : Bool := 14 * ms ≤ totalHalf * 1000

/-- Aggregate adjustment at most `T_q` per 200 ms window. -/
@[req "REQ-36133-7.1.2-010"]
def withinMaximumRate (tqHalf windowTotalHalf : Nat) : Bool := windowTotalHalf ≤ tqHalf

/-- The UE may stop adjusting a TAG when the adjusted transmission timing difference would
exceed the maximum transmission timing difference. -/
@[req "REQ-36133-7.1.2-004"]
def mayStopAdjusting (differenceNs maximumNs : Nat) : Bool := maximumNs < differenceNs

/-- Maximum transmission timing difference (ns): between TAGs (32.47 µs), and between the
pTAG and psTAG in synchronous dual connectivity (35.21 µs). -/
def maxTimingDifferenceNs (dualConnectivity : Bool) : Nat :=
  if dualConnectivity then 35210 else 32470

/-- Table 7.2.2-1: the accuracy of a TS 36.331 timer: ±0.1 s below 4 s, ±2.5 % from 4 s,
as the absolute tolerance in ms for a timer of `ms` milliseconds. -/
@[req "REQ-36133-7.2.2-001"]
def timerToleranceMs (ms : Nat) : Nat := if ms < 4000 then 100 else ms * 25 / 1000

/-- A timing advance command received in subframe `n` is applied at `n + 6` (legacy TTI,
normal processing time). -/
@[req "REQ-36133-7.3.2.1-001"]
def taApplySubframe (n : Nat) : Nat := n + 6

/-- TTI and processing time configurations of Table 7.3.2.1-1. -/
inductive TtiConfig where
  | shortProcessing
  | slot
  | subslotNplus4
  | subslotNplus6
  | subslotNplus8
  deriving Repr, DecidableEq

/-- Table 7.3.2.1-1: delay, in subframes (`shortProcessing`), slots or subslots. -/
@[req "REQ-36133-7.3.2.1-002"]
def taDelay : TtiConfig → Nat
  | .shortProcessing => 5
  | .slot => 8
  | .subslotNplus4 => 16
  | .subslotNplus6 => 18
  | .subslotNplus8 => 20

/-- Relative accuracy of a timing advance adjustment: within `±4·T_s` of the commanded
value. -/
@[req "REQ-36133-7.3.2.2-001"]
def taAccurate (commandedTs actualTs : Int) : Bool := (actualTs - commandedTs).natAbs ≤ 4

/-! ## Properties -/

/-- The legacy `T_q` does not increase with the bandwidth. -/
theorem tq_antitone :
    [Bandwidth.mhz1_4, .mhz3, .mhz5, .mhz10].map (fun b => (tqHalfTs false b).getD 0)
      = [35, 19, 11, 7] := by decide

/-- `T_q` is always below the initial error limit `T_e` for the same bandwidth. -/
theorem tq_lt_te (h : Bool) (b : Bandwidth) (q : Nat) (hq : tqHalfTs h b = some q) :
    q < 2 * te b := by
  cases h <;> cases b <;> simp [tqHalfTs] at hq <;> subst hq <;> decide

/-- The 0.1 s branch and the 2.5 % branch agree at 4 s. -/
theorem timerTolerance_continuous : timerToleranceMs 3999 = timerToleranceMs 4000 := by decide

#guard stepAllowed 35 35
#guard meetsMinimumRate 14 1000
#guard timerToleranceMs 10000 = 250
#guard taApplySubframe 3 = 9

end FiveGLean.TS36133
