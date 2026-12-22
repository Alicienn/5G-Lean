/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clauses 8.17.2 and 8.17.3: SFTD and E-UTRA inter-frequency measurements in EN-DC

The SFN and frame timing difference (SFTD) measurement between PCell and NR PSCell, including
the variant for an NR target under clear channel assessment (CCA), and the measurement period
of E-UTRA FDD inter-frequency measurements in EN-DC. Times are in ms.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- The DRX cycle that counts for SFTD: the longer of the PCell and PSCell cycles, 0 without
DRX. -/
def sftdDrxMs (pcellDrx pscellDrx : Option Nat) : Nat :=
  max (pcellDrx.getD 0) (pscellDrx.getD 0)

/-- `T_measure_SFTD1` without CCA: `max(200, 5 SMTC)` without DRX or up to 40 ms DRX,
`8 max(DRX, SMTC)` up to 320 ms, `5 DRX` up to 10.24 s; no requirement above. -/
@[req "REQ-36133-8.17.2.2-001" "REQ-36133-8.17.2.2-002"]
def sftdPeriodMs (drxMs smtcMs : Nat) : Option Nat :=
  if drxMs ≤ 40 then some (max 200 (5 * smtcMs))
  else if drxMs ≤ 320 then some (8 * max drxMs smtcMs)
  else if drxMs ≤ 10240 then some (5 * drxMs)
  else none

/-- `L_max`, the most SMTC occasions that may be missed (Table 8.17.2.2.a-2). -/
def sftdLMax (drxMs smtcMs : Nat) : Nat :=
  if max drxMs smtcMs ≤ 40 then 7
  else if max drxMs smtcMs ≤ 320 then 5
  else 3

/-- `T_measure_SFTD1` with CCA on the target frequency and `l` occasions not available; `none`
when `l` exceeds `L_max` (the measurement is then terminated). -/
@[req "REQ-36133-8.17.2.2-007" "REQ-36133-8.17.2.2-008"]
def sftdPeriodCcaMs (drxMs smtcMs l : Nat) : Option Nat :=
  if sftdLMax drxMs smtcMs < l then none
  else if drxMs ≤ 40 then some (max 200 ((5 + l) * smtcMs))
  else if drxMs ≤ 320 then some ((8 + l) * max drxMs smtcMs)
  else if drxMs ≤ 10240 then some ((5 + l) * drxMs)
  else none

/-- What happens to an ongoing SFTD measurement when the cells change. -/
inductive SftdEvent where
  | pcellChange
  | pscellChangeSameFrequency
  | pscellChangeOtherFrequency
  deriving Repr, DecidableEq

/-- The effect of an event: restart for a PSCell change on the same carrier, termination
otherwise. -/
inductive SftdOutcome where
  | restart
  | terminate
  deriving Repr, DecidableEq

@[req "REQ-36133-8.17.2.2-003" "REQ-36133-8.17.2.2-005" "REQ-36133-8.17.2.2-012"]
def sftdOnEvent : SftdEvent → SftdOutcome
  | .pscellChangeSameFrequency => .restart
  | .pcellChange | .pscellChangeOtherFrequency => .terminate

/-- `T_measure_SFTD2 = (M + 1) T_SFTD1 + M T_change`, the bound after `m` PSCell changes on
the same carrier; `T_change` is at most 25 ms. -/
@[req "REQ-36133-8.17.2.2-004"]
def sftdRestartBoundMs (m t1Ms tChangeMs : Nat) : Nat :=
  (m + 1) * t1Ms + m * min tChangeMs 25

/-- The SFTD reporting delay is less than the measurement period. -/
@[req "REQ-36133-8.17.2.3-001"]
def sftdReportingInTime (delayMs periodMs : Nat) : Bool := delayMs < periodMs

/-! ## E-UTRA FDD inter-frequency measurements in EN-DC -/

/-- Measurement configuration of Table 8.17.3.2.1.2-1: configuration 1 (50 resource blocks)
is optional. -/
inductive InterFreqConfig where
  | config0
  | config1
  deriving Repr, DecidableEq

/-- Measurement bandwidth in resource blocks. -/
def InterFreqConfig.bandwidthRb : InterFreqConfig → Nat
  | .config0 => 6
  | .config1 => 50

/-- `T_Measurement_Period_Inter_FDD = 480 CSSF` (configuration 0) or `240 CSSF`. -/
@[req "REQ-36133-8.17.3.2.1.2-008"]
def interFreqFddPeriodMs (c : InterFreqConfig) (cssf : Nat) : Nat :=
  (match c with
   | .config0 => 480
   | .config1 => 240) * cssf

/-- Monitoring capability: at least 4 cells on each of at least 6 FDD inter-frequencies. -/
@[req "REQ-36133-8.17.3.2.1.2-009"]
def meetsInterFreqCapability (frequencies cellsPerFrequency : Nat) : Bool :=
  decide (6 ≤ frequencies) && decide (4 ≤ cellsPerFrequency)

/-- Clause 8.17.3 applies in EN-DC; without EN-DC the requirements of clause 8.1.2.3 apply. -/
@[req "REQ-36133-8.17.3.1-001" "REQ-36133-8.17.3.1-003"]
def interFreqClause (enDc : Bool) : String := if enDc then "8.17.3" else "8.1.2.3"

/-! ## Properties -/

/-- Without any missed occasion, CCA costs nothing: both tables give the same period. -/
theorem cca_no_miss (d s : Nat) : sftdPeriodCcaMs d s 0 = sftdPeriodMs d s := by
  unfold sftdPeriodCcaMs sftdPeriodMs
  rw [ite_eq_right (Nat.not_lt_zero _)]

/-- Without a PSCell change the restart bound is the single period. -/
theorem restart_bound_zero (t c : Nat) : sftdRestartBoundMs 0 t c = t := by
  simp [sftdRestartBoundMs]

/-- Each PSCell change adds at most one period and 25 ms. -/
theorem restart_bound_step (m t c : Nat) :
    sftdRestartBoundMs (m + 1) t c ≤ sftdRestartBoundMs m t c + t + 25 := by
  unfold sftdRestartBoundMs
  have h : min c 25 ≤ 25 := Nat.min_le_right _ _
  have e1 : (m + 1 + 1) * t = (m + 1) * t + t := Nat.succ_mul _ _
  have e2 : (m + 1) * min c 25 = m * min c 25 + min c 25 := Nat.succ_mul _ _
  omega

/-- The tolerated number of missed occasions shrinks as DRX and SMTC get longer. -/
theorem lMax_antitone (d d' s : Nat) (h : d ≤ d') : sftdLMax d' s ≤ sftdLMax d s := by
  unfold sftdLMax
  repeat' split
  all_goals omega

#guard sftdPeriodMs 0 20 = some 200
#guard sftdPeriodMs 320 20 = some 2560
#guard sftdPeriodMs 640 20 = some 3200
#guard sftdPeriodCcaMs 0 20 7 = some 240
#guard sftdPeriodCcaMs 0 20 8 = none
#guard interFreqFddPeriodMs .config1 2 = 480

end FiveGLean.TS36133
