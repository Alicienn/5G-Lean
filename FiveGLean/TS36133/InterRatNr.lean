/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.SplitIfs
import FiveGLean.Core.Spec

/-!
# TS 36.133 clauses 8.1.2.4.21 and 8.17.4: E-UTRA measurements of NR cells

The delay budgets (ms) within which a UE connected to E-UTRA must detect and measure inter-RAT
NR cells: clause 8.1.2.4.21 (UE not configured with EN-DC, the case before the NR leg is added)
and clause 8.17.4 (configured with EN-DC). Both clauses use the same table shape; the scaling
factor is `N_freq` in the first and `CSSF_NR,EN-DC` in the second, so it is a parameter
`scale`. The multiplication signs of the tables are lost in the conversion (see
`docs/FROM_MEMORY.md`).
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- The three periods that add up to an identification time. -/
inductive NrStep where
  /-- `T_PSS/SSS_sync`. -/
  | pssSssSync
  /-- `T_SSB_time_index`. -/
  | timeIndex
  /-- `T_SSB_measurement_period`. -/
  | measurement
  deriving Repr, DecidableEq

/-- UE power class, which fixes the FR2 sample counts. -/
inductive PowerClass where
  | pc1 | pc2 | pc3 | pc4 | pc5
  deriving Repr, DecidableEq

/-- Frequency range of the measured NR carrier. -/
inductive MeasuredRange where
  | fr1
  | fr2 (pc : PowerClass)
  deriving Repr, DecidableEq

/-- Number of samples `k` of a step: 8, 3, 8 in FR1; in FR2 the `M` of the UE power class.
Power class 5 is not listed for the PSS/SSS detection of clause 8.1.2.4.21 (AMB-3613307). -/
def samples (endc : Bool) : NrStep → MeasuredRange → Option Nat
  | .pssSssSync, .fr1 => some 8
  | .timeIndex, .fr1 => some 3
  | .measurement, .fr1 => some 8
  | .pssSssSync, .fr2 .pc1 => some 64
  | .pssSssSync, .fr2 .pc5 => if endc then some 64 else none
  | .pssSssSync, .fr2 _ => some 40
  | .timeIndex, .fr2 .pc1 => some 40
  | .timeIndex, .fr2 .pc5 => some 40
  | .timeIndex, .fr2 _ => some 24
  | .measurement, .fr2 .pc1 => some 64
  | .measurement, .fr2 .pc5 => some 64
  | .measurement, .fr2 _ => some 40

/-- Lower bound (ms) of a step. -/
def floorMs : NrStep → MeasuredRange → Nat
  | .pssSssSync, _ => 600
  | .timeIndex, .fr1 => 120
  | .timeIndex, .fr2 _ => 200
  | .measurement, .fr1 => 200
  | .measurement, .fr2 _ => 400

/-- Gap and DRX timing of the measurement. `drxMs = none` means no DRX. In EN-DC the DRX
cycle is the SCG one. -/
structure MeasTiming where
  mgrpMs : Nat
  smtcMs : Nat
  drxMs : Option Nat := none
  deriving Repr, DecidableEq

/-- The effective MGRP: a per-FR gap capable UE measuring FR2 objects needs no gap and uses
20 ms. -/
def effectiveMgrp (perFrGap : Bool) (r : MeasuredRange) (mgrpMs : Nat) : Nat :=
  match perFrGap, r with
  | true, .fr2 _ => 20
  | _, _ => mgrpMs

/-- One row of the tables: `max(floor, k·max(MGRP, SMTC))·scale` without DRX,
`max(floor, ⌈1.5 k⌉·max(MGRP, SMTC, DRX))·scale` for a DRX cycle of at most 320 ms,
`k·DRX·scale` above. -/
def periodMs (floor k scale : Nat) (t : MeasTiming) : Nat :=
  match t.drxMs with
  | none => max floor (k * max t.mgrpMs t.smtcMs) * scale
  | some d =>
    if d ≤ 320 then max floor ((3 * k + 1) / 2 * max (max t.mgrpMs t.smtcMs) d) * scale
    else k * d * scale

/-- The period of one step, `none` if the UE class has no requirement. -/
def stepMs (endc : Bool) (s : NrStep) (r : MeasuredRange) (scale : Nat) (t : MeasTiming) :
    Option Nat :=
  (samples endc s r).map fun k => periodMs (floorMs s r) k scale t

/-- `T_identify = T_sync + T_measurement`, plus `T_time_index` when the SSB index is
reported. -/
def identifyMs (endc withIndex : Bool) (r : MeasuredRange) (scale : Nat) (t : MeasTiming) :
    Option Nat := do
  let sync ← stepMs endc .pssSssSync r scale t
  let meas ← stepMs endc .measurement r scale t
  if withIndex then
    let idx ← stepMs endc .timeIndex r scale t
    pure (sync + meas + idx)
  else pure (sync + meas)

/-- Identification budget without EN-DC (clause 8.1.2.4.21.1.1), `nFreq` layers. -/
@[req "REQ-36133-8.1.2.4.21.1.1-001" "REQ-36133-8.1.2.4.21.1.1-002"
  "REQ-36133-8.1.2.4.21.1.1-003"]
def identifyInterRatNr (withIndex : Bool) (r : MeasuredRange) (nFreq : Nat) (t : MeasTiming) :
    Option Nat :=
  identifyMs false withIndex r nFreq t

/-- Identification budget when configured with EN-DC (clause 8.17.4.1.1). -/
@[req "REQ-36133-8.17.4.1.1-001" "REQ-36133-8.17.4.1.1-002" "REQ-36133-8.17.4.1.1-003"]
def identifyNrEnDc (withIndex : Bool) (r : MeasuredRange) (cssf : Nat) (t : MeasTiming) :
    Option Nat :=
  identifyMs true withIndex r cssf t

/-- SS-RSRP, SS-RSRQ and SS-SINR measurement period without EN-DC. -/
@[req "REQ-36133-8.1.2.4.21.1.1-004"]
def measurementPeriodInterRatNr (r : MeasuredRange) (nFreq : Nat) (t : MeasTiming) :
    Option Nat :=
  stepMs false .measurement r nFreq t

/-- The same in EN-DC (clause 8.17.4.1.2). -/
@[req "REQ-36133-8.17.4.1.2-001"]
def measurementPeriodNrEnDc (r : MeasuredRange) (cssf : Nat) (t : MeasTiming) : Option Nat :=
  stepMs true .measurement r cssf t

/-! ## High speed (`highSpeedInterRAT-r16`), FR1 -/

/-- Twice `M`: 2 when the SMTC period is at most 40 ms, 3 above. -/
def highSpeedM2 (smtcMs : Nat) : Nat := if smtcMs ≤ 40 then 2 else 3

/-- FR1 high speed periods. Below 320 ms DRX the factor is `⌈k·M⌉`; from 320 ms it is `k`,
except for the measurement period where it is `4·M`. -/
def highSpeedStepMs (s : NrStep) (scale : Nat) (t : MeasTiming) : Nat :=
  let k := match s with | .timeIndex => 3 | _ => 8
  let floor := floorMs s .fr1
  match t.drxMs with
  | none => max floor (k * max t.mgrpMs t.smtcMs) * scale
  | some d =>
    if d < 320 then
      max floor ((k * highSpeedM2 t.smtcMs + 1) / 2 * max (max t.mgrpMs t.smtcMs) d) * scale
    else match s with
      | .measurement => 4 * highSpeedM2 t.smtcMs * d / 2 * scale
      | _ => k * d * scale

/-! ## Monitoring capabilities without EN-DC -/

/-- Minimum numbers a UE must be able to monitor per NR layer. -/
structure NrMonitoringCapability where
  carriers : Nat
  cellsPerLayer : Nat
  ssbsFr1 : Nat
  ssbsFr2 : Nat
  ssbsPerCell : Nat
  deriving Repr, DecidableEq

/-- 7 NR carriers; per layer 4 cells, 7 SSBs in FR1 or 10 in FR2 per layer 1 period, at least
one SSB per cell. -/
@[req "REQ-36133-8.1.2.4.21.1.1-005" "REQ-36133-8.1.2.4.21.1.1-006"
  "REQ-36133-8.1.2.4.21.1.1-007" "REQ-36133-8.1.2.4.21.1.1-008"]
def minNrMonitoring : NrMonitoringCapability := ⟨7, 4, 7, 10, 1⟩

/-- A UE capability meets the minimum. -/
@[req "REQ-36133-8.1.2.4.21.1.1-009"]
def meetsNrMonitoring (c : NrMonitoringCapability) : Bool :=
  minNrMonitoring.carriers ≤ c.carriers && minNrMonitoring.cellsPerLayer ≤ c.cellsPerLayer &&
  minNrMonitoring.ssbsFr1 ≤ c.ssbsFr1 && minNrMonitoring.ssbsFr2 ≤ c.ssbsFr2 &&
  minNrMonitoring.ssbsPerCell ≤ c.ssbsPerCell

/-! ## Event triggered reporting delay -/

/-- State of the cell that triggers the event. -/
structure TriggerContext where
  /-- The cell had already been detectable for the identification time. -/
  alreadyDetectable : Bool
  /-- The timing to the cell did not change by more than 3200 `T_c` while gaps were not
  available. -/
  timingStable : Bool := true
  deriving Repr, DecidableEq

/-- Reporting delay bound (ms) without L3 filtering: the measurement period for an already
detected cell with stable timing, else the identification time. -/
@[req "REQ-36133-8.1.2.4.21.1.3-003"]
def eventReportingBoundMs (c : TriggerContext) (withIndex : Bool) (r : MeasuredRange)
    (nFreq : Nat) (t : MeasTiming) : Option Nat :=
  if c.alreadyDetectable && c.timingStable then measurementPeriodInterRatNr r nFreq t
  else identifyInterRatNr withIndex r nFreq t

/-- No event triggered report is sent while the reporting criteria are not fulfilled. -/
@[req "REQ-36133-8.1.2.4.21.1.3-002"]
def eventReportAllowed (criteriaFulfilled : Bool) : Bool := criteriaFulfilled

/-! ## Properties -/

theorem periodMs_scale_mono (floor k : Nat) (t : MeasTiming) {a b : Nat} (h : a ≤ b) :
    periodMs floor k a t ≤ periodMs floor k b t := by
  unfold periodMs
  split
  · exact Nat.mul_le_mul_left _ h
  · split_ifs <;> exact Nat.mul_le_mul_left _ h

/-- Without DRX a budget is at least the floor times the scaling factor. -/
theorem periodMs_noDrx_floor (floor k scale m s : Nat) :
    floor * scale ≤ periodMs floor k scale ⟨m, s, none⟩ :=
  Nat.mul_le_mul_right _ (Nat.le_max_left _ _)

/-- Reporting the SSB index can only add time. -/
theorem identify_index_adds (endc : Bool) (r : MeasuredRange) (scale : Nat) (t : MeasTiming)
    (a b : Nat) (ha : identifyMs endc false r scale t = some a)
    (hb : identifyMs endc true r scale t = some b) : a ≤ b := by
  unfold identifyMs at ha hb
  cases hs : stepMs endc .pssSssSync r scale t <;>
    cases hm : stepMs endc .measurement r scale t <;>
    cases hi : stepMs endc .timeIndex r scale t <;>
    simp [hs, hm, hi] at ha hb
  omega

/-- The table is not monotone in the DRX cycle: at 320 ms the FR1 PSS/SSS budget is larger
than just above, because the 1.5 factor no longer applies. -/
theorem budget_drops_above_320ms :
    periodMs 600 8 1 ⟨40, 20, some 321⟩ < periodMs 600 8 1 ⟨40, 20, some 320⟩ := by decide

#guard identifyInterRatNr false .fr1 1 ⟨40, 20, none⟩ = some (600 + 320)
#guard identifyInterRatNr true .fr1 1 ⟨40, 20, none⟩ = some (600 + 320 + 120)
#guard identifyNrEnDc false (.fr2 .pc3) 1 ⟨40, 20, none⟩ = some (1600 + 1600)
#guard identifyInterRatNr false (.fr2 .pc5) 1 ⟨40, 20, none⟩ = none
#guard highSpeedStepMs .measurement 1 ⟨40, 20, some 640⟩ = 2560

end FiveGLean.TS36133
