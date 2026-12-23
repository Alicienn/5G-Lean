/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 4.2C: cell re-selection for satellite access

`N1 = 1` in FR1-NTN and FR2-NTN tables. Periods are in ms. Distances to reference locations,
`t-Service` and the SMTC selection are inputs; values in square brackets in the specification are
transcribed as printed.
-/

namespace FiveGLean.TS38133.CellReselectionNtn

open CellReselection

/-! ## General rules (clauses 4.2C.1 and 4.2C.2.1) -/

@[req "REQ-38133-4.2C.1-001"]
def mustMonitorNtn (campedNormally campedOnAnyCell indicated : Bool) : Bool :=
  mustMonitor campedNormally campedOnAnyCell indicated

@[req "REQ-38133-4.2C.1-002"]
def canIdentifyNtn (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentify carrierAndBandwidth neighbourList

inductive Deployment | earthFixed | quasiEarthFixed | earthMoving
  deriving DecidableEq, Repr

/-- The requirements apply to every deployment: GSO and NGSO. -/
@[req "REQ-38133-4.2C.1-003"]
def applies (_d : Deployment) : Bool := true

@[req "REQ-38133-4.2C.2.1-001" "REQ-38133-4.2C.2.1-002" "REQ-38133-4.2C.2.1-003"
  "REQ-38133-4.2C.2.1-004"]
theorem ntnLayers :
    minimumLayers.intra = 1 ∧ minimumLayers.nrInter = 7 ∧ minimumLayers.eutraFdd = 7 :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-38133-4.2C.2.1-005" "REQ-38133-4.2C.2.1-006"]
theorem ntnLayers_total : minimumLayers.eutraTdd = 7 ∧ totalLayersOk 14 = true := by decide

/-! ## Serving cell (clause 4.2C.2.2) -/

/-- `M1` in tenths: 2 with one SMTC, 2.5 with two to four, when the SMTC period exceeds 20 ms and
the DRX cycle is at most 0.64 s; else 1. -/
@[req "REQ-38133-4.2C.2.2-002" "REQ-38133-4.2C.2.2-003"]
def m1x10 (smtcMs nSmtc : Nat) (d : Drx) : Nat :=
  if 20 < smtcMs ∧ d.ms ≤ 640 then (if nSmtc ≤ 1 then 20 else 25) else 10

/-- The serving cell is evaluated at least once every `M1 · N1` DRX cycles. -/
@[req "REQ-38133-4.2C.2.2-001"]
def servingEvaluationPeriodMs (smtcMs nSmtc : Nat) (d : Drx) : Nat :=
  d.ms * m1x10 smtcMs nSmtc d / 10

@[req "REQ-38133-4.2C.2.2-004" "REQ-38133-4.2C.2.2-005"]
def servingFilterOk (samplesMs : List Nat) (d : Drx) : Bool := spacedOk samplesMs d.ms

/-- Table 4.2C.2.2-1: `N_serv` in DRX cycles. -/
def nServ (smtcMs nSmtc : Nat) (d : Drx) : Nat :=
  if d.ms ≤ 640 then m1x10 smtcMs nSmtc d * 4 / 10 else 2

@[req "REQ-38133-4.2C.2.2-006"]
def mustMeasureNeighboursOnFailure (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

/-- With `t-Service` neighbour measurements start before the serving cell stops serving. -/
@[req "REQ-38133-4.2C.2.2-007"]
def measurementStartedInTime (startS tServiceS : Nat) : Bool := startS < tServiceS

/-- Beyond `distanceThresh` from the (fixed or moving) reference location all indicated
neighbour cells are measured. -/
@[req "REQ-38133-4.2C.2.2-008" "REQ-38133-4.2C.2.2-009"]
def mustMeasureOnDistance (configured hasLocation : Bool) (distanceM threshM : Nat) : Bool :=
  configured && hasLocation && decide (threshM < distanceM)

/-- Cell selection without a suitable cell: after 10 s. With `t-Service`, 10 s after `T1` (when
the criterion `S` failed, before `t-Service`) or after `t-Service`. -/
@[req "REQ-38133-4.2C.2.2-010" "REQ-38133-4.2C.2.2-011" "REQ-38133-4.2C.2.2-012"]
def startCellSelection (tService t1 : Option Nat) (nowS noCellForS : Nat) : Bool :=
  match tService with
  | none => 10 ≤ noCellForS
  | some ts =>
    (match t1 with
      | some t => decide (t < ts) && decide (t + 10 ≤ nowS)
      | none => false) || decide (ts + 10 ≤ nowS)

/-! ## Periods (clauses 4.2C.2.3 and 4.2C.2.4) -/

/-- `M2` in halves for table 4.2C.2.3-1: 2 with several SMTCs, 1.5 with one, when the SMTC
period exceeds 20 ms; it enters the 0.32 s row only. -/
def m2x2 (smtcMs nSmtc : Nat) : Nat :=
  if 20 < smtcMs then (if nSmtc ≤ 1 then 3 else 4) else 2

def intraPeriodsNtn (d : Drx) (smtcMs nSmtc : Nat) : Periods :=
  let p := baseNr d
  let k := if d = .ms320 then m2x2 smtcMs nSmtc else 2
  ⟨p.detect * k / 2, p.measure * k / 2, p.evaluate * k / 2⟩

/-- Table 4.2C.2.4-1: inter-frequency periods, factor 1.5 on the 0.32 s row. -/
def interPeriodsNtn (d : Drx) : Periods := intraPeriodsNtn d 40 1

/-- Table 4.2C.2.3-2: enhanced intra-frequency periods. -/
def intraEnhPeriods (d : Drx) (smtcMs : Nat) : Periods :=
  let slow := 40 < smtcMs
  match d with
  | .ms320 => ⟨2560 * (if slow then 2 else 1), 320 * (if slow then 5 else 2) / 2,
      960 * (if slow then 5 else 2) / 2⟩
  | .ms640 => ⟨5120, 640, 1920⟩
  | .ms1280 => ⟨8960, 1280, 3840⟩
  | .ms2560 => ⟨58880, 2560, 7680⟩

/-- Table 4.2C.2.4-2: enhanced inter-frequency periods. -/
def interEnhPeriods (d : Drx) (smtcMs : Nat) : Periods :=
  let slow := 40 < smtcMs
  match d with
  | .ms320 => ⟨3200 * (if slow then 3 else 2) / 2, 320 * (if slow then 2 else 1),
      960 * (if slow then 2 else 1)⟩
  | .ms640 => ⟨6400, 640, 1920⟩
  | .ms1280 => ⟨10240, 1280, 3840⟩
  | .ms2560 => ⟨58880, 2560, 7680⟩

theorem enh_le_normal (d : Drx) :
    (intraEnhPeriods d 20).detect ≤ (intraPeriodsNtn d 20 1).detect ∧
      (interEnhPeriods d 20).detect ≤ (interPeriodsNtn d).detect := by
  cases d <;> decide

/-- Enhanced periods need the UE capability and `enhancedMeasurementNGSO-r17`. -/
def usesEnhanced (capability enabled : Bool) : Bool := capability && enabled

/-! ## Intra-frequency (clause 4.2C.2.3) -/

@[req "REQ-38133-4.2C.2.3-001" "REQ-38133-4.2C.2.4-001" "REQ-38133-4.2C.2.10-002"]
def canIdentifyNeighbour (carrierInfo hasPciList : Bool) : Bool :=
  canIdentify carrierInfo hasPciList

/-- `K_multi_SMTC · T_detect`; `K_multi_SMTC = 1` in FR2-NTN. -/
@[req "REQ-38133-4.2C.2.3-002"]
def detectBudgetMs (kMulti : Nat) (p : Periods) : Nat := kMulti * p.detect

@[req "REQ-38133-4.2C.2.3-003"]
def measureBudgetMs (kMulti : Nat) (p : Periods) : Nat := kMulti * p.measure

@[req "REQ-38133-4.2C.2.3-007"]
def evaluateBudgetMs (kMulti : Nat) (p : Periods) : Nat := kMulti * p.evaluate

@[req "REQ-38133-4.2C.2.3-004" "REQ-38133-4.2C.2.3-005" "REQ-38133-4.2C.2.4-009"
  "REQ-38133-4.2C.2.4-010"]
def filterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2C.2.10-010" "REQ-38133-4.2C.2.10-011"]
def filterOkTn (p : Periods) (samplesMs : List Nat) : Bool := filterOk p samplesMs

@[req "REQ-38133-4.2C.2.3-006" "REQ-38133-4.2C.2.4-011" "REQ-38133-4.2C.2.10-012"
  "REQ-38133-4.2C.2.11-012"]
def consideredNtn (notAllowed : List Nat) (pci : Nat) : Bool := considered notAllowed pci

/-- Ranking margin in tenths of dB for FR1-NTN or FR2, with or without `rangeToBestCell`. -/
@[req "REQ-38133-4.2C.2.3-008" "REQ-38133-4.2C.2.3-010"]
def rankingMargin (fr2 : Bool) : Nat := if fr2 then 45 else 30

/-- With `rangeToBestCell` the cell with most beams above the threshold is preferred. -/
@[req "REQ-38133-4.2C.2.3-009"]
def mostBeams (beams : Nat) (others : List Nat) : Bool := others.all (· ≤ beams)

@[req "REQ-38133-4.2C.2.3-011" "REQ-38133-4.2C.2.3-012" "REQ-38133-4.2C.2.4-013"
  "REQ-38133-4.2C.2.4-014"]
def reselectAfterNtn (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

@[req "REQ-38133-4.2C.2.10-014" "REQ-38133-4.2C.2.10-015" "REQ-38133-4.2C.2.11-014"
  "REQ-38133-4.2C.2.11-015"]
def reselectAfterTn (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

/-- With a broadcast `t-Service` neighbours are detected, measured and evaluated before it,
whatever the distance and level conditions; the start time is up to the UE. -/
@[req "REQ-38133-4.2C.2.3-013" "REQ-38133-4.2C.2.4-015" "REQ-38133-4.2C.2.10-016"]
def doneBeforeService (doneS tServiceS : Nat) : Bool := doneS ≤ tServiceS

/-- Above `parallelSMTC` the SMTCs are measured one subset after the other. -/
@[req "REQ-38133-4.2C.2.3-014" "REQ-38133-4.2C.2.3-015" "REQ-38133-4.2C.2.4-016"
  "REQ-38133-4.2C.2.4-017"]
def smtcSubsets (nSmtc parallelSmtc : Nat) : Nat :=
  if parallelSmtc = 0 then 0 else (nSmtc + parallelSmtc - 1) / parallelSmtc

@[req "REQ-38133-4.2C.2.10-017" "REQ-38133-4.2C.2.10-018"]
def smtcSubsetsTn (nSmtc parallelSmtc : Nat) : Nat := smtcSubsets nSmtc parallelSmtc

/-! ## Inter-frequency search (clauses 4.2C.2.4 and 4.2C.2.10) -/

/-- Only higher priority layers above the level thresholds and within `distanceThresh`. -/
def searchScopeNtn (srxlevAbove squalAbove beyondDistance : Bool) : SearchScope :=
  if beyondDistance then .allPriorities else searchScope srxlevAbove squalAbove

@[req "REQ-38133-4.2C.2.4-002" "REQ-38133-4.2C.2.4-003"]
theorem searchScope_beyond (s q : Bool) : searchScopeNtn s q true = .allPriorities := rfl

@[req "REQ-38133-4.2C.2.10-003" "REQ-38133-4.2C.2.10-004" "REQ-38133-4.2C.2.11-002"
  "REQ-38133-4.2C.2.11-003"]
theorem searchScope_near (s q : Bool) : searchScopeNtn s q false = searchScope s q := rfl

@[req "REQ-38133-4.2C.2.4-004" "REQ-38133-4.2C.2.4-007" "REQ-38133-4.2C.2.10-005"
  "REQ-38133-4.2C.2.10-008"]
def higherPriorityRateOkNtn (gapMs : Nat) (p : Periods) : Bool := higherPriorityRateOk gapMs p

@[req "REQ-38133-4.2C.2.4-006" "REQ-38133-4.2C.2.10-007"]
def higherMeasureOk (p : Periods) (gapMs : Nat) : Bool := gapMs ≤ p.measure

/-- `K_carrier · K_multi_SMTC · T`. -/
def interBudgetMs (kCarrier kMulti t : Nat) : Nat := kCarrier * kMulti * t

@[req "REQ-38133-4.2C.2.4-005"]
def interDetectBudgetMs (k kMulti : Nat) (p : Periods) : Nat := interBudgetMs k kMulti p.detect

@[req "REQ-38133-4.2C.2.4-008"]
def interMeasureBudgetMs (k kMulti : Nat) (p : Periods) : Nat := interBudgetMs k kMulti p.measure

@[req "REQ-38133-4.2C.2.4-012"]
def interEvaluateBudgetMs (k kMulti : Nat) (p : Periods) : Nat :=
  interBudgetMs k kMulti p.evaluate

/-- With TN carriers too: `K_carrier_TN · T_TN` plus the NTN part. -/
def tnBudgetMs (kTn tTn k kMulti t : Nat) : Nat := kTn * tTn + interBudgetMs k kMulti t

@[req "REQ-38133-4.2C.2.10-006"]
def tnDetectBudgetMs (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnBudgetMs kTn tn.detect k kMulti p.detect

@[req "REQ-38133-4.2C.2.10-009"]
def tnMeasureBudgetMs (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnBudgetMs kTn tn.measure k kMulti p.measure

@[req "REQ-38133-4.2C.2.10-013"]
def tnEvaluateBudgetMs (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnBudgetMs kTn tn.evaluate k kMulti p.evaluate

/-- A TN cell is measured if the UE is inside the coverage radius of its reference location. -/
@[req "REQ-38133-4.2C.2.10-001" "REQ-38133-4.2C.2.11-001"]
def mustMeasureTn (distanceM radiusM : Nat) : Bool := distanceM < radiusM

/-! ## Inter-RAT E-UTRAN (clause 4.2C.2.11) -/

@[req "REQ-38133-4.2C.2.11-004" "REQ-38133-4.2C.2.11-011"]
def eutraHigherRateOk (gapMs : Nat) (p : Periods) : Bool := gapMs ≤ p.measure

@[req "REQ-38133-4.2C.2.11-005"]
def eutraMeasuredNtn (rulesIndicate detected : Bool) : Bool := eutraMeasured rulesIndicate detected

@[req "REQ-38133-4.2C.2.11-006" "REQ-38133-4.2C.2.11-007"]
def eutraFilterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2C.2.11-008"]
def eutraDetectBudgetMs (n : Nat) (d : Drx) : Nat := n * (eutraPeriods d).detect

@[req "REQ-38133-4.2C.2.11-009"]
def eutraMeasureBudgetMs (n : Nat) (d : Drx) : Nat := n * (eutraPeriods d).measure

@[req "REQ-38133-4.2C.2.11-010"]
def eutraHigherMeasureOk (d : Drx) (gapMs : Nat) : Bool := gapMs ≤ (eutraPeriods d).measure

@[req "REQ-38133-4.2C.2.11-013"]
def eutraEvaluateBudgetMs (n : Nat) (d : Drx) : Nat := n * (eutraPeriods d).evaluate

/-! ## Interruption (clause 4.2C.2.5) and higher priority search (clause 4.2C.2.9) -/

@[req "REQ-38133-4.2C.2.5-001" "REQ-38133-4.2C.2.5-002" "REQ-38133-4.2C.2.5-004"
  "REQ-38133-4.2C.2.5-006"]
def monitoredCellNtn (targetReady : Bool) : String := monitoredCell targetReady

/-- Target cell kinds of clause 4.2C.2.5, for a known target. -/
inductive Target | sameSatellite | otherGeo | otherNonGeo | terrestrial
  deriving DecidableEq, Repr

def kTarget : Target → Nat
  | .otherNonGeo => 5
  | _ => 2

/-- At most `T_SI-NR + K · T_SMTC` of the target cell. -/
@[req "REQ-38133-4.2C.2.5-003" "REQ-38133-4.2C.2.5-005"]
def interruptionMaxMs (tSi tSmtc : Nat) (t : Target) : Nat := tSi + kTarget t * tSmtc

/-- `T_higher_priority_search = 60 · N_layers` seconds. -/
@[req "REQ-38133-4.2C.2.9-001"]
def higherPrioritySearchPeriodS (nLayers : Nat) : Nat := 60 * nLayers

/-! ## Examples -/

example : servingEvaluationPeriodMs 40 3 .ms320 = 800 := by decide
example : nServ 40 3 .ms640 = 10 := by decide
example : startCellSelection (some 100) (some 50) 60 0 = true := by decide
example : smtcSubsets 4 2 = 2 := by decide

end FiveGLean.TS38133.CellReselectionNtn
