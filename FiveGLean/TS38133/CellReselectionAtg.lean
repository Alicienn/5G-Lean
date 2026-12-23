/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 4.2D: cell re-selection for air-to-ground

FR1 only. `N1` is 1, or 3 or 4 for ATG UEs with an antenna array. Periods are in ms.
-/

namespace FiveGLean.TS38133.CellReselectionAtg

open CellReselection

@[req "REQ-38133-4.2D.1-001"]
def mustMonitorAtg (campedNormally campedOnAnyCell indicated : Bool) : Bool :=
  mustMonitor campedNormally campedOnAnyCell indicated

@[req "REQ-38133-4.2D.1-002"]
def canIdentifyAtg (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentify carrierAndBandwidth neighbourList

/-- One intra-frequency and 7 NR inter-frequency carriers; no inter-RAT. -/
@[req "REQ-38133-4.2D.2.1-001" "REQ-38133-4.2D.2.1-002" "REQ-38133-4.2D.2.1-003"]
theorem atgLayers : minimumLayers.intra = 1 ∧ minimumLayers.nrInter = 7 := ⟨rfl, rfl⟩

/-- `N1`: with `antennaArrayType`, 3 when reference locations of ATG cells are provided. -/
def n1Atg (antennaArray assistance : Bool) : Nat :=
  if antennaArray then (if assistance then 3 else 4) else 1

/-! ## Serving cell (clause 4.2D.2.2) -/

@[req "REQ-38133-4.2D.2.2-001" "REQ-38133-4.2D.2.2-002"]
def servingEvaluationPeriodMs (n1v smtcMs : Nat) (d : Drx) : Nat := m1 smtcMs d * n1v * d.ms

@[req "REQ-38133-4.2D.2.2-003" "REQ-38133-4.2D.2.2-004"]
def servingFilterOk (samplesMs : List Nat) (d : Drx) : Bool := spacedOk samplesMs d.ms

/-- Table 4.2D.2.2-1. -/
def nServ (n1v smtcMs : Nat) (d : Drx) : Nat :=
  if d.ms ≤ 640 then m1 smtcMs d * n1v * 4 else n1v * 2

@[req "REQ-38133-4.2D.2.2-005"]
def mustMeasureNeighbours (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

@[req "REQ-38133-4.2D.2.2-006"]
def startCellSelection (noCellForMs : Nat) : Bool := 10000 ≤ noCellForMs

/-! ## Neighbour cells (clauses 4.2D.2.3 and 4.2D.2.4) -/

/-- Tables 4.2D.2.3-1 and 4.2D.2.4-1: clause 4.2.2 periods times `N1`, with `M2` on the 0.32 s
row when the SMTC period exceeds 20 ms (always for inter-frequency, `smtcMs := 40`). -/
def periods (n1v smtcMs : Nat) (d : Drx) : Periods :=
  let p := baseNr d
  ⟨scaleM2 smtcMs d (p.detect * n1v), scaleM2 smtcMs d (p.measure * n1v),
    scaleM2 smtcMs d (p.evaluate * n1v)⟩

def interPeriodsAtg (n1v : Nat) (d : Drx) : Periods := periods n1v 40 d

/-- Table 4.2D.2.4-2: detection with `hs-ATG-cellReselectionSet`; `m2x2` is `M2` in halves. -/
def interDetectEnhMs (n1v m2x2 : Nat) : Drx → Nat
  | .ms320 => 3200 * n1v * m2x2 / 2
  | .ms640 => 6400 * n1v
  | .ms1280 => 10240 * n1v
  | .ms2560 => 58880 * n1v

@[req "REQ-38133-4.2D.2.3-001" "REQ-38133-4.2D.2.4-001"]
def canIdentifyNeighbour (carrierInfo hasPciList : Bool) : Bool :=
  canIdentify carrierInfo hasPciList

@[req "REQ-38133-4.2D.2.3-002"]
def detectOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.detectOk p elapsedMs

@[req "REQ-38133-4.2D.2.3-003" "REQ-38133-4.2D.2.4-006"]
def measuredOftenEnough (p : Periods) (gapMs : Nat) : Bool :=
  CellReselection.measuredOftenEnough p gapMs

@[req "REQ-38133-4.2D.2.3-004" "REQ-38133-4.2D.2.3-005" "REQ-38133-4.2D.2.4-009"
  "REQ-38133-4.2D.2.4-010"]
def filterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2D.2.3-006" "REQ-38133-4.2D.2.4-011"]
def consideredAtg (notAllowed : List Nat) (pci : Nat) : Bool := considered notAllowed pci

@[req "REQ-38133-4.2D.2.3-007"]
def evaluateOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.evaluateOk p elapsedMs

@[req "REQ-38133-4.2D.2.3-008" "REQ-38133-4.2D.2.3-009" "REQ-38133-4.2D.2.4-013"
  "REQ-38133-4.2D.2.4-014"]
def reselectAfterAtg (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

@[req "REQ-38133-4.2D.2.4-002" "REQ-38133-4.2D.2.4-003"]
def searchScopeAtg (srxlevAbove squalAbove : Bool) : SearchScope :=
  searchScope srxlevAbove squalAbove

@[req "REQ-38133-4.2D.2.4-004" "REQ-38133-4.2D.2.4-007"]
def higherPriorityRateOkAtg (gapMs : Nat) (p : Periods) : Bool := higherPriorityRateOk gapMs p

/-- `K_carrier · T_detect`, with the enhanced period for capable UEs. -/
@[req "REQ-38133-4.2D.2.4-005"]
def interDetectBudgetMs (k tDetectMs : Nat) : Nat := k * tDetectMs

@[req "REQ-38133-4.2D.2.4-008"]
def interMeasureBudgetMs (k : Nat) (p : Periods) : Nat := k * p.measure

@[req "REQ-38133-4.2D.2.4-012"]
def interEvaluateBudgetMs (k : Nat) (p : Periods) : Nat := k * p.evaluate

/-! ## Interruption and higher priority search (clauses 4.2D.2.5 and 4.2D.2.6) -/

/-- Clause 4.2.2.6 without inter-RAT re-selection. -/
@[req "REQ-38133-4.2D.2.5-001"]
def interruptionMaxMsAtg (tSi tSmtc : Nat) : Nat := interruptionMaxMs tSi tSmtc

@[req "REQ-38133-4.2D.2.6-001"]
def higherPrioritySearchPeriodS (nLayers : Nat) : Nat := 60 * nLayers

/-! ## Examples -/

example : servingEvaluationPeriodMs (n1Atg true true) 20 .ms1280 = 3840 := by decide
example : (periods 1 20 .ms640).detect = 17920 := by decide

end FiveGLean.TS38133.CellReselectionAtg
