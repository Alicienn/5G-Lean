/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 4.2B: cell re-selection of RedCap UEs

RedCap UEs have 1 or 2 receive branches. The DRX periods are those of clause 4.2.2 with the FR2-1
values of `N1`; the eDRX tables carry no requirement sentence and are not transcribed. Periods are
in ms, margins in tenths of dB.
-/

namespace FiveGLean.TS38133.CellReselectionRedCap

open CellReselection

/-! ## Carriers (clause 4.2B.2.1.1) -/

/-- 1 intra-frequency and 6 carriers of each other kind. -/
def redCapLayers : Layers := ⟨1, 6, 6, 6⟩

@[req "REQ-38133-4.2B.2.1.1-001" "REQ-38133-4.2B.2.1.1-002" "REQ-38133-4.2B.2.1.1-003"
  "REQ-38133-4.2B.2.1.1-004"]
theorem redCapLayers_values :
    redCapLayers.intra = 1 ∧ redCapLayers.nrInter = 6 ∧ redCapLayers.eutraFdd = 6 := ⟨rfl, rfl, rfl⟩

@[req "REQ-38133-4.2B.2.1.1-005"]
theorem redCapLayers_tdd : redCapLayers.eutraTdd = 6 := rfl

@[req "REQ-38133-4.2B.2.1.1-006"]
def totalLayersOk (supported : Nat) : Bool := 11 ≤ supported

/-! ## Serving cell (clause 4.2B.2.2) -/

/-- All FR2 power classes use the FR2-1 values of `N1`. -/
def fr (fr2 : Bool) : Fr := if fr2 then .fr2_1 else .fr1

/-- The serving cell is evaluated at least once every `M1 · N1` DRX cycles. -/
@[req "REQ-38133-4.2B.2.2-001" "REQ-38133-4.2B.2.2-002"]
def servingEvaluationPeriodMs (fr2 : Bool) (d : Drx) (smtcMs : Nat) : Nat :=
  CellReselection.servingEvaluationPeriodMs (fr fr2) d smtcMs

@[req "REQ-38133-4.2B.2.2-003" "REQ-38133-4.2B.2.2-004"]
def servingFilterOk (samplesMs : List Nat) (edrxMs : Option Nat) (d : Drx) : Bool :=
  CellReselection.servingFilterOk samplesMs edrxMs d

/-- After `N_serv_RedCap` consecutive cycles failing `S`, all neighbour cells are measured. -/
@[req "REQ-38133-4.2B.2.2-005" "REQ-38133-4.2B.2.2-007"]
def mustMeasureAllNeighbours (consecutiveFailures nServCycles : Nat) : Bool :=
  CellReselection.mustMeasureAllNeighbours consecutiveFailures nServCycles

/-- In that case no neighbour measurement is relaxed, whatever the relaxation criteria. -/
@[req "REQ-38133-4.2B.2.2-006" "REQ-38133-4.2B.2.2-008"]
def mayRelax (servingFailed relaxationCriteriaMet : Bool) : Bool :=
  !servingFailed && relaxationCriteriaMet

/-- Time `T` without any suitable cell before cell selection starts. -/
@[req "REQ-38133-4.2B.2.2-009"]
def cellSelectionTimeMs (fr2 : Bool) (n1v : Nat) (edrxMs : Option Nat) : Nat :=
  CellReselection.cellSelectionTimeMs (fr fr2) n1v edrxMs

@[req "REQ-38133-4.2B.2.2-010" "REQ-38133-4.2B.2.3-010" "REQ-38133-4.2B.2.4-015"
  "REQ-38133-4.2B.2.5-015"]
theorem transition_ge (a b : Nat) :
    a ≤ transitionRequirementMs a b ∧ b ≤ transitionRequirementMs a b :=
  transitionRequirement_ge a b

@[req "REQ-38133-4.2B.2.2-011" "REQ-38133-4.2B.2.3-011" "REQ-38133-4.2B.2.4-016"
  "REQ-38133-4.2B.2.5-016"]
def requirementAt (sinceTransitionMs first second : Nat) : Nat :=
  CellReselection.requirementAt sinceTransitionMs first second

/-! ## Intra- and inter-frequency cells (clauses 4.2B.2.3 and 4.2B.2.4) -/

@[req "REQ-38133-4.2B.2.3-001" "REQ-38133-4.2B.2.4-001"]
def canIdentifyNeighbour (carrierInfo hasPciList : Bool) : Bool :=
  canIdentify carrierInfo hasPciList

/-- Table 4.2B.2.3-1. -/
def periods (fr2 : Bool) (d : Drx) (smtcMs : Nat) : Periods := intraPeriods (fr fr2) d smtcMs

@[req "REQ-38133-4.2B.2.3-002"]
def detectOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.detectOk p elapsedMs

@[req "REQ-38133-4.2B.2.3-003" "REQ-38133-4.2B.2.4-006"]
def measuredOftenEnough (p : Periods) (gapMs : Nat) : Bool :=
  CellReselection.measuredOftenEnough p gapMs

@[req "REQ-38133-4.2B.2.3-004" "REQ-38133-4.2B.2.3-005" "REQ-38133-4.2B.2.4-009"
  "REQ-38133-4.2B.2.4-010"]
def filterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2B.2.3-006" "REQ-38133-4.2B.2.4-011" "REQ-38133-4.2B.2.5-011"]
def consideredRedCap (notAllowed : List Nat) (pci : Nat) : Bool := considered notAllowed pci

/-- Intra-frequency ranking margin; a 1 Rx RedCap UE has FR1 values only. -/
def intraRankingMargin (oneRx fr2 : Bool) : Nat := if oneRx then 40 else if fr2 then 45 else 30

@[req "REQ-38133-4.2B.2.3-007"]
def evaluateOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.evaluateOk p elapsedMs

@[req "REQ-38133-4.2B.2.3-008" "REQ-38133-4.2B.2.3-009" "REQ-38133-4.2B.2.4-013"
  "REQ-38133-4.2B.2.4-014"]
def reselectAfterRedCap (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

@[req "REQ-38133-4.2B.2.4-002" "REQ-38133-4.2B.2.4-003"]
def searchScopeInter (srxlevAbove squalAbove : Bool) : SearchScope :=
  searchScope srxlevAbove squalAbove

@[req "REQ-38133-4.2B.2.4-004" "REQ-38133-4.2B.2.4-007"]
def higherPriorityRateOk (gapMs : Nat) (p : Periods) : Bool :=
  CellReselection.higherPriorityRateOk gapMs p

/-- `K_carrier_RedCap · T`. -/
@[req "REQ-38133-4.2B.2.4-005"]
def interDetectBudgetMs (k : Nat) (p : Periods) : Nat := k * p.detect

@[req "REQ-38133-4.2B.2.4-008"]
def interMeasureBudgetMs (k : Nat) (p : Periods) : Nat := k * p.measure

@[req "REQ-38133-4.2B.2.4-012"]
def interEvaluateBudgetMs (k : Nat) (p : Periods) : Nat := k * p.evaluate

/-! ## Inter-RAT E-UTRAN (clause 4.2B.2.5) -/

@[req "REQ-38133-4.2B.2.5-001" "REQ-38133-4.2B.2.5-002"]
def searchScopeEutra (srxlevAbove squalAbove : Bool) : SearchScope :=
  searchScope srxlevAbove squalAbove

/-- Higher priority layers are searched at least at the rate defined for lower priority RATs. -/
@[req "REQ-38133-4.2B.2.5-003" "REQ-38133-4.2B.2.5-010"]
def eutraHigherRateOk (gapMs : Nat) (p : Periods) : Bool := gapMs ≤ p.measure

@[req "REQ-38133-4.2B.2.5-004"]
def eutraMeasured (rulesIndicate detected : Bool) : Bool :=
  CellReselection.eutraMeasured rulesIndicate detected

@[req "REQ-38133-4.2B.2.5-005" "REQ-38133-4.2B.2.5-006"]
def eutraFilterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2B.2.5-007"]
def eutraDetectBudgetMs (n : Nat) (p : Periods) : Nat := n * p.detect

@[req "REQ-38133-4.2B.2.5-008"]
def eutraMeasureBudgetMs (n : Nat) (p : Periods) : Nat := n * p.measure

@[req "REQ-38133-4.2B.2.5-009"]
def eutraHigherMeasureOk (p : Periods) (gapMs : Nat) : Bool := gapMs ≤ p.measure

@[req "REQ-38133-4.2B.2.5-012"]
def eutraEvaluateBudgetMs (n : Nat) (p : Periods) : Nat := n * p.evaluate

@[req "REQ-38133-4.2B.2.5-013" "REQ-38133-4.2B.2.5-014"]
def eutraReselectAfter (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

/-! ## Interruption (clause 4.2B.2.6) -/

/-- The requirements of clause 4.2.2.6 apply. -/
@[req "REQ-38133-4.2B.2.6-001"]
def interruptionMaxMs (tSi tSmtc : Nat) : Nat := CellReselection.interruptionMaxMs tSi tSmtc

@[req "REQ-38133-4.2B.2.6-002"]
def pagingMustBeReceived (cyclesBeforePtwEnd : Nat) : Bool :=
  CellReselection.pagingMustBeReceived cyclesBeforePtwEnd

/-! ## Changes of mobility scenario (clause 4.2B.2.8) -/

inductive Scenario | normal | lowMobility | stationary | stationaryNotAtEdge
  deriving DecidableEq, Repr

/-- Requirements that apply while changing from `old` to `new`, during (`inPeriod`) or after the
measurement period. Leaving low mobility for a stationary scenario, and leaving normal mode, take
effect after one period; the other changes are immediate. -/
def requirementDuring : Scenario → Scenario → Bool → Scenario
  | .lowMobility, .stationary, true => .lowMobility
  | .lowMobility, .stationaryNotAtEdge, true => .lowMobility
  | .normal, _, true => .normal
  | _, new, _ => new

@[req "REQ-38133-4.2B.2.8-001"]
theorem leaving_low_mobility (b : Bool) :
    requirementDuring .lowMobility .stationary b = (if b then .lowMobility else .stationary) := by
  cases b <;> rfl

@[req "REQ-38133-4.2B.2.8-002" "REQ-38133-4.2B.2.8-004"]
theorem immediate_changes (b : Bool) :
    requirementDuring .stationary .lowMobility b = .lowMobility ∧
      requirementDuring .lowMobility .normal b = .normal := by
  cases b <;> decide

@[req "REQ-38133-4.2B.2.8-003"]
theorem leaving_normal (s : Scenario) : requirementDuring .normal s true = .normal := by
  cases s <;> rfl

/-! ## Higher priority search under relaxation (clauses 4.2B.2.10 and 4.2B.2.11) -/

/-- `K2 = 240` for the relaxation cases of clauses 4.2B.2.10.2, .3, .3A and 4.2B.2.11.2, .3,
.3A. -/
def k2Stationary : Nat := 240

@[req "REQ-38133-4.2B.2.10.2-001" "REQ-38133-4.2B.2.10.3-002" "REQ-38133-4.2B.2.10.3A-001"
  "REQ-38133-4.2B.2.11.2-001"]
def stationarySearchS (tSearchS : Nat) : Nat := k2Stationary * tSearchS

@[req "REQ-38133-4.2B.2.11.3-002" "REQ-38133-4.2B.2.11.3A-001"]
def stationaryEutraSearchS (tSearchS : Nat) : Nat := stationarySearchS tSearchS

/-- Below the thresholds all layers are searched at least every 4 hours. -/
@[req "REQ-38133-4.2B.2.10.3-001" "REQ-38133-4.2B.2.11.3-001"]
def fourHourSearchOk (gapS : Nat) : Bool := gapS ≤ 4 * 3600

/-- With `highPriorityMeasRelax` the factor is 60, else 1. -/
@[req "REQ-38133-4.2B.2.10.9-001" "REQ-38133-4.2B.2.10.9-002" "REQ-38133-4.2B.2.11.9-001"
  "REQ-38133-4.2B.2.11.9-002"]
def relaxedSearchS (highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat :=
  k2 highPriorityMeasRelax * tSearchS

/-- Here the higher priority search is never relaxed. -/
@[req "REQ-38133-4.2B.2.10.10-001" "REQ-38133-4.2B.2.11.10-001"]
def notRelaxedSearchS (_highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat := tSearchS

@[req "REQ-38133-4.2B.2.10.11-001" "REQ-38133-4.2B.2.11.11-001"]
def hourlySearchOk (gapS : Nat) : Bool := gapS ≤ 3600

@[req "REQ-38133-4.2B.2.10.11-002" "REQ-38133-4.2B.2.11.11-002"]
def hourlyHigherSearchS (tSearchS : Nat) : Nat := veryRelaxedHigherSearchS tSearchS

/-! ## Examples -/

example : servingEvaluationPeriodMs false .ms1280 20 = 1280 := by decide
example : relaxedSearchS true 180 = 10800 := by decide
example : requirementDuring .normal .stationary false = .stationary := by decide

end FiveGLean.TS38133.CellReselectionRedCap
