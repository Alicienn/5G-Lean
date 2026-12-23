/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselectionNtn

/-!
# TS 38.133 clause 4.2E: cell re-selection of RedCap UEs for satellite access

Most rules are those of clause 4.2C (`TS38133.CellReselectionNtn`). RedCap differs in the number
of carriers, the ranking margins, the enhanced periods and the eDRX requirements. Periods are in
ms.
-/

namespace FiveGLean.TS38133.CellReselectionNtnRedCap

open CellReselection CellReselectionNtn

/-! ## General rules (clauses 4.2E.1 and 4.2E.2.1) -/

@[req "REQ-38133-4.2E.1-001"]
def mustMonitorRedCap (campedNormally campedOnAnyCell indicated : Bool) : Bool :=
  mustMonitorNtn campedNormally campedOnAnyCell indicated

@[req "REQ-38133-4.2E.1-002"]
def canIdentifyRedCap (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentifyNtn carrierAndBandwidth neighbourList

@[req "REQ-38133-4.2E.1-003"]
def appliesRedCap (d : Deployment) : Bool := applies d

/-- 1 intra-frequency and 6 NR inter-frequency carriers, at least 11 layers in total. -/
@[req "REQ-38133-4.2E.2.1.1-001" "REQ-38133-4.2E.2.1.1-002" "REQ-38133-4.2E.2.1.1-003"
  "REQ-38133-4.2E.2.1.1-004"]
def carriersOk (intra nrInter total : Nat) : Bool := 1 ≤ intra && 6 ≤ nrInter && 11 ≤ total

/-- At most the required number of E-UTRA carriers: 6 FDD and 6 TDD, by capability. -/
@[req "REQ-38133-4.2E.2.1.1-005" "REQ-38133-4.2E.2.1.1-006"]
def eutraCarriersRequired (fddSupported tddSupported : Bool) : Nat × Nat :=
  (if fddSupported then 6 else 0, if tddSupported then 6 else 0)

/-- Without idle mode E-UTRA measurements the capability of clause 4.2C.2.1 applies. -/
@[req "REQ-38133-4.2E.2.1.2-001"]
def defaultLayers : Layers := minimumLayers

/-! ## Serving cell (clause 4.2E.2.2) -/

@[req "REQ-38133-4.2E.2.2-001" "REQ-38133-4.2E.2.2-002" "REQ-38133-4.2E.2.2-003"]
def servingPeriodMs (smtcMs nSmtc : Nat) (d : Drx) : Nat :=
  CellReselectionNtn.servingEvaluationPeriodMs smtcMs nSmtc d

@[req "REQ-38133-4.2E.2.2-004" "REQ-38133-4.2E.2.2-005"]
def servingFilterOkRedCap (samplesMs : List Nat) (edrxMs : Option Nat) (d : Drx) : Bool :=
  CellReselection.servingFilterOk samplesMs edrxMs d

/-- Failing `S` for `N_serv_RedCap` cycles (table 4.2C.2.2-1 without eDRX, table 4.2E.2.2-1 or
4.2B.2.2-2 with eDRX) starts all neighbour measurements. -/
@[req "REQ-38133-4.2E.2.2-006" "REQ-38133-4.2E.2.2-008" "REQ-38133-4.2E.2.2-010"]
def mustMeasureNeighbours (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

/-- Which table gives `N_serv_RedCap` with eDRX. -/
def edrxServingTable (ngso : Bool) : String := if ngso then "4.2E.2.2-1" else "4.2B.2.2-2"

@[req "REQ-38133-4.2E.2.2-007" "REQ-38133-4.2E.2.2-009"]
def mayRelax (servingFailed relaxationCriteriaMet : Bool) : Bool :=
  !servingFailed && relaxationCriteriaMet

@[req "REQ-38133-4.2E.2.2-011" "REQ-38133-4.2E.2.2-012"]
def mustMeasureOnDistanceRedCap (configured hasLocation : Bool) (distanceM threshM : Nat) : Bool :=
  mustMeasureOnDistance configured hasLocation distanceM threshM

/-- `T`: 10 s, or one eDRX cycle if longer. -/
def selectionTimeS (edrxS : Option Nat) : Nat :=
  match edrxS with
  | none => 10
  | some e => max 10 e

/-- Cell selection after `T` without a suitable cell; with `t-Service`, `T` after `T1` or after
`t-Service`. -/
@[req "REQ-38133-4.2E.2.2-013" "REQ-38133-4.2E.2.2-014" "REQ-38133-4.2E.2.2-015"]
def startCellSelectionRedCap (edrxS tService t1 : Option Nat) (nowS noCellForS : Nat) : Bool :=
  let t := selectionTimeS edrxS
  match tService with
  | none => t ≤ noCellForS
  | some ts =>
    (match t1 with
      | some x => decide (x < ts) && decide (x + t ≤ nowS)
      | none => false) || decide (ts + t ≤ nowS)

/-! ## Periods (clauses 4.2E.2.3 and 4.2E.2.4) -/

/-- Table 4.2E.2.3-2: enhanced intra-frequency periods. -/
def intraEnhPeriods (d : Drx) (smtcMs : Nat) : Periods :=
  let slow := 40 < smtcMs
  match d with
  | .ms320 => ⟨3200 * (if slow then 2 else 1), 320 * (if slow then 5 else 2) / 2,
      960 * (if slow then 5 else 2) / 2⟩
  | .ms640 => ⟨6400, 640, 1920⟩
  | .ms1280 => ⟨11520, 1280, 3840⟩
  | .ms2560 => ⟨64000, 2560, 7680⟩

/-- Table 4.2E.2.4-2: enhanced inter-frequency periods. -/
def interEnhPeriods (d : Drx) (smtcMs : Nat) : Periods :=
  let slow := 40 < smtcMs
  match d with
  | .ms320 => ⟨3840 * (if slow then 3 else 2) / 2, 320 * (if slow then 2 else 1),
      960 * (if slow then 2 else 1)⟩
  | .ms640 => ⟨7680, 640, 1920⟩
  | .ms1280 => ⟨12800, 1280, 3840⟩
  | .ms2560 => ⟨64000, 2560, 7680⟩

/-- RedCap detection is never faster than that of clause 4.2C. -/
theorem enh_ge_ntn (d : Drx) :
    (CellReselectionNtn.intraEnhPeriods d 20).detect ≤ (intraEnhPeriods d 20).detect ∧
      (CellReselectionNtn.interEnhPeriods d 20).detect ≤ (interEnhPeriods d 20).detect := by
  cases d <;> decide

/-! ## Intra-frequency (clause 4.2E.2.3) -/

@[req "REQ-38133-4.2E.2.3-001" "REQ-38133-4.2E.2.4-001" "REQ-38133-4.2E.2.10-002"]
def canIdentifyNeighbourRedCap (carrierInfo hasPciList : Bool) : Bool :=
  canIdentifyNeighbour carrierInfo hasPciList

@[req "REQ-38133-4.2E.2.3-002"]
def detectBudget (kMulti : Nat) (p : Periods) : Nat := detectBudgetMs kMulti p

@[req "REQ-38133-4.2E.2.3-003"]
def measureBudget (kMulti : Nat) (p : Periods) : Nat := measureBudgetMs kMulti p

@[req "REQ-38133-4.2E.2.3-006"]
def evaluateBudget (kMulti : Nat) (p : Periods) : Nat := evaluateBudgetMs kMulti p

@[req "REQ-38133-4.2E.2.3-004" "REQ-38133-4.2E.2.4-009" "REQ-38133-4.2E.2.4-010"]
def filterOkRedCap (p : Periods) (samplesMs : List Nat) : Bool := filterOk p samplesMs

@[req "REQ-38133-4.2E.2.10-010" "REQ-38133-4.2E.2.10-011"]
def filterOkTnRedCap (p : Periods) (samplesMs : List Nat) : Bool := filterOk p samplesMs

@[req "REQ-38133-4.2E.2.3-005" "REQ-38133-4.2E.2.4-011" "REQ-38133-4.2E.2.10-012"
  "REQ-38133-4.2E.2.11-012"]
def consideredRedCap (notAllowed : List Nat) (pci : Nat) : Bool := considered notAllowed pci

/-- Ranking margin in tenths of dB (FR1). -/
@[req "REQ-38133-4.2E.2.3-007" "REQ-38133-4.2E.2.3-008" "REQ-38133-4.2E.2.3-010"
  "REQ-38133-4.2E.2.3-011"]
def rankingMarginRedCap (oneRx : Bool) : Nat := if oneRx then 40 else 30

@[req "REQ-38133-4.2E.2.3-009"]
def mostBeamsRedCap (beams : Nat) (others : List Nat) : Bool := mostBeams beams others

@[req "REQ-38133-4.2E.2.3-012" "REQ-38133-4.2E.2.3-013" "REQ-38133-4.2E.2.4-013"
  "REQ-38133-4.2E.2.4-014"]
def reselectAfterRedCap (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

@[req "REQ-38133-4.2E.2.10-014" "REQ-38133-4.2E.2.10-015" "REQ-38133-4.2E.2.11-014"
  "REQ-38133-4.2E.2.11-015"]
def reselectAfterTnRedCap (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

@[req "REQ-38133-4.2E.2.3-014"]
theorem transition_ge (a b : Nat) :
    a ≤ transitionRequirementMs a b ∧ b ≤ transitionRequirementMs a b :=
  transitionRequirement_ge a b

@[req "REQ-38133-4.2E.2.3-015"]
def requirementAtRedCap (sinceTransitionMs first second : Nat) : Nat :=
  requirementAt sinceTransitionMs first second

@[req "REQ-38133-4.2E.2.3-016" "REQ-38133-4.2E.2.4-015" "REQ-38133-4.2E.2.10-016"]
def doneBeforeServiceRedCap (doneS tServiceS : Nat) : Bool := doneBeforeService doneS tServiceS

/-- Above `parallelSMTC` the SMTCs are measured in successive subsets. -/
@[req "REQ-38133-4.2E.2.3-017" "REQ-38133-4.2E.2.4-016" "REQ-38133-4.2E.2.10-017"]
def smtcSubsetsRedCap (nSmtc parallelSmtc : Nat) : Nat := smtcSubsets nSmtc parallelSmtc

/-! ## Inter-frequency (clauses 4.2E.2.4 and 4.2E.2.10) -/

@[req "REQ-38133-4.2E.2.4-002" "REQ-38133-4.2E.2.4-003"]
def searchScopeRedCap (srxlevAbove squalAbove beyondDistance : Bool) : SearchScope :=
  searchScopeNtn srxlevAbove squalAbove beyondDistance

@[req "REQ-38133-4.2E.2.10-003" "REQ-38133-4.2E.2.10-004" "REQ-38133-4.2E.2.11-002"
  "REQ-38133-4.2E.2.11-003"]
theorem searchScope_near (s q : Bool) : searchScopeRedCap s q false = searchScope s q := rfl

@[req "REQ-38133-4.2E.2.4-004" "REQ-38133-4.2E.2.4-007" "REQ-38133-4.2E.2.10-005"
  "REQ-38133-4.2E.2.10-008"]
def higherPriorityRateOkRedCap (gapMs : Nat) (p : Periods) : Bool := higherPriorityRateOk gapMs p

@[req "REQ-38133-4.2E.2.4-006" "REQ-38133-4.2E.2.10-007"]
def higherMeasureOkRedCap (p : Periods) (gapMs : Nat) : Bool := higherMeasureOk p gapMs

@[req "REQ-38133-4.2E.2.4-005"]
def interDetectBudget (k kMulti : Nat) (p : Periods) : Nat := interDetectBudgetMs k kMulti p

@[req "REQ-38133-4.2E.2.4-008"]
def interMeasureBudget (k kMulti : Nat) (p : Periods) : Nat := interMeasureBudgetMs k kMulti p

@[req "REQ-38133-4.2E.2.4-012"]
def interEvaluateBudget (k kMulti : Nat) (p : Periods) : Nat := interEvaluateBudgetMs k kMulti p

@[req "REQ-38133-4.2E.2.10-006"]
def tnDetectBudget (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnDetectBudgetMs kTn k kMulti tn p

@[req "REQ-38133-4.2E.2.10-009"]
def tnMeasureBudget (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnMeasureBudgetMs kTn k kMulti tn p

@[req "REQ-38133-4.2E.2.10-013"]
def tnEvaluateBudget (kTn k kMulti : Nat) (tn p : Periods) : Nat :=
  tnEvaluateBudgetMs kTn k kMulti tn p

@[req "REQ-38133-4.2E.2.10-001" "REQ-38133-4.2E.2.11-001"]
def mustMeasureTnRedCap (distanceM radiusM : Nat) : Bool := mustMeasureTn distanceM radiusM

/-! ## Inter-RAT E-UTRAN (clause 4.2E.2.11) -/

@[req "REQ-38133-4.2E.2.11-004" "REQ-38133-4.2E.2.11-011"]
def eutraHigherRateOkRedCap (gapMs : Nat) (p : Periods) : Bool := eutraHigherRateOk gapMs p

@[req "REQ-38133-4.2E.2.11-005"]
def eutraMeasuredRedCap (rulesIndicate detected : Bool) : Bool :=
  eutraMeasured rulesIndicate detected

@[req "REQ-38133-4.2E.2.11-006" "REQ-38133-4.2E.2.11-007"]
def eutraFilterOkRedCap (p : Periods) (samplesMs : List Nat) : Bool := eutraFilterOk p samplesMs

@[req "REQ-38133-4.2E.2.11-008"]
def eutraDetectBudget (n : Nat) (d : Drx) : Nat := eutraDetectBudgetMs n d

@[req "REQ-38133-4.2E.2.11-009"]
def eutraMeasureBudget (n : Nat) (d : Drx) : Nat := eutraMeasureBudgetMs n d

@[req "REQ-38133-4.2E.2.11-010"]
def eutraHigherMeasureOkRedCap (d : Drx) (gapMs : Nat) : Bool := CellReselectionNtn.eutraHigherMeasureOk d gapMs

@[req "REQ-38133-4.2E.2.11-013"]
def eutraEvaluateBudget (n : Nat) (d : Drx) : Nat := eutraEvaluateBudgetMs n d

/-! ## Interruption (clause 4.2E.2.5) -/

@[req "REQ-38133-4.2E.2.5-001"]
def monitoredCellRedCap (targetReady : Bool) : String := monitoredCell targetReady

/-- Clause 4.2C.2.5 with the RedCap detection periods and clauses. -/
@[req "REQ-38133-4.2E.2.5-002" "REQ-38133-4.2E.2.5-003"]
def interruptionMaxMsRedCap (tSi tSmtc : Nat) (t : Target) : Nat := interruptionMaxMs tSi tSmtc t

/-! ## Higher priority search under relaxation (clause 4.2E.2.8) -/

@[req "REQ-38133-4.2E.2.8.2-001" "REQ-38133-4.2E.2.8.2-002"]
def relaxedSearchS (highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat :=
  k2 highPriorityMeasRelax * tSearchS

@[req "REQ-38133-4.2E.2.8.3-001"]
def notRelaxedSearchS (_highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat := tSearchS

@[req "REQ-38133-4.2E.2.8.4-001"]
def hourlySearchOk (gapS : Nat) : Bool := gapS ≤ 3600

@[req "REQ-38133-4.2E.2.8.4-002"]
def hourlyHigherSearchS (tSearchS : Nat) : Nat := veryRelaxedHigherSearchS tSearchS

/-! ## Higher priority search period (clause 4.2E.2.9) -/

/-- `T_higher_priority_search` in seconds; `ptwCycles` is the number of DRX cycles in a PTW. The
long eDRX formula is stated for a GSO serving cell. -/
@[req "REQ-38133-4.2E.2.9-001" "REQ-38133-4.2E.2.9-002" "REQ-38133-4.2E.2.9-003"
  "REQ-38133-4.2E.2.9-004"]
def searchPeriodS (edrxMs : Option Nat) (ptwCycles nLayers : Nat) : Nat :=
  higherPrioritySearchS edrxMs ptwCycles nLayers false

/-! ## Examples -/

example : selectionTimeS (some 5) = 10 := by decide
example : searchPeriodS none 1 4 = 240 := by decide

end FiveGLean.TS38133.CellReselectionNtnRedCap
