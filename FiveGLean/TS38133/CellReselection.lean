/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 4.2.1 and 4.2.2: cell re-selection in idle mode

Measurement and evaluation periods are given in ms. Each row of a table is a triple of periods
`T_detect`, `T_measure`, `T_evaluate`; the theorems check the periods against the number of DRX
cycles printed in the table. Scaling factors `N1`, `M1`, `M2`, `K1` are parameters. Conditions on
signal levels (`Srxlev`, `Squal`, side conditions of annex B) are inputs.
-/

namespace FiveGLean.TS38133.CellReselection

/-! ## Carriers to monitor (clause 4.2.2.1) -/

/-- Number of layers the UE is asked to monitor in idle mode. -/
structure Layers where
  intra : Nat
  nrInter : Nat
  eutraFdd : Nat
  eutraTdd : Nat
  deriving DecidableEq, Repr

/-- Minimum capability: 1 intra-frequency carrier, 7 NR inter-frequency and 7 carriers of each
E-UTRA duplex mode. -/
def minimumLayers : Layers := ⟨1, 7, 7, 7⟩

@[req "REQ-38133-4.2.2.1-001" "REQ-38133-4.2.2.1-002" "REQ-38133-4.2.2.1-003"
  "REQ-38133-4.2.2.1-004"]
theorem minimumLayers_values :
    minimumLayers.intra = 1 ∧ minimumLayers.nrInter = 7 ∧ minimumLayers.eutraFdd = 7 := ⟨rfl, rfl, rfl⟩

@[req "REQ-38133-4.2.2.1-005"]
theorem minimumLayers_tdd : minimumLayers.eutraTdd = 7 := rfl

/-- A UE with E-UTRA idle measurements monitors at least 14 layers, serving layers included. -/
@[req "REQ-38133-4.2.2.1-006"]
def totalLayersOk (supported : Nat) : Bool := 14 ≤ supported

/-! ## What the UE does (clause 4.2.1) -/

/-- Camped UEs detect, synchronise and monitor the cells indicated by the serving cell. -/
@[req "REQ-38133-4.2.1-001"]
def mustMonitor (campedNormally campedOnAnyCell indicated : Bool) : Bool :=
  (campedNormally || campedOnAnyCell) && indicated

/-- A neighbour list is optional: the carrier frequency is enough. -/
@[req "REQ-38133-4.2.1-002" "REQ-38133-4.2.2.3-001" "REQ-38133-4.2.2.4-001"
  "REQ-38133-4.2.2.12-001"]
def canIdentify (carrierInfo _neighbourList : Bool) : Bool := carrierInfo

/-- Clause 4.2.2.12 applies when an NTN carrier is configured, else clause 4.2.2.4. -/
@[req "REQ-38133-4.2.1-003"]
def interFrequencyClause (ntnCarrier : Bool) : String :=
  if ntnCarrier then "4.2.2.12" else "4.2.2.4"

/-! ## Serving cell (clause 4.2.2.2) -/

/-- DRX cycle lengths of the tables. -/
inductive Drx | ms320 | ms640 | ms1280 | ms2560
  deriving DecidableEq, Repr

def Drx.ms : Drx → Nat
  | .ms320 => 320
  | .ms640 => 640
  | .ms1280 => 1280
  | .ms2560 => 2560

/-- `M1`: 2 when the SMTC period exceeds 20 ms and the DRX cycle is at most 0.64 s. -/
@[req "REQ-38133-4.2.2.2-002"]
def m1 (smtcMs : Nat) (d : Drx) : Nat := if 20 < smtcMs ∧ d.ms ≤ 640 then 2 else 1

/-- Frequency range of the serving cell. -/
inductive Fr | fr1 | fr2_1 | fr2_2
  deriving DecidableEq, Repr

/-- `N1` of the DRX tables, for UE power classes 2, 3 and 4 in FR2. -/
def n1 (f : Fr) (d : Drx) : Nat :=
  match f, d with
  | .fr1, _ => 1
  | .fr2_1, .ms320 => 8
  | .fr2_1, .ms640 => 5
  | .fr2_1, .ms1280 => 4
  | .fr2_1, .ms2560 => 3
  | .fr2_2, .ms320 => 12
  | .fr2_2, .ms640 => 8
  | .fr2_2, .ms1280 => 6
  | .fr2_2, .ms2560 => 5

/-- Table 4.2.2.2-1: `N_serv` in DRX cycles. -/
def nServ (f : Fr) (d : Drx) (smtcMs : Nat) : Nat :=
  match d with
  | .ms320 | .ms640 => m1 smtcMs d * n1 f d * 4
  | .ms1280 | .ms2560 => n1 f d * 2

/-- The serving cell is evaluated at least once every `M1 · N1` DRX cycles. -/
@[req "REQ-38133-4.2.2.2-001"]
def servingEvaluationPeriodMs (f : Fr) (d : Drx) (smtcMs : Nat) : Nat :=
  m1 smtcMs d * n1 f d * d.ms

/-- Serving cell filtering: at least two measurements spaced by half a (e)DRX cycle. -/
def spacedOk (samplesMs : List Nat) (periodMs : Nat) : Bool :=
  2 ≤ samplesMs.length && samplesMs.any fun a => samplesMs.any fun b => a + periodMs / 2 ≤ b

@[req "REQ-38133-4.2.2.2-003" "REQ-38133-4.2.2.2-004"]
def servingFilterOk (samplesMs : List Nat) (edrxMs : Option Nat) (d : Drx) : Bool :=
  spacedOk samplesMs (match edrxMs with
    | some e => if e ≤ 10240 then e else d.ms
    | none => d.ms)

/-- After `N_serv` consecutive cycles failing the criterion `S`, all neighbour cells are
measured regardless of the measurement rules. -/
@[req "REQ-38133-4.2.2.2-005" "REQ-38133-4.2.2.2-006" "REQ-38133-4.2.2.2-007"]
def mustMeasureAllNeighbours (consecutiveFailures nServCycles : Nat) : Bool :=
  nServCycles ≤ consecutiveFailures

/-- Time without any suitable cell before cell selection starts: at least 10 s. -/
@[req "REQ-38133-4.2.2.2-008"]
def cellSelectionTimeMs (f : Fr) (n1v : Nat) (edrxMs : Option Nat) : Nat :=
  match edrxMs with
  | none => 10000
  | some e =>
    match f with
    | .fr1 => max 10000 e
    | _ => if e < 20480 then max 10000 (n1v * e) else max 10000 e

/-- In a transition between eDRX states the less stringent (longer) requirement applies for one
period of that length. -/
def transitionRequirementMs (first second : Nat) : Nat := max first second

@[req "REQ-38133-4.2.2.2-009" "REQ-38133-4.2.2.3-011" "REQ-38133-4.2.2.4-020"
  "REQ-38133-4.2.2.5-017"]
theorem transitionRequirement_ge (a b : Nat) :
    a ≤ transitionRequirementMs a b ∧ b ≤ transitionRequirementMs a b := by
  unfold transitionRequirementMs; omega

/-- After the transition interval the requirement of the second state applies. -/
@[req "REQ-38133-4.2.2.2-010" "REQ-38133-4.2.2.3-012" "REQ-38133-4.2.2.4-021"
  "REQ-38133-4.2.2.5-018"]
def requirementAt (sinceTransitionMs first second : Nat) : Nat :=
  if sinceTransitionMs < transitionRequirementMs first second then transitionRequirementMs first second
  else second

/-! ## Intra- and inter-frequency tables (clauses 4.2.2.3 and 4.2.2.4) -/

/-- Periods `T_detect`, `T_measure`, `T_evaluate` in ms. -/
structure Periods where
  detect : Nat
  measure : Nat
  evaluate : Nat
  deriving DecidableEq, Repr

/-- Base row of tables 4.2.2.3-1 and 4.2.2.4-1, before `N1` and `M2`. -/
def baseNr : Drx → Periods
  | .ms320 => ⟨11520, 1280, 5120⟩
  | .ms640 => ⟨17920, 1280, 5120⟩
  | .ms1280 => ⟨32000, 1280, 6400⟩
  | .ms2560 => ⟨58880, 2560, 7680⟩

/-- Cycle counts printed beside the periods. -/
def baseCycles : Drx → Periods
  | .ms320 => ⟨36, 4, 16⟩
  | .ms640 => ⟨28, 2, 8⟩
  | .ms1280 => ⟨25, 1, 5⟩
  | .ms2560 => ⟨23, 1, 3⟩

theorem baseNr_matches_cycles (d : Drx) :
    (baseNr d).detect = (baseCycles d).detect * d.ms ∧
      (baseNr d).measure = (baseCycles d).measure * d.ms ∧
      (baseNr d).evaluate = (baseCycles d).evaluate * d.ms := by
  cases d <;> decide

/-- `M2 = 1.5` when the SMTC period exceeds 20 ms; it only enters the 0.32 s row. -/
def scaleM2 (smtcMs : Nat) (d : Drx) (t : Nat) : Nat :=
  if d = .ms320 ∧ 20 < smtcMs then t * 3 / 2 else t

/-- Table 4.2.2.3-1: intra-frequency periods. -/
def intraPeriods (f : Fr) (d : Drx) (smtcMs : Nat) : Periods :=
  let p := baseNr d
  let k := n1 f d
  ⟨scaleM2 smtcMs d (p.detect * k), scaleM2 smtcMs d (p.measure * k),
    scaleM2 smtcMs d (p.evaluate * k)⟩

/-- Table 4.2.2.4-1: inter-frequency periods; the 0.32 s row always has the factor 1.5. -/
def interPeriods (f : Fr) (d : Drx) : Periods := intraPeriods f d 40

/-- A newly detectable cell is evaluated within `T_detect` when `Treselection = 0`. -/
@[req "REQ-38133-4.2.2.3-002"]
def detectOk (p : Periods) (elapsedMs : Nat) : Bool := elapsedMs ≤ p.detect

/-- Detected cells are measured at least every `T_measure`. -/
@[req "REQ-38133-4.2.2.3-003" "REQ-38133-4.2.2.4-007" "REQ-38133-4.2.2.12-006"]
def measuredOftenEnough (p : Periods) (gapMs : Nat) : Bool := gapMs ≤ p.measure

/-- An already detected cell is evaluated within `T_evaluate`. -/
@[req "REQ-38133-4.2.2.3-007"]
def evaluateOk (p : Periods) (elapsedMs : Nat) : Bool := elapsedMs ≤ p.evaluate

/-- Filtering uses at least two measurements spaced by at least `T_measure / 2`. -/
@[req "REQ-38133-4.2.2.3-004" "REQ-38133-4.2.2.3-005"]
def intraFilterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

/-- Cells listed as not allowed are not considered in re-selection. -/
@[req "REQ-38133-4.2.2.3-006" "REQ-38133-4.2.2.4-015" "REQ-38133-4.2.2.12-011"
  "REQ-38133-4.2.2.5-012"]
def considered (notAllowed : List Nat) (pci : Nat) : Bool := !notAllowed.contains pci

/-- With `Treselection ≠ 0` the cell must fulfil the criteria for the whole duration. -/
def reselectAfter (tReselectionMs satisfiedForMs : Nat) : Bool := tReselectionMs ≤ satisfiedForMs

@[req "REQ-38133-4.2.2.3-008" "REQ-38133-4.2.2.3-009" "REQ-38133-4.2.2.4-018"
  "REQ-38133-4.2.2.4-019"]
theorem reselectAfter_iff (t s : Nat) : reselectAfter t s = true ↔ t ≤ s := by
  simp [reselectAfter]

@[req "REQ-38133-4.2.2.12-013" "REQ-38133-4.2.2.12-014" "REQ-38133-4.2.2.5-015"
  "REQ-38133-4.2.2.5-016"]
theorem reselectAfter_not_before (t s : Nat) (h : s < t) : reselectAfter t s = false := by
  simp [reselectAfter]; omega

/-- Outside the stationary, not-high-speed case the high speed tables apply. -/
@[req "REQ-38133-4.2.2.3-010" "REQ-38133-4.2.2.4-005" "REQ-38133-4.2.2.5-005"]
def usesHighSpeed (highSpeedFlag capability : Bool) : Bool := highSpeedFlag && capability

/-! ## Higher priority search (clauses 4.2.2.4, 4.2.2.7) -/

/-- Above both non-intra search thresholds only higher priority layers are searched, at least
every `T_higher_priority_search`; otherwise all layers are searched. -/
inductive SearchScope | higherPriorityOnly | allPriorities
  deriving DecidableEq, Repr

def searchScope (srxlevAbove squalAbove : Bool) : SearchScope :=
  if srxlevAbove && squalAbove then .higherPriorityOnly else .allPriorities

@[req "REQ-38133-4.2.2.4-002" "REQ-38133-4.2.2.4-003" "REQ-38133-4.2.2.12-002"
  "REQ-38133-4.2.2.12-003"]
theorem searchScope_all (s q : Bool) : searchScope s q = .allPriorities ↔ s = false ∨ q = false := by
  cases s <;> cases q <;> decide

@[req "REQ-38133-4.2.2.5-001" "REQ-38133-4.2.2.5-002"]
theorem searchScope_eutra : searchScope true true = .higherPriorityOnly := rfl

/-- `T_higher_priority_search` in seconds. `prsNoParallel` adds one layer; `ptwCycles` is the
number of DRX cycles in a PTW. -/
@[req "REQ-38133-4.2.2.7-002" "REQ-38133-4.2.2.7-003" "REQ-38133-4.2.2.7-006"]
def higherPrioritySearchS (edrxMs : Option Nat) (ptwCycles nLayers : Nat) (prsNoParallel : Bool) :
    Nat :=
  let layers := if prsNoParallel then nLayers + 1 else nLayers
  match edrxMs with
  | none => 60 * layers
  | some e =>
    if e ≤ 10240 then max 60 (15 * e / 1000) * layers
    else max 60 ((15 + ptwCycles - 1) / ptwCycles * e / 1000) * layers

@[req "REQ-38133-4.2.2.7-001" "REQ-38133-4.2.2.7-004" "REQ-38133-4.2.2.7-005"]
theorem higherPrioritySearch_ge_layers (e : Option Nat) (c n : Nat) (p : Bool) :
    60 * n ≤ higherPrioritySearchS e c n p := by
  have key : ∀ x m : Nat, n ≤ m → 60 * n ≤ max 60 x * m :=
    fun x m h => Nat.mul_le_mul (Nat.le_max_left 60 x) h
  have hn : n ≤ (if p then n + 1 else n) := by split <;> omega
  unfold higherPrioritySearchS
  cases e with
  | none => exact Nat.mul_le_mul_left 60 hn
  | some v =>
    simp only
    split
    · exact key _ _ hn
    · exact key _ _ hn

/-- The minimum rate for higher priority layers is the one of the same clause. -/
@[req "REQ-38133-4.2.2.4-004" "REQ-38133-4.2.2.12-004" "REQ-38133-4.2.2.5-003"]
def higherPriorityRateOk (gapMs : Nat) (p : Periods) : Bool := gapMs ≤ p.measure

/-! ## Inter-frequency requirements (clauses 4.2.2.4 and 4.2.2.12) -/

/-- `K · T + K_HST · T_HST`; with PRS measurement without parallel support `K + 1`. -/
def interBudgetMs (k t kHst tHst : Nat) (prsNoParallel : Bool) : Nat :=
  (if prsNoParallel then k + 1 else k) * t + kHst * tHst

@[req "REQ-38133-4.2.2.4-006"]
def interDetectBudgetMs (k kHst : Nat) (p pHst : Periods) (prs : Bool) : Nat :=
  interBudgetMs k p.detect kHst pHst.detect prs

@[req "REQ-38133-4.2.2.4-009" "REQ-38133-4.2.2.4-012"]
def interMeasureBudgetMs (k kHst : Nat) (p pHst : Periods) (prs : Bool) : Nat :=
  interBudgetMs k p.measure kHst pHst.measure prs

@[req "REQ-38133-4.2.2.4-016" "REQ-38133-4.2.2.4-017"]
def interEvaluateBudgetMs (k kHst : Nat) (p pHst : Periods) (prs : Bool) : Nat :=
  interBudgetMs k p.evaluate kHst pHst.evaluate prs

/-- Filtering of inter-frequency cells: measurements spaced by at least `T_measure / 2`, with
the periods of the carrier (`T_measure,NR_Inter_HST` for high speed carriers). -/
@[req "REQ-38133-4.2.2.4-010" "REQ-38133-4.2.2.4-011" "REQ-38133-4.2.2.4-013"
  "REQ-38133-4.2.2.4-014"]
def interFilterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2.2.4-008" "REQ-38133-4.2.2.12-007" "REQ-38133-4.2.2.5-011"]
def higherPriorityDecisionOk (p : Periods) (samplesMs : List Nat) : Bool :=
  spacedOk samplesMs p.measure

@[req "REQ-38133-4.2.2.12-009" "REQ-38133-4.2.2.12-010" "REQ-38133-4.2.2.5-006"
  "REQ-38133-4.2.2.5-007"]
def atLeastTwoSpaced (periodMs : Nat) (samplesMs : List Nat) : Bool := spacedOk samplesMs periodMs

/-- NTN (clause 4.2.2.12): terrestrial carriers, plus `K_multi_SMTC`-weighted NTN carriers,
plus `T_GNSS`. -/
@[req "REQ-38133-4.2.2.12-005" "REQ-38133-4.2.2.12-008" "REQ-38133-4.2.2.12-012"]
def ntnBudgetMs (kTn tTn : Nat) (ntn : List (Nat × Nat)) (tGnss : Nat) : Nat :=
  kTn * tTn + (ntn.map fun c => c.1 * c.2).sum + tGnss

/-- Above the SMTC capability the UE measures subsets sequentially, with longer delay. -/
@[req "REQ-38133-4.2.2.12-015"]
def ntnRequirementsApply (smtcs parallelSmtc : Nat) : Bool := smtcs ≤ parallelSmtc

/-! ## Inter-RAT E-UTRAN (clause 4.2.2.5) -/

/-- Table 4.2.2.5-1: the same periods as NR without `N1`. -/
def eutraPeriods : Drx → Periods := baseNr

/-- E-UTRA cells indicated by the measurement rules are measured. -/
@[req "REQ-38133-4.2.2.5-004"]
def eutraMeasured (rulesIndicate detected : Bool) : Bool := rulesIndicate && detected

/-- `N_carrier_HST · T_HST + N_carrier · T`. -/
def eutraBudgetMs (nHst tHst n t : Nat) : Nat := nHst * tHst + n * t

@[req "REQ-38133-4.2.2.5-008" "REQ-38133-4.2.2.5-009" "REQ-38133-4.2.2.5-013"
  "REQ-38133-4.2.2.5-014"]
theorem eutraBudget_no_hst (t n tHst : Nat) : eutraBudgetMs 0 tHst n t = n * t := by
  simp [eutraBudgetMs]

/-- A higher priority cell found by the search is measured every `T_measure,EUTRAN`. -/
@[req "REQ-38133-4.2.2.5-010"]
def eutraHigherMeasureOk (d : Drx) (gapMs : Nat) : Bool := gapMs ≤ (eutraPeriods d).measure

/-! ## Interruption at re-selection (clause 4.2.2.6) -/

/-- Interruption of paging reception is at most `T_SI-NR + 2 · T_SMTC` of the target cell. -/
@[req "REQ-38133-4.2.2.6-001" "REQ-38133-4.2.2.6-004"]
def interruptionMaxMs (tSi tSmtc : Nat) : Nat := tSi + 2 * tSmtc

/-- With eDRX a paging sent at least two DRX cycles before the end of a PTW is not missed. -/
@[req "REQ-38133-4.2.2.6-002"]
def pagingMustBeReceived (cyclesBeforePtwEnd : Nat) : Bool := 2 ≤ cyclesBeforePtwEnd

/-- The serving cell is monitored until the UE can monitor the target cell. -/
@[req "REQ-38133-4.2.2.6-003" "REQ-38133-4.2.2.6-005"]
def monitoredCell (targetReady : Bool) : String := if targetReady then "target" else "serving"

/-! ## Changes of mobility scenario (clause 4.2.2.8) -/

/-- Relaxation scenario of the UE. -/
inductive Scenario | normal | oneCriterion | bothCriteria
  deriving DecidableEq, Repr

/-- Requirements that apply during a change from `old` to `new`, before (`inPeriod`) and after
the end of the current measurement period. Entering a more relaxed state waits for one period;
going back to a stricter one is immediate. -/
def requirementDuring : Scenario → Scenario → Bool → Scenario
  | .oneCriterion, .bothCriteria, true => .oneCriterion
  | .normal, .oneCriterion, true => .normal
  | .normal, .bothCriteria, true => .normal
  | _, new, _ => new

@[req "REQ-38133-4.2.2.8-001" "REQ-38133-4.2.2.8-003"]
theorem requirementDuring_relaxing (b : Bool) :
    requirementDuring .oneCriterion .bothCriteria b = (if b then .oneCriterion else .bothCriteria) ∧
      requirementDuring .normal .oneCriterion b = (if b then .normal else .oneCriterion) := by
  cases b <;> decide

@[req "REQ-38133-4.2.2.8-002" "REQ-38133-4.2.2.8-004"]
theorem requirementDuring_tightening (b : Bool) :
    requirementDuring .bothCriteria .oneCriterion b = .oneCriterion ∧
      requirementDuring .oneCriterion .normal b = .normal := by
  cases b <;> decide

/-! ## Relaxed measurements (clauses 4.2.2.10 and 4.2.2.11) -/

/-- `K1 = 3` for a UE in low mobility. -/
def k1 : Nat := 3

/-- Relaxed periods: the normal ones times `K1`. -/
def relaxedPeriods (p : Periods) : Periods := ⟨k1 * p.detect, k1 * p.measure, k1 * p.evaluate⟩

/-- Carriers of idle mode CA/DC measurements are not relaxed while T331 runs. -/
@[req "REQ-38133-4.2.2.10.2-001" "REQ-38133-4.2.2.10.3-001" "REQ-38133-4.2.2.11.2-001"
  "REQ-38133-4.2.2.11.3-001"]
def mayRelax (idleCaCarrier t331Running : Bool) : Bool := !(idleCaCarrier && t331Running)

/-- `N_relax · T_relax + N_non_relax · T`. -/
def relaxBudgetMs (nRelax tRelax nNon t : Nat) : Nat := nRelax * tRelax + nNon * t

@[req "REQ-38133-4.2.2.10.2-002" "REQ-38133-4.2.2.10.3-002" "REQ-38133-4.2.2.11.2-002"
  "REQ-38133-4.2.2.11.3-002"]
def relaxDetectBudgetMs (nRelax nNon : Nat) (relaxed normal : Periods) : Nat :=
  relaxBudgetMs nRelax relaxed.detect nNon normal.detect

@[req "REQ-38133-4.2.2.10.2-003" "REQ-38133-4.2.2.10.3-003" "REQ-38133-4.2.2.11.2-003"
  "REQ-38133-4.2.2.11.3-003"]
def relaxMeasureBudgetMs (nRelax nNon : Nat) (relaxed normal : Periods) : Nat :=
  relaxBudgetMs nRelax relaxed.measure nNon normal.measure

@[req "REQ-38133-4.2.2.10.2-004" "REQ-38133-4.2.2.10.3-004" "REQ-38133-4.2.2.11.2-004"
  "REQ-38133-4.2.2.11.3-004"]
def relaxEvaluateBudgetMs (nRelax nNon : Nat) (relaxed normal : Periods) : Nat :=
  relaxBudgetMs nRelax relaxed.evaluate nNon normal.evaluate

/-- `K2 = 60` with `highPriorityMeasRelax`, else 1. -/
def k2 (highPriorityMeasRelax : Bool) : Nat := if highPriorityMeasRelax then 60 else 1

@[req "REQ-38133-4.2.2.10.2-005" "REQ-38133-4.2.2.10.2-006" "REQ-38133-4.2.2.11.2-005"
  "REQ-38133-4.2.2.11.2-006"]
def relaxedHigherSearchS (highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat :=
  k2 highPriorityMeasRelax * tSearchS

/-- Above the thresholds the higher priority search is not relaxed (clauses 4.2.2.10.3 and
4.2.2.11.3), whatever `highPriorityMeasRelax` says. -/
@[req "REQ-38133-4.2.2.10.3-005" "REQ-38133-4.2.2.11.3-005"]
def higherSearchNotRelaxedS (_highPriorityMeasRelax : Bool) (tSearchS : Nat) : Nat := tSearchS

/-- Clauses 4.2.2.10.4 and 4.2.2.11.4: below the thresholds all layers at least every hour. -/
@[req "REQ-38133-4.2.2.10.4-001" "REQ-38133-4.2.2.11.4-001"]
def veryRelaxedSearchOk (gapS : Nat) : Bool := gapS ≤ 3600

@[req "REQ-38133-4.2.2.10.4-002" "REQ-38133-4.2.2.11.4-002"]
def veryRelaxedHigherSearchS (tSearchS : Nat) : Nat := 60 * tSearchS

/-! ## Examples -/

example : intraPeriods .fr1 .ms320 20 = ⟨11520, 1280, 5120⟩ := by decide
example : (intraPeriods .fr2_1 .ms320 40).detect = 138240 := by decide
example : nServ .fr1 .ms320 40 = 8 := by decide
example : higherPrioritySearchS none 0 3 false = 180 := by decide

end FiveGLean.TS38133.CellReselection
