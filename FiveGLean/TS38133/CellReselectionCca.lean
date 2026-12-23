/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 4.2A: cell re-selection on carriers with shared spectrum channel access

The periods of clause 4.2.2 are extended by the SMTC occasions that were not available at the UE
(`Ms`, `Md`, `Mm`, `Me`), which are inputs. Periods are in ms.
-/

namespace FiveGLean.TS38133.CellReselectionCca

open CellReselection

/-! ## General rules (clauses 4.2A.1 and 4.2A.2.1) -/

@[req "REQ-38133-4.2A.1-001"]
def mustMonitorCca (campedNormally campedOnAnyCell indicated : Bool) : Bool :=
  mustMonitor campedNormally campedOnAnyCell indicated

@[req "REQ-38133-4.2A.1-002"]
def canIdentifyCca (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentify carrierAndBandwidth neighbourList

/-- At least one candidate SSB position is used for cell detection. -/
@[req "REQ-38133-4.2A.1-003"]
def detectionPositionsOk (n : Nat) : Bool := 1 ≤ n

@[req "REQ-38133-4.2A.2.1-001" "REQ-38133-4.2A.2.1-002" "REQ-38133-4.2A.2.1-003"
  "REQ-38133-4.2A.2.1-004"]
theorem ccaLayers :
    minimumLayers.intra = 1 ∧ minimumLayers.nrInter = 7 ∧ minimumLayers.eutraFdd = 7 :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-38133-4.2A.2.1-005" "REQ-38133-4.2A.2.1-006"]
theorem ccaLayers_total : minimumLayers.eutraTdd = 7 ∧ totalLayersOk 14 = true := by decide

/-! ## Serving cell (clause 4.2A.2.2) -/

/-- Table 4.2A.2.2-1: `N_serv_CCA` in DRX cycles, with `Ms` groups of cycles that contain an
unavailable SMTC occasion. -/
def nServCca (f : Fr) (d : Drx) (smtcMs ms : Nat) : Nat :=
  match d with
  | .ms320 | .ms640 => n1 f d * m1 smtcMs d * (4 + ms)
  | .ms1280 | .ms2560 => n1 f d * (2 + ms)

/-- `M_n`: the filtering samples are at most `N1 · 2` DRX cycles apart. -/
def mn : Nat := 2

/-- The serving cell is evaluated at least once every `(1 + Mn) · M1 · N1` DRX cycles. -/
@[req "REQ-38133-4.2A.2.2-001" "REQ-38133-4.2A.2.2-002"]
def servingPeriodCycles (f : Fr) (d : Drx) (smtcMs : Nat) : Nat :=
  (1 + mn) * m1 smtcMs d * n1 f d

/-- Two filtering samples are at least half a DRX cycle apart and at most `N1 · Mn` cycles. -/
@[req "REQ-38133-4.2A.2.2-003" "REQ-38133-4.2A.2.2-004" "REQ-38133-4.2A.2.2-005"]
def servingSamplesOk (samplesMs : List Nat) (f : Fr) (d : Drx) : Bool :=
  2 ≤ samplesMs.length && samplesMs.any fun a => samplesMs.any fun b =>
    a + d.ms / 2 ≤ b && b ≤ a + n1 f d * mn * d.ms

/-- Failing the criterion `S` for `N_serv_CCA` cycles starts all neighbour measurements. -/
@[req "REQ-38133-4.2A.2.2-006"]
def mustMeasureNeighbours (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

/-- `M_p`: 4 for short DRX cycles, 2 from 1.28 s. -/
def mp (d : Drx) : Nat := if d.ms < 1280 then 4 else 2

/-- `M_q`: 8 for short DRX cycles, 4 from 1.28 s. -/
def mq (d : Drx) : Nat := if d.ms < 1280 then 8 else 4

/-- Neighbours are measured when the serving cell could not be measured for `N1 · Mp`
consecutive DRX cycles. -/
@[req "REQ-38133-4.2A.2.2-007"]
def measureOnCcaLoss (f : Fr) (d : Drx) (unavailableCycles : Nat) : Bool :=
  n1 f d * mp d ≤ unavailableCycles

/-- After `N1 · Mq` cycles the search ignores the non-intra search thresholds. -/
@[req "REQ-38133-4.2A.2.2-008"]
def measureAllOnCcaLoss (f : Fr) (d : Drx) (unavailableCycles : Nat) : Bool :=
  n1 f d * mq d ≤ unavailableCycles

theorem measureAll_implies_measure (f : Fr) (d : Drx) (c : Nat)
    (h : measureAllOnCcaLoss f d c = true) : measureOnCcaLoss f d c = true := by
  have hle : n1 f d * mp d ≤ n1 f d * mq d := by
    apply Nat.mul_le_mul_left
    unfold mp mq; split <;> omega
  simp only [measureAllOnCcaLoss, measureOnCcaLoss, decide_eq_true_eq] at h ⊢
  omega

@[req "REQ-38133-4.2A.2.2-009"]
def startCellSelection (noCellForMs : Nat) : Bool := 10000 ≤ noCellForMs

/-- Serving cell measurements restart when `Ms` exceeds its maximum. -/
@[req "REQ-38133-4.2A.2.2-010"]
def restartServing (ms msMax : Nat) : Bool := msMax < ms

/-! ## Neighbour cells (clauses 4.2A.2.3 and 4.2A.2.4) -/

/-- Identification works without a list of physical cell identities. -/
@[req "REQ-38133-4.2A.2.3-001" "REQ-38133-4.2A.2.4-001"]
def canIdentifyNeighbour (carrierInfo hasPciList : Bool) : Bool :=
  canIdentify carrierInfo hasPciList

/-- In FR2-2 `channelAccessMode2` says whether CCA applies; it selects the clause. -/
@[req "REQ-38133-4.2A.2.3-002" "REQ-38133-4.2A.2.3-003"]
def intraClause (channelAccessMode2 : Bool) : String :=
  if channelAccessMode2 then "4.2A.2.3" else "4.2.2.3"

@[req "REQ-38133-4.2A.2.4-002" "REQ-38133-4.2A.2.4-003"]
def interClause (channelAccessMode2 : Bool) : String :=
  if channelAccessMode2 then "4.2A.2.4" else "4.2.2.4"

/-- Numbers of SMTC occasions not available at the UE during detection, measurement and
evaluation. -/
structure Unavailable where
  md : Nat
  mm : Nat
  me : Nat
  deriving DecidableEq, Repr

/-- Tables 4.2A.2.3-1 and 4.2A.2.4-1: the periods of clause 4.2.2, lengthened by the occasions
that were not available; `M2 = 1.5` applies to the 0.32 s row when the SMTC period exceeds
20 ms. -/
def ccaPeriods (f : Fr) (d : Drx) (smtcMs : Nat) (u : Unavailable) : Periods :=
  let c := baseCycles d
  let k := n1 f d
  ⟨scaleM2 smtcMs d (d.ms * k * (c.detect + u.md)),
    scaleM2 smtcMs d (d.ms * k * (c.measure + u.mm)),
    scaleM2 smtcMs d (d.ms * k * (c.evaluate + u.me))⟩

/-- Without unavailable occasions, FR1 periods are those of clause 4.2.2. -/
theorem ccaPeriods_available (d : Drx) (smtcMs : Nat) :
    ccaPeriods .fr1 d smtcMs ⟨0, 0, 0⟩ = intraPeriods .fr1 d smtcMs := by
  cases d <;> simp [ccaPeriods, intraPeriods, baseCycles, baseNr, n1, Drx.ms]

@[req "REQ-38133-4.2A.2.3-004"]
def detectOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.detectOk p elapsedMs

@[req "REQ-38133-4.2A.2.3-005" "REQ-38133-4.2A.2.4-008"]
def measuredOftenEnough (p : Periods) (gapMs : Nat) : Bool :=
  CellReselection.measuredOftenEnough p gapMs

/-- After two failed attempts on an identified cell, any carrier may be used for detection. -/
@[req "REQ-38133-4.2A.2.3-006" "REQ-38133-4.2A.2.4-011"]
def mayDetectOnAnyCarrier (failedAttempts : Nat) : Bool := 2 ≤ failedAttempts

@[req "REQ-38133-4.2A.2.3-007" "REQ-38133-4.2A.2.3-008" "REQ-38133-4.2A.2.4-012"
  "REQ-38133-4.2A.2.4-013"]
def filterOk (p : Periods) (samplesMs : List Nat) : Bool := spacedOk samplesMs p.measure

@[req "REQ-38133-4.2A.2.3-009" "REQ-38133-4.2A.2.4-014"]
def consideredCca (notAllowed : List Nat) (pci : Nat) : Bool := considered notAllowed pci

@[req "REQ-38133-4.2A.2.3-010"]
def evaluateOk (p : Periods) (elapsedMs : Nat) : Bool := CellReselection.evaluateOk p elapsedMs

@[req "REQ-38133-4.2A.2.3-011" "REQ-38133-4.2A.2.3-012" "REQ-38133-4.2A.2.4-016"
  "REQ-38133-4.2A.2.4-017"]
def reselectAfterCca (tReselectionMs satisfiedForMs : Nat) : Bool :=
  reselectAfter tReselectionMs satisfiedForMs

/-- Measurements restart when an unavailability count exceeds its maximum. -/
@[req "REQ-38133-4.2A.2.3-013" "REQ-38133-4.2A.2.4-018"]
def restartNeighbour (u max : Unavailable) : Bool :=
  max.mm < u.mm || max.md < u.md || max.me < u.me

@[req "REQ-38133-4.2A.2.4-004" "REQ-38133-4.2A.2.4-005"]
def searchScopeCca (srxlevAbove squalAbove : Bool) : SearchScope :=
  searchScope srxlevAbove squalAbove

/-- The minimum rate for higher priority layers is the one of this clause. -/
@[req "REQ-38133-4.2A.2.4-006" "REQ-38133-4.2A.2.4-009"]
def higherPriorityRateOk (gapMs : Nat) (p : Periods) : Bool :=
  CellReselection.higherPriorityRateOk gapMs p

/-- `K_carrier · T + K_carrier_CCA · T_CCA` for licensed and shared carriers. -/
def mixedBudgetMs (k t kCca tCca : Nat) : Nat := k * t + kCca * tCca

/-- Margins of 4.2A.2.4 in tenths of dB, for FR1 or FR2-2. -/
def rankingMargin (fr2 : Bool) : Nat := if fr2 then 65 else 50

def rsrpPriorityMargin (fr2 : Bool) : Nat := if fr2 then 75 else 60

def rsrqPriorityMargin (_fr2 : Bool) : Nat := 40

@[req "REQ-38133-4.2A.2.4-007"]
def interDetectBudgetMs (k kCca : Nat) (p pCca : Periods) : Nat :=
  mixedBudgetMs k p.detect kCca pCca.detect

@[req "REQ-38133-4.2A.2.4-010"]
def interMeasureBudgetMs (k kCca : Nat) (p pCca : Periods) : Nat :=
  mixedBudgetMs k p.measure kCca pCca.measure

@[req "REQ-38133-4.2A.2.4-015"]
def interEvaluateBudgetMs (k kCca : Nat) (p pCca : Periods) : Nat :=
  mixedBudgetMs k p.evaluate kCca pCca.evaluate

/-! ## Inter-RAT, interruption and higher priority search (clauses 4.2A.2.5 to 4.2A.2.7) -/

@[req "REQ-38133-4.2A.2.5-001"]
def interRatClause : String := "4.2.2.5"

/-- Paging is monitored on the serving cell until the target cell can be monitored. -/
@[req "REQ-38133-4.2A.2.6-001" "REQ-38133-4.2A.2.6-002" "REQ-38133-4.2A.2.6-004"]
def monitoredCellCca (targetReady : Bool) : String := monitoredCell targetReady

/-- NR re-selection: at most `T_SI,CCA + 2 · T_SMTC` of the target cell. -/
@[req "REQ-38133-4.2A.2.6-003"]
def interruptionMaxMs (tSiCca tSmtc : Nat) : Nat := tSiCca + 2 * tSmtc

/-- NR to E-UTRAN: at most `T_SI-EUTRA + 55` ms. -/
@[req "REQ-38133-4.2A.2.6-005"]
def eutraInterruptionMaxMs (tSiEutra : Nat) : Nat := tSiEutra + 55

@[req "REQ-38133-4.2A.2.7-001"]
def higherPrioritySearchClause : String := "4.2.2.7"

/-! ## Examples -/

example : nServCca .fr1 .ms1280 20 1 = 3 := by decide
example : (ccaPeriods .fr1 .ms640 20 ⟨1, 0, 0⟩).detect = 18560 := by decide

end FiveGLean.TS38133.CellReselectionCca
