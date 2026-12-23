/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.IntraFrequency

/-!
# TS 38.133 clause 9.3: NR inter-frequency measurements

Capability minima, identification and measurement periods (tables 9.3.4-1 to 9.3.4-3,
9.3.5-1 and 9.3.5-2), reporting and the inter-frequency SFTD measurement. The periods reuse
`IntraFrequency.Shape` with the base `max(MGRP, SMTC period)`.
-/

namespace FiveGLean.TS38133.InterFrequency

open IntraFrequency

/-! ## General (clauses 9.3.1 and 9.3.2) -/

@[req "REQ-38133-9.3.1-001"]
def interMustMeasure (carrierProvided neighbourListProvided : Bool) : Bool :=
  mustMeasure carrierProvided neighbourListProvided

@[req "REQ-38133-9.3.1-002" "REQ-38133-9.3.1-003" "REQ-38133-9.3.1-004" "REQ-38133-9.3.1-005"]
def restrictionClause (ncsg noGapNoNcsg : Bool) : String :=
  if ncsg then "9.3.10.3" else if noGapNoNcsg then "9.3.9.4" else "9.3.9.3"

@[req "REQ-38133-9.3.1-006"]
def windowPerObjectOk (configured : Nat) : Bool := decide (configured ≤ 1)

@[req "REQ-38133-9.3.1-007"]
def appliesWithSrsSwitching (_usingGaps : Bool) : Bool := true

@[req "REQ-38133-9.3.2-001" "REQ-38133-9.3.2-002" "REQ-38133-9.3.2-003" "REQ-38133-9.3.2-004"]
def interDetectable (s : List Detectability) : Bool := detectable s

@[req "REQ-38133-9.3.2-005"]
def sideConditionAnnex : String := "B.2.3"

/-! ## Capability (clause 9.3.3) -/

@[req "REQ-38133-9.3.3.1-001" "REQ-38133-9.3.3.1-002" "REQ-38133-9.3.3.1-003"]
def fr1Capability (cells ssbs : Nat) : Bool := decide (4 ≤ cells ∧ 7 ≤ ssbs)

@[req "REQ-38133-9.3.3.2-001" "REQ-38133-9.3.3.2-002" "REQ-38133-9.3.3.2-003"
  "REQ-38133-9.3.3.2-004"]
def fr2Capability (ssbsPerCell : List Nat) (ssbs : Nat) : Bool :=
  decide (4 ≤ ssbsPerCell.length ∧ 10 ≤ ssbs) && ssbsPerCell.all fun n => decide (1 ≤ n)

/-! ## Periods (clauses 9.3.4 and 9.3.5) -/

/-- PSS/SSS detection: FR1 has `n = 8`, FR2 `n = M * K_FR`. -/
def pssSss (samples knum kden baseMs cssf : Nat) : Shape := ⟨600, samples, knum, kden, baseMs, cssf⟩

def timeIndex (knum kden baseMs cssf : Nat) : Shape := ⟨120, 3, knum, kden, baseMs, cssf⟩

def measurementFr1 (knum kden baseMs cssf : Nat) : Shape := ⟨200, 8, knum, kden, baseMs, cssf⟩

def measurementFr2 (m knum kden baseMs cssf : Nat) : Shape := ⟨400, m, knum, kden, baseMs, cssf⟩

def mPssSss (fr22 : Bool) (powerClass : Nat) : Nat :=
  if fr22 then (if powerClass = 1 then 96 else 60)
  else if powerClass = 1 ∨ powerClass = 5 then 64 else 40

def mMeasPeriod (fr22 : Bool) (powerClass : Nat) : Nat := mPssSss fr22 powerClass

def mSsbIndex (fr22 : Bool) (powerClass : Nat) : Nat :=
  if fr22 then (if powerClass = 1 then 72 else 48)
  else if powerClass = 1 ∨ powerClass = 5 then 40 else 24

@[req "REQ-38133-9.3.4-001" "REQ-38133-9.3.4-002" "REQ-38133-9.3.4-003"]
def indexNeeded (indexReported deriveIndexConfigured : Bool) : Bool :=
  indexReported && !deriveIndexConfigured

@[req "REQ-38133-9.3.4-004"]
def fastRxSamples (nReduced : Nat) : Nat := 3 * nReduced

@[req "REQ-38133-9.3.5-001"]
def accuracyClauses : List String := ["10.1.4", "10.1.5", "10.1.9", "10.1.10", "10.1.14", "10.1.15"]

@[req "REQ-38133-9.3.5-002"]
def meetsWithCancellation (conditionsMet : Bool) : Bool := conditionsMet

/-! ## Reporting (clause 9.3.6) -/

@[req "REQ-38133-9.3.6.1-001" "REQ-38133-9.3.6.2-001" "REQ-38133-9.3.6.3-001"]
def reportClauses : List String :=
  ["10.1.4.1", "10.1.5.1", "10.1.9.1", "10.1.10.1", "10.1.14.1", "10.1.15.1"]

@[req "REQ-38133-9.3.6.2-002"]
def firstReportClause : String := "9.3.6.3"

@[req "REQ-38133-9.3.6.3-002"]
def maySendEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

/-- The delay is bounded by the identification time matching whether the index is needed. -/
@[req "REQ-38133-9.3.6.3-003" "REQ-38133-9.3.6.3-004"]
def eventDelayOk (indexNeeded : Bool) (delayMs withoutIndexMs withIndexMs : Nat) : Bool :=
  decide (delayMs ≤ if indexNeeded then withIndexMs else withoutIndexMs)

@[req "REQ-38133-9.3.6.3-005"]
def reappearedBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) : Nat :=
  reappearedDelayBound goneMs identifyMs measurementMs timingKept

/-! ## Inter-frequency SFTD (clause 9.3.8) -/

@[req "REQ-38133-9.3.8.1-001"]
def performsSftd (networkRequest : Bool) : Bool := networkRequest

@[req "REQ-38133-9.3.8.2-001"]
def carriedOutWithOrWithoutGaps (_gapsConfigured : Bool) : Bool := true

/-- Up to 3 of the strongest cells; RSRP is added for the one or more strongest. -/
@[req "REQ-38133-9.3.8.2-002" "REQ-38133-9.3.8.2-003" "REQ-38133-9.3.8.2-004"]
def reportedCells (strongestFirst : List Nat) : List Nat := strongestFirst.take 3

theorem reportedCells_le (l : List Nat) : (reportedCells l).length ≤ 3 := by
  simp only [reportedCells, List.length_take]
  omega

@[req "REQ-38133-9.3.8.2-005" "REQ-38133-9.3.8.2-008"]
def findableAnySsbPosition (gapsProvided supportedBandCombination ssbSometimesInGap : Bool) :
    Bool :=
  if gapsProvided then ssbSometimesInGap else supportedBandCombination

@[req "REQ-38133-9.3.8.2-006" "REQ-38133-9.3.8.2-007"]
def interruptionAllowed (capability sustainedConnection : Bool) : Bool :=
  capability && sustainedConnection

/-- `T_SFTD1` in SMTC periods without gaps: 14 (FR1) or 112 (FR2), with RSRP 19 or 152. -/
@[req "REQ-38133-9.3.8.2-009"]
def sftdNoGapPeriods (fr2 withRsrp : Bool) : Nat :=
  match fr2, withRsrp with
  | false, false => 14
  | true, false => 112
  | false, true => 19
  | true, true => 152

/-- With gaps: `CSSF * n * max(MGRP, SMTC period)`, `n` being 8, 64, 13 or 104. -/
def sftdGapMs (fr2 withRsrp : Bool) (cssf mgrpMs smtcMs : Nat) : Nat :=
  let n := match fr2, withRsrp with
    | false, false => 8
    | true, false => 64
    | false, true => 13
    | true, true => 104
  cssf * n * max mgrpMs smtcMs

@[req "REQ-38133-9.3.8.2-010"]
def terminatesOnHandover (pcellChanged : Bool) : Bool := pcellChanged

@[req "REQ-38133-9.3.8.2-011" "REQ-38133-9.3.8.2-012"]
def sftdAccuracyClauses : List String := ["10.1.21.3", "10.1.4.1", "10.1.5.1"]

@[req "REQ-38133-9.3.8.3-001"]
def sftdReportDelayOk (delayMs measurementMs rrcDelayMs : Nat) : Bool :=
  decide (delayMs < measurementMs + rrcDelayMs)

/-! ## Without gaps and with NCSG (clauses 9.3.9 and 9.3.10) -/

@[req "REQ-38133-9.3.9.1-001" "REQ-38133-9.3.9.1-002" "REQ-38133-9.3.9.1-003"]
def noGapIndexNeeded (indexReported deriveIndexConfigured : Bool) : Bool :=
  indexNeeded indexReported deriveIndexConfigured

@[req "REQ-38133-9.3.9.2-001"]
def noGapAccuracyClauses (supportsNoGaps : Bool) : List String :=
  if supportsNoGaps then accuracyClauses else []

@[req "REQ-38133-9.3.9.3.3-001" "REQ-38133-9.3.9.4.3-001" "REQ-38133-9.3.10.3.3-001"]
def receivesPdcchAndPdschOnSsb (pattern : Nat) : Bool := receivesPdcchAndPdsch pattern

@[req "REQ-38133-9.3.9.3.3-002" "REQ-38133-9.3.9.4.3-002" "REQ-38133-9.3.10.3.3-002"]
def receivesPdschOnlyOnSsb (pattern : Nat) : Bool := receivesPdschOnly pattern

@[req "REQ-38133-9.3.10.1-001" "REQ-38133-9.3.10.1-002" "REQ-38133-9.3.10.1-003"]
def ncsgIndexNeeded (indexReported deriveIndexConfigured : Bool) : Bool :=
  indexNeeded indexReported deriveIndexConfigured

@[req "REQ-38133-9.3.10.1-004"]
def ncsgFastRxSamples (nReduced : Nat) : Nat := fastRxSamples nReduced

@[req "REQ-38133-9.3.10.2-001"]
def ncsgAccuracyClauses : List String := accuracyClauses

example : (measurementFr1 1 1 40 1).period none = 320 := by decide
example : (measurementFr1 1 1 40 1).period (some 640) = 5120 := by decide
example : sftdGapMs false false 2 40 20 = 640 := by decide

end FiveGLean.TS38133.InterFrequency
