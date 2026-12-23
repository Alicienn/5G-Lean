/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.InterFrequency

/-!
# TS 38.133 clauses 9.3A to 9.3E: inter-frequency measurement variants

Operation with CCA (9.3A), RedCap (9.3B), satellite access (9.3C), the variant of clause 9.3D
and RedCap satellite access (9.3E), reusing the rules of clause 9.3.
-/

namespace FiveGLean.TS38133.InterFrequencyVariants

open IntraFrequency InterFrequency

/-! ## Common to the variants -/

@[req "REQ-38133-9.3A.1-001" "REQ-38133-9.3B.1-001" "REQ-38133-9.3C.1-001"
  "REQ-38133-9.3D.1-001"]
def variantMustMeasure (carrierProvided neighbourListProvided : Bool) : Bool :=
  interMustMeasure carrierProvided neighbourListProvided

@[req "REQ-38133-9.3A.1-004" "REQ-38133-9.3B.1-003" "REQ-38133-9.3D.1-003"]
def variantWindowOk (configured : Nat) : Bool := windowPerObjectOk configured

@[req "REQ-38133-9.3B.1-002" "REQ-38133-9.3C.1-002" "REQ-38133-9.3D.1-002"]
def variantRestrictionClause (variant : String) : String :=
  if variant = "9.3D" then "9.3D.9.3" else variant ++ ".7.3"

@[req "REQ-38133-9.3A.2-001" "REQ-38133-9.3B.2-001" "REQ-38133-9.3C.2-001"
  "REQ-38133-9.3D.2-001"]
def variantDetectable (s : List Detectability) : Bool := detectable s

@[req "REQ-38133-9.3E.2-001"]
def ntnRedCapDetectable (s : List Detectability) : Bool := detectable s

/-! ## Side conditions -/

@[req "REQ-38133-9.3A.2-002" "REQ-38133-9.3A.2-003" "REQ-38133-9.3A.2-004"
  "REQ-38133-9.3A.2-005"]
def ccaSideConditions : List String := ["10.1.28", "10.1.30", "10.1.32", "B.2.9"]

@[req "REQ-38133-9.3B.2-002" "REQ-38133-9.3B.2-003" "REQ-38133-9.3B.2-004"
  "REQ-38133-9.3B.2-005"]
def redCap2RxSideConditions : List String := ["10.1.4", "10.1.9", "10.1.14", "B.2.3"]

@[req "REQ-38133-9.3B.2-006" "REQ-38133-9.3B.2-007" "REQ-38133-9.3B.2-008"
  "REQ-38133-9.3B.2-009"]
def redCap1RxSideConditions : List String := ["10.1A.4", "10.1A.8", "10.1A.12", "B.2.16"]

@[req "REQ-38133-9.3C.2-002" "REQ-38133-9.3C.2-003" "REQ-38133-9.3C.2-004"
  "REQ-38133-9.3C.2-005"]
def ntnSideConditions : List String := ["10.1.4C", "10.1.9C", "10.1.14C", "B.2.18"]

@[req "REQ-38133-9.3D.2-002" "REQ-38133-9.3D.2-003" "REQ-38133-9.3D.2-004"
  "REQ-38133-9.3D.2-005"]
def nineDSideConditions : List String := ["10.1.4", "10.1.9", "10.1.14", "B.2.3"]

@[req "REQ-38133-9.3E.2-002" "REQ-38133-9.3E.2-003" "REQ-38133-9.3E.2-004"
  "REQ-38133-9.3E.2-005"]
def ntnRedCap2RxSideConditions : List String := ["10.1.4D", "10.1.9D", "10.1.14D", "B.2.18"]

@[req "REQ-38133-9.3E.2-006" "REQ-38133-9.3E.2-007" "REQ-38133-9.3E.2-008"
  "REQ-38133-9.3E.2-009"]
def ntnRedCap1RxSideConditions : List String := ["10.1.4D", "10.1.9D", "10.1.14D", "B.2.18"]

/-! ## Capability -/

@[req "REQ-38133-9.3A.3.1-001" "REQ-38133-9.3A.3.1-002" "REQ-38133-9.3A.3.1-003"
  "REQ-38133-9.3B.3.1-001"]
def variantFr1Capability (cells ssbs : Nat) : Bool := InterFrequency.fr1Capability cells ssbs

@[req "REQ-38133-9.3B.3.1-002" "REQ-38133-9.3B.3.1-003" "REQ-38133-9.3C.3.1-001"
  "REQ-38133-9.3C.3.1-002"]
def variantFr1Counts : Nat × Nat := (4, 7)

@[req "REQ-38133-9.3C.3.1-003" "REQ-38133-9.3D.3.1-001" "REQ-38133-9.3D.3.1-002"
  "REQ-38133-9.3D.3.1-003"]
def ntnSsbsOk (ssbs : Nat) : Bool := decide (7 ≤ ssbs)

@[req "REQ-38133-9.3C.3.1-004"]
def geoNeighbourSsbsOk (ssbs : Nat) : Bool := decide (4 ≤ ssbs)

@[req "REQ-38133-9.3C.3.1-005"]
def ngsoSatellites (maxPerCarrier : Option Nat) : Nat := maxPerCarrier.getD 2

@[req "REQ-38133-9.3A.3.2-001" "REQ-38133-9.3A.3.2-002" "REQ-38133-9.3A.3.2-003"
  "REQ-38133-9.3A.3.2-004"]
def ccaFr2Capability (ssbsPerCell : List Nat) (ssbs : Nat) : Bool :=
  InterFrequency.fr2Capability ssbsPerCell ssbs

@[req "REQ-38133-9.3B.3.2-001" "REQ-38133-9.3B.3.2-002" "REQ-38133-9.3B.3.2-003"
  "REQ-38133-9.3B.3.2-004"]
def redCapFr2Capability (ssbsPerCell : List Nat) (ssbs : Nat) : Bool :=
  InterFrequency.fr2Capability ssbsPerCell ssbs

/-! ## Identification -/

@[req "REQ-38133-9.3A.4-001" "REQ-38133-9.3A.4-002" "REQ-38133-9.3A.4-003"]
def ccaIndexNeeded (indexReported deriveIndex : Bool) : Bool := indexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3A.4-004" "REQ-38133-9.3A.4-006" "REQ-38133-9.3A.4-007"
  "REQ-38133-9.3A.4-009"]
def occasionsCloseEnough (knownTimeMs : Nat) (gapsMs : List Nat) : Bool :=
  gapsMs.all fun g => decide (g ≤ knownTimeMs)

@[req "REQ-38133-9.3A.4-005" "REQ-38133-9.3A.4-008"]
def restartIndexDetection (unavailable maxUnavailable : Nat) : Bool :=
  decide (maxUnavailable < unavailable)

@[req "REQ-38133-9.3B.4-001" "REQ-38133-9.3B.4-002" "REQ-38133-9.3B.4-003"]
def redCapIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  indexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3C.4-001" "REQ-38133-9.3C.4-002" "REQ-38133-9.3C.4-003"]
def ntnIndexNeeded (indexReported deriveIndex : Bool) : Bool := indexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3D.4-001" "REQ-38133-9.3D.4-002" "REQ-38133-9.3D.4-003"]
def nineDIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  indexNeeded indexReported deriveIndex

/-! ## Measurement and accuracy -/

@[req "REQ-38133-9.3A.5-001"]
def ccaAccuracyClauses : List String := ["10.1.28", "10.1.30", "10.1.32"]

@[req "REQ-38133-9.3A.5-002" "REQ-38133-9.3A.5-007"]
def restartMeasurement (unavailable maxUnavailable : Nat) : Bool :=
  decide (maxUnavailable < unavailable)

@[req "REQ-38133-9.3A.5-003" "REQ-38133-9.3A.5-008"]
def measurementOccasionsCloseEnough (knownTimeMs : Nat) (gapsMs : List Nat) : Bool :=
  occasionsCloseEnough knownTimeMs gapsMs

/-- Detection starts again when both conditions hold. -/
@[req "REQ-38133-9.3A.5-004" "REQ-38133-9.3A.5-005" "REQ-38133-9.3A.5-006"]
def detectAgain (lMeas lMeasMax unsuccessfulMs knownTimeMs : Nat) : Bool :=
  decide (lMeasMax < lMeas ∧ knownTimeMs < unsuccessfulMs)

@[req "REQ-38133-9.3B.5-001"]
def redCapAccuracyClauses : List String := ["10.1A.4", "10.1A.8", "10.1A.12"]

@[req "REQ-38133-9.3C.5-001"]
def ntnAccuracyClauses : List String := ["10.1.4C", "10.1.9C", "10.1.14C"]

@[req "REQ-38133-9.3D.5-001"]
def nineDAccuracy : List String := ["10.1.4", "10.1.9", "10.1.14"]

/-! ## Reporting -/

@[req "REQ-38133-9.3A.6.1-001" "REQ-38133-9.3A.6.2-001" "REQ-38133-9.3A.6.3-001"]
def ccaReportClauses : List String := ccaAccuracyClauses

@[req "REQ-38133-9.3A.6.2-002" "REQ-38133-9.3B.6.2-003" "REQ-38133-9.3C.6.2-002"
  "REQ-38133-9.3D.6.2-002"]
def variantFirstReportClause (variant : String) : String := variant ++ ".6.3"

@[req "REQ-38133-9.3E.6.2-003"]
def ntnRedCapFirstReportClause : String := "9.3E.6.3"

@[req "REQ-38133-9.3A.6.3-002" "REQ-38133-9.3B.6.3-003" "REQ-38133-9.3C.6.3-002"
  "REQ-38133-9.3D.6.3-002"]
def variantMaySendEventReport (criterionFulfilled : Bool) : Bool :=
  InterFrequency.maySendEventReport criterionFulfilled

@[req "REQ-38133-9.3A.6.3-003" "REQ-38133-9.3A.6.3-004" "REQ-38133-9.3B.6.3-004"
  "REQ-38133-9.3B.6.3-005"]
def variantEventDelayOk (indexNeeded : Bool) (delayMs withoutMs withMs : Nat) : Bool :=
  eventDelayOk indexNeeded delayMs withoutMs withMs

@[req "REQ-38133-9.3C.6.3-003" "REQ-38133-9.3C.6.3-004" "REQ-38133-9.3D.6.3-003"
  "REQ-38133-9.3D.6.3-004"]
def ntnEventDelayOk (indexNeeded : Bool) (delayMs withoutMs withMs : Nat) : Bool :=
  eventDelayOk indexNeeded delayMs withoutMs withMs

@[req "REQ-38133-9.3A.6.3-005"]
def ccaReappearedBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) : Nat :=
  if goneMs ≤ 8000 ∧ timingKept then measurementMs else identifyMs

@[req "REQ-38133-9.3B.6.3-006" "REQ-38133-9.3C.6.3-005" "REQ-38133-9.3D.6.3-005"]
def variantReappearedBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) : Nat :=
  reappearedBound goneMs identifyMs measurementMs timingKept

@[req "REQ-38133-9.3B.6.1-001" "REQ-38133-9.3B.6.2-001" "REQ-38133-9.3B.6.3-001"]
def redCap2RxReportClauses : List String := InterFrequency.reportClauses

@[req "REQ-38133-9.3B.6.1-002" "REQ-38133-9.3B.6.2-002" "REQ-38133-9.3B.6.3-002"]
def redCap1RxReportClauses : List String := ["10.1A.4.1", "10.1A.8.1", "10.1A.12.1"]

@[req "REQ-38133-9.3C.6.1-001" "REQ-38133-9.3C.6.2-001" "REQ-38133-9.3C.6.3-001"]
def ntnReportClauses : List String := ntnAccuracyClauses

@[req "REQ-38133-9.3D.6.1-001" "REQ-38133-9.3D.6.2-001" "REQ-38133-9.3D.6.3-001"]
def nineDReportClauses : List String := ["10.1.4.1", "10.1.9.1", "10.1.14.1"]

/-! ## RSSI and channel occupancy (clauses 9.3A.8 and 9.3A.9) -/

@[req "REQ-38133-9.3A.8-001"]
def measuresRssi (indicatedByHigherLayers : Bool) : Bool := indicatedByHigherLayers

@[req "REQ-38133-9.3A.8-002"]
def rssiSamples (durationSymbols : Nat) : Nat := durationSymbols

@[req "REQ-38133-9.3A.8-003" "REQ-38133-9.3A.8-004"]
def qclFromTci (tciProvided : Bool) : Bool := tciProvided

@[req "REQ-38133-9.3A.8-005"]
def rssiUsedSymbols (durationSymbols : Nat) : Option Nat :=
  if durationSymbols = 1 then none else some (durationSymbols - 2)

@[req "REQ-38133-9.3A.8-006" "REQ-38133-9.3A.8-007" "REQ-38133-9.3A.9-002"
  "REQ-38133-9.3A.9-003"]
def rssiWithinGap (start length gapStart gapLength : Nat) : Bool :=
  decide (gapStart ≤ start ∧ start + length ≤ gapStart + gapLength)

@[req "REQ-38133-9.3A.8-008" "REQ-38133-9.3A.8-009" "REQ-38133-9.3A.9-004"]
def occupancyClauses : List String := ["10.1.34.2", "10.1.34.3", "10.1.35.2"]

@[req "REQ-38133-9.3A.9-001"]
def estimatesOccupancy (indicatedByHigherLayers : Bool) : Bool := indicatedByHigherLayers

@[req "REQ-38133-9.3A.9-005"]
def occupancyReportRange : Nat × Nat := (0, 100)

/-! ## CCA mode and cell detection -/

@[req "REQ-38133-9.3A.1-002" "REQ-38133-9.3A.1-003"]
def requirementsClause (channelAccessMode2Enabled : Bool) : String :=
  if channelAccessMode2Enabled then "9.3A" else "9.3"

@[req "REQ-38133-9.3A.1-005"]
def detectionSsbPositionsOk (positions : Nat) : Bool := decide (1 ≤ positions)

/-! ## Without gaps (clauses 9.3B.7, 9.3C.7, 9.3C.8, 9.3C.10 and 9.3D.9) -/

@[req "REQ-38133-9.3B.7.1-001" "REQ-38133-9.3B.7.1-002" "REQ-38133-9.3B.7.1-003"]
def redCapNoGapIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  noGapIndexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3C.7.1-001" "REQ-38133-9.3C.7.1-002" "REQ-38133-9.3C.7.1-003"]
def ntnNoGapIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  noGapIndexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3C.8-001" "REQ-38133-9.3C.8-002" "REQ-38133-9.3C.8-003"]
def ntnNcsgIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  indexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3C.10.1-001" "REQ-38133-9.3C.10.1-002" "REQ-38133-9.3C.10.1-003"]
def ntnSecondNoGapIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  noGapIndexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3D.9.1-001" "REQ-38133-9.3D.9.1-002" "REQ-38133-9.3D.9.1-003"]
def nineDNoGapIndexNeeded (indexReported deriveIndex : Bool) : Bool :=
  noGapIndexNeeded indexReported deriveIndex

@[req "REQ-38133-9.3C.10.1-004"]
def ntnKpNoOccasion (availableSan : Nat) : Option Nat := if availableSan = 0 then some 1 else none

@[req "REQ-38133-9.3B.7.2-001"]
def redCapNoGapAccuracy : List String :=
  ["10.1A.4", "10.1A.5", "10.1A.8", "10.1A.9", "10.1A.12", "10.1A.13"]

@[req "REQ-38133-9.3C.7.2-001" "REQ-38133-9.3C.9-001"]
def ntnNoGapAccuracy : List String := ntnAccuracyClauses

@[req "REQ-38133-9.3C.10.2-001"]
def ntnFr2Accuracy : List String := ["10.1.5C", "10.1.10C", "10.1.15C"]

@[req "REQ-38133-9.3D.9.2-001"]
def nineDNoGapAccuracy : List String := nineDAccuracy

@[req "REQ-38133-9.3B.7.3.3-001" "REQ-38133-9.3B.7.3.3-002"]
def redCapReceivesOnSsb (pattern : Nat) : Bool :=
  receivesPdcchAndPdsch pattern || receivesPdschOnly pattern

/-! ## Satellite windows -/

@[req "REQ-38133-9.3C.1-003"]
def ntnWindowPerObject : Bool := true

@[req "REQ-38133-9.3C.1-004"]
def ntnWindowsOk (configured parallelSmtc : Nat) : Bool := decide (configured ≤ parallelSmtc)

@[req "REQ-38133-9.3C.1-005" "REQ-38133-9.3D.1-004"]
def appliesWithSrsSwitching (usingGaps : Bool) : Bool := InterFrequency.appliesWithSrsSwitching usingGaps

/-! ## RedCap satellite access (clause 9.3E) -/

@[req "REQ-38133-9.3E.1-001" "REQ-38133-9.3E.3.1-001" "REQ-38133-9.3E.4-001"
  "REQ-38133-9.3E.5-001"]
def inheritedClauses : List String := ["9.3C.1", "9.3C.3.1", "9.3C.4", "9.3C.5"]

@[req "REQ-38133-9.3E.6.3-001" "REQ-38133-9.3E.7.1-001" "REQ-38133-9.3E.7.3-001"
  "REQ-38133-9.3E.7.3.1-001"]
def inheritedGapClauses : List String := ["9.3C.6.3", "9.3C.7.1", "9.3C.7.3", "9.3C.7.3.2"]

@[req "REQ-38133-9.3E.1-002" "REQ-38133-9.3E.1-003" "REQ-38133-9.3E.1-004"
  "REQ-38133-9.3E.1-005"]
def replacements : List (String × String) :=
  [("9.2C", "9.2E"), ("9.3C.5.3", "9.3E.5.3"), ("9.3C.4", "9.3E.4"), ("9.3C.5", "9.3E.5")]

@[req "REQ-38133-9.3E.1-006"]
def noGapReplacement : String × String := ("9.3C.7", "9.3E.7")

@[req "REQ-38133-9.3E.5-002" "REQ-38133-9.3E.7.2-001"]
def ntnRedCapAccuracyClauses : List String := ["10.1.4D", "10.1.9D", "10.1.14D"]

@[req "REQ-38133-9.3E.6.1-001" "REQ-38133-9.3E.6.1-002" "REQ-38133-9.3E.6.2-001"
  "REQ-38133-9.3E.6.2-002"]
def ntnRedCapReportClauses : List String := ntnRedCapAccuracyClauses

@[req "REQ-38133-9.3E.6.3-002" "REQ-38133-9.3E.6.3-003"]
def ntnRedCapEventClauses : List String := ntnRedCapAccuracyClauses

inductive Rx where
  | two
  | one

@[req "REQ-38133-9.3E.7.1-002" "REQ-38133-9.3E.7.1-003" "REQ-38133-9.3E.7.1-004"]
def table (rx : Rx) (index : Nat) : String :=
  match rx with
  | .two => ["9.3C.7.1-1", "9.3C.7.1-2", "9.3C.7.2-1"].getD index ""
  | .one => ["9.3E.7.1-1", "9.3E.7.1-2", "9.3E.7.2-1"].getD index ""

@[req "REQ-38133-9.3E.7.1-005"]
def redCapKpNoOccasion (availableSan : Nat) : Option Nat := ntnKpNoOccasion availableSan

@[req "REQ-38133-9.3E.7.1-006"]
def cssfClause : String := "9.1A.5.1"

/-- `K_p = N_total_SAN / N_available_SAN` (numerator, denominator). -/
@[req "REQ-38133-9.3E.7.1-007" "REQ-38133-9.3E.7.1-008" "REQ-38133-9.3E.7.1-009"]
def kp (totalOccasions availableOccasions : Nat) : Option (Nat × Nat) :=
  if availableOccasions = 0 then none else some (totalOccasions, availableOccasions)

@[req "REQ-38133-9.3E.7.1-010"]
def collisionClause : String := "9.1E.9.1"

example : requirementsClause false = "9.3" := by decide

end FiveGLean.TS38133.InterFrequencyVariants
