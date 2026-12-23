/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.IntraFrequency

/-!
# TS 38.133 clauses 9.2A to 9.2E: intra-frequency measurement variants

Operation with CCA (9.2A), RedCap (9.2B), satellite access (9.2C), the variant of clause 9.2D
and RedCap satellite access (9.2E), reusing the rules of clause 9.2.
-/

namespace FiveGLean.TS38133.IntraFrequencyVariants

open IntraFrequency

/-! ## Common to the variants -/

@[req "REQ-38133-9.2A.1-003" "REQ-38133-9.2B.1-001" "REQ-38133-9.2C.1-001"
  "REQ-38133-9.2D.1-001"]
def variantMustMeasure (carrierProvided neighbourListProvided : Bool) : Bool :=
  mustMeasure carrierProvided neighbourListProvided

@[req "REQ-38133-9.2A.1-004" "REQ-38133-9.2B.1-002" "REQ-38133-9.2C.1-002"
  "REQ-38133-9.2D.1-002"]
def restrictionClause (variant : String) : String := variant ++ ".5.3"

@[req "REQ-38133-9.2A.1-005" "REQ-38133-9.2B.1-003" "REQ-38133-9.2D.1-003"]
def variantWindowsOk (configured : Nat) : Bool := windowPeriodicitiesOk configured

@[req "REQ-38133-9.2A.2-001" "REQ-38133-9.2B.2-001" "REQ-38133-9.2C.2-001"
  "REQ-38133-9.2D.2-001"]
def variantDetectable (s : List Detectability) : Bool := detectable s

@[req "REQ-38133-9.2E.2-001"]
def redCapNtnDetectable (s : List Detectability) : Bool := detectable s

/-- The clauses holding the side conditions of RSRP, RSRQ and SINR, per variant. -/
@[req "REQ-38133-9.2A.2-002" "REQ-38133-9.2A.2-003" "REQ-38133-9.2A.2-004"
  "REQ-38133-9.2A.2-005"]
def ccaSideConditions : List String := ["10.1.27", "10.1.29", "10.1.31", "B.2.8"]

@[req "REQ-38133-9.2B.2-002" "REQ-38133-9.2B.2-003" "REQ-38133-9.2B.2-004"
  "REQ-38133-9.2B.2-005"]
def redCap2RxSideConditions : List String := ["10.1.2", "10.1.7", "10.1.12", "B.2.2"]

@[req "REQ-38133-9.2B.2-006" "REQ-38133-9.2B.2-007" "REQ-38133-9.2B.2-008"
  "REQ-38133-9.2B.2-009"]
def redCap1RxSideConditions : List String := ["10.1A.2", "10.1A.6", "10.1A.10", "B.2.15"]

@[req "REQ-38133-9.2C.2-002" "REQ-38133-9.2C.2-003" "REQ-38133-9.2C.2-004"
  "REQ-38133-9.2C.2-005"]
def ntnSideConditions : List String := ["10.1.2C", "10.1.7C", "10.1.12C", "B.2.17"]

@[req "REQ-38133-9.2D.2-002" "REQ-38133-9.2D.2-003" "REQ-38133-9.2D.2-004"
  "REQ-38133-9.2D.2-005"]
def nineDSideConditions : List String := ["10.1.2", "10.1.7", "10.1.12", "B.2.2"]

@[req "REQ-38133-9.2E.2-002" "REQ-38133-9.2E.2-003" "REQ-38133-9.2E.2-004"
  "REQ-38133-9.2E.2-005"]
def ntnRedCap2RxSideConditions : List String := ["10.1.2C", "10.1.7C", "10.1.12C", "B.2.17"]

@[req "REQ-38133-9.2E.2-006" "REQ-38133-9.2E.2-007" "REQ-38133-9.2E.2-008"
  "REQ-38133-9.2E.2-009"]
def ntnRedCap1RxSideConditions : List String := ["10.1.2D", "10.1.6D", "10.1.10D", "B.2.15"]

/-! ## CCA (clause 9.2A) -/

/-- In FR2-2 the CCA mode of the neighbour cell selects clause 9.2A or 9.2. -/
@[req "REQ-38133-9.2A.1-001" "REQ-38133-9.2A.1-002"]
def requirementsClause (channelAccessMode2Enabled : Bool) : String :=
  if channelAccessMode2Enabled then "9.2A" else "9.2"

/-- At least one candidate SSB position, not limited by those already measured. -/
@[req "REQ-38133-9.2A.1-006"]
def detectionSsbPositionsOk (positions : Nat) : Bool := decide (1 ≤ positions)

@[req "REQ-38133-9.2A.3.1-001" "REQ-38133-9.2A.3.1-002" "REQ-38133-9.2A.3.1-003"
  "REQ-38133-9.2D.3.1-001"]
def variantFr1Capability (cells ssbs : Nat) : Bool := fr1Capability cells ssbs

@[req "REQ-38133-9.2D.3.1-002" "REQ-38133-9.2D.3.1-003" "REQ-38133-9.2B.3.1-001"
  "REQ-38133-9.2B.3.1-002"]
def variantFr1Counts : Nat × Nat := (8, 14)

@[req "REQ-38133-9.2B.3.1-003"]
def redCapSsbsOk (servingSsbs rlmRsSsbs : Nat) : Bool := decide (rlmRsSsbs ≤ servingSsbs)

@[req "REQ-38133-9.2A.3.2-001" "REQ-38133-9.2A.3.2-002" "REQ-38133-9.2A.3.2-003"
  "REQ-38133-9.2B.3.2-001"]
def variantFr2Capability (cells ssbs : Nat) : Bool := fr2Capability cells ssbs

@[req "REQ-38133-9.2B.3.2-002" "REQ-38133-9.2B.3.2-003"]
def redCapFr2Counts : Nat × Nat := (6, 24)

@[req "REQ-38133-9.2A.3.2-004" "REQ-38133-9.2A.3.2-005" "REQ-38133-9.2A.3.2-006"
  "REQ-38133-9.2A.3.2-007"]
def ccaSingleLayer (b : FrBand) : Cc := singleLayer b

@[req "REQ-38133-9.2B.3.2-004" "REQ-38133-9.2B.3.2-005"]
def redCapSingleLayer (pccInBand : Bool) : Option Cc := if pccInBand then some .pcc else none

@[req "REQ-38133-9.2A.3.2-008"]
def ccaOtherLayerSsbsOk (ssbsMeasured : Nat) : Bool := otherLayerSsbsOk ssbsMeasured

@[req "REQ-38133-9.2A.4-001" "REQ-38133-9.2A.4-002" "REQ-38133-9.2A.4-004"]
def ccaAccuracyClauses : List String := ["10.1.36", "10.1.29", "10.1.31"]

@[req "REQ-38133-9.2A.4-003" "REQ-38133-9.2B.4.2-003" "REQ-38133-9.2C.4.2-002"
  "REQ-38133-9.2D.4.2-002"]
def variantFirstReportClause (variant : String) : String := variant ++ ".4.3"

@[req "REQ-38133-9.2E.4.2-002"]
def ntnRedCapFirstReportClause : String := "9.2E.4.3"

@[req "REQ-38133-9.2A.4-005" "REQ-38133-9.2B.4.3-003" "REQ-38133-9.2C.4.3-002"
  "REQ-38133-9.2D.4.3-002"]
def variantMaySendEventReport (criterionFulfilled : Bool) : Bool :=
  maySendEventReport criterionFulfilled

@[req "REQ-38133-9.2A.4-006" "REQ-38133-9.2B.4.3-004" "REQ-38133-9.2C.4.3-003"
  "REQ-38133-9.2D.4.3-003"]
def variantEventDelayOk (delayMs identifyMs : Nat) : Bool := eventDelayOk delayMs identifyMs

/-- With CCA the cell may be undetectable for up to 8 s. -/
@[req "REQ-38133-9.2A.4-007"]
def ccaReappearedDelayBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) : Nat :=
  if goneMs ≤ 8000 ∧ timingKept then measurementMs else identifyMs

@[req "REQ-38133-9.2B.4.3-005" "REQ-38133-9.2D.4.3-004"]
def variantReappearedDelayBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) :
    Nat :=
  reappearedDelayBound goneMs identifyMs measurementMs timingKept

@[req "REQ-38133-9.2A.5-001" "REQ-38133-9.2A.5-002" "REQ-38133-9.2A.5-003"]
def ccaWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2A.5-004" "REQ-38133-9.2A.5-005" "REQ-38133-9.2A.5-006"]
def ccaIdentificationDrx (groupDrx : Option Nat) : Option Nat := identificationDrx groupDrx

@[req "REQ-38133-9.2A.5.2-001" "REQ-38133-9.2A.5.2-002"]
def ccaMeasurementDrx (groupDrx : Option Nat) : Option Nat := measurementDrx groupDrx

/-- The requirements apply while consecutive available SMTC occasions are no further apart
than the time for the cell to stay known. -/
@[req "REQ-38133-9.2A.5-007" "REQ-38133-9.2A.5.2-003"]
def occasionsCloseEnough (knownTimeMs : Nat) (gapsMs : List Nat) : Bool :=
  gapsMs.all fun g => decide (g ≤ knownTimeMs)

/-- Beyond that time the UE stops and detects the cell again. -/
@[req "REQ-38133-9.2A.5.2-004"]
def restartDetection (unsuccessfulMs knownTimeMs : Nat) : Bool := decide (knownTimeMs < unsuccessfulMs)

@[req "REQ-38133-9.2A.5.3-001" "REQ-38133-9.2B.5.3-001" "REQ-38133-9.2D.5.3-001"]
def variantCapableWithoutGaps (ssbInActiveBwp : Bool) : Bool := ssbInActiveBwp

@[req "REQ-38133-9.2A.6.1-001" "REQ-38133-9.2A.6.1-002" "REQ-38133-9.2A.6.1-003"]
def ccaGapWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2A.6.1-004" "REQ-38133-9.2A.6.1-005" "REQ-38133-9.2A.6.1-006"]
def ccaGapIdentificationDrx (groupDrx : Option Nat) : Option Nat := gapIdentificationDrx groupDrx

@[req "REQ-38133-9.2A.6.2-001" "REQ-38133-9.2A.6.2-002" "REQ-38133-9.2A.6.2-003"]
def ccaGapMeasurementDrx (groupDrx : Option Nat) : Option Nat := gapMeasurementDrx groupDrx

@[req "REQ-38133-9.2A.6.1-007" "REQ-38133-9.2A.6.2-004"]
def gapOccasionsCloseEnough (knownTimeMs : Nat) (gapsMs : List Nat) : Bool :=
  occasionsCloseEnough knownTimeMs gapsMs

@[req "REQ-38133-9.2A.6.2-005"]
def gapRestartDetection (unsuccessfulMs knownTimeMs : Nat) : Bool :=
  restartDetection unsuccessfulMs knownTimeMs

/-! ## RSSI and channel occupancy (clause 9.2A.7) -/

@[req "REQ-38133-9.2A.7.1-001"]
def measuresRssi (indicatedByHigherLayers : Bool) : Bool := indicatedByHigherLayers

/-- One sample for each OFDM symbol of the configured duration. -/
@[req "REQ-38133-9.2A.7.1-002"]
def rssiSamples (durationSymbols : Nat) : Nat := durationSymbols

inductive RssiQcl where
  | tciState
  | latestPdschOrCoreset
  deriving DecidableEq

@[req "REQ-38133-9.2A.7.1-003" "REQ-38133-9.2A.7.1-004"]
def rssiQcl (tciProvided : Bool) : RssiQcl :=
  if tciProvided then .tciState else .latestPdschOrCoreset

/-- With 480 or 960 kHz the first and last symbols are excluded; a duration of one symbol has
no requirement. -/
@[req "REQ-38133-9.2A.7.1-005"]
def rssiUsedSymbols (durationSymbols : Nat) : Option Nat :=
  if durationSymbols = 1 then none else some (durationSymbols - 2)

@[req "REQ-38133-9.2A.7.1-006" "REQ-38133-9.2A.7.1-007" "REQ-38133-9.2A.7.2-002"
  "REQ-38133-9.2A.7.2-003"]
def rssiWithinGap (start length gapStart gapLength : Nat) : Bool :=
  decide (gapStart ≤ start ∧ start + length ≤ gapStart + gapLength)

@[req "REQ-38133-9.2A.7.1-008" "REQ-38133-9.2A.7.1-009" "REQ-38133-9.2A.7.2-004"]
def occupancyClauses : List String := ["10.1.34.1", "10.1.34.3", "10.1.35.1"]

/-- Channel occupancy in percent of samples above the threshold. -/
@[req "REQ-38133-9.2A.7.2-001"]
def channelOccupancyPercent (samples : List Int) (threshold : Int) : Nat :=
  if samples.length = 0 then 0
  else (samples.filter fun s => decide (threshold < s)).length * 100 / samples.length

@[req "REQ-38133-9.2A.7.2-005"]
def occupancyReportRange : Nat × Nat := (0, 100)

/-! ## RedCap (clause 9.2B) -/

@[req "REQ-38133-9.2B.4.1-001" "REQ-38133-9.2B.4.2-001" "REQ-38133-9.2B.4.3-001"]
def redCap2RxReportClauses : List String := ["9.2.4.1", "9.2.4.2", "9.2.4.3"]

@[req "REQ-38133-9.2B.4.1-002" "REQ-38133-9.2B.4.2-002" "REQ-38133-9.2B.4.3-002"]
def redCap1RxAccuracyClauses : List String := ["10.1A.2.1", "10.1A.6.1", "10.1A.10.1"]

@[req "REQ-38133-9.2B.5.1-001" "REQ-38133-9.2B.5.1-002" "REQ-38133-9.2B.5.1-003"]
def redCapWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2B.6.1-001" "REQ-38133-9.2B.6.1-002" "REQ-38133-9.2B.6.1-003"]
def redCapGapWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2B.5.3.2-001" "REQ-38133-9.2C.5.3.2-001" "REQ-38133-9.2D.5.3.2-001"]
def variantReceivesType0 (siUpdatePaged : Bool) (gapSlots : Nat) : Bool :=
  receivesType0OnSsbSymbols siUpdatePaged gapSlots

@[req "REQ-38133-9.2B.5.3.3-001" "REQ-38133-9.2B.5.3.3-002"]
def redCapReceivesOnSsbSymbols (pattern : Nat) : Bool :=
  receivesPdcchAndPdsch pattern || receivesPdschOnly pattern

/-! ## Satellite access (clause 9.2C) -/

/-- Without `SSB-MTC4List` up to two periodicities; with it, the number of window offsets is
limited by `parallelSMTC`. -/
@[req "REQ-38133-9.2C.1-003" "REQ-38133-9.2C.1-004"]
def ntnWindowsOk (mtc4Configured : Bool) (configured parallelSmtc : Nat) : Bool :=
  if mtc4Configured then decide (configured ≤ parallelSmtc) else windowPeriodicitiesOk configured

@[req "REQ-38133-9.2C.3.1-001" "REQ-38133-9.2C.3.1-002" "REQ-38133-9.2C.3.1-003"]
def ntnCapability (cells ssbs : Nat) : Bool := decide (8 ≤ cells ∧ 8 ≤ ssbs)

@[req "REQ-38133-9.2C.3.1-004"]
def geoNeighbourSsbsOk (ssbs : Nat) : Bool := decide (4 ≤ ssbs)

/-- Cells of 2 satellites, or of the 3 or 4 indicated by the capability. -/
@[req "REQ-38133-9.2C.3.1-005"]
def ngsoSatellites (maxPerCarrier : Option Nat) : Nat := maxPerCarrier.getD 2

@[req "REQ-38133-9.2C.4.1-001" "REQ-38133-9.2C.4.2-001" "REQ-38133-9.2C.4.3-001"]
def ntnAccuracyClauses : List String :=
  ["10.1.2C.1", "10.1.3C", "10.1.7C.1", "10.1.8C", "10.1.12C.1", "10.1.13C"]

@[req "REQ-38133-9.2C.5.1-001" "REQ-38133-9.2C.5.1-002" "REQ-38133-9.2C.5.1-003"]
def ntnWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2C.6.2-001" "REQ-38133-9.2C.6.2-002" "REQ-38133-9.2C.6.2-003"]
def ntnGapWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2C.7.1-001" "REQ-38133-9.2C.7.1-002" "REQ-38133-9.2C.7.1-003"]
def ntnNcsgWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

/-- `K_p = 1` (in brackets in the specification) without any available occasion. -/
@[req "REQ-38133-9.2C.7.1-004"]
def ntnKpNoOccasion (availableSan : Nat) : Option Nat := if availableSan = 0 then some 1 else none

@[req "REQ-38133-9.2C.8.1-001" "REQ-38133-9.2C.8.1-002" "REQ-38133-9.2C.8.1-003"]
def ntnSecondWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

/-! ## Clause 9.2D -/

@[req "REQ-38133-9.2D.1-004" "REQ-38133-9.2D.1-005"]
def nineDAppliesToDormant (activated : Bool) : Bool := appliesToDormantSCell activated

@[req "REQ-38133-9.2D.4.1-001" "REQ-38133-9.2D.4.2-001" "REQ-38133-9.2D.4.3-001"
  "REQ-38133-9.2D.4.4-002"]
def nineDAccuracyClauses : List String := ["10.1.2.1", "10.1.7.1", "10.1.12.1"]

@[req "REQ-38133-9.2D.4.4-001"]
def nineDScellReportApplies (supports validL3 unknownScell : Bool) : Bool :=
  scellReportApplies supports validL3 unknownScell

@[req "REQ-38133-9.2D.4.4-003"]
def nineDScellReportDelayMs (tHarqMs : Nat) : Nat := scellReportDelayMs tHarqMs

@[req "REQ-38133-9.2D.5.1-001" "REQ-38133-9.2D.5.1-002" "REQ-38133-9.2D.5.1-003"]
def nineDWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2D.6.2-001" "REQ-38133-9.2D.6.2-002" "REQ-38133-9.2D.6.2-003"]
def nineDGapWithIndexNeeded (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

/-! ## RedCap satellite access (clause 9.2E) -/

/-- Each clause 9.2E defers to the clause 9.2C or 9.2B rule with the listed replacements. -/
@[req "REQ-38133-9.2E.1-001" "REQ-38133-9.2E.3.1-001" "REQ-38133-9.2E.4.3-001"
  "REQ-38133-9.2E.5.1-001"]
def inheritedClauses : List String := ["9.2C.1", "9.2C.3.1", "9.2C.4.3", "9.2C.5.1"]

@[req "REQ-38133-9.2E.5.2-001" "REQ-38133-9.2E.5.3-001" "REQ-38133-9.2E.5.3.1-001"
  "REQ-38133-9.2E.5.3.2-001"]
def inheritedPeriodClauses : List String := ["9.2C.5.2", "9.2C.5.3", "9.2C.5.3.1", "9.2C.5.3.2"]

@[req "REQ-38133-9.2E.5.3.4-001" "REQ-38133-9.2E.6.1-001" "REQ-38133-9.2E.6.2-001"]
def inheritedGapClauses : List String := ["9.2B.5.3.4", "9.2C.6.2", "9.2C.6.3"]

@[req "REQ-38133-9.2E.4.1-001" "REQ-38133-9.2E.4.2-001" "REQ-38133-9.2E.4.3-002"]
def ntnRedCapAccuracyClauses : List String := ["10.1.2D.1", "10.1.6D.1", "10.1.10D.1"]

inductive Rx where
  | two
  | one

/-- Which table holds a RedCap satellite period: that of clause 9.2C for 2Rx, that of 9.2E
for 1Rx. -/
@[req "REQ-38133-9.2E.5.1-002" "REQ-38133-9.2E.5.1-003" "REQ-38133-9.2E.5.1-004"]
def noGapTable (rx : Rx) (index : Nat) : String :=
  match rx with
  | .two => ["9.2C.5.1-1", "9.2C.5.1-2", "9.2C.5.2-1"].getD index ""
  | .one => ["9.2E.5.1-1", "9.2E.5.1-2", "9.2E.5.2-1"].getD index ""

@[req "REQ-38133-9.2E.6.1-002" "REQ-38133-9.2E.6.1-003" "REQ-38133-9.2E.6.1-004"]
def gapTable (rx : Rx) (index : Nat) : String :=
  match rx with
  | .two => ["9.2C.6.2-1", "9.2C.6.2-2", "9.2C.6.3-1"].getD index ""
  | .one => ["9.2E.6.1-1", "9.2E.6.1-2", "9.2E.6.2-1"].getD index ""

@[req "REQ-38133-9.2E.5.1-005"]
def cssfClause (outsideGap : Bool) : String := if outsideGap then "9.1A.5.1" else "9.1.5.2"

/-- Clause replacements. -/
@[req "REQ-38133-9.2E.5.1-006" "REQ-38133-9.2E.5.1-007" "REQ-38133-9.2E.5.1-008"
  "REQ-38133-9.2E.5.1-009"]
def noGapReplacements : List (String × String) :=
  [("9.1C.8.3", "9.1E.8.3"), ("9.1C.9.1", "9.1E.9.1"), ("9.2C.5.1", "9.2E.5.1"),
    ("9.2C.5.2", "9.2E.5.2")]

@[req "REQ-38133-9.2E.6.1-005" "REQ-38133-9.2E.6.1-006"]
def gapReplacements : List (String × String) :=
  [("9.1.5.2", "9.1E.5.2"), ("9.1C.8.3", "9.1E.8.3")]

@[req "REQ-38133-9.2E.5.2-002" "REQ-38133-9.2E.6.2-002"]
def measurementTable (withGaps : Bool) : String := if withGaps then "9.2E.6.2-1" else "9.2C.5.2-1"

example : requirementsClause true = "9.2A" := by decide
example : rssiUsedSymbols 1 = none := by decide

end FiveGLean.TS38133.IntraFrequencyVariants
