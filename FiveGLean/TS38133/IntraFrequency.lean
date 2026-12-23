/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.2: NR intra-frequency measurements

Cell identification and measurement periods (tables 9.2.5.1-1 to 9.2.5.1-3, 9.2.5.2-1,
9.2.5.2-2, 9.2.6.3-1 and 9.2.6.3-2), capability minima, reporting rules and the SFTD
measurement. Times are in milliseconds. Fractional scaling factors are given as a numerator
and a denominator.
-/

namespace FiveGLean.TS38133.IntraFrequency

/-! ## General and capability -/

/-- Identification and measurement need only the carrier frequency, no neighbour list. -/
@[req "REQ-38133-9.2.1-001"]
def mustMeasure (carrierProvided _neighbourListProvided : Bool) : Bool := carrierProvided

@[req "REQ-38133-9.2.1-002"]
def ncsgRestrictionClause : String := "9.2.7.3"

@[req "REQ-38133-9.2.1-003"]
def noGapRestrictionClause : String := "9.2.5.3"

@[req "REQ-38133-9.2.1-004"]
def windowPeriodicitiesOk (configured : Nat) : Bool := decide (configured ≤ 2)

@[req "REQ-38133-9.2.1-005"]
def appliesWithSrsSwitching (_usingGaps : Bool) : Bool := true

@[req "REQ-38133-9.2.1-006"]
def appliesToDormantSCell (activated : Bool) : Bool := activated

/-- A cell is detectable when all side conditions hold for each relevant SSB. -/
structure Detectability where
  rsrp : Bool
  rsrq : Bool
  sinr : Bool
  ssbRpAndEsIot : Bool

@[req "REQ-38133-9.2.2-001" "REQ-38133-9.2.2-002" "REQ-38133-9.2.2-003"]
def detectable (s : List Detectability) : Bool :=
  s.all fun d => d.rsrp && d.rsrq && d.sinr && d.ssbRpAndEsIot

@[req "REQ-38133-9.2.2-004" "REQ-38133-9.2.2-005"]
def ssbDetectable (d : Detectability) : Bool := detectable [d]

/-- At least 8 cells and 14 SSBs per layer in FR1. -/
@[req "REQ-38133-9.2.3.1-001" "REQ-38133-9.2.3.1-002" "REQ-38133-9.2.3.1-003"]
def fr1Capability (cells ssbs : Nat) : Bool := decide (8 ≤ cells ∧ 14 ≤ ssbs)

/-- At least 6 cells and 24 SSBs on the single FR2 layer in a band. -/
@[req "REQ-38133-9.2.3.2-001" "REQ-38133-9.2.3.2-004" "REQ-38133-9.2.3.2-005"
  "REQ-38133-9.2.3.2-006"]
def fr2Capability (cells ssbs : Nat) : Bool := decide (6 ≤ cells ∧ 24 ≤ ssbs)

@[req "REQ-38133-9.2.3.2-013" "REQ-38133-9.2.3.2-014"]
def fr2CapabilityCounts : Nat × Nat := (6, 24)

inductive Cc where
  | pcc
  | pscc
  | scc
  deriving DecidableEq

structure FrBand where
  pccInBand : Bool
  psccInBand : Bool
  sccReported : List Bool

/-- The single FR2 layer: the PCC in SA or NE-DC, the PSCC in EN-DC or NR-DC, else an SCC
with SS-RSRP reporting if one exists. -/
@[req "REQ-38133-9.2.3.2-002" "REQ-38133-9.2.3.2-007" "REQ-38133-9.2.3.2-008"
  "REQ-38133-9.2.3.2-015"]
def singleLayer (b : FrBand) : Cc :=
  if b.pccInBand then .pcc else if b.psccInBand then .pscc else .scc

@[req "REQ-38133-9.2.3.2-009" "REQ-38133-9.2.3.2-010" "REQ-38133-9.2.3.2-016"
  "REQ-38133-9.2.3.2-017"]
def isPsccLayer (b : FrBand) : Bool := singleLayer b == .pscc

/-- The SCC with SS-RSRP reporting, or the UE's choice (index 0) if there is none. -/
@[req "REQ-38133-9.2.3.2-003" "REQ-38133-9.2.3.2-011" "REQ-38133-9.2.3.2-018"
  "REQ-38133-9.2.3.2-019"]
def selectedScc (b : FrBand) : Nat := (b.sccReported.idxOf? true).getD 0

/-- Two SSBs on each other layer in the band. -/
@[req "REQ-38133-9.2.3.2-012"]
def otherLayerSsbsOk (ssbsMeasured : Nat) : Bool := decide (2 ≤ ssbsMeasured)

/-! ## Reporting (clause 9.2.4) -/

@[req "REQ-38133-9.2.4.1-001" "REQ-38133-9.2.4.2-001" "REQ-38133-9.2.4.3-001"
  "REQ-38133-9.2.4.4-002"]
def reportAccuracyClauses : List String :=
  ["10.1.2.1", "10.1.3.1", "10.1.7.1", "10.1.8.1", "10.1.12.1", "10.1.13.1"]

@[req "REQ-38133-9.2.4.2-002"]
def firstReportClause : String := "9.2.4.3"

@[req "REQ-38133-9.2.4.3-002"]
def maySendEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.2.4.3-003"]
def eventDelayOk (delayMs identifyMs : Nat) : Bool := decide (delayMs < identifyMs)

/-- A cell that reappears within 5 s is reported within the measurement period. -/
@[req "REQ-38133-9.2.4.3-004"]
def reappearedDelayBound (goneMs identifyMs measurementMs : Nat) (timingKept : Bool) : Nat :=
  if goneMs ≤ 5000 ∧ timingKept then measurementMs else identifyMs

@[req "REQ-38133-9.2.4.4-001"]
def scellReportApplies (supportsL3Unknown validL3 unknownScell : Bool) : Bool :=
  supportsL3Unknown && validL3 && unknownScell

/-- `T_HARQ + 3 ms + 4 ms` after the SCell activation command. -/
@[req "REQ-38133-9.2.4.4-003"]
def scellReportDelayMs (tHarqMs : Nat) : Nat := tHarqMs + 3 + 4

/-! ## Periods of the tables -/

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- The shape shared by the tables: `n` samples scaled by `knum / kden`, with a floor, a base
period (SMTC, or `max(MGRP, SMTC)` with gaps) and the DRX cycle. -/
structure Shape where
  floorMs : Nat
  samples : Nat
  knum : Nat
  kden : Nat
  baseMs : Nat
  cssf : Nat

def Shape.period (s : Shape) (drxMs : Option Nat) : Nat :=
  match drxMs with
  | none => max s.floorMs (ceilDiv (s.samples * s.knum) s.kden * s.baseMs) * s.cssf
  | some d =>
    if d ≤ 320 then
      max s.floorMs (ceilDiv (3 * s.samples * s.knum) (2 * s.kden) * max s.baseMs d) * s.cssf
    else ceilDiv (s.samples * s.knum) s.kden * d * s.cssf

theorem floor_le_period_noDrx (s : Shape) (h : 1 ≤ s.cssf) : s.floorMs ≤ s.period none := by
  simp only [Shape.period]
  calc s.floorMs ≤ max s.floorMs (ceilDiv (s.samples * s.knum) s.kden * s.baseMs) :=
        Nat.le_max_left _ _
    _ ≤ _ := Nat.le_mul_of_pos_right _ h

/-- PSS/SSS detection, tables 9.2.5.1-1 and 9.2.5.1-2: floor 600 ms. -/
def pssSss (samples knum kden smtcMs cssf : Nat) : Shape := ⟨600, samples, knum, kden, smtcMs, cssf⟩

/-- Time index detection in FR1, table 9.2.5.1-3: floor 120 ms and 3 samples. -/
def timeIndex (knum kden smtcMs cssf : Nat) : Shape := ⟨120, 3, knum, kden, smtcMs, cssf⟩

def measurementFr1 (knum kden baseMs cssf : Nat) : Shape := ⟨200, 5, knum, kden, baseMs, cssf⟩

def measurementFr2 (m knum kden baseMs cssf : Nat) : Shape := ⟨400, m, knum, kden, baseMs, cssf⟩

/-- `M` for PSS/SSS detection and measurement without gaps, by FR2 power class. -/
def mSamplesFr21 (powerClass : Nat) : Nat := if powerClass = 1 ∨ powerClass = 5 then 40 else 24

def mSamplesFr22 (powerClass : Nat) : Nat := if powerClass = 1 then 60 else 36

def mSsbIndexFr22 (powerClass : Nat) : Nat := if powerClass = 1 then 72 else 48

/-- `T_SSB_processing`: 2 ms with fast receive beam switching, 0 otherwise. -/
def ssbProcessingMs (fastRxBsf : Bool) : Nat := if fastRxBsf then 2 else 0

def identifyWithoutIndex (pssSssMs measurementMs processingMs : Nat) : Nat :=
  pssSssMs + measurementMs + processingMs

def identifyWithIndex (pssSssMs measurementMs indexMs : Nat) : Nat :=
  pssSssMs + measurementMs + indexMs

/-! ## Without gaps (clause 9.2.5) -/

/-- The index is not needed when not reported or when the neighbour is synchronous. -/
@[req "REQ-38133-9.2.5.1-001" "REQ-38133-9.2.5.1-002" "REQ-38133-9.2.5.1-003"]
def withIndexNeeded (indexReported synchronous : Bool) : Bool := indexReported && !synchronous

@[req "REQ-38133-9.2.5.1-004" "REQ-38133-9.2.5.2-001" "REQ-38133-9.2.6.2-004"
  "REQ-38133-9.2.6.3-001"]
def pc6SccTable (smtcMs : Nat) : String := if smtcMs ≤ 40 then "pc6-short" else "pc6-long"

/-- The FR2-1 power class 3 sample counts with fast receive beam switching:
`3 * N_reduced_Rx_BSF`. -/
@[req "REQ-38133-9.2.5.1-005" "REQ-38133-9.2.6.2-005" "REQ-38133-9.2.7.1-004"]
def fastRxSamples (nReduced : Nat) : Nat := 3 * nReduced

/-- The DRX cycle used by a cell group: its own, or none. -/
@[req "REQ-38133-9.2.5.1-006" "REQ-38133-9.2.5.1-007" "REQ-38133-9.2.5.1-008"]
def identificationDrx (groupDrx : Option Nat) : Option Nat := groupDrx

@[req "REQ-38133-9.2.5.2-002" "REQ-38133-9.2.5.2-003" "REQ-38133-9.2.5.2-004"]
def measurementDrx (groupDrx : Option Nat) : Option Nat := groupDrx

@[req "REQ-38133-9.2.5.1-009"]
def measuredWithoutGap (ssbInActiveBwp activeIsInitialBwp : Bool) : Bool :=
  ssbInActiveBwp || activeIsInitialBwp

@[req "REQ-38133-9.2.5.3-001"]
def capableWithoutGaps (ssbInActiveBwp noGapNoInterruption noGapWithInterruption : Bool) : Bool :=
  ssbInActiveBwp || noGapNoInterruption || noGapWithInterruption

/-- After a paging notified system information update, with more than 2 slots between the
paging PDCCH and the Type0 PDCCH, the UE receives Type0 PDCCH and its PDSCH even on SSB
symbols to be measured. -/
@[req "REQ-38133-9.2.5.3.2-001"]
def receivesType0OnSsbSymbols (siUpdatePaged : Bool) (gapSlots : Nat) : Bool :=
  siUpdatePaged && decide (2 < gapSlots)

/-- With multiplexing pattern 3, both PDCCH and PDSCH. -/
@[req "REQ-38133-9.2.5.3.3-001"]
def receivesPdcchAndPdsch (pattern : Nat) : Bool := pattern == 3

/-- With multiplexing pattern 2, the PDSCH only. -/
@[req "REQ-38133-9.2.5.3.3-002"]
def receivesPdschOnly (pattern : Nat) : Bool := pattern == 2

/-! ## SFTD (clause 9.2.5.4) -/

@[req "REQ-38133-9.2.5.4.1-001"]
def measuresSftd (reportSftd : Bool) : Bool := reportSftd

@[req "REQ-38133-9.2.5.4.2-001"]
def sftdNoDrxMs (smtcPCellMs smtcPSCellMs : Nat) : Nat := max 200 (5 * max smtcPCellMs smtcPSCellMs)

/-- Table 9.2.5.4.2-1 for DRX. -/
@[req "REQ-38133-9.2.5.4.2-002"]
def sftdDrxMs (drxMs smtcMs : Nat) : Nat :=
  if drxMs ≤ 40 then max 200 (5 * smtcMs)
  else if drxMs ≤ 320 then 8 * max drxMs smtcMs
  else 5 * drxMs

@[req "REQ-38133-9.2.5.4.2-003"]
def keepsRequirementsOnSameFrequency (sameCarrier : Bool) : Bool := sameCarrier

/-- `T_SFTD2 = (M+1) * T_SFTD1 + M * T_PSCell_change`, the change taking up to 25 ms. -/
@[req "REQ-38133-9.2.5.4.2-004"]
def sftdAfterChangesMs (changes t1Ms changeMs : Nat) : Nat := (changes + 1) * t1Ms + changes * changeMs

@[req "REQ-38133-9.2.5.4.2-005"]
def terminatesSftd (pcellChanged pscellCarrierChanged : Bool) : Bool :=
  pcellChanged || pscellCarrierChanged

@[req "REQ-38133-9.2.5.4.2-006"]
def sftdAccuracyClause : String := "10.1.21"

/-- Plus the RRC procedure delay. -/
@[req "REQ-38133-9.2.5.4.3-001"]
def sftdReportDelayOk (delayMs measurementMs rrcDelayMs : Nat) : Bool :=
  decide (delayMs < measurementMs + rrcDelayMs)

theorem sftd_no_changes (t c : Nat) : sftdAfterChangesMs 0 t c = t := by
  simp [sftdAfterChangesMs]

/-! ## With gaps and with NCSG (clauses 9.2.6 and 9.2.7) -/

@[req "REQ-38133-9.2.6.2-001" "REQ-38133-9.2.6.2-002" "REQ-38133-9.2.6.2-003"]
def gapIdentifyWithIndex (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2.7.1-001" "REQ-38133-9.2.7.1-002" "REQ-38133-9.2.7.1-003"]
def ncsgIdentifyWithIndex (indexReported synchronous : Bool) : Bool :=
  withIndexNeeded indexReported synchronous

@[req "REQ-38133-9.2.6.2-006" "REQ-38133-9.2.6.2-007" "REQ-38133-9.2.6.2-008"]
def gapIdentificationDrx (groupDrx : Option Nat) : Option Nat := groupDrx

@[req "REQ-38133-9.2.6.3-002" "REQ-38133-9.2.6.3-003" "REQ-38133-9.2.6.3-004"]
def gapMeasurementDrx (groupDrx : Option Nat) : Option Nat := groupDrx

/-- Measurement accuracy and period still hold with gap cancellation. -/
@[req "REQ-38133-9.2.6.3-005"]
def meetsWithCancellation (conditionsMet : Bool) : Bool := conditionsMet

example : (measurementFr1 1 1 40 1).period none = 200 := by decide
example : (measurementFr1 1 1 80 2).period (some 640) = 6400 := by decide
example : sftdDrxMs 320 40 = 2560 := by decide

end FiveGLean.TS38133.IntraFrequency
