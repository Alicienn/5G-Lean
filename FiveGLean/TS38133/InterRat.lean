/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.4: inter-RAT measurements from NR

E-UTRAN FDD and TDD measurements (with and without gaps), RSTD, E-CID, UTRA FDD measurements
and E-UTRAN CGI reading. Times are in milliseconds unless the name says otherwise.
-/

namespace FiveGLean.TS38133.InterRat

/-! ## General (clause 9.4.1) -/

@[req "REQ-38133-9.4.1-001" "REQ-38133-9.4.1-002"]
def restrictionClauses (ncsg : Bool) : List String :=
  if ncsg then ["9.4.2.5", "9.4.3.5"] else ["9.4.8.3.5", "9.4.8.4.5"]

/-- In NE-DC, a measurement on an E-UTRA serving carrier follows the E-UTRA rules. -/
@[req "REQ-38133-9.4.1-003" "REQ-38133-9.4.4.1.1-001" "REQ-38133-9.4.4.2.1-001"]
def followsEutraIntraRules (nedc onServingCarrier : Bool) : Bool := nedc && onServingCarrier

/-- The margin in µs at the end of the gap for gap pattern `p`: 500 (FDD) or 750 (TDD) for
patterns 2, 3 and 10, 1500 or 1750 for 6, 7 and 8. -/
def endMarginUs (pattern : Nat) (tdd : Bool) : Option Nat :=
  if pattern ∈ [2, 3, 10] then some (if tdd then 750 else 500)
  else if pattern ∈ [6, 7, 8] then some (if tdd then 1750 else 1500)
  else none

/-- Subframe 0 or 5 of the target begins at least 500 µs after the gap starts and ends early
enough before it ends. -/
@[req "REQ-38133-9.4.1-004" "REQ-38133-9.4.1-005"]
def detectableInGap (pattern : Nat) (tdd : Bool) (gapUs subframeStartUs : Nat) : Bool :=
  match endMarginUs pattern tdd with
  | some m => decide (500 ≤ subframeStartUs ∧ subframeStartUs + 1000 + m ≤ gapUs)
  | none => false

example : detectableInGap 2 false 6000 4500 = true := by decide
example : detectableInGap 6 true 4000 500 = true := by decide
example : detectableInGap 6 true 3000 500 = false := by decide

/-! ## E-UTRAN measurements with gaps (clauses 9.4.2 and 9.4.3) -/

/-- `T_BasicIdentify = 480 ms`. -/
def basicIdentifyMs : Nat := 480

/-- `T_Identify = T_BasicIdentify * 480 / T_Inter1 * CSSF * K_gap`, with `K_gap` as a
fraction. -/
def identifyMs (tInter1 cssf knum kden : Nat) : Nat :=
  basicIdentifyMs * 480 * cssf * knum / (tInter1 * kden)

example : identifyMs 60 1 1 1 = 3840 := by decide
example : identifyMs 30 2 1 1 = 15360 := by decide

@[req "REQ-38133-9.4.2.2-001" "REQ-38133-9.4.3.2-001"]
def gapScheduled (gapOrNcsg concurrentGaps preMgActive : Bool) : Bool :=
  gapOrNcsg || concurrentGaps || preMgActive

/-- Identification detects the cell and then measures it once over `T_Measure`. -/
@[req "REQ-38133-9.4.2.2-002" "REQ-38133-9.4.3.2-002" "REQ-38133-9.4.8.3.2-002"
  "REQ-38133-9.4.8.4.2-002"]
def identificationTotal (detectMs measureMs : Nat) : Nat := detectMs + measureMs

@[req "REQ-38133-9.4.2.2-003" "REQ-38133-9.4.3.2-003" "REQ-38133-9.4.8.3.2-003"
  "REQ-38133-9.4.8.4.2-003"]
def reportedWithin (elapsedMs measureMs : Nat) : Bool := decide (elapsedMs ≤ measureMs)

/-- The accuracy clauses of RSRP, RSRQ and RS-SINR. -/
def accuracy : List String := ["10.2.2", "10.2.3", "10.2.5"]

@[req "REQ-38133-9.4.2.2-004" "REQ-38133-9.4.2.2-005" "REQ-38133-9.4.2.2-006"]
def fddGapAccuracy : List String := accuracy

@[req "REQ-38133-9.4.3.2-004" "REQ-38133-9.4.3.2-005" "REQ-38133-9.4.3.2-006"]
def tddGapAccuracy : List String := accuracy

@[req "REQ-38133-9.4.2.3-001" "REQ-38133-9.4.3.3-001" "REQ-38133-9.4.8.3.3-001"
  "REQ-38133-9.4.8.4.3-001"]
def drxIdentifyApplies (drx gapOrPreMg : Bool) : Bool := drx && gapOrPreMg

@[req "REQ-38133-9.4.2.3-002" "REQ-38133-9.4.3.3-002"]
def highSpeedTable (highSpeed supportsEnhanced tdd : Bool) : Option String :=
  if highSpeed && supportsEnhanced then
    some (if tdd then "9.4.3.3-1b" else "9.4.2.3-1b")
  else none

@[req "REQ-38133-9.4.2.3-003" "REQ-38133-9.4.3.3-003"]
def cancellationTable (cancellation tdd : Bool) : Option String :=
  if cancellation then some (if tdd then "9.4.3.3-4" else "9.4.2.3-4") else none

/-- At least 4 cells per layer for up to 7 layers. -/
@[req "REQ-38133-9.4.2.3-004" "REQ-38133-9.4.3.3-004" "REQ-38133-9.4.8.3.3-002"
  "REQ-38133-9.4.8.4.3-002"]
def drxCapability (cellsPerLayer layers : Nat) : Bool := decide (4 ≤ cellsPerLayer ∧ layers ≤ 7)

@[req "REQ-38133-9.4.2.3-005" "REQ-38133-9.4.2.3-006" "REQ-38133-9.4.2.3-007"]
def fddDrxAccuracy : List String := accuracy

@[req "REQ-38133-9.4.3.3-005" "REQ-38133-9.4.3.3-006" "REQ-38133-9.4.3.3-007"]
def tddDrxAccuracy : List String := accuracy

/-! ## Reporting -/

@[req "REQ-38133-9.4.2.4.1-001" "REQ-38133-9.4.2.4.2-001" "REQ-38133-9.4.2.4.3-001"]
def fddReportAccuracy : List String := accuracy

@[req "REQ-38133-9.4.3.4.1-001" "REQ-38133-9.4.3.4.2-001" "REQ-38133-9.4.3.4.3-001"]
def tddReportAccuracy : List String := accuracy

@[req "REQ-38133-9.4.8.3.4.1-001" "REQ-38133-9.4.8.3.4.2-001" "REQ-38133-9.4.8.3.4.3-001"]
def fddNoGapReportAccuracy : List String := accuracy

@[req "REQ-38133-9.4.8.4.4.1-001" "REQ-38133-9.4.8.4.4.2-001" "REQ-38133-9.4.8.4.4.3-001"]
def tddNoGapReportAccuracy : List String := accuracy

@[req "REQ-38133-9.4.2.4.2-002" "REQ-38133-9.4.3.4.2-002" "REQ-38133-9.4.8.3.4.2-002"
  "REQ-38133-9.4.8.4.4.2-002"]
def firstReportClause (base : String) : String := base ++ ".3"

@[req "REQ-38133-9.4.2.4.3-002" "REQ-38133-9.4.3.4.3-002" "REQ-38133-9.4.8.3.4.3-002"
  "REQ-38133-9.4.8.4.4.3-002"]
def maySendEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.4.2.4.3-003" "REQ-38133-9.4.3.4.3-003" "REQ-38133-9.4.8.3.4.3-003"
  "REQ-38133-9.4.8.4.4.3-003"]
def eventDelayOk (delayMs identifyNoDrxMs identifyDrxMs : Nat) (drx : Bool) : Bool :=
  decide (delayMs < if drx then identifyDrxMs else identifyNoDrxMs)

/-- A cell back within 5 s is reported within `T_Measure`, timing change at most 50 Ts. -/
@[req "REQ-38133-9.4.2.4.3-004" "REQ-38133-9.4.3.4.3-004" "REQ-38133-9.4.8.3.4.3-004"
  "REQ-38133-9.4.8.4.4.3-004"]
def reappearedBound (goneMs identifyMs measureMs timingChangeTs : Nat) : Nat :=
  if goneMs ≤ 5000 ∧ timingChangeTs ≤ 50 then measureMs else identifyMs

/-! ## Without gaps (clause 9.4.8) -/

@[req "REQ-38133-9.4.8.3.2-001" "REQ-38133-9.4.8.4.2-001"]
def noGapIdentifyMs (tInter1 cssf : Nat) : Nat := identifyMs tInter1 cssf 1 1

@[req "REQ-38133-9.4.8.3.2-004" "REQ-38133-9.4.8.3.2-005" "REQ-38133-9.4.8.3.2-006"]
def fddNoGapAccuracy : List String := accuracy

@[req "REQ-38133-9.4.8.4.2-004" "REQ-38133-9.4.8.4.2-005" "REQ-38133-9.4.8.4.2-006"]
def tddNoGapAccuracy : List String := accuracy

@[req "REQ-38133-9.4.8.3.3-003" "REQ-38133-9.4.8.3.3-004" "REQ-38133-9.4.8.3.3-005"]
def fddNoGapDrxAccuracy : List String := accuracy

@[req "REQ-38133-9.4.8.4.3-003" "REQ-38133-9.4.8.4.3-004" "REQ-38133-9.4.8.4.3-005"]
def tddNoGapDrxAccuracy : List String := accuracy

/-! ## RSTD (clause 9.4.4) -/

/-- In NE-DC with a serving carrier: PSCC follows the E-UTRA intra-frequency rules, an SCC
clause 8.4, and accuracy clause 9.1.12, with PCell roles swapped with PSCell. -/
@[req "REQ-38133-9.4.4.1.1-002" "REQ-38133-9.4.4.1.1-003" "REQ-38133-9.4.4.1.1-004"]
def fddServingCarrierClauses : List String := ["8.1.2.5", "8.4", "9.1.12"]

@[req "REQ-38133-9.4.4.2.1-002" "REQ-38133-9.4.4.2.1-003" "REQ-38133-9.4.4.2.1-004"]
def tddServingCarrierClauses : List String := fddServingCarrierClauses

@[req "REQ-38133-9.4.4.1.1-005" "REQ-38133-9.4.4.2.1-005"]
def mayUseAutonomousGapsForSfn (sfnKnown : Bool) : Bool := !sfnKnown

@[req "REQ-38133-9.4.4.1.1-006" "REQ-38133-9.4.4.2.1-006"]
def mayRequestGapsForDetection (subframeOffsetKnown : Bool) : Bool := !subframeOffsetKnown

/-- At least 16 cells, the reference cell included. -/
@[req "REQ-38133-9.4.4.1.2-001" "REQ-38133-9.4.4.2.2-001"]
def rstdCellsOk (cells : Nat) : Bool := decide (16 ≤ cells)

/-- The reference cell and at least `n - 1 = 15` neighbours. -/
@[req "REQ-38133-9.4.4.1.2-002" "REQ-38133-9.4.4.2.2-004"]
def rstdNeighboursOk (neighbours : Nat) : Bool := decide (15 ≤ neighbours)

@[req "REQ-38133-9.4.4.1.2-003" "REQ-38133-9.4.4.2.2-005"]
def rstdAccuracyClause : String := "10.2.4"

@[req "REQ-38133-9.4.4.2.2-002" "REQ-38133-9.4.4.2.2-003"]
def tddConfigurationTable (withoutGaps : Bool) : String :=
  if withoutGaps then "9.4.4.2.2-3" else "9.4.4.2.2-2"

/-- Per-FR gap capable UEs make autonomous gaps in FR1 cells only; per-UE only in all. -/
@[req "REQ-38133-9.4.4.1.2.2-001" "REQ-38133-9.4.4.2.2.2-001"
  "REQ-38133-9.4.4.1.2.2-002" "REQ-38133-9.4.4.2.2.2-002"]
def autonomousGapCells (perFr : Bool) (cellsIsFr1 : List Bool) : List Bool :=
  if perFr then cellsIsFr1 else cellsIsFr1.map fun _ => true

@[req "REQ-38133-9.4.4.1.2.2-003" "REQ-38133-9.4.4.2.2.2-003"]
def requestsGapsForFineTiming (offsetKnown : Bool) : Bool := !offsetKnown

@[req "REQ-38133-9.4.4.1.2.2-004" "REQ-38133-9.4.4.2.2.2-004"]
def timingDetermined (acquiringSfnOrDetecting determined : Bool) : Bool :=
  !acquiringSfnOrDetecting || determined

@[req "REQ-38133-9.4.4.1.2.2-005" "REQ-38133-9.4.4.2.2.2-005"]
def detectabilityClause (tdd : Bool) : String := if tdd then "9.4.3.1" else "9.4.2.1"

@[req "REQ-38133-9.4.4.1.2.2-006" "REQ-38133-9.4.4.2.2.2-006"]
def mibDecodable (pbchRequirementsMet : Bool) : Bool := pbchRequirementsMet

/-- ACK/NACK and MIB, plus ECGI when read, on the cells with autonomous gaps. -/
@[req "REQ-38133-9.4.4.1.2.2-007" "REQ-38133-9.4.4.2.2.2-007"
  "REQ-38133-9.4.4.1.2.2-008" "REQ-38133-9.4.4.2.2.2-008"]
def minimumAcks (nackPerSlot mib ecgi : Nat) (readingMib readingEcgi : Bool) : Nat :=
  nackPerSlot + (if readingMib then mib else 0) + (if readingEcgi then ecgi else 0)

/-! ## E-CID (clause 9.4.5) -/

@[req "REQ-38133-9.4.5.1.1-001" "REQ-38133-9.4.5.2.1-001"]
def ecidApplies (requestReceived : Bool) : Bool := requestReceived

@[req "REQ-38133-9.4.5.1.3-001" "REQ-38133-9.4.5.2.3-001"]
def ecidAccuracyClauses : List String := ["10.2.2", "10.2.3"]

/-! ## UTRA FDD (clause 9.4.6) -/

@[req "REQ-38133-9.4.6.2.1-001" "REQ-38133-9.4.6.3-001"]
def utraIdentifyApplies (neighbourList gapsOrNoGapCapability : Bool) : Bool :=
  neighbourList && gapsOrNoGapCapability

@[req "REQ-38133-9.4.6.2.1-002" "REQ-38133-9.4.6.3-002"]
def utraDetectable (conditionsMet : Bool) : Bool := conditionsMet

@[req "REQ-38133-9.4.6.2.2-001" "REQ-38133-9.4.6.2.3-001" "REQ-38133-9.4.6.2.4-001"
  "REQ-38133-9.4.6.2.5-001"]
def utraAccuracyClause : String := "10"

@[req "REQ-38133-9.4.6.2.2-002"]
def utraMeasurementCells (cells xBasic : Nat) : Bool := decide (xBasic ≤ cells)

@[req "REQ-38133-9.4.6.2.4-002" "REQ-38133-9.4.6.3.2-002"]
def utraMaySendEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.4.6.2.4-003" "REQ-38133-9.4.6.3.2-003"]
def utraEventDelayOk (delayMs identifyMs : Nat) : Bool := decide (delayMs < identifyMs)

@[req "REQ-38133-9.4.6.2.4-004" "REQ-38133-9.4.6.3.2-004"]
def utraReappearedBound (previouslyDetected : Bool) (identifyMs measureMs : Nat) : Nat :=
  if previouslyDetected then measureMs else identifyMs

@[req "REQ-38133-9.4.6.2.5-002" "REQ-38133-9.4.6.3.3-002"]
def utraFirstReportClause (drx : Bool) : String := if drx then "9.4.6.3.2" else "9.4.6.2.4"

/-- At least 6 cells per carrier for up to 3 carriers. -/
@[req "REQ-38133-9.4.6.3-003"]
def utraDrxCapability (cellsPerCarrier carriers : Nat) : Bool :=
  decide (6 ≤ cellsPerCarrier ∧ carriers ≤ 3)

@[req "REQ-38133-9.4.6.3-004"]
def utraDrxAccuracyClause : String := "10.3"

@[req "REQ-38133-9.4.6.3.1-001" "REQ-38133-9.4.6.3.2-001" "REQ-38133-9.4.6.3.3-001"]
def utraDrxReportClause : String := utraAccuracyClause

/-! ## E-UTRAN CGI reading (clause 9.4.7) -/

@[req "REQ-38133-9.4.7.1-001"]
def reportsCgi (requested : Bool) : Bool := requested

@[req "REQ-38133-9.4.7.1-002"]
def mayUseAutonomousGapsForCgi (readingMibOrSib1 : Bool) : Bool := readingMibOrSib1

/-- With autonomous gaps the CGI is identified within 150 ms. -/
@[req "REQ-38133-9.4.7.1-003"]
def cgiIdentifyMs : Nat := 150

structure CgiConditions where
  rsrpOk : Bool
  schRpOk : Bool
  mibDecodable : Bool

@[req "REQ-38133-9.4.7.1-004" "REQ-38133-9.4.7.1-005" "REQ-38133-9.4.7.1-006"
  "REQ-38133-9.4.7.1-007"]
def cgiIdentifiable (c : CgiConditions) : Bool := c.rsrpOk && c.schRpOk && c.mibDecodable

/-- The identification time plus the RRC procedure delay plus 30 ms. -/
@[req "REQ-38133-9.4.7.2-001"]
def cgiReportDelayOk (delayMs rrcDelayMs : Nat) : Bool :=
  decide (delayMs < cgiIdentifyMs + rrcDelayMs + 30)

end FiveGLean.TS38133.InterRat
