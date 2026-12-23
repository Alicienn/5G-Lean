/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.InterRat

/-!
# TS 38.133 clause 9.4A: inter-RAT measurements for RedCap UEs

E-UTRAN FDD and TDD measurements and CGI reading for 1 Rx and 2 Rx RedCap UEs, reusing the
rules of clause 9.4.
-/

namespace FiveGLean.TS38133.InterRatRedCap

open InterRat

@[req "REQ-38133-9.4A.1-001" "REQ-38133-9.4A.1-002"]
def redCapDetectableInGap (pattern : Nat) (tdd : Bool) (gapUs subframeStartUs : Nat) : Bool :=
  detectableInGap pattern tdd gapUs subframeStartUs

@[req "REQ-38133-9.4A.2.2-001" "REQ-38133-9.4A.3.2-001"]
def identifyNeedsGaps (gapsRequired patternScheduled : Bool) : Bool :=
  gapsRequired && patternScheduled

@[req "REQ-38133-9.4A.2.2-002" "REQ-38133-9.4A.3.2-002"]
def redCapIdentification (detectMs measureMs : Nat) : Nat := identificationTotal detectMs measureMs

/-- At least 4 identified cells per layer. -/
@[req "REQ-38133-9.4A.2.2-003" "REQ-38133-9.4A.3.2-003" "REQ-38133-9.4A.2.3-002"
  "REQ-38133-9.4A.3.3-002"]
def redCapCapability (cellsPerLayer : Nat) : Bool := decide (4 ≤ cellsPerLayer)

@[req "REQ-38133-9.4A.2.2-004" "REQ-38133-9.4A.2.2-005" "REQ-38133-9.4A.2.2-006"]
def fddAccuracy2Rx : List String := accuracy

@[req "REQ-38133-9.4A.2.2-007" "REQ-38133-9.4A.2.2-008"]
def fddAccuracy1Rx : List String := ["10.2A.2", "10.2A.3"]

@[req "REQ-38133-9.4A.3.2-004" "REQ-38133-9.4A.3.2-005" "REQ-38133-9.4A.3.2-006"]
def tddAccuracy2Rx : List String := accuracy

@[req "REQ-38133-9.4A.3.2-007" "REQ-38133-9.4A.3.2-008"]
def tddAccuracy1Rx : List String := fddAccuracy1Rx

@[req "REQ-38133-9.4A.2.3-001" "REQ-38133-9.4A.3.3-001"]
def redCapDrxIdentifyApplies (drx gapsConfigured : Bool) : Bool := drx && gapsConfigured

@[req "REQ-38133-9.4A.2.3-003" "REQ-38133-9.4A.2.3-004" "REQ-38133-9.4A.2.3-005"]
def fddDrxAccuracy2Rx : List String := accuracy

@[req "REQ-38133-9.4A.2.3-006" "REQ-38133-9.4A.2.3-007"]
def fddDrxAccuracy1Rx : List String := fddAccuracy1Rx

@[req "REQ-38133-9.4A.3.3-003" "REQ-38133-9.4A.3.3-004" "REQ-38133-9.4A.3.3-005"]
def tddDrxAccuracy2Rx : List String := accuracy

@[req "REQ-38133-9.4A.3.3-006" "REQ-38133-9.4A.3.3-007"]
def tddDrxAccuracy1Rx : List String := fddAccuracy1Rx

/-! ## Reporting -/

@[req "REQ-38133-9.4A.2.4.1-001" "REQ-38133-9.4A.3.4.1-001"]
def periodic2RxClause (tdd : Bool) : String := if tdd then "9.4.3.4.1" else "9.4.2.4.1"

@[req "REQ-38133-9.4A.2.4.1-002" "REQ-38133-9.4A.3.4.1-002" "REQ-38133-9.4A.2.4.2-002"
  "REQ-38133-9.4A.3.4.2-002"]
def periodicReport1Rx : List String := fddAccuracy1Rx

@[req "REQ-38133-9.4A.2.4.2-001" "REQ-38133-9.4A.3.4.2-001" "REQ-38133-9.4A.2.4.3-001"
  "REQ-38133-9.4A.3.4.3-001"]
def eventReport2Rx : List String := accuracy

@[req "REQ-38133-9.4A.2.4.3-002" "REQ-38133-9.4A.3.4.3-002"]
def eventReport1Rx : List String := fddAccuracy1Rx

@[req "REQ-38133-9.4A.2.4.2-003" "REQ-38133-9.4A.3.4.2-003"]
def redCapFirstReportClause (tdd : Bool) : String := if tdd then "9.4A.3.4.3" else "9.4A.2.4.3"

@[req "REQ-38133-9.4A.2.4.3-003" "REQ-38133-9.4A.3.4.3-003"]
def redCapMaySendEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.4A.2.4.3-004" "REQ-38133-9.4A.3.4.3-004"]
def redCapEventDelayOk (delayMs noDrxMs drxMs : Nat) (drx : Bool) : Bool :=
  eventDelayOk delayMs noDrxMs drxMs drx

@[req "REQ-38133-9.4A.2.4.3-005" "REQ-38133-9.4A.3.4.3-005"]
def redCapReappearedBound (goneMs identifyMs measureMs timingChangeTs : Nat) : Nat :=
  reappearedBound goneMs identifyMs measureMs timingChangeTs

/-! ## CGI reading -/

@[req "REQ-38133-9.4A.4.1-001"]
def redCapReportsCgi (requested : Bool) : Bool := reportsCgi requested

@[req "REQ-38133-9.4A.4.1-002"]
def redCapAutonomousGaps (readingMibOrSib1 : Bool) : Bool :=
  mayUseAutonomousGapsForCgi readingMibOrSib1

/-- 150 ms with 2 Rx antennas, 190 ms with 1. -/
@[req "REQ-38133-9.4A.4.1-003" "REQ-38133-9.4A.4.1-004"]
def redCapCgiMs (oneRx : Bool) : Nat := if oneRx then 190 else cgiIdentifyMs

theorem oneRx_slower : redCapCgiMs false < redCapCgiMs true := by decide

@[req "REQ-38133-9.4A.4.1-005" "REQ-38133-9.4A.4.1-007" "REQ-38133-9.4A.4.1-008"
  "REQ-38133-9.4A.4.1-006"]
def redCapCgiIdentifiable (c : CgiConditions) : Bool := cgiIdentifiable c

@[req "REQ-38133-9.4A.4.2-001"]
def redCapCgiReportDelayOk (oneRx : Bool) (delayMs rrcDelayMs : Nat) : Bool :=
  decide (delayMs < redCapCgiMs oneRx + rrcDelayMs + 30)

/-- The assumptions under which the minimum ACK/NACK transmissions of clause 9.4A.4.3 hold. -/
structure AckAssumptions where
  continuousData : Bool
  noDrx : Bool
  noGaps : Bool
  oneCodeWord : Bool
  twoSlotFeedback : Bool
  smtcMs : Nat

@[req "REQ-38133-9.4A.4.3-001" "REQ-38133-9.4A.4.3-002" "REQ-38133-9.4A.4.3-003"
  "REQ-38133-9.4A.4.3-004"]
def ackRequirementApplies (a : AckAssumptions) : Bool :=
  a.continuousData && a.noDrx && a.noGaps && a.oneCodeWord && a.twoSlotFeedback && a.smtcMs == 20

@[req "REQ-38133-9.4A.4.3-005" "REQ-38133-9.4A.4.3-006" "REQ-38133-9.4A.4.3-007"]
def referenceAssumptions : AckAssumptions := ⟨true, true, true, true, true, 20⟩

theorem reference_applies : ackRequirementApplies referenceAssumptions = true := by decide

end FiveGLean.TS38133.InterRatRedCap
