/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.9: NR positioning measurements

RSTD, PRS-RSRP, UE Rx-Tx time difference, E-CID, PRS-RSRPP, RSCPD and RSCP measurements: when
they apply, when they restart or continue, and the accuracy and mapping clauses. Rules shared
by several measurements are linked in groups of at most four. Processing windows of priority
`st2` (clause 9.9.1.3) are modelled as reception rules.
-/

namespace FiveGLean.TS38133.PositioningMeasurements

@[req "REQ-38133-9.9.2.1-001" "REQ-38133-9.9.3.1-001"
  "REQ-38133-9.9.4.1-001" "REQ-38133-9.9.5.1-001"]
def requestReceived1 (requested : Bool) : Bool :=
  requested

@[req "REQ-38133-9.9.6.1-001" "REQ-38133-9.9.6.1-002"
  "REQ-38133-9.9.7.1-001" "REQ-38133-9.9.8.1-001"]
def requestReceived2 (requested : Bool) : Bool :=
  requested

@[req "REQ-38133-9.9.1.1-001" "REQ-38133-9.9.1.2-002"]
def appliesWithAnyDrx (_drx : Option Nat) : Bool :=
  true

@[req "REQ-38133-9.9.1.1-002" "REQ-38133-9.9.1.2-003"]
def mayBeLonger (requests periodMs extraMs : Nat) : Nat :=
  if 1 < requests then periodMs + extraMs else periodMs

@[req "REQ-38133-9.9.2.10-005" "REQ-38133-9.9.2.5-003"
  "REQ-38133-9.9.2.7-002" "REQ-38133-9.9.3.5-006"]
def handoverContinues1 (handover : Bool) : Bool :=
  handover

@[req "REQ-38133-9.9.7.5-006"]
def handoverContinues2 (handover : Bool) : Bool :=
  handover

@[req "REQ-38133-9.9.2.10-004" "REQ-38133-9.9.2.5-002"
  "REQ-38133-9.9.3.5-002" "REQ-38133-9.9.4.5-002"]
def periodicEventReporting1 (periodicLocation : Bool) : Bool :=
  periodicLocation

@[req "REQ-38133-9.9.4.9-004" "REQ-38133-9.9.7.5-005"
  "REQ-38133-9.9.8.5-005"]
def periodicEventReporting2 (periodicLocation : Bool) : Bool :=
  periodicLocation

@[req "REQ-38133-9.9.2.4-002" "REQ-38133-9.9.2.5-004"
  "REQ-38133-9.9.2.7-003" "REQ-38133-9.9.7.4-003"]
def rstdAccuracyClause1 : String :=
  "10.1.23"

@[req "REQ-38133-9.9.7.5-007"]
def rstdAccuracyClause2 : String :=
  "10.1.23"

@[req "REQ-38133-9.9.2.10-006"]
def aggregatedRstdAccuracyClause : String :=
  "10.1.23A.2"

@[req "REQ-38133-9.9.2.4-001" "REQ-38133-9.9.7.4-001"]
def rstdMappingClause : String :=
  "10.1.23.3"

@[req "REQ-38133-9.9.3.4-002" "REQ-38133-9.9.3.5-007"]
def prsRsrpAccuracyClause : String :=
  "10.1.24"

@[req "REQ-38133-9.9.3.4-001"]
def prsRsrpMappingClause : String :=
  "10.1.24.3"

@[req "REQ-38133-9.9.4.4-001" "REQ-38133-9.9.4.4-002"
  "REQ-38133-9.9.8.4-001" "REQ-38133-9.9.8.4-003"]
def rxTxClause : String :=
  "10.1.25"

@[req "REQ-38133-9.9.4.9-013"]
def rxTxAggregatedClause : String :=
  "10.1.25A.2"

@[req "REQ-38133-9.9.6.4-001" "REQ-38133-9.9.6.4-002"]
def rsrppClauses : List String :=
  ["10.1.38.3", "10.1.38.2"]

@[req "REQ-38133-9.9.7.4-002" "REQ-38133-9.9.7.4-004"
  "REQ-38133-9.9.7.5-008"]
def rscpdClauses : List String :=
  ["10.1.43.3", "10.1.43.2"]

@[req "REQ-38133-9.9.8.4-002" "REQ-38133-9.9.8.4-004"]
def rscpClauses : List String :=
  ["10.1.44"]

@[req "REQ-38133-9.9.3.5-003" "REQ-38133-9.9.3.6-002"]
def followsRstdRequirements (withRstd : Bool) : Option String :=
  if withRstd then some "9.9.2" else none

@[req "REQ-38133-9.9.3.5-004" "REQ-38133-9.9.3.6-003"]
def followsRxTxRequirements (withRxTx : Bool) : Option String :=
  if withRxTx then some "9.9.4" else none

@[req "REQ-38133-9.9.3.5-005" "REQ-38133-9.9.4.5-003"
  "REQ-38133-9.9.4.6-002" "REQ-38133-9.9.8.5-006"]
def longerWithDroppedPrs (prsDropped : Bool) (periodMs extraMs : Nat) : Nat :=
  if prsDropped then periodMs + extraMs else periodMs

@[req "REQ-38133-9.9.4.5-004" "REQ-38133-9.9.4.6-003"
  "REQ-38133-9.9.4.6-004" "REQ-38133-9.9.4.9-005"]
def restartOnSrsReconfiguration1 (srsReconfigured : Bool) : Bool :=
  srsReconfigured

@[req "REQ-38133-9.9.4.9-006" "REQ-38133-9.9.8.5-008"
  "REQ-38133-9.9.8.5-009"]
def restartOnSrsReconfiguration2 (srsReconfigured : Bool) : Bool :=
  srsReconfigured

@[req "REQ-38133-9.9.4.5-007" "REQ-38133-9.9.4.6-005"
  "REQ-38133-9.9.4.6-006" "REQ-38133-9.9.4.9-007"]
def restartOnTimingChange1 (taCommandOrOffsetChange : Bool) : Bool :=
  taCommandOrOffsetChange

@[req "REQ-38133-9.9.4.9-009" "REQ-38133-9.9.8.5-011"
  "REQ-38133-9.9.8.5-012"]
def restartOnTimingChange2 (taCommandOrOffsetChange : Bool) : Bool :=
  taCommandOrOffsetChange

@[req "REQ-38133-9.9.4.5-006" "REQ-38133-9.9.4.9-008"
  "REQ-38133-9.9.8.5-007"]
def continueOnCellChange (impactsSrs : Bool) : Bool :=
  !impactsSrs

@[req "REQ-38133-9.9.8.5-010"]
def restartAfterCellChange (_servingCellChanged : Bool) : Bool :=
  true

@[req "REQ-38133-9.9.4.5-008" "REQ-38133-9.9.4.5-009"
  "REQ-38133-9.9.4.6-007" "REQ-38133-9.9.4.6-008"]
def appliesToCell1 (downlinkReferenceCell : Bool) : Bool :=
  downlinkReferenceCell

@[req "REQ-38133-9.9.4.9-010" "REQ-38133-9.9.4.9-011"
  "REQ-38133-9.9.8.5-013" "REQ-38133-9.9.8.5-014"]
def appliesToCell2 (downlinkReferenceCell : Bool) : Bool :=
  downlinkReferenceCell

@[req "REQ-38133-9.9.4.5-010" "REQ-38133-9.9.4.6-009"
  "REQ-38133-9.9.4.9-012" "REQ-38133-9.9.8.5-015"]
def mayRestart (notReferenceCell : Bool) : Bool :=
  notReferenceCell

@[req "REQ-38133-9.9.2.10-001" "REQ-38133-9.9.2.5-001"
  "REQ-38133-9.9.2.7-001" "REQ-38133-9.9.3.5-001"]
def measuresWhenConfigured1 (assistanceAndRequestReceived : Bool) : Bool :=
  assistanceAndRequestReceived

@[req "REQ-38133-9.9.3.6-001" "REQ-38133-9.9.4.5-001"
  "REQ-38133-9.9.4.6-001" "REQ-38133-9.9.4.9-001"]
def measuresWhenConfigured2 (assistanceAndRequestReceived : Bool) : Bool :=
  assistanceAndRequestReceived

@[req "REQ-38133-9.9.7.5-001" "REQ-38133-9.9.7.5-002"
  "REQ-38133-9.9.7.5-003" "REQ-38133-9.9.7.5-004"]
def measuresInWindow1 (assistanceAndRequestReceived windowConfigured : Bool) : Bool :=
  assistanceAndRequestReceived && windowConfigured

@[req "REQ-38133-9.9.8.5-001" "REQ-38133-9.9.8.5-002"
  "REQ-38133-9.9.8.5-003" "REQ-38133-9.9.8.5-004"]
def measuresInWindow2 (assistanceAndRequestReceived windowConfigured : Bool) : Bool :=
  assistanceAndRequestReceived && windowConfigured

@[req "REQ-38133-9.9.2.10-002" "REQ-38133-9.9.2.10-003"
  "REQ-38133-9.9.4.9-002" "REQ-38133-9.9.4.9-003"]
def sampleCount (latencyReducedSupported latencyReducedConfigured : Bool) : Nat :=
  if latencyReducedSupported && latencyReducedConfigured then 2 else 4

@[req "REQ-38133-9.9.2.9-001" "REQ-38133-9.9.3.8-001"
  "REQ-38133-9.9.4.8-001"]
def withinGapsOrWindow (gapApplicable ppwConfigured : Bool) : Bool :=
  gapApplicable && ppwConfigured

/-! ## Specific rules -/

/-- Without gaps the requirements apply under the stated conditions. -/
@[req "REQ-38133-9.9.1.2-001"]
def appliesWithoutGaps (conditionsMet : Bool) : Bool := conditionsMet

/-- An SRS reconfiguration without a serving cell change restarts the measurement, as does a
timing advance change. -/
@[req "REQ-38133-9.9.4.5-005"]
def restartsOnSrsOrTa (srsReconfigured taCommand : Bool) : Bool := srsReconfigured || taCommand

/-! ## PRS processing windows and E-CID -/

inductive PpwType where
  | type1A
  | type1B
  | type2
  deriving DecidableEq

/-- Inside an `st2` window PDCCH and URLLC PDSCH are still received; PDSCH and CSI-RS are not
on the covered symbols. -/
structure Reception where
  pdcch : Bool
  urllcPdsch : Bool
  pdschCsiRs : Bool
  deriving DecidableEq

def inWindow : Reception := ⟨true, true, false⟩

@[req "REQ-38133-9.9.1.3-001" "REQ-38133-9.9.1.3-002" "REQ-38133-9.9.1.3-003"]
def receptionInPpw (_t : PpwType) : Reception := inWindow

/-- A higher priority signal announced later than `N2` symbols need not be received, and the
PRS may be received instead. -/
@[req "REQ-38133-9.9.1.3-004" "REQ-38133-9.9.1.3-005"]
def mayReceivePrsInstead (symbolsBeforeNotice n2 : Nat) : Bool := decide (symbolsBeforeNotice < n2)

@[req "REQ-38133-9.9.5.2.1-001"]
def ecidIntraClauses : List String := ["9.2", "9.10.2"]

@[req "REQ-38133-9.9.5.2.1-002"]
def ecidIntraAlsoReportsAccuracy (accuracyMet : Bool) : Bool := accuracyMet

@[req "REQ-38133-9.9.5.2.2-001"]
def ecidInterClauses : List String := ["9.3", "9.10.4"]

@[req "REQ-38133-9.9.5.2.2-002"]
def ecidInterAlsoReportsAccuracy (accuracyMet : Bool) : Bool := accuracyMet

@[req "REQ-38133-9.9.5.2.3-001"]
def ecidMappingClause : String := "10.1.6"

@[req "REQ-38133-9.9.5.2.3-002"]
def ecidMayReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

end FiveGLean.TS38133.PositioningMeasurements
