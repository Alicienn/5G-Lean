/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.PositioningMeasurements

/-!
# TS 38.133 clauses 9.9A, 9.9C, 9.9D and 9.9E: positioning measurement variants

RedCap (9.9A), satellite access (9.9C), the variant of clause 9.9D and AI/ML positioning
(9.9E). Rules shared by several clauses are linked in groups of at most four.
-/

namespace FiveGLean.TS38133.PositioningVariants

@[req "REQ-38133-9.9A.1.1-001" "REQ-38133-9.9A.1.2-011"
  "REQ-38133-9.9C.1.1-001" "REQ-38133-9.9C.1.2-002"]
def appliesWithAnyDrx1 (_drx : Option Nat) : Bool :=
  true

@[req "REQ-38133-9.9E.2-001" "REQ-38133-9.9E.3-001"]
def appliesWithAnyDrx2 (_drx : Option Nat) : Bool :=
  true

@[req "REQ-38133-9.9A.1.1-002" "REQ-38133-9.9A.1.2-012"
  "REQ-38133-9.9C.1.1-002" "REQ-38133-9.9C.1.2-003"]
def mayBeLonger (requests periodMs extraMs : Nat) : Nat :=
  if 1 < requests then periodMs + extraMs else periodMs

@[req "REQ-38133-9.9A.2.1-001" "REQ-38133-9.9A.3.1-001"
  "REQ-38133-9.9C.4.1-001" "REQ-38133-9.9D.4.1-001"]
def requestReceived (requested : Bool) : Bool :=
  requested

@[req "REQ-38133-9.9A.2.5.1-001" "REQ-38133-9.9A.2.5.2-001"
  "REQ-38133-9.9A.2.6.1-001" "REQ-38133-9.9A.3.5.1-001"]
def measuresWhenReceived1 (assistanceAndRequestReceived : Bool) : Bool :=
  assistanceAndRequestReceived

@[req "REQ-38133-9.9A.3.5.2-001" "REQ-38133-9.9A.3.6.1-001"
  "REQ-38133-9.9C.4.5-001" "REQ-38133-9.9C.4.6-001"]
def measuresWhenReceived2 (assistanceAndRequestReceived : Bool) : Bool :=
  assistanceAndRequestReceived

@[req "REQ-38133-9.9E.5-001" "REQ-38133-9.9E.6-001"
  "REQ-38133-9.9E.7-001"]
def measuresAiMl (assistanceAndRequestReceived : Bool) : Bool :=
  assistanceAndRequestReceived

@[req "REQ-38133-9.9A.2.5.1-002" "REQ-38133-9.9A.3.5.1-002"
  "REQ-38133-9.9C.4.5-002" "REQ-38133-9.9E.5-002"]
def periodicEventReporting1 (periodicLocation : Bool) : Bool :=
  periodicLocation

@[req "REQ-38133-9.9E.7-002"]
def periodicEventReporting2 (periodicLocation : Bool) : Bool :=
  periodicLocation

@[req "REQ-38133-9.9A.2.5.1-003" "REQ-38133-9.9A.2.5.2-002"
  "REQ-38133-9.9A.3.5.1-006"]
def handoverContinues (handover : Bool) : Bool :=
  handover

@[req "REQ-38133-9.9A.2.4-002" "REQ-38133-9.9A.2.5.1-004"
  "REQ-38133-9.9A.2.5.2-003"]
def redCapRstdAccuracyClause : String :=
  "10.1A.16.2"

@[req "REQ-38133-9.9A.3.4-002" "REQ-38133-9.9A.3.5.1-007"]
def redCapRsrpAccuracyClause : String :=
  "10.1A.17.2"

@[req "REQ-38133-9.9A.3.5.1-003"]
def followsRstdRequirements (withRstd : Bool) : Option String :=
  if withRstd then some "9.9.2" else none

@[req "REQ-38133-9.9A.3.5.1-004"]
def followsRxTxRequirements (withRxTx : Bool) : Option String :=
  if withRxTx then some "9.9.4" else none

@[req "REQ-38133-9.9A.3.5.2-002" "REQ-38133-9.9A.3.5.2-003"]
def followsRedCapRequirements (withRstd withRxTx : Bool) : List String :=
  (if withRstd then ["9.9A.2"] else []) ++ (if withRxTx then ["9.9A.4"] else [])

@[req "REQ-38133-9.9A.3.5.1-005" "REQ-38133-9.9C.4.5-005"
  "REQ-38133-9.9C.4.6-004"]
def longerWithDroppedPrs (prsDropped : Bool) (periodMs extraMs : Nat) : Nat :=
  if prsDropped then periodMs + extraMs else periodMs

@[req "REQ-38133-9.9A.2.1-002" "REQ-38133-9.9A.3.1-002"
  "REQ-38133-9.9A.4.1-001" "REQ-38133-9.9A.5.1-001"]
def fhNotConfigured (supportsFh configured : Bool) : Bool :=
  !(supportsFh && configured)

@[req "REQ-38133-9.9A.2.1-003" "REQ-38133-9.9A.3.1-003"
  "REQ-38133-9.9A.4.1-002" "REQ-38133-9.9A.5.1-002"]
def fhConfigured (supportsFh configured : Bool) : Bool :=
  supportsFh && configured

@[req "REQ-38133-9.9A.2.6.1-002" "REQ-38133-9.9A.2.6.1-003"
  "REQ-38133-9.9A.2.6.1-004" "REQ-38133-9.9A.3.6.1-002"]
def sampleCount1 (reducedSupported reducedRequested : Bool) : Nat :=
  if reducedSupported && reducedRequested then 2 else 4

@[req "REQ-38133-9.9A.3.6.1-003" "REQ-38133-9.9A.3.6.1-004"]
def sampleCount2 (reducedSupported reducedRequested : Bool) : Nat :=
  if reducedSupported && reducedRequested then 2 else 4

@[req "REQ-38133-9.9A.2.6.1-005" "REQ-38133-9.9A.3.6.1-005"]
def hopSample (_hops : Nat) : Nat :=
  1

@[req "REQ-38133-9.9A.2.6.1-006" "REQ-38133-9.9A.3.6.1-006"
  "REQ-38133-9.9A.4.8-002"]
def measuredBandwidthAtLeast (measuredBw totalBw : Nat) : Bool :=
  decide (totalBw ≤ measuredBw)

@[req "REQ-38133-9.9A.2.5.3-001" "REQ-38133-9.9A.3.5.3-001"]
def withinGapsOrWindow (gapApplicable ppwConfigured : Bool) : Bool :=
  gapApplicable && ppwConfigured

@[req "REQ-38133-9.9A.2.4-001" "REQ-38133-9.9A.3.4-001"]
def inheritedClauses : List String :=
  ["9.9.2.4", "9.9.3.4", "9.9.4.4"]

@[req "REQ-38133-9.9A.4.5-001" "REQ-38133-9.9A.4.6-001"
  "REQ-38133-9.9A.4.7-001" "REQ-38133-9.9A.4.8-001"]
def inheritedRxTxClauses : List String :=
  ["9.9.4.5", "9.9.4.6", "9.9.4.8", "9.9A.4.5"]

@[req "REQ-38133-9.9A.4.4-001"]
def redCapRxTxClauses : List String :=
  ["9.9.4.4", "10.1A.18.2"]

@[req "REQ-38133-9.9A.5.4-001" "REQ-38133-9.9A.5.4-002"]
def rsrppClauses : List String :=
  ["10.1A.19.3", "10.1A.19.2"]

@[req "REQ-38133-9.9C.4.4-001" "REQ-38133-9.9C.4.4-002"]
def ntnMappingClause : String :=
  "10.1.25C"

@[req "REQ-38133-9.9C.4.5-003" "REQ-38133-9.9C.4.6-002"]
def restartAfterHandover (targetSrsReconfigured : Bool) : Bool :=
  targetSrsReconfigured

@[req "REQ-38133-9.9C.4.5-004" "REQ-38133-9.9C.4.6-003"]
def satelliteSwitchStopTime (softSwitch : Bool) (tService tServiceStart : Nat) : Nat :=
  if softSwitch then tServiceStart else tService

@[req "REQ-38133-9.9C.4.5-006" "REQ-38133-9.9C.4.6-005"]
def restartOnSrsReconfiguration (srsReconfigured : Bool) : Bool :=
  srsReconfigured

@[req "REQ-38133-9.9C.4.5-007" "REQ-38133-9.9C.4.5-008"
  "REQ-38133-9.9C.4.6-006" "REQ-38133-9.9C.4.6-007"]
def restartOnTimingChange (taCommandOrOffsetChange : Bool) : Bool :=
  taCommandOrOffsetChange

@[req "REQ-38133-9.9C.4.5-009" "REQ-38133-9.9C.4.6-008"]
def appliesToCell (downlinkReferenceCell : Bool) : Bool :=
  downlinkReferenceCell

@[req "REQ-38133-9.9D.1.2-001" "REQ-38133-9.9D.1.3-001"
  "REQ-38133-9.9D.4.5-001" "REQ-38133-9.9D.4.6-001"]
def nineDInherited : List String :=
  ["9.9C.1.2", "9.9C.1.3", "9.9C.4.5", "9.9C.4.6"]

@[req "REQ-38133-9.9D.4.4-001" "REQ-38133-9.9D.4.4-002"
  "REQ-38133-9.9D.4.4-003"]
def nineDAccuracyClauses : List String :=
  ["9.9C.4.4", "10.1.25D.2", "10.1.25D.3"]

@[req "REQ-38133-9.9D.4.5-002" "REQ-38133-9.9D.4.5-003"]
def nineDReplacements : List (String × String) :=
  [("9.1.5.2", "9.1A.5.2"), ("9.9C.4", "9.9D.4")]

@[req "REQ-38133-9.9E.1-001"]
def aiMlApplies (supportsAiMl requestReceived : Bool) : Bool :=
  supportsAiMl && requestReceived

/-! ## Measurement without gaps and PRS processing windows (RedCap) -/

open PositioningMeasurements

structure NoGapConditions where
  layerInActiveBwp : Bool
  ppwActivated : Bool
  noBwpSwitch : Bool
  prsInPpwUnprioritised : Bool
  timeDifferenceWithinThreshold : Bool
  sameScs : Bool

@[req "REQ-38133-9.9A.1.2-001" "REQ-38133-9.9A.1.2-002" "REQ-38133-9.9A.1.2-003"
  "REQ-38133-9.9A.1.2-004"]
def appliesWithoutGaps (c : NoGapConditions) : Bool :=
  c.layerInActiveBwp && c.ppwActivated && c.noBwpSwitch && c.prsInPpwUnprioritised &&
    c.timeDifferenceWithinThreshold && c.sameScs

@[req "REQ-38133-9.9A.1.2-005" "REQ-38133-9.9A.1.2-010"]
def prsConditions (prsInPpw unprioritised scsOfPrsAndBwpEqual : Bool) : Bool :=
  prsInPpw && unprioritised && scsOfPrsAndBwpEqual

/-- `max |ΔT| ≤ THR`, with `ΔT` between the PRS slot of the neighbour and the closest serving
slot, within the expected RSTD and uncertainty. -/
@[req "REQ-38133-9.9A.1.2-006" "REQ-38133-9.9A.1.2-007" "REQ-38133-9.9A.1.2-008"
  "REQ-38133-9.9A.1.2-009"]
def timeDifferenceOk (deltaTUs : List Int) (thresholdUs : Nat) : Bool :=
  deltaTUs.all fun d => decide (d.natAbs ≤ thresholdUs)

@[req "REQ-38133-9.9A.1.3-001" "REQ-38133-9.9A.1.3-002" "REQ-38133-9.9A.1.3-003"]
def redCapReceptionInPpw (t : PpwType) : Reception := receptionInPpw t

@[req "REQ-38133-9.9A.1.3-004" "REQ-38133-9.9A.1.3-005"]
def redCapMayReceivePrsInstead (symbolsBeforeNotice n2 : Nat) : Bool :=
  mayReceivePrsInstead symbolsBeforeNotice n2

/-- UE Rx-Tx measurement without gaps applies under the stated conditions. -/
@[req "REQ-38133-9.9C.1.2-001"]
def ntnAppliesWithoutGaps (conditionsMet : Bool) : Bool := conditionsMet

end FiveGLean.TS38133.PositioningVariants
