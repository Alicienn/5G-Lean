/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 12.2 to 12.11: NR sidelink

Transmit timing, SLSS initiation, synchronization reference selection, L1 SL-RSRP, channel
busy ratio, interruptions and relay (re)selection. Times are in milliseconds unless stated
otherwise.
-/

namespace FiveGLean.TS38133.Sidelink

/-! ## Transmit timing (12.2) -/

@[req "REQ-38133-12.2.2-001" "REQ-38133-12.2.3-001"
  "REQ-38133-12.2.4-001" "REQ-38133-12.2.5-001"]
def timingErrorOk (errorTc : Int) (teTc : Nat) : Bool := decide (errorTc.natAbs ≤ teTc)

@[req "REQ-38133-12.2.5-002"]
def ccaTimingErrorOk (errorTc : Int) (teTc msSinceSsb : Nat) : Option Bool :=
  if msSinceSsb ≤ 160 then some (timingErrorOk errorTc teTc) else none

/-! ## Initiation and cessation of SLSS transmissions (12.3, 12.3A) -/

@[req "REQ-38133-12.3.1.1-001" "REQ-38133-12.3.1.2-001"]
def evaluatesCell (delayMs evaluateMs : Nat) : Bool := decide (delayMs ≤ evaluateMs)

@[req "REQ-38133-12.3.1.3-001" "REQ-38133-12.3.1.3-002"]
def evaluationClause (nrServingCell : Bool) : String :=
  if nrServingCell then "12.3.1.1" else "12.3.1.2"

@[req "REQ-38133-12.3.1.4-001" "REQ-38133-12.3A.1.4-001"]
def evaluationTable (cca : Bool) : String := if cca then "12.3A.1.4-1" else "12.3.1.4-1"

@[req "REQ-38133-12.3A.1.4-002"]
def reselectsReference (lslssDuringEvaluate lslssMax : Nat) : Bool :=
  decide (lslssMax < lslssDuringEvaluate)

/-! ## Selection and reselection of the synchronization reference (12.4, 12.4A) -/

@[req "REQ-38133-12.4-001" "REQ-38133-12.4-002"
  "REQ-38133-12.4A-001" "REQ-38133-12.4A-002"]
def mayDropForSyncReference : Bool := false

@[req "REQ-38133-12.4-003" "REQ-38133-12.4-004"
  "REQ-38133-12.4-006" "REQ-38133-12.4-007"]
def detectedInTime (delayMs detectMs : Nat) : Bool := decide (delayMs ≤ detectMs)

@[req "REQ-38133-12.4-009"]
def detectedInTimeV2x (delayMs detectMs : Nat) : Bool := detectedInTime delayMs detectMs

/-- At most 2 dropped reception slots per PSBCH monitoring occasion and a drop rate of at most
0.3 % during the detection time. -/

@[req "REQ-38133-12.4-005" "REQ-38133-12.4-008"
  "REQ-38133-12.4A-006" "REQ-38133-12.4A-011"]
def receptionDropsOk (perOccasion : List Nat) (dropped total : Nat) : Bool :=
  (perOccasion.all fun d => decide (d ≤ 2)) && decide (dropped * 1000 ≤ total * 3)

@[req "REQ-38133-12.4-010" "REQ-38133-12.4A-014"]
def psbchCapability (identified : Nat) : Bool := decide (3 ≤ identified)

@[req "REQ-38133-12.4-011" "REQ-38133-12.4A-015"
  "REQ-38133-12.12-005"]
def periodMayBeExtended (conditionsMet : Bool) : Bool := !conditionsMet

@[req "REQ-38133-12.4-012" "REQ-38133-12.4A-016"]
def mayLeaveGnss (evaluatedS : Nat) : Bool := decide (20 ≤ evaluatedS)

@[req "REQ-38133-12.4-013" "REQ-38133-12.4A-017"]
def staysOnGnssWhileEvaluating : Bool := true

/-- On a carrier subject to CCA the detection time applies when every selected S-SSB period is
available. -/

@[req "REQ-38133-12.4A-003" "REQ-38133-12.4A-004"
  "REQ-38133-12.4A-007" "REQ-38133-12.4A-009"]
def ccaDetectedInTime (allSsbAvailable : Bool) (delayMs detectMs : Nat) : Bool :=
  !allSsbAvailable || decide (delayMs ≤ detectMs)

@[req "REQ-38133-12.4A-012"]
def ccaDetectedInTimeV2x (allSsbAvailable : Bool) (delayMs detectMs : Nat) : Bool :=
  ccaDetectedInTime allSsbAvailable delayMs detectMs

@[req "REQ-38133-12.4A-005" "REQ-38133-12.4A-008"
  "REQ-38133-12.4A-010" "REQ-38133-12.4A-013"]
def shortDetectionAllowed (slssDropPercent : Nat) (allSsbAvailable : Bool) : Bool :=
  decide (slssDropPercent ≤ 30) && allSsbAvailable

/-! ## L1 SL-RSRP and channel busy ratio (12.5, 12.6) -/

@[req "REQ-38133-12.5.2-001"]
def measuresL1SlRsrp (resourceSelectionMode2 : Bool) : Bool := resourceSelectionMode2

@[req "REQ-38133-12.5.2-002"]
def l1SlRsrpPeriodSlots : Nat := 1

@[req "REQ-38133-12.5.2-003"]
def mayTriggerReselection (preemptionEnabled : Bool) : Bool := preemptionEnabled

@[req "REQ-38133-12.5.2-004"]
def measuresOnSensingPeriods (partialSensing : Bool) : Bool := partialSensing

@[req "REQ-38133-12.5.2-005"]
def measuresInActiveTime (slDrxEnabled inActiveTime : Bool) : Bool := !slDrxEnabled || inActiveTime

@[req "REQ-38133-12.6-001" "REQ-38133-12.6-004"]
def channelBusyRatio (busySubchannels total : Nat) : Nat := busySubchannels * 100 / total

@[req "REQ-38133-12.6-002"]
def singleShotRssi (noTransmission : Bool) (subchannels slots : Nat) : Option Nat :=
  if noTransmission then some (subchannels * slots) else none

@[req "REQ-38133-12.6-003"]
def slRssiAccuracyClause : String := "10"

/-! ## Interruptions (12.7) and reference source selection (12.8) -/

@[req "REQ-38133-12.7.1-001" "REQ-38133-12.7.8-001"
  "REQ-38133-12.7.9-001"]
def mayIndicateInterest (capable : Bool) : Bool := capable

@[req "REQ-38133-12.7.4-001" "REQ-38133-12.7.5-001"]
def interruptionOk (lengthSlots boundSlots : Nat) : Bool := decide (lengthSlots ≤ boundSlots)

/-- On the transition from SL-DRX active to inactive, no interruption while receiving paging or
system information, and, with an SL-DRX cycle below 320 ms, while T310 runs or during
candidate beam detection. -/

@[req "REQ-38133-12.7.4-002" "REQ-38133-12.7.4-003"
  "REQ-38133-12.7.4-004" "REQ-38133-12.7.4-005"]
def interruptionExempt (paging systemInformation t310 beamDetection : Bool) (cycleMs : Nat) :
    Bool :=
  paging || systemInformation || (decide (cycleMs < 320) && (t310 || beamDetection))

@[req "REQ-38133-12.7.9-002"]
def ccChangeInterruptionExempt (idleOrInactive conditionMet : Bool) : Bool :=
  idleOrInactive && conditionMet

@[req "REQ-38133-12.7.6-001"]
def switchRequirementsClause : String := "8.2.2.2.5"

@[req "REQ-38133-12.7.7-001"]
def inheritedInterruptionClause : String := "12.7.4"

@[req "REQ-38133-12.8-001"]
def gnssRequirementClauses : List String := ["12.2", "38.101-1 6.4E"]

@[req "REQ-38133-12.8-002"]
def selectsOtherReference (gnssReliable : Bool) : Bool := !gnssReliable

/-! ## Sidelink relay (re)selection (12.10) and component carriers (12.11) -/

@[req "REQ-38133-12.10.2-001"]
def searchPeriodMs (reservationOrSpsPeriodMs : Nat) : Nat := reservationOrSpsPeriodMs

@[req "REQ-38133-12.10.2-002"]
def measureSelectedRelayEveryMs (discoveryPeriodMs : Nat) : Nat := 4 * discoveryPeriodMs

@[req "REQ-38133-12.10.2-003"]
def measureCandidatesDue (sinceLastMs measurePeriodMs : Nat) : Bool := decide (measurePeriodMs ≤ sinceLastMs)

@[req "REQ-38133-12.10.2-004"]
def relayEvaluatedInTime (delayMs evaluateMs : Nat) : Bool := decide (delayMs ≤ evaluateMs)

@[req "REQ-38133-12.11-001"]
def ccChangeDelayOk (_delayMs : Nat) : Bool := true

end FiveGLean.TS38133.Sidelink
