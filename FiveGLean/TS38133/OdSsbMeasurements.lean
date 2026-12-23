/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.17: on-demand SSB based measurements

Intra-frequency cell identification and measurement, and the measurement of a deactivated
SCell with on-demand SSB. Times are in milliseconds unless stated otherwise.
-/

namespace FiveGLean.TS38133.OdSsbMeasurements

@[req "REQ-38133-9.17.2-001"]
def accuracyClause : String := "9.2.2"

@[req "REQ-38133-9.17.3-001"]
def capabilityClause : String := "9.2.3"

@[req "REQ-38133-9.17.4-001"]
def reportingClause : String := "9.2.4"

/-! ## Cell identification (9.17.5.1) -/

inductive IdentifyKind where
  | withoutIndex
  | withIndex

/-- Without the index when no SSB index has to be reported, or the neighbour is synchronous. -/

@[req "REQ-38133-9.17.5.1-001" "REQ-38133-9.17.5.1-002"]
def identifyKind (indexReported synchronous : Bool) : IdentifyKind :=
  if !indexReported || synchronous then .withoutIndex else .withIndex

@[req "REQ-38133-9.17.5.1-003"]
def newSsbOfDetectedCellKind : IdentifyKind := .withoutIndex

@[req "REQ-38133-9.17.5.1-004"]
def powerClass6SccPeriodTable (smtcMs : Nat) : String :=
  if smtcMs ≤ 40 then "9.17.5.2-4" else "9.17.5.2-2"

@[req "REQ-38133-9.17.5.2-001"]
def powerClass6SccMeasurementTable (smtcMs : Nat) : String :=
  if smtcMs ≤ 40 then "9.2.5.2-3" else "9.2.5.2-2"

/-- The DRX cycle that applies to a cell group: its own group's cycle, none without DRX. -/

@[req "REQ-38133-9.17.5.1-005" "REQ-38133-9.17.5.1-006"
  "REQ-38133-9.17.5.1-007"]
def identifyDrxCycleMs (inScg : Bool) (mcgDrxMs scgDrxMs : Option Nat) : Option Nat :=
  if inScg then scgDrxMs else mcgDrxMs

@[req "REQ-38133-9.17.5.2-002" "REQ-38133-9.17.5.2-003"
  "REQ-38133-9.17.5.2-004"]
def measurementDrxCycleMs (inScg : Bool) (mcgDrxMs scgDrxMs : Option Nat) : Option Nat :=
  identifyDrxCycleMs inScg mcgDrxMs scgDrxMs

@[req "REQ-38133-9.17.5.1-008"]
def measuredWithoutGap (ssbInActiveBwp activeBwpIsInitial : Bool) : Bool :=
  ssbInActiveBwp || activeBwpIsInitial

/-! ## Deactivated SCell (9.17.5.3) -/

@[req "REQ-38133-9.17.5.3-005"]
def processingTimeOk (ms : Nat) : Bool := ms = 2 || ms = 5

/-- The first slot after `n + (T_HARQ + 3 ms + T_processing) / slot length`. Times are in
microseconds. -/

@[req "REQ-38133-9.17.5.3-001"]
def measurementStartSlot (n harqUs processingUs slotUs : Nat) : Nat :=
  n + (harqUs + 3000 + processingUs) / slotUs

@[req "REQ-38133-9.17.5.3-002"]
def fastWindowMs (reportMs firstOdSsbMs identifyMs : Nat) : Nat :=
  min reportMs (firstOdSsbMs + identifyMs)

@[req "REQ-38133-9.17.5.3-003"]
def timeToFirstOdSsbMs (burstEndMs startMs : Nat) : Nat := burstEndMs - startMs

@[req "REQ-38133-9.17.5.3-004"]
def identifyTimeMs (newCell detectedUnder5s : Bool) (identifyMs periodMs : Nat) :
    Option Nat :=
  if newCell then some identifyMs else if detectedUnder5s then some periodMs else none

@[req "REQ-38133-9.17.5.3-006"]
def reportDurationMs (firstReportMs startMs : Nat) : Nat := firstReportMs - startMs

@[req "REQ-38133-9.17.5.3-007"]
def cssfClause : String := "9.1.5.1"

@[req "REQ-38133-9.17.5.3-008"]
def kpAppliesTo (odSsbBased deactivated : Bool) : Bool := odSsbBased && deactivated

/-- `T2` in milliseconds: `5 max(measCycleSCell, DRX cycle)` in FR1, 4 s for power classes 1
and 5 and 3 s for classes 2 to 4 in FR2. -/
def t2Ms (fr2 : Bool) (powerClass measCycleMs drxMs : Nat) : Nat :=
  if !fr2 then 5 * max measCycleMs drxMs
  else if powerClass = 1 || powerClass = 5 then 4000 else 3000

inductive SccProcedure where
  /-- Tables 9.17.5.3-1, -2 and 9.17.5.4-1 until the fast measurement window ends. -/
  | fastWindow
  /-- Tables 9.17.5.3-3 to -5, 9.17.5.4-2 and -3. -/
  | legacy

@[req "REQ-38133-9.17.5.3-009" "REQ-38133-9.17.5.3-010"]
def onReactivation (sinceDeactivationMs t2 : Nat) : SccProcedure :=
  if sinceDeactivationMs < t2 then .legacy else .fastWindow

@[req "REQ-38133-9.17.5.3-011"]
def skipsIdentification (sameQclAndFrequency detectable timingUnchanged : Bool)
    (sinceDeactivationMs : Nat) : Bool :=
  sameQclAndFrequency && detectable && timingUnchanged && decide (sinceDeactivationMs < 5000)

@[req "REQ-38133-9.17.5.3-012"]
def afterFastWindow (odSsbStillActive : Bool) : Option SccProcedure :=
  if odSsbStillActive then some .legacy else none

@[req "REQ-38133-9.17.5.3-013" "REQ-38133-9.17.5.3-014"]
def onActivation (validReportSentRecently : Bool) : SccProcedure :=
  if validReportSentRecently then .legacy else .fastWindow

@[req "REQ-38133-9.17.5.3-015"]
def outsideActivation (odSsbTransmitted : Bool) : Option SccProcedure :=
  if odSsbTransmitted then some .legacy else none

@[req "REQ-38133-9.17.5.3-016"]
def neighbourCellProcedure (_odSsbActivated : Bool) : SccProcedure := .legacy

@[req "REQ-38133-9.17.5.3-017" "REQ-38133-9.17.5.3-018"
  "REQ-38133-9.17.5.3-019"]
def deactivatedDrxCycleMs (inScg : Bool) (mcgDrxMs scgDrxMs : Option Nat) : Option Nat :=
  identifyDrxCycleMs inScg mcgDrxMs scgDrxMs

@[req "REQ-38133-9.17.5.3-020"]
def appliesToSeveralSCells (windows : List (Nat × Nat)) : Bool :=
  windows.Pairwise fun a b => a.2 ≤ b.1 || b.2 ≤ a.1

@[req "REQ-38133-9.17.5.3-021" "REQ-38133-9.17.5.3-022"]
def odSsbOccasions (overlapped : List Bool) : Nat × Nat :=
  (overlapped.length, (overlapped.filter (! ·)).length)

@[req "REQ-38133-9.17.5.4-001" "REQ-38133-9.17.5.4-002"
  "REQ-38133-9.17.5.4-003"]
def periodDrxCycleMs (inScg : Bool) (mcgDrxMs scgDrxMs : Option Nat) : Option Nat :=
  identifyDrxCycleMs inScg mcgDrxMs scgDrxMs

@[req "REQ-38133-9.17.5.5-001"]
def withoutGapCapable (odSsbInActiveBwp : Bool) : Bool := odSsbInActiveBwp

@[req "REQ-38133-9.17.5.5.2-001"]
def receivesType0OnSsbSymbols : List String := ["PDCCH", "PDSCH"]

end FiveGLean.TS38133.OdSsbMeasurements
