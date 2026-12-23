/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.13: L1-RSRP measurements of a cell with a different PCI

Capability, measurability, reporting, event triggered reporting delays and measurement and
scheduling restrictions. Times are in milliseconds.
-/

namespace FiveGLean.TS38133.InterCellL1Rsrp

@[req "REQ-38133-9.13.1-001"]
def measuresOtherPci (configuredByNetwork : Bool) : Bool := configuredByNetwork

@[req "REQ-38133-9.13.1-002"]
def resourcesWithinCapability (otherPci serving capability : Nat) : Bool :=
  decide (otherPci + serving ≤ capability)

@[req "REQ-38133-9.13.1-003"]
def reportTypes : List String := ["periodic", "semiPersistent", "aperiodic"]

@[req "REQ-38133-9.13.2-001" "REQ-38133-9.13.2-002"
  "REQ-38133-9.13.2-003"]
def ssbMeasurable (sideConditions rpAndEsIot : Bool) : Bool := sideConditions && rpAndEsIot

@[req "REQ-38133-9.13.3-001"]
def mayReport (forActiveBwp : Bool) : Bool := forActiveBwp

/-- 1 dB steps in [-140, -44] dBm for one resource, 4-bit differential with 2 dB steps
otherwise. -/

@[req "REQ-38133-9.13.3-002" "REQ-38133-9.13.3-003"]
def usesDifferentialReporting (nrofReportedRs : Nat) (groupBasedR17 : Bool) : Bool :=
  decide (1 < nrofReportedRs) || groupBasedR17

@[req "REQ-38133-9.13.3.1-001" "REQ-38133-9.13.3.2-001"
  "REQ-38133-9.13.3.3-001" "REQ-38133-9.13.3.4-001"]
def accuracyClauses : List String := ["10.1.19", "10.1.20"]

@[req "REQ-38133-9.13.3.1-002"]
def sendsPeriodic (activeBwp : Bool) : Bool := activeBwp

@[req "REQ-38133-9.13.3.1-003" "REQ-38133-9.13.3.2-004"]
def periodicityClause : String := "38.214 5.2.1.4"

@[req "REQ-38133-9.13.3.2-002"]
def semiPersistentOnPusch (dciReceived : Bool) : Bool := dciReceived

@[req "REQ-38133-9.13.3.2-003"]
def semiPersistentOnPucch (activationCommand : Bool) : Bool := activationCommand

@[req "REQ-38133-9.13.3.3-002"]
def sendsAperiodic (dciTrigger : Bool) : Bool := dciTrigger

@[req "REQ-38133-9.13.3.3-003"]
def aperiodicTimingClause : String := "38.214 6.1.2.1"

@[req "REQ-38133-9.13.3.4-002"]
def sendsEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.13.3.4-003"]
def eventDelayBoundMs (basicMs firstUlMs : Nat) : Nat := basicMs + firstUlMs

inductive IbrEvent where
  | event1
  | event2
  | event7

@[req "REQ-38133-9.13.3.4-004" "REQ-38133-9.13.3.4-005"
  "REQ-38133-9.13.3.4-006"]
def measuredBeams : IbrEvent → List String
  | .event2 => ["current", "new"]
  | .event1 => ["current"]
  | .event7 => ["activeTciStates", "new"]

@[req "REQ-38133-9.13.3.4-007"]
def countedEventDelayBoundMs (instanceCount l basicMs firstUlMs : Nat) : Nat :=
  (instanceCount + l) * basicMs + firstUlMs

@[req "REQ-38133-9.13.4.1-001"]
def measuresKnownCell (known : Bool) : Bool := known

/-! ## Measurement restrictions (9.13.5) and scheduling restrictions (9.13.6) -/

inductive Rs where
  | ssb
  | csiRs (sameScs : Bool)

/-- In FR1 the other-PCI SSB is measured without restriction, unless the other signal is a
CSI-RS of another subcarrier spacing and the UE lacks `simultaneousRxDataSSB-DiffNumerology`. -/

@[req "REQ-38133-9.13.5.1-001" "REQ-38133-9.13.5.1-002"
  "REQ-38133-9.13.5.1-003"]
def fr1Unrestricted (other : Rs) (diffNumerology : Bool) : Bool :=
  match other with
  | .ssb => true
  | .csiRs sameScs => sameScs || diffNumerology

@[req "REQ-38133-9.13.5.1-004" "REQ-38133-9.13.5.1-005"
  "REQ-38133-9.13.5.1-006"]
def fr1UnrestrictedTwoTa (overlapping : Rs) (diffNumerology : Bool) : Bool :=
  fr1Unrestricted overlapping diffNumerology

@[req "REQ-38133-9.13.5.1-007"]
def unrestrictedAcrossFr2Bands (differentBand : Bool) : Bool := differentBand

@[req "REQ-38133-9.13.6.3-001"]
def receivesType0OnSsbSymbols (multiplexingPattern : Nat) : List String :=
  if multiplexingPattern = 3 then ["PDCCH", "PDSCH"]
  else if multiplexingPattern = 2 then ["PDSCH"]
  else []

@[req "REQ-38133-9.13.6.3-002"]
def receivesRmsiPdschOnSsbSymbols (multiplexingPattern : Nat) : Bool :=
  decide (multiplexingPattern = 2 ∨ multiplexingPattern = 3)

@[req "REQ-38133-9.13.6.5-001"]
def mayTransmit (symbolOfMeasuredSsb : Bool) : Bool := !symbolOfMeasuredSsb

end FiveGLean.TS38133.InterCellL1Rsrp
