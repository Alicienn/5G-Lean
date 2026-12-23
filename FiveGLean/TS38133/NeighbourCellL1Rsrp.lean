/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clauses 9.14 and 9.15: L1-RSRP measurements of neighbour cells (LTM)

Intra-frequency (9.14) and inter-frequency (9.15) neighbour cells: measurability, reporting,
measurement periods and measurement and scheduling restrictions. Times are in milliseconds.
-/

namespace FiveGLean.TS38133.NeighbourCellL1Rsrp

/-! ## Intra-frequency neighbour cells (9.14) -/

@[req "REQ-38133-9.14.1-001"]
def measuresNeighbourCell (ltmResourcesConfigured : Bool) : Bool := ltmResourcesConfigured

@[req "REQ-38133-9.14.1-002"]
def exceedsCapability (configured capability : Nat) : Bool := decide (capability < configured)

@[req "REQ-38133-9.14.1-003" "REQ-38133-9.14.7.5-003"
  "REQ-38133-9.15.1-005"]
def reportTypes : List String := ["periodic", "semiPersistent", "aperiodic"]

@[req "REQ-38133-9.14.2-001" "REQ-38133-9.14.2-002"
  "REQ-38133-9.14.2-003" "REQ-38133-9.15.2-001"]
def ssbMeasurable (sideConditions rpAndEsIot : Bool) : Bool := sideConditions && rpAndEsIot

@[req "REQ-38133-9.15.2-002" "REQ-38133-9.15.2-003"]
def interSsbMeasurable (sideConditions rpAndEsIot : Bool) : Bool := ssbMeasurable sideConditions rpAndEsIot

/-- Differential reporting as soon as more than one resource per cell or more than one cell is
reported; otherwise 7 bits with 1 dB steps over [-140, -44] dBm. -/

@[req "REQ-38133-9.14.3-001" "REQ-38133-9.14.3-002"
  "REQ-38133-9.14.7.5-004" "REQ-38133-9.14.7.5-005"]
def usesDifferentialReporting (rsPerCell cells : Nat) : Bool :=
  decide (1 < rsPerCell) || decide (1 < cells)

@[req "REQ-38133-9.15.3-002" "REQ-38133-9.15.3-003"]
def interUsesDifferentialReporting (rsPerCell cells : Nat) : Bool :=
  usesDifferentialReporting rsPerCell cells

@[req "REQ-38133-9.15.3-001"]
def sendsInterReport (configuredForInterFreqL1 : Bool) : Bool := configuredForInterFreqL1

@[req "REQ-38133-9.14.3.1-001" "REQ-38133-9.14.3.2-001"
  "REQ-38133-9.14.3.3-001"]
def accuracyClauses : List String := ["10.1.19D", "10.1.20A"]

@[req "REQ-38133-9.14.3.4-001" "REQ-38133-9.14.3.5-001"]
def eventAccuracyClauses : List String := ["10.1.19", "10.1.19D", "10.1.20", "10.1.20A"]

@[req "REQ-38133-9.14.7.5-006" "REQ-38133-9.14.7.5-008"
  "REQ-38133-9.14.7.5-012"]
def csiRsAccuracyClauses : List String := ["10.1.19D.2", "10.1.20A.2"]

@[req "REQ-38133-9.14.7.5-015" "REQ-38133-9.14.7.5-017"]
def csiRsEventAccuracyClauses : List String :=
  ["10.1.19.2", "10.1.19D.2", "10.1.20.2", "10.1.20A.2"]

@[req "REQ-38133-9.15.3.1-001" "REQ-38133-9.15.3.2-001"
  "REQ-38133-9.15.3.3-001"]
def interAccuracyClauses : List String := ["10.1.19E", "10.1.20B"]

@[req "REQ-38133-9.15.3.4-001" "REQ-38133-9.15.3.5-001"]
def interEventAccuracyClauses : List String := ["10.1.19", "10.1.19E", "10.1.20", "10.1.20B"]

@[req "REQ-38133-9.14.3.1-002" "REQ-38133-9.14.3.2-004"
  "REQ-38133-9.14.7.5-007" "REQ-38133-9.14.7.5-011"]
def periodicityClause : String := "38.214 5.2.1.4"

@[req "REQ-38133-9.15.3.1-002" "REQ-38133-9.15.3.2-004"]
def interPeriodicityClause : String := periodicityClause

@[req "REQ-38133-9.14.3.2-002" "REQ-38133-9.14.7.5-009"
  "REQ-38133-9.15.3.2-002"]
def semiPersistentOnPusch (dciReceived : Bool) : Bool := dciReceived

@[req "REQ-38133-9.14.3.2-003" "REQ-38133-9.14.7.5-010"
  "REQ-38133-9.15.3.2-003"]
def semiPersistentOnPucch (activationCommand : Bool) : Bool := activationCommand

@[req "REQ-38133-9.14.3.3-002" "REQ-38133-9.14.7.5-013"
  "REQ-38133-9.15.3.3-002"]
def sendsAperiodic (dciTrigger : Bool) : Bool := dciTrigger

@[req "REQ-38133-9.14.3.3-003" "REQ-38133-9.14.7.5-014"
  "REQ-38133-9.15.3.3-003"]
def aperiodicTimingClause : String := "38.214 6.1.2.1"

@[req "REQ-38133-9.14.3.4-002" "REQ-38133-9.14.7.5-018"
  "REQ-38133-9.15.3.4-002"]
def sendsEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

@[req "REQ-38133-9.14.3.4-003" "REQ-38133-9.14.7.5-019"
  "REQ-38133-9.15.3.4-003"]
def eventDelayOk (delayMs : Nat) (cellPeriodsMs : List Nat) : Bool :=
  decide (delayMs ≤ cellPeriodsMs.foldl max 0)

@[req "REQ-38133-9.14.3.5-002" "REQ-38133-9.14.7.5-016"
  "REQ-38133-9.15.3.5-002"]
def firstReportClause (which : String) : String :=
  match which with
  | "inter" => "9.15.3.4"
  | "csiRs" => "9.14a.3.5"
  | _ => "9.14.3.4"

@[req "REQ-38133-9.14.4-001"]
def capabilityParameters : List String :=
  ["supportedMaxIntraInterFreqLayersWithoutGaps-r18", "supportedMaxNeighCellsPerFreqLayersWithoutGaps-r18",
    "supportedMaxSSB-PerFreqLayersWithoutGaps-r18", "supportedMaxCellsWithoutGapsL1-Meas-r18",
    "supportedMaxSSB-L1-Meas-r18", "supportedMaxSSB-WithinSlotL1-Meas-r18"]

@[req "REQ-38133-9.14.4-002"]
def fr2LayerIsL3Layer (l1Layer l3IntraLayer : Nat) : Bool := decide (l1Layer = l3IntraLayer)

/-- Without a known SSB index the time to acquire it is added to the measurement period. -/

@[req "REQ-38133-9.14.5.1-001" "REQ-38133-9.14.5.1-002"]
def reportedPeriodMs (deriveEnabled indexReported : Bool) (periodMs indexMs : Nat) : Nat :=
  if deriveEnabled || indexReported then periodMs else periodMs + indexMs

/-! ## Measurement and scheduling restrictions (9.14.6, 9.14.7) -/

inductive Rs where
  | ssb
  | csiRs (sameScs : Bool)

@[req "REQ-38133-9.14.6.1-001" "REQ-38133-9.14.6.1-002"
  "REQ-38133-9.14.6.1-003"]
def fr1Unrestricted (other : Rs) (diffNumerology : Bool) : Bool :=
  match other with
  | .ssb => true
  | .csiRs sameScs => sameScs || diffNumerology

@[req "REQ-38133-9.14.6.1-004"]
def unrestrictedAcrossFr2Bands (differentBand : Bool) : Bool := differentBand

@[req "REQ-38133-9.14.7.3-001"]
def receivesType0OnSsbSymbols (multiplexingPattern : Nat) : List String :=
  if multiplexingPattern = 3 then ["PDCCH", "PDSCH"]
  else if multiplexingPattern = 2 then ["PDSCH"]
  else []

@[req "REQ-38133-9.14.7.3-002"]
def receivesRmsiPdsch (multiplexingPattern : Nat) : Bool :=
  decide (multiplexingPattern = 2 ∨ multiplexingPattern = 3)

@[req "REQ-38133-9.14.7.5-001" "REQ-38133-9.14.7.5-038"]
def mayTransmit (onRestrictedSymbol : Bool) : Bool := !onRestrictedSymbol

/-! ## CSI-RS based L1-RSRP of a neighbour cell (9.14.7.5) -/

@[req "REQ-38133-9.14.7.5-002"]
def measuresCsiRs (configuredByNetwork : Bool) : Bool := configuredByNetwork

@[req "REQ-38133-9.14.7.5-020"]
def capabilityReported (reported : Bool) : Bool := reported

@[req "REQ-38133-9.14.7.5-021"]
def csiRsPeriodApplies (known : Bool) : Bool := known

@[req "REQ-38133-9.14.7.5-022"]
def relaxedRxBeamFactorEight (skipSsbCapable typeDWithL3Ssb ltmResource : Bool) : Bool :=
  skipSsbCapable && typeDWithL3Ssb && ltmResource

@[req "REQ-38133-9.14.7.5-023" "REQ-38133-9.14.7.5-024"
  "REQ-38133-9.14.7.5-025" "REQ-38133-9.14.7.5-026"]
def csiRsFr1Unrestricted (sameScs diffNumerology : Bool) : Bool := sameScs || diffNumerology

@[req "REQ-38133-9.14.7.5-027" "REQ-38133-9.14.7.5-028"]
def csiRsWithCsiRsUnrestricted : Bool := true

structure Fr2Overlap where
  relaxationSupported : Bool
  repetitionOn : Bool
  firstQclKnown : Bool
  secondQclKnown : Bool
  groupReported : Bool

@[req "REQ-38133-9.14.7.5-029" "REQ-38133-9.14.7.5-030"]
def relaxationCandidate (o : Fr2Overlap) : Bool := o.relaxationSupported && !o.repetitionOn

@[req "REQ-38133-9.14.7.5-031" "REQ-38133-9.14.7.5-032"
  "REQ-38133-9.14.7.5-033"]
def qclSourceOk (matchesActiveTci matchesDefaultQcl : Bool) : Bool :=
  matchesActiveTci || matchesDefaultQcl

@[req "REQ-38133-9.14.7.5-034" "REQ-38133-9.14.7.5-035"
  "REQ-38133-9.14.7.5-036" "REQ-38133-9.14.7.5-037"]
def fr2SimultaneousCsiRs (o : Fr2Overlap) : Bool :=
  relaxationCandidate o && o.firstQclKnown && o.secondQclKnown && o.groupReported

/-! ## Inter-frequency neighbour cells (9.15) -/

@[req "REQ-38133-9.15.1-001"]
def measuresWithGaps (supportsGapMeas gapsConfigured : Bool) : Bool :=
  supportsGapMeas && gapsConfigured

@[req "REQ-38133-9.15.1-002"]
def measuresWithoutGaps (supportsNoGap ssbsInActiveBwp : Bool) : Bool :=
  supportsNoGap && ssbsInActiveBwp

@[req "REQ-38133-9.15.1-003"]
def measuresLtmResources (withinCapability : Bool) : Bool := withinCapability

@[req "REQ-38133-9.15.1-004"]
def prioritised (hasActiveLtmTci : List Bool) : List Bool :=
  hasActiveLtmTci.filter id ++ hasActiveLtmTci.filter (! ·)

@[req "REQ-38133-9.15.4-001"]
def interCapabilityParameters : List String :=
  ["maxFreqLayersL1-Meas-r18", "maxNeighCellsPerFreqLayerL1-Meas-r18", "maxSSB-PerFreqLayerL1-Meas-r18"]

@[req "REQ-38133-9.15.5.1-001" "REQ-38133-9.15.5.1-002"]
def interReportedPeriodMs (indexKnown : Bool) (periodMs indexMs : Nat) : Nat :=
  if indexKnown then periodMs else periodMs + indexMs

@[req "REQ-38133-9.15.6.1.1-001"]
def measuresInterWithoutGaps (configured ssbInActiveBwp : Bool) : Bool :=
  configured && ssbInActiveBwp

@[req "REQ-38133-9.15.6.1.1-002" "REQ-38133-9.15.6.1.1-003"]
def noGapPeriodMs (deriveEnabled indexReported : Bool) (periodMs indexMs : Nat) : Nat :=
  reportedPeriodMs deriveEnabled indexReported periodMs indexMs

@[req "REQ-38133-9.15.6.2.1-001" "REQ-38133-9.15.6.2.1-002"
  "REQ-38133-9.15.6.2.1-003"]
def interFr1Unrestricted (other : Rs) (diffNumerology : Bool) : Bool :=
  fr1Unrestricted other diffNumerology

@[req "REQ-38133-9.15.6.2.1-004"]
def interUnrestrictedAcrossFr2Bands (differentBand : Bool) : Bool := differentBand

@[req "REQ-38133-9.15.6.3.3-001" "REQ-38133-9.15.6.3.3-002"]
def interReceivesOnSsbSymbols (multiplexingPattern : Nat) : List String × Bool :=
  (receivesType0OnSsbSymbols multiplexingPattern, receivesRmsiPdsch multiplexingPattern)

@[req "REQ-38133-9.15.6.3.5-001" "REQ-38133-9.15.6.3.5-002"]
def restrictedSymbol (measuredSsbSymbol adjacentSymbol rtdBeyondCp : Bool) : Bool :=
  measuredSsbSymbol || (rtdBeyondCp && adjacentSymbol)

end FiveGLean.TS38133.NeighbourCellL1Rsrp
