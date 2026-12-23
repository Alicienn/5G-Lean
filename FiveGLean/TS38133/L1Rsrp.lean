/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.133 clause 9.5: L1-RSRP measurements

Measurable resources, reporting (range, periodic, semi-persistent, aperiodic and event
triggered), measurement periods and scheduling restrictions.
-/

namespace FiveGLean.TS38133.L1Rsrp

/-! ## General (clause 9.5.1) -/

structure Resources where
  csiRs : List Nat
  ssb : List Nat

/-- All configured resources of both kinds are measured. -/
@[req "REQ-38133-9.5.1-001" "REQ-38133-9.5.1-004"]
def toMeasure (r : Resources) : List Nat := r.csiRs ++ r.ssb

@[req "REQ-38133-9.5.1-002"]
def withinActiveBwp (bwpStart bwpLength resourceStart resourceLength : Nat) : Bool :=
  decide (bwpStart ≤ resourceStart ∧ resourceStart + resourceLength ≤ bwpStart + bwpLength)

/-- SSBs outside the active BWP are measured when inside the UE specific channel bandwidth
and the UE supports operation without interruption. -/
@[req "REQ-38133-9.5.1-003" "REQ-38133-9.5.1-005"]
def measuresOutsideBwp (supportsBwpOperation ssbInUeCbw : Bool) : Bool :=
  supportsBwpOperation && ssbInUeCbw

/-- The number of resources, other PCI cells included, is limited by the capability. -/
def resourcesWithinCapability (serving otherPci capability : Nat) : Bool :=
  decide (serving + otherPci ≤ capability)

@[req "REQ-38133-9.5.1-006"]
def reportTypes : List String := ["periodic", "semiPersistent", "aperiodic"]

/-- With on-demand SSB indicated. -/
@[req "REQ-38133-9.5.1-007" "REQ-38133-9.5.1-008"]
def measuresOdSsb (supportsOdSsb indicated withoutFirstSsb conditionsMet : Bool) : Bool :=
  supportsOdSsb && indicated && (withoutFirstSsb || conditionsMet)

/-- The conditions that let an OD-SSB and an existing SSB be treated as one. -/
structure SsbPair where
  sameCellId : Bool
  sameFrequency : Bool
  sameScs : Bool
  samePower : Bool
  qclWhenSameIndex : Bool

@[req "REQ-38133-9.5.1-009" "REQ-38133-9.5.1-010" "REQ-38133-9.5.1-011" "REQ-38133-9.5.1-012"]
def sameSsb (p : SsbPair) : Bool :=
  p.sameCellId && p.sameFrequency && p.sameScs && p.samePower && p.qclWhenSameIndex

@[req "REQ-38133-9.5.1-013"]
def qclProperties : List String :=
  ["dopplerShift", "dopplerSpread", "averageGain", "averageDelay", "delaySpread", "spatialRx"]

/-! ## Measurable resources (clause 9.5.2) -/

structure Measurable where
  sideConditions : Bool
  rpAndEsIot : Bool

@[req "REQ-38133-9.5.2-001" "REQ-38133-9.5.2-002" "REQ-38133-9.5.2-003"]
def ssbMeasurable (m : Measurable) : Bool := m.sideConditions && m.rpAndEsIot

@[req "REQ-38133-9.5.2-004" "REQ-38133-9.5.2-005" "REQ-38133-9.5.2-006"]
def csiRsMeasurable (m : Measurable) : Bool := m.sideConditions && m.rpAndEsIot

@[req "REQ-38133-9.5.2-007"]
def pairMeasurable (csiRs ssb : Measurable) : Bool := csiRsMeasurable csiRs && ssbMeasurable ssb

/-! ## Reporting (clause 9.5.3) -/

@[req "REQ-38133-9.5.3-001" "REQ-38133-9.5.3.1-002"]
def mayReport (activeBwp supportsBwpOperation ssbInUeCbw : Bool) : Bool :=
  activeBwp || measuresOutsideBwp supportsBwpOperation ssbInUeCbw

/-- 7 bits, -140 to -44 dBm in 1 dB steps. -/
@[req "REQ-38133-9.5.3-002"]
def reportedDbm (dbm : Int) : Int := max (-140) (min dbm (-44))

theorem reportedDbm_range (d : Int) : -140 ≤ reportedDbm d ∧ reportedDbm d ≤ -44 := by
  unfold reportedDbm
  omega

example : ((-44 : Int) - (-140)).toNat + 1 ≤ 2 ^ 7 := by decide

/-- Differential reporting when more than one resource or group based reporting. -/
@[req "REQ-38133-9.5.3-003"]
def differentialReporting (nrofReportedRs : Nat) (groupBased groupBasedR17 : Bool) : Bool :=
  decide (1 < nrofReportedRs) || groupBased || groupBasedR17

@[req "REQ-38133-9.5.3.1-001" "REQ-38133-9.5.3.2-001" "REQ-38133-9.5.3.3-001"
  "REQ-38133-9.5.3.4-001"]
def reportClauses : List String := ["10.1.19", "10.1.20"]

@[req "REQ-38133-9.5.3.1-003" "REQ-38133-9.5.3.2-004"]
def periodicityClause : String := "38.214 5.2.1.4"

@[req "REQ-38133-9.5.3.2-002"]
def semiPersistentOnPusch (dciReceived : Bool) : Bool := dciReceived

@[req "REQ-38133-9.5.3.2-003"]
def semiPersistentOnPucch (activationCommand : Bool) : Bool := activationCommand

@[req "REQ-38133-9.5.3.3-002"]
def sendsAperiodic (dciTrigger : Bool) : Bool := dciTrigger

@[req "REQ-38133-9.5.3.3-003"]
def aperiodicTimingClause : String := "38.214 6.1.2.1"

@[req "REQ-38133-9.5.3.4-002"]
def sendsEventReport (criterionFulfilled : Bool) : Bool := criterionFulfilled

/-- `T_L1-meas_basic + T_first_UL_channel`. -/
@[req "REQ-38133-9.5.3.4-003"]
def eventDelayBound (basicMs firstUlMs : Nat) : Nat := basicMs + firstUlMs

inductive EventType where
  | event1
  | event2
  | event7

/-- Which measurement periods each event type uses. -/
@[req "REQ-38133-9.5.3.4-004" "REQ-38133-9.5.3.4-005" "REQ-38133-9.5.3.4-006"]
def eventBasis : EventType → List String
  | .event1 => ["currentBeam"]
  | .event2 => ["currentBeam", "newBeams"]
  | .event7 => ["activeTciBeams", "newBeams"]

/-- With `eventCountWindow`, `(eventInstanceCount + L) * T_basic + T_first_UL`. -/
@[req "REQ-38133-9.5.3.4-007"]
def countedEventDelayBound (instanceCount l basicMs firstUlMs : Nat) : Nat :=
  (instanceCount + l) * basicMs + firstUlMs

/-! ## Measurement periods (clause 9.5.4) -/

/-- Table 9.5.4.1-1 (FR1 SSB): `M*P` given as a fraction `mpNum / mpDen`; `K = 1.5`, or 1
with a high speed flag and `T_SSB ≤ 40 ms`. -/
def ssbPeriodFr1 (tReportMs mpNum mpDen tSsbMs : Nat) (drxMs : Option Nat) (highSpeed : Bool) :
    Nat :=
  match drxMs with
  | none => max tReportMs ((mpNum + mpDen - 1) / mpDen * tSsbMs)
  | some d =>
    if d ≤ 320 then
      let (kn, kd) := if highSpeed && decide (tSsbMs ≤ 40) then (1, 1) else (3, 2)
      max tReportMs ((kn * mpNum + kd * mpDen - 1) / (kd * mpDen) * max d tSsbMs)
    else (mpNum + mpDen - 1) / mpDen * d

theorem report_le_period_noDrx (r n m t : Nat) : r ≤ ssbPeriodFr1 r n m t none false :=
  Nat.le_max_left _ _

example : ssbPeriodFr1 40 3 1 20 none false = 60 := by decide
example : ssbPeriodFr1 40 3 1 20 (some 640) false = 1920 := by decide

@[req "REQ-38133-9.5.4.1-001" "REQ-38133-9.5.4.1-002"]
def ssbResourceSets (groupBasedR17 : Bool) : Nat := if groupBasedR17 then 2 else 1

@[req "REQ-38133-9.5.4.2-001" "REQ-38133-9.5.4.2-002"]
def csiRsResourceSets (groupBasedR17 : Bool) : Nat := if groupBasedR17 then 2 else 1

/-! ## Scheduling restrictions (clauses 9.5.5 and 9.5.6) -/

@[req "REQ-38133-9.5.5.1-001" "REQ-38133-9.5.5.1-002" "REQ-38133-9.5.5.1-003"
  "REQ-38133-9.5.5.1-004"]
def ssbUnrestricted (sameScs simultaneousRx : Bool) : Bool := sameScs || simultaneousRx

@[req "REQ-38133-9.5.5.1-005"]
def otherBandUnrestricted (independentBeamManagement : Bool) : Bool := independentBeamManagement

@[req "REQ-38133-9.5.5.2-001" "REQ-38133-9.5.5.2-002" "REQ-38133-9.5.5.2-003"]
def csiRsRestricted (sameScsAsSsb simultaneousRx : Bool) : Bool := !sameScsAsSsb && !simultaneousRx

/-- Restricted measurement takes longer and has no requirement. -/
@[req "REQ-38133-9.5.5.2-004"]
def requirementDefined (restricted : Bool) : Bool := !restricted

/-- In the same symbol as another CSI-RS for RLM, BFD, CBD or L1-RSRP the restriction
applies, otherwise none. -/
@[req "REQ-38133-9.5.5.2-005" "REQ-38133-9.5.5.2-006" "REQ-38133-9.5.5.2-007"]
def csiRsRestrictedWithCsiRs (sameSymbol fdmSupported : Bool) : Bool := sameSymbol && !fdmSupported

/-- Which QCL source a CSI-RS may share with a PDSCH scheduled in the same symbol. -/
structure CsiQcl where
  inRepetitionOnSet : Bool
  qclActiveTci : Bool
  qclDefault : Bool

def qclMatches (c : CsiQcl) : Bool := c.qclActiveTci || c.qclDefault

@[req "REQ-38133-9.5.5.2-008" "REQ-38133-9.5.5.2-009" "REQ-38133-9.5.5.2-010"
  "REQ-38133-9.5.5.2-011"]
def firstCsiEligible (a : CsiQcl) : Bool := !a.inRepetitionOnSet && qclMatches a

@[req "REQ-38133-9.5.5.2-012" "REQ-38133-9.5.5.2-013" "REQ-38133-9.5.5.2-014"
  "REQ-38133-9.5.5.2-015"]
def bothEligible (a b : CsiQcl) (tciResourcesKnown : Bool) : Bool :=
  firstCsiEligible a && firstCsiEligible b && tciResourcesKnown

@[req "REQ-38133-9.5.6.3-001"]
def receivesPdcchAndPdsch (pattern : Nat) : Bool := pattern == 3

@[req "REQ-38133-9.5.6.3-002"]
def receivesPdschOnly (pattern : Nat) : Bool := pattern == 2

/-! ## SSB type changes (clause 9.5.7) -/

@[req "REQ-38133-9.5.7-001"]
def transitionPeriod (first second : Nat) : Nat := max first second

end FiveGLean.TS38133.L1Rsrp
