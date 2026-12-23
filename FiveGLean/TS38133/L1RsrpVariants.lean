/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.L1Rsrp

/-!
# TS 38.133 clauses 9.5A to 9.5F: L1-RSRP measurement variants

Operation with CCA (9.5A), RedCap (9.5B), satellite access (9.5C), the variant of clause 9.5D,
RedCap satellite access (9.5E) and UE sided prediction (9.5F). Rules shared by several
variants are linked in groups of at most four.
-/

namespace FiveGLean.TS38133.L1RsrpVariants

open L1Rsrp

@[req "REQ-38133-9.5A.1-001" "REQ-38133-9.5B.1-001"
  "REQ-38133-9.5C.1-001" "REQ-38133-9.5D.1-001"]
def measuresConfigured (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.5A.1-002" "REQ-38133-9.5B.1-002"
  "REQ-38133-9.5C.1-002" "REQ-38133-9.5D.1-002"]
def measuresInActiveBwp (bs bl rs rl : Nat) : Bool :=
  withinActiveBwp bs bl rs rl

@[req "REQ-38133-9.5A.1-003" "REQ-38133-9.5B.1-003"
  "REQ-38133-9.5C.1-003" "REQ-38133-9.5D.1-003"]
def measuresAll (r : Resources) : List Nat :=
  toMeasure r

@[req "REQ-38133-9.5A.1-004" "REQ-38133-9.5B.1-004"
  "REQ-38133-9.5C.1-004" "REQ-38133-9.5D.1-004"]
def reportKinds : List String :=
  reportTypes

@[req "REQ-38133-9.5A.2-001" "REQ-38133-9.5A.2-002"
  "REQ-38133-9.5A.2-003" "REQ-38133-9.5B.2-001"]
def ssbOk1 (m : Measurable) : Bool :=
  ssbMeasurable m

@[req "REQ-38133-9.5C.1-005" "REQ-38133-9.5C.1-006"
  "REQ-38133-9.5C.1-007" "REQ-38133-9.5D.2-001"]
def ssbOk2 (m : Measurable) : Bool :=
  ssbMeasurable m

@[req "REQ-38133-9.5D.2-002" "REQ-38133-9.5D.2-003"
  "REQ-38133-9.5E.2-001"]
def ssbOk3 (m : Measurable) : Bool :=
  ssbMeasurable m

@[req "REQ-38133-9.5B.2-002" "REQ-38133-9.5C.1-008"
  "REQ-38133-9.5C.1-009" "REQ-38133-9.5C.1-010"]
def csiOk1 (m : Measurable) : Bool :=
  csiRsMeasurable m

@[req "REQ-38133-9.5D.2-004" "REQ-38133-9.5D.2-005"
  "REQ-38133-9.5D.2-006" "REQ-38133-9.5E.2-002"]
def csiOk2 (m : Measurable) : Bool :=
  csiRsMeasurable m

@[req "REQ-38133-9.5A.2-004" "REQ-38133-9.5B.2-003"
  "REQ-38133-9.5C.1-011" "REQ-38133-9.5D.2-007"]
def pairOk1 (csiRs ssb : Measurable) : Bool :=
  pairMeasurable csiRs ssb

@[req "REQ-38133-9.5E.2-003"]
def pairOk2 (csiRs ssb : Measurable) : Bool :=
  pairMeasurable csiRs ssb

@[req "REQ-38133-9.5A.3-001" "REQ-38133-9.5B.3-001"
  "REQ-38133-9.5C.3-001" "REQ-38133-9.5D.3-001"]
def reportsActiveOnly1 (activeBwp : Bool) : Bool :=
  activeBwp

@[req "REQ-38133-9.5E.3-001" "REQ-38133-9.5A.3.1-002"
  "REQ-38133-9.5B.3.1-003" "REQ-38133-9.5C.3.1-002"]
def reportsActiveOnly2 (activeBwp : Bool) : Bool :=
  activeBwp

@[req "REQ-38133-9.5D.3.1-002" "REQ-38133-9.5E.3.1-003"]
def reportsActiveOnly3 (activeBwp : Bool) : Bool :=
  activeBwp

@[req "REQ-38133-9.5A.3-002" "REQ-38133-9.5B.3-002"
  "REQ-38133-9.5C.3-002" "REQ-38133-9.5D.3-002"]
def value1 (dbm : Int) : Int :=
  reportedDbm dbm

@[req "REQ-38133-9.5E.3-002"]
def value2 (dbm : Int) : Int :=
  reportedDbm dbm

@[req "REQ-38133-9.5A.3-003" "REQ-38133-9.5B.3-003"
  "REQ-38133-9.5C.3-003" "REQ-38133-9.5D.3-003"]
def differential1 (n : Nat) (groupBased : Bool) : Bool :=
  differentialReporting n groupBased false

@[req "REQ-38133-9.5E.3-003"]
def differential2 (n : Nat) (groupBased : Bool) : Bool :=
  differentialReporting n groupBased false

@[req "REQ-38133-9.5A.3.1-003" "REQ-38133-9.5B.3.1-004"
  "REQ-38133-9.5C.3.1-003" "REQ-38133-9.5D.3.1-003"]
def periodicityClauses1 : String :=
  periodicityClause

@[req "REQ-38133-9.5E.3.1-004" "REQ-38133-9.5A.3.2-004"
  "REQ-38133-9.5B.3.2-005" "REQ-38133-9.5C.3.2-004"]
def periodicityClauses2 : String :=
  periodicityClause

@[req "REQ-38133-9.5D.3.2-004" "REQ-38133-9.5E.3.2-005"]
def periodicityClauses3 : String :=
  periodicityClause

@[req "REQ-38133-9.5A.3.2-002" "REQ-38133-9.5B.3.2-003"
  "REQ-38133-9.5C.3.2-002" "REQ-38133-9.5D.3.2-002"]
def onPusch1 (dci : Bool) : Bool :=
  semiPersistentOnPusch dci

@[req "REQ-38133-9.5E.3.2-003"]
def onPusch2 (dci : Bool) : Bool :=
  semiPersistentOnPusch dci

@[req "REQ-38133-9.5A.3.2-003" "REQ-38133-9.5B.3.2-004"
  "REQ-38133-9.5C.3.2-003" "REQ-38133-9.5D.3.2-003"]
def onPucch1 (activation : Bool) : Bool :=
  semiPersistentOnPucch activation

@[req "REQ-38133-9.5E.3.2-004"]
def onPucch2 (activation : Bool) : Bool :=
  semiPersistentOnPucch activation

@[req "REQ-38133-9.5A.3.3-002" "REQ-38133-9.5B.3.3-003"
  "REQ-38133-9.5C.3.3-002" "REQ-38133-9.5D.3.3-002"]
def aperiodicOnTrigger1 (dci : Bool) : Bool :=
  sendsAperiodic dci

@[req "REQ-38133-9.5E.3.3-003"]
def aperiodicOnTrigger2 (dci : Bool) : Bool :=
  sendsAperiodic dci

@[req "REQ-38133-9.5A.3.3-003" "REQ-38133-9.5B.3.3-004"
  "REQ-38133-9.5C.3.3-003" "REQ-38133-9.5D.3.3-003"]
def aperiodicClause1 : String :=
  aperiodicTimingClause

@[req "REQ-38133-9.5E.3.3-004"]
def aperiodicClause2 : String :=
  aperiodicTimingClause

@[req "REQ-38133-9.5A.3.1-001" "REQ-38133-9.5A.3.2-001"
  "REQ-38133-9.5A.3.3-001"]
def ccaReportClauses : List String :=
  ["10.1.19", "10.1.20"]

@[req "REQ-38133-9.5B.3.1-001" "REQ-38133-9.5B.3.2-001"
  "REQ-38133-9.5B.3.3-001"]
def redCap1RxReportClauses : List String :=
  ["10.1A.14"]

@[req "REQ-38133-9.5B.3.1-002" "REQ-38133-9.5B.3.2-002"
  "REQ-38133-9.5B.3.3-002"]
def redCap2RxReportClauses : List String :=
  ["10.1.19", "10.1.20"]

@[req "REQ-38133-9.5C.3.1-001" "REQ-38133-9.5C.3.2-001"
  "REQ-38133-9.5C.3.3-001"]
def ntnReportClauses : List String :=
  ["10.1.19C"]

@[req "REQ-38133-9.5D.3.1-001" "REQ-38133-9.5D.3.2-001"
  "REQ-38133-9.5D.3.3-001"]
def nineDReportClauses : List String :=
  ["10.1.19"]

@[req "REQ-38133-9.5E.3.1-001" "REQ-38133-9.5E.3.1-002"
  "REQ-38133-9.5E.3.2-001" "REQ-38133-9.5E.3.2-002"]
def ntnRedCapReportClauses1 : List String :=
  ["10.1.19F"]

@[req "REQ-38133-9.5E.3.3-001" "REQ-38133-9.5E.3.3-002"]
def ntnRedCapReportClauses2 : List String :=
  ["10.1.19F"]

@[req "REQ-38133-9.5B.4.1-001" "REQ-38133-9.5C.4.1-001"
  "REQ-38133-9.5C.7.1-001" "REQ-38133-9.5D.4.1-001"]
def ssbResourceReport (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.5B.4.2-001" "REQ-38133-9.5C.4.1-002"
  "REQ-38133-9.5C.7.2-001" "REQ-38133-9.5D.4.2-001"]
def csiResourceReport (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.5A.5.1-001" "REQ-38133-9.5A.5.1-002"
  "REQ-38133-9.5B.5.1-001" "REQ-38133-9.5B.5.1-002"]
def ssbNoRestriction1 (sameScs simultaneousRx : Bool) : Bool :=
  ssbUnrestricted sameScs simultaneousRx

@[req "REQ-38133-9.5C.5.1-001" "REQ-38133-9.5C.5.1-002"
  "REQ-38133-9.5C.8.1-001" "REQ-38133-9.5C.8.1-002"]
def ssbNoRestriction2 (sameScs simultaneousRx : Bool) : Bool :=
  ssbUnrestricted sameScs simultaneousRx

@[req "REQ-38133-9.5D.5.1-001" "REQ-38133-9.5D.5.1-002"]
def ssbNoRestriction3 (sameScs simultaneousRx : Bool) : Bool :=
  ssbUnrestricted sameScs simultaneousRx

@[req "REQ-38133-9.5B.5.2-001" "REQ-38133-9.5B.5.2-002"
  "REQ-38133-9.5B.5.2-003" "REQ-38133-9.5C.5.2-001"]
def csiRestricted1 (sameScs simultaneousRx : Bool) : Bool :=
  csiRsRestricted sameScs simultaneousRx

@[req "REQ-38133-9.5C.5.2-002" "REQ-38133-9.5C.5.2-003"
  "REQ-38133-9.5C.8.2-001" "REQ-38133-9.5C.8.2-002"]
def csiRestricted2 (sameScs simultaneousRx : Bool) : Bool :=
  csiRsRestricted sameScs simultaneousRx

@[req "REQ-38133-9.5C.8.2-003" "REQ-38133-9.5D.5.2-001"
  "REQ-38133-9.5D.5.2-002" "REQ-38133-9.5D.5.2-003"]
def csiRestricted3 (sameScs simultaneousRx : Bool) : Bool :=
  csiRsRestricted sameScs simultaneousRx

@[req "REQ-38133-9.5B.5.2-004" "REQ-38133-9.5C.5.2-004"
  "REQ-38133-9.5C.8.2-004" "REQ-38133-9.5D.5.2-004"]
def csiRequirementDefined (restricted : Bool) : Bool :=
  requirementDefined restricted

@[req "REQ-38133-9.5B.5.2-005" "REQ-38133-9.5C.5.2-005"
  "REQ-38133-9.5C.8.2-005" "REQ-38133-9.5D.5.2-005"]
def csiWithCsi (sameSymbol fdm : Bool) : Bool :=
  csiRsRestrictedWithCsiRs sameSymbol fdm

@[req "REQ-38133-9.5A.6.3B-001" "REQ-38133-9.5B.6.3-001"]
def type0PdcchAndPdsch (pattern : Nat) : Bool :=
  receivesPdcchAndPdsch pattern

@[req "REQ-38133-9.5A.6.3B-002" "REQ-38133-9.5B.6.3-002"]
def type0PdschOnly (pattern : Nat) : Bool :=
  receivesPdschOnly pattern

/-! ## Specific rules -/

/-- With UL LBT failure an activation is not applied, a deactivation is, at the originally
scheduled time. -/
@[req "REQ-38133-9.5A.3.2-005" "REQ-38133-9.5A.3.2-006"]
def appliesMacCe (deactivation harqAckSent : Bool) : Bool := deactivation || harqAckSent

/-- `RSRP_0`, meaning not valid, when `L1 > L1max`. -/
@[req "REQ-38133-9.5A.4.1-001"]
def ccaReport (l1 l1Max : Nat) (rsrpDbm : Int) : Option Int :=
  if l1Max < l1 then none else some (reportedDbm rsrpDbm)

@[req "REQ-38133-9.5E.4.1-001" "REQ-38133-9.5E.5-001" "REQ-38133-9.5E.6.2-001"]
def ntnRedCapInherited : List String := ["9.5C.4.1", "9.5C.5", "9.5E.6.1"]

/-- For HD-FDD, CSI-RS must not collide with UL under semi-static UL priority or with PRACH. -/
@[req "REQ-38133-9.5E.4.2-001" "REQ-38133-9.5E.4.2-002" "REQ-38133-9.5E.4.2-003"
  "REQ-38133-9.5E.4.2-004"]
def csiRequirementsApply (hdFdd collidesUlPriority collidesPrach : Bool) : Bool :=
  !hdFdd || (!collidesUlPriority && !collidesPrach)

/-! ## UE sided prediction (clause 9.5F) -/

/-- The quantity decides what is predicted; `timeInstances` counts the predicted instants. -/
@[req "REQ-38133-9.5F.1-001" "REQ-38133-9.5F.1-002" "REQ-38133-9.5F.1-003"
  "REQ-38133-9.5F.1-004"]
def predictedInstances (configured : Option Nat) : Nat := configured.getD 1

@[req "REQ-38133-9.5F.1-005"]
def predictionWithinBwp (bs bl rs rl : Nat) : Bool := withinActiveBwp bs bl rs rl

@[req "REQ-38133-9.5F.1-006"]
def predictionMeasuresAll (r : Resources) : List Nat := toMeasure r

@[req "REQ-38133-9.5F.1-007"]
def predictionQuantities : List String :=
  ["p-cri-r19", "p-cri-RSRP-r19", "p-ssb-index-r19", "p-ssb-index-RSRP-r19"]

@[req "REQ-38133-9.5F.2-001" "REQ-38133-9.5F.2-002" "REQ-38133-9.5F.2-003"]
def predictionSsbOk (m : Measurable) : Bool := ssbMeasurable m

@[req "REQ-38133-9.5F.2-004" "REQ-38133-9.5F.2-005" "REQ-38133-9.5F.2-006"]
def predictionCsiOk (m : Measurable) : Bool := csiRsMeasurable m

@[req "REQ-38133-9.5F.2-007"]
def predictionPairOk (csiRs ssb : Measurable) : Bool := pairMeasurable csiRs ssb

@[req "REQ-38133-9.5F.3-001" "REQ-38133-9.5F.3-002"]
def predictionReportAllowed (activeBwp : Bool) : Bool := activeBwp

@[req "REQ-38133-9.5F.3-003"]
def predictionValue (dbm : Int) : Int := reportedDbm dbm

@[req "REQ-38133-9.5F.3-004"]
def predictionDifferential (timeInstances nrofPredictedRs : Nat) : Bool :=
  timeInstances == 1 && decide (1 < nrofPredictedRs)

@[req "REQ-38133-9.5F.3.1-001" "REQ-38133-9.5F.3.2-001" "REQ-38133-9.5F.3.3-001"]
def predictionReportClauses : List String := ["10.1.20"]

@[req "REQ-38133-9.5F.3.1-002"]
def predictionPeriodicAllowed (activeBwp : Bool) : Bool := activeBwp

@[req "REQ-38133-9.5F.3.1-003" "REQ-38133-9.5F.3.2-004"]
def predictionPeriodicity : String := periodicityClause

@[req "REQ-38133-9.5F.3.2-002"]
def predictionOnPusch (dci : Bool) : Bool := semiPersistentOnPusch dci

@[req "REQ-38133-9.5F.3.2-003"]
def predictionOnPucch (activation : Bool) : Bool := semiPersistentOnPucch activation

@[req "REQ-38133-9.5F.3.3-002"]
def predictionAperiodic (dci : Bool) : Bool := sendsAperiodic dci

@[req "REQ-38133-9.5F.3.3-003"]
def predictionAperiodicClause : String := aperiodicTimingClause

@[req "REQ-38133-9.5F.4.1-001" "REQ-38133-9.5F.4.2-001"]
def predictionMeasured (configured : Bool) : Bool := configured

end FiveGLean.TS38133.L1RsrpVariants
