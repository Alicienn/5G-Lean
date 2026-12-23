/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.L1Rsrp

/-!
# TS 38.133 clauses 9.8 and 9.8D: L1-SINR measurements

Resource combinations, measurability, reporting, measurement rules and scheduling
restrictions; clause 9.8D restates them for its variant. Rules shared by both clauses are
linked in groups of at most four.
-/

namespace FiveGLean.TS38133.L1Sinr

/-- A CSI-RS CMR with or without a dedicated IMR, or an SSB CMR with a dedicated IMR. -/
def validCombination (csiCmr ssbCmr dedicatedImr : Bool) : Bool :=
  (csiCmr && !ssbCmr) || (ssbCmr && !csiCmr && dedicatedImr)

/-- -23 to 40 dB in 0.5 dB steps, here in half dB. -/
def reportedHalfDb (v : Int) : Int := max (-46) (min v 80)

theorem reportedHalfDb_range (v : Int) : -46 ≤ reportedHalfDb v ∧ reportedHalfDb v ≤ 80 := by
  unfold reportedHalfDb
  omega

/-! ## Rules -/

@[req "REQ-38133-9.8.1-001" "REQ-38133-9.8.1-002"
  "REQ-38133-9.8.1-003" "REQ-38133-9.8.1-004"]
def resourceCombination1 (csiCmr ssbCmr dedicatedImr : Bool) : Bool :=
  validCombination csiCmr ssbCmr dedicatedImr

@[req "REQ-38133-9.8D.1-001" "REQ-38133-9.8D.1-002"
  "REQ-38133-9.8D.1-003" "REQ-38133-9.8D.1-004"]
def resourceCombination2 (csiCmr ssbCmr dedicatedImr : Bool) : Bool :=
  validCombination csiCmr ssbCmr dedicatedImr

@[req "REQ-38133-9.8.1-007" "REQ-38133-9.8D.1-005"]
def measuresActiveBwp (bs bl rs rl : Nat) : Bool :=
  L1Rsrp.withinActiveBwp bs bl rs rl

@[req "REQ-38133-9.8.1-010" "REQ-38133-9.8D.1-006"]
def measuresAll (resources : List Nat) : List Nat :=
  resources

@[req "REQ-38133-9.8.1-012" "REQ-38133-9.8D.1-007"]
def reportKinds : List String :=
  L1Rsrp.reportTypes

@[req "REQ-38133-9.8.2-001" "REQ-38133-9.8.2-002"
  "REQ-38133-9.8.2-003" "REQ-38133-9.8D.2-001"]
def measurableCsiOnly1 (sideConditions rpAndEsIot : Bool) : Bool :=
  sideConditions && rpAndEsIot

@[req "REQ-38133-9.8D.2-002" "REQ-38133-9.8D.2-003"]
def measurableCsiOnly2 (sideConditions rpAndEsIot : Bool) : Bool :=
  sideConditions && rpAndEsIot

@[req "REQ-38133-9.8.2-004" "REQ-38133-9.8.2-006"
  "REQ-38133-9.8.2-007" "REQ-38133-9.8.2-008"]
def measurableSsbImr1 (sideConditions ssbOk imrOk : Bool) : Bool :=
  sideConditions && ssbOk && imrOk

@[req "REQ-38133-9.8D.2-004" "REQ-38133-9.8D.2-005"
  "REQ-38133-9.8D.2-006" "REQ-38133-9.8D.2-007"]
def measurableSsbImr2 (sideConditions ssbOk imrOk : Bool) : Bool :=
  sideConditions && ssbOk && imrOk

@[req "REQ-38133-9.8.2-005" "REQ-38133-9.8.2-009"
  "REQ-38133-9.8.2-010" "REQ-38133-9.8.2-011"]
def measurableCsiImr1 (sideConditions csiOk imrOk : Bool) : Bool :=
  sideConditions && csiOk && imrOk

@[req "REQ-38133-9.8D.2-008" "REQ-38133-9.8D.2-009"
  "REQ-38133-9.8D.2-010" "REQ-38133-9.8D.2-011"]
def measurableCsiImr2 (sideConditions csiOk imrOk : Bool) : Bool :=
  sideConditions && csiOk && imrOk

@[req "REQ-38133-9.8.3-002" "REQ-38133-9.8D.3-002"]
def value (halfDb : Int) : Int :=
  reportedHalfDb halfDb

@[req "REQ-38133-9.8.3-003" "REQ-38133-9.8D.3-003"]
def differential (nrofReported : Nat) (groupBased : Bool) : Bool :=
  decide (1 < nrofReported) || groupBased

@[req "REQ-38133-9.8.3.1-001" "REQ-38133-9.8.3.2-001"
  "REQ-38133-9.8.3.2-005"]
def reportClauses : List String :=
  ["10.1.27", "10.1.28"]

@[req "REQ-38133-9.8D.3.1-001" "REQ-38133-9.8D.3.2-001"
  "REQ-38133-9.8D.3.3-001"]
def atgReportClauses : List String :=
  ["10.1.27"]

@[req "REQ-38133-9.8.3.1-002" "REQ-38133-9.8.3.2-004"
  "REQ-38133-9.8D.3.1-002" "REQ-38133-9.8D.3.2-004"]
def periodicityClause : String :=
  L1Rsrp.periodicityClause

@[req "REQ-38133-9.8.3.2-002" "REQ-38133-9.8D.3.2-002"]
def onPusch (dci : Bool) : Bool :=
  dci

@[req "REQ-38133-9.8.3.2-003" "REQ-38133-9.8D.3.2-003"]
def onPucch (activation : Bool) : Bool :=
  activation

@[req "REQ-38133-9.8.3.2-006" "REQ-38133-9.8D.3.3-002"]
def aperiodicOnDci (dci : Bool) : Bool :=
  dci

@[req "REQ-38133-9.8.3.2-007" "REQ-38133-9.8D.3.3-003"]
def aperiodicClause : String :=
  L1Rsrp.periodicityClause

@[req "REQ-38133-9.8.4.1-001" "REQ-38133-9.8D.4.1-001"]
def csiCmrOnly (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.8.4.2-001" "REQ-38133-9.8.4.2-002"
  "REQ-38133-9.8D.4.2-001" "REQ-38133-9.8D.4.2-002"]
def ssbCmrImr (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.8.4.2-003" "REQ-38133-9.8D.4.2-003"]
def pCmrFromSsb (pRsrpSsb : Nat) : Nat :=
  pRsrpSsb

@[req "REQ-38133-9.8.4.2-004" "REQ-38133-9.8D.4.2-004"
  "REQ-38133-9.8.4.3-004" "REQ-38133-9.8D.4.3-004"]
def pImrFromCsiRs (pRsrpCsiRs : Nat) : Nat :=
  pRsrpCsiRs

@[req "REQ-38133-9.8.4.2-005" "REQ-38133-9.8D.4.2-005"]
def ssbCmrApplies (repetitionOff : Bool) : Bool :=
  repetitionOff

@[req "REQ-38133-9.8.4.2-006" "REQ-38133-9.8D.4.2-006"
  "REQ-38133-9.8.4.3-007" "REQ-38133-9.8D.4.3-007"]
def noRequirementWhenOverlapped (fullyOverlapped : Bool) : Bool :=
  fullyOverlapped

@[req "REQ-38133-9.8.4.3-001" "REQ-38133-9.8.4.3-002"
  "REQ-38133-9.8D.4.3-001" "REQ-38133-9.8D.4.3-002"]
def csiCmrImr (configured : Bool) : Bool :=
  configured

@[req "REQ-38133-9.8.4.3-003" "REQ-38133-9.8D.4.3-003"]
def mOne (conditionMet : Bool) : Option Nat :=
  if conditionMet then some 1 else none

@[req "REQ-38133-9.8.4.3-005" "REQ-38133-9.8D.4.3-005"]
def csiImrSameRepetition (sameRepetition : Bool) (cmr imr : Nat) : Bool :=
  sameRepetition && cmr == imr

@[req "REQ-38133-9.8.4.3-006" "REQ-38133-9.8D.4.3-006"]
def csiImCountsMatch (cmr imr : Nat) : Bool :=
  cmr == imr

@[req "REQ-38133-9.8.5.1-001" "REQ-38133-9.8.5.1-002"
  "REQ-38133-9.8D.5.1-001" "REQ-38133-9.8D.5.1-002"]
def ssbNoRestriction (sameScs simultaneousRx : Bool) : Bool :=
  L1Rsrp.ssbUnrestricted sameScs simultaneousRx

@[req "REQ-38133-9.8.5.2-001" "REQ-38133-9.8.5.2-002"
  "REQ-38133-9.8D.5.2-001" "REQ-38133-9.8D.5.2-002"]
def csiRestricted1 (sameScs simultaneousRx : Bool) : Bool :=
  L1Rsrp.csiRsRestricted sameScs simultaneousRx

@[req "REQ-38133-9.8D.5.2-003"]
def csiRestricted2 (sameScs simultaneousRx : Bool) : Bool :=
  L1Rsrp.csiRsRestricted sameScs simultaneousRx

@[req "REQ-38133-9.8.5.2-003" "REQ-38133-9.8.5.2-004"
  "REQ-38133-9.8.5.2-005" "REQ-38133-9.8D.5.2-005"]
def csiWithCsi (sameSymbol fdm : Bool) : Bool :=
  L1Rsrp.csiRsRestrictedWithCsiRs sameSymbol fdm

@[req "REQ-38133-9.8.5.2-006" "REQ-38133-9.8.5.2-007"
  "REQ-38133-9.8.5.2-008" "REQ-38133-9.8.5.2-009"]
def csiQclFirst (inRepetitionOn qclMatches : Bool) : Bool :=
  !inRepetitionOn && qclMatches

@[req "REQ-38133-9.8.5.2-010" "REQ-38133-9.8.5.2-011"
  "REQ-38133-9.8.5.2-012" "REQ-38133-9.8.5.2-013"]
def csiQclSecond (first secondQclMatches tciKnown : Bool) : Bool :=
  first && secondQclMatches && tciKnown

@[req "REQ-38133-9.8.5.3-001" "REQ-38133-9.8.5.3-002"
  "REQ-38133-9.8D.5.3-001"]
def csiImUnrestricted (_fr1 : Bool) : Bool :=
  true

/-! ## Specific rules of clause 9.8 -/

@[req "REQ-38133-9.8.1-005" "REQ-38133-9.8.1-006"]
def measuresOdSsb (supportsOdSsb indicated withoutFirstSsb conditionsMet : Bool) : Bool :=
  supportsOdSsb && indicated && (withoutFirstSsb || conditionsMet)

@[req "REQ-38133-9.8.1-008" "REQ-38133-9.8.1-011"]
def measuresOutsideBwp (supportsBwpOperation ssbInUeCbw : Bool) : Bool :=
  L1Rsrp.measuresOutsideBwp supportsBwpOperation ssbInUeCbw

@[req "REQ-38133-9.8.1-009"]
def measuresOdSsbOnSCell (supportsOdSsb inActiveBwp : Bool) : Bool := supportsOdSsb && inActiveBwp

@[req "REQ-38133-9.8.1-013" "REQ-38133-9.8.1-014" "REQ-38133-9.8.1-015" "REQ-38133-9.8.1-016"]
def sameCellAndCarrier (sameCellId sameFrequency sameScs samePower : Bool) : Bool :=
  sameCellId && sameFrequency && sameScs && samePower

@[req "REQ-38133-9.8.1-017"]
def qclProperties : List String := L1Rsrp.qclProperties

@[req "REQ-38133-9.8.3-001" "REQ-38133-9.8D.3-001"]
def mayReport (activeBwp supportsBwpOperation ssbInUeCbw : Bool) : Bool :=
  L1Rsrp.mayReport activeBwp supportsBwpOperation ssbInUeCbw

@[req "REQ-38133-9.8.6.2-001"]
def receivesPdcchAndPdsch (pattern : Nat) : Bool := L1Rsrp.receivesPdcchAndPdsch pattern

@[req "REQ-38133-9.8.6.2-002"]
def receivesPdschOnly (pattern : Nat) : Bool := L1Rsrp.receivesPdschOnly pattern

@[req "REQ-38133-9.8.7-001"]
def transitionPeriod (first second : Nat) : Nat := L1Rsrp.transitionPeriod first second

@[req "REQ-38133-9.8D.5.2-004"]
def atgRequirementDefined (restricted : Bool) : Bool := L1Rsrp.requirementDefined restricted

end FiveGLean.TS38133.L1Sinr
