/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.BeamFailure

/-!
# TS 38.133 clauses 8.5A to 8.5E: beam failure detection variants

CCA (8.5A), RedCap (8.5B), satellite access (8.5C), air-to-ground (8.5D) and RedCap satellite
access (8.5E). The rules of clause 8.5 are reused.
-/

namespace FiveGLean.TS38133.BeamFailureVariants

open BeamFailure

/-! ## Assessment and thresholds -/

/-- The serving cells of clause 8.5A. -/
inductive CcaMode | saPcell | enDcPscell | nrDcPscell
  deriving DecidableEq, Repr

@[req "REQ-38133-8.5A.1-001" "REQ-38133-8.5A.1-002" "REQ-38133-8.5A.1-003"
  "REQ-38133-8.5A.1-004"]
def ccaDetects (_m : CcaMode) : Bool := true

@[req "REQ-38133-8.5B.1-001" "REQ-38133-8.5C.1-001" "REQ-38133-8.5D.1-001"
  "REQ-38133-8.5E.1-001"]
def assessesVariant (_c : Cell) : Bool := true

@[req "REQ-38133-8.5D.1-002"]
def atgResourceAllowed (c : Cell) (periodicCsiRs : Bool) : Bool := q0ResourceAllowed c periodicCsiRs

@[req "REQ-38133-8.5A.1-005" "REQ-38133-8.5B.1-002" "REQ-38133-8.5C.1-002"
  "REQ-38133-8.5D.1-003"]
def failingVariant (qoutLr snr : Int) : Bool := failing qoutLr snr

@[req "REQ-38133-8.5E.1-002"]
def failingRedCapNtn (qoutLr snr : Int) : Bool := failing qoutLr snr

/-- The thresholds of the variants are all defined at the same block error rate. -/
@[req "REQ-38133-8.5A.1-006" "REQ-38133-8.5B.1-003" "REQ-38133-8.5C.1-003"
  "REQ-38133-8.5D.1-004"]
def blerVariantPercent : Nat := blerLrPercent

@[req "REQ-38133-8.5E.1-003"]
def blerRedCapNtnPercent : Nat := blerLrPercent

@[req "REQ-38133-8.5A.1-007" "REQ-38133-8.5B.1-004" "REQ-38133-8.5C.1-004"
  "REQ-38133-8.5D.1-005"]
def candidatesVariant (qinLr : Int) (measured : List (Nat × Int)) : List (Nat × Int) :=
  candidates qinLr measured

@[req "REQ-38133-8.5E.1-004"]
def candidatesRedCapNtn (qinLr : Int) (measured : List (Nat × Int)) : List (Nat × Int) :=
  candidates qinLr measured

/-! ## Evaluation -/

/-- The SSB requirements of 8.5A apply when the SSB is configured for failure detection. -/
@[req "REQ-38133-8.5A.2.1-001"]
def appliesSsbBfd (configuredForBfd inActiveBwp : Bool) : Bool := configuredForBfd && inActiveBwp

@[req "REQ-38133-8.5A.5.1-001"]
def appliesSsbCbd (configuredForCbd inActiveBwp : Bool) : Bool := configuredForCbd && inActiveBwp

@[req "REQ-38133-8.5A.2.2-001" "REQ-38133-8.5B.2.2-001" "REQ-38133-8.5C.2.2-001"
  "REQ-38133-8.5D.2.2-001"]
def ssbFailureInTime (elapsedMs periodMs : Nat) : Bool := evaluatedInTime elapsedMs periodMs

@[req "REQ-38133-8.5B.3.2-001" "REQ-38133-8.5C.3.2-001" "REQ-38133-8.5D.3.2-001"]
def csiFailureInTime (elapsedMs periodMs : Nat) : Bool := evaluatedInTime elapsedMs periodMs

@[req "REQ-38133-8.5B.3.2-002" "REQ-38133-8.5C.3.2-002" "REQ-38133-8.5D.3.2-002"]
def csiApplies (isActiveTciResource tciInfoGiven : Bool) : Bool :=
  csiRequirementsApply isActiveTciResource tciInfoGiven

@[req "REQ-38133-8.5A.5.2-001" "REQ-38133-8.5B.5.2-001" "REQ-38133-8.5C.5.2-001"
  "REQ-38133-8.5D.5.2-001"]
def ssbCandidateInTime (qinLr rsrp : Int) (elapsedMs periodMs : Nat) : Bool :=
  candidateFoundInTime qinLr rsrp elapsedMs periodMs

@[req "REQ-38133-8.5B.6.2-001" "REQ-38133-8.5C.6.2-001" "REQ-38133-8.5D.6.2-001"]
def csiCandidateInTime (qinLr rsrp : Int) (elapsedMs periodMs : Nat) : Bool :=
  candidateFoundInTime qinLr rsrp elapsedMs periodMs

@[req "REQ-38133-8.5A.5.2-002" "REQ-38133-8.5B.5.2-002" "REQ-38133-8.5C.5.2-002"
  "REQ-38133-8.5D.5.2-002"]
def ssbCbdUsesNoDrxTable (drx : Option Nat) : Bool := cbdUsesNoDrxTable drx

@[req "REQ-38133-8.5B.6.2-002" "REQ-38133-8.5C.6.2-002" "REQ-38133-8.5D.6.2-002"]
def csiCbdUsesNoDrxTable (drx : Option Nat) : Bool := cbdUsesNoDrxTable drx

/-! ## Measurement restrictions -/

@[req "REQ-38133-8.5A.2.3-001" "REQ-38133-8.5A.2.3-002" "REQ-38133-8.5A.5.3-001"
  "REQ-38133-8.5A.5.3-002"]
def ssbUnrestrictedCca (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestrictedBeam sameScs simultaneous

@[req "REQ-38133-8.5B.2.3-001" "REQ-38133-8.5B.2.3-002" "REQ-38133-8.5B.5.3-001"
  "REQ-38133-8.5B.5.3-002"]
def ssbUnrestrictedRedCap (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestrictedBeam sameScs simultaneous

@[req "REQ-38133-8.5C.2.3-001" "REQ-38133-8.5C.2.3-002" "REQ-38133-8.5C.5.3-001"
  "REQ-38133-8.5C.5.3-002"]
def ssbUnrestrictedNtn (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestrictedBeam sameScs simultaneous

@[req "REQ-38133-8.5D.2.3-001" "REQ-38133-8.5D.2.3-002" "REQ-38133-8.5D.5.3-001"
  "REQ-38133-8.5D.5.3-002"]
def ssbUnrestrictedAtg (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestrictedBeam sameScs simultaneous

@[req "REQ-38133-8.5B.3.3-001" "REQ-38133-8.5B.3.3-002" "REQ-38133-8.5B.3.3-003"
  "REQ-38133-8.5B.6.3-001"]
def csiUnrestrictedRedCap (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5C.3.3-001" "REQ-38133-8.5C.3.3-002" "REQ-38133-8.5C.3.3-003"
  "REQ-38133-8.5C.6.3-001"]
def csiUnrestrictedNtn (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5D.3.3-001" "REQ-38133-8.5D.3.3-002" "REQ-38133-8.5D.3.3-003"
  "REQ-38133-8.5D.6.3-001"]
def csiUnrestrictedAtg (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5B.6.3-002" "REQ-38133-8.5B.6.3-003" "REQ-38133-8.5C.6.3-002"
  "REQ-38133-8.5C.6.3-003"]
def csiCandidateUnrestricted (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5D.6.3-002" "REQ-38133-8.5D.6.3-003"]
def csiCandidateUnrestrictedAtg (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5B.3.3-004" "REQ-38133-8.5C.3.3-004" "REQ-38133-8.5D.3.3-004"]
def csiBfdPeriodRequired (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiPeriodRequiredBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5B.6.3-004" "REQ-38133-8.5C.6.3-004" "REQ-38133-8.5D.6.3-004"]
def csiCbdPeriodRequired (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiPeriodRequiredBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.5B.3.3-005" "REQ-38133-8.5B.3.3-006" "REQ-38133-8.5C.3.3-005"
  "REQ-38133-8.5D.3.3-005"]
def csiBfdWithCsi (sameSymbol : Bool) : Bool := csiWithCsiUnrestrictedBeam sameSymbol

@[req "REQ-38133-8.5B.6.3-005" "REQ-38133-8.5C.6.3-005" "REQ-38133-8.5D.6.3-005"]
def csiCbdWithCsi (sameSymbol : Bool) : Bool := csiWithCsiUnrestrictedBeam sameSymbol

/-! ## Indication, SIB1 multiplexing and recovery -/

@[req "REQ-38133-8.5A.4-001" "REQ-38133-8.5B.4-001" "REQ-38133-8.5C.4-001"]
def instanceIndicatedVariant (qoutLr : Int) (snrs : List Int) : Bool :=
  instanceIndicated qoutLr snrs

@[req "REQ-38133-8.5A.4-002" "REQ-38133-8.5B.4-002" "REQ-38133-8.5C.4-002"]
def instanceClauseVariant : String := instanceEvaluationClause

@[req "REQ-38133-8.5A.4-003" "REQ-38133-8.5B.4-003" "REQ-38133-8.5C.4-003"]
def instancesSeparatedVariant (firstMs secondMs : Nat) (drx : Option Nat) (tRs : Nat) : Bool :=
  instancesSeparated firstMs secondMs drx tRs

/-- The ATG indication rules of clause 8.5.4 apply only in standalone operation. -/
@[req "REQ-38133-8.5D.4-001"]
def atgIndicationApplies (standalone : Bool) : Bool := standalone

@[req "REQ-38133-8.5B.7.3-001" "REQ-38133-8.5B.7.3-002" "REQ-38133-8.5B.8.3-001"
  "REQ-38133-8.5B.8.3-002"]
def receivedOnSymbolsRedCap (pattern : Nat) : List String := receivedOnMeasuredSymbols pattern

/-- Clause 8.5.9 with `T2` the ATG candidate beam evaluation period. -/
@[req "REQ-38133-8.5D.10-001" "REQ-38133-8.5D.10-002"]
def atgLrrBoundMs (t1 atgEvaluationMs : Nat) : Nat := lrrBoundMs t1 atgEvaluationMs

/-! ## Transitions -/

@[req "REQ-38133-8.5B.9-001" "REQ-38133-8.5B.9-002"]
def redCapSsbSwitchPeriod (switchWithinPeriod : Bool) (first second : Nat) : Nat :=
  ssbTypeSwitchPeriod switchWithinPeriod first second

@[req "REQ-38133-8.5B.9-003"]
def redCapOtherTransitionClause : String := "8.5.10"

@[req "REQ-38133-8.5C.9-001" "REQ-38133-8.5C.9-003"]
def ntnTransitionOk (elapsedMs used first second : Nat) : Bool :=
  transitionOk elapsedMs used first second

@[req "REQ-38133-8.5C.9-002" "REQ-38133-8.5C.9-004"]
def ntnAfterTransitionOk (used second : Nat) : Bool := afterTransitionOk used second

@[req "REQ-38133-8.5C.9-005"]
def ntnTciChangePeriod (first second : Nat) : Nat := tciChangePeriod first second

@[req "REQ-38133-8.5D.9-001"]
def atgTransitionClause : String := "8.5.10"

/-! ## RedCap satellite access (clause 8.5E) -/

/-- The 2 Rx UE follows clause 8.5C; the 1 Rx UE uses its own evaluation period tables. -/
@[req "REQ-38133-8.5E.2.2-001" "REQ-38133-8.5E.2.2-002" "REQ-38133-8.5E.2.2-003"]
def ssbBfdTable (oneRx : Bool) : String := if oneRx then "8.5E.2.2-1" else "8.5C.2.2"

@[req "REQ-38133-8.5E.3.2-001" "REQ-38133-8.5E.3.2-002" "REQ-38133-8.5E.3.2-003"]
def csiBfdTable (oneRx : Bool) : String := if oneRx then "8.5E.3.2-1" else "8.5C.3.2"

/-- An HD-FDD UE indicating `ntn-Collision-RedCap-r19` is covered when the measured CSI-RS
does not collide with uplink. -/
@[req "REQ-38133-8.5E.3.2-004" "REQ-38133-8.5E.3.2-005"]
def hdFddBfdApplies (indicated collidesWithUl : Bool) : Bool := indicated && !collidesWithUl

@[req "REQ-38133-8.5E.6-002" "REQ-38133-8.5E.6-003"]
def hdFddCbdApplies (indicated collidesWithUl : Bool) : Bool := indicated && !collidesWithUl

@[req "REQ-38133-8.5E.2.3-001" "REQ-38133-8.5E.3.3-001" "REQ-38133-8.5E.4-001"
  "REQ-38133-8.5E.5-001"]
def inheritedClauses : List String := ["8.5C.2.3", "8.5C.3.3", "8.5C.4", "8.5C.5"]

@[req "REQ-38133-8.5E.6-001" "REQ-38133-8.5E.7-001" "REQ-38133-8.5E.8-001"
  "REQ-38133-8.5E.9-001"]
def inheritedClausesLater : List String := ["8.5C.6", "8.5C.7", "8.5C.8", "8.5C.9"]

end FiveGLean.TS38133.BeamFailureVariants
