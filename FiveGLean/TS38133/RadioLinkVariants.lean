/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.RadioLinkMonitoring

/-!
# TS 38.133 clauses 8.1A to 8.1E: radio link monitoring variants

Shared spectrum (8.1A), RedCap (8.1B), satellite access (8.1C), air-to-ground (8.1D) and RedCap
satellite access (8.1E). The behaviour is that of clause 8.1; what differs is modelled here.
Evaluation periods of the variant tables are inputs.
-/

namespace FiveGLean.TS38133.RadioLinkVariants

open RadioLinkMonitoring

/-! ## Monitored cell and thresholds -/

@[req "REQ-38133-8.1A.1-001" "REQ-38133-8.1B.1-001" "REQ-38133-8.1C.1-001" "REQ-38133-8.1D.1-001"]
def monitorsCell (rlmRsConfigured : Bool) : Bool := rlmRsConfigured

@[req "REQ-38133-8.1A.1-002" "REQ-38133-8.1B.1-002" "REQ-38133-8.1C.1-002" "REQ-38133-8.1D.1-002"]
def assessVariant (t : Thresholds) (snr : Int) : Quality := assess t snr

/-- The thresholds correspond to the block error rates of configuration 0 (10 % and 2 %). -/
@[req "REQ-38133-8.1A.1-003" "REQ-38133-8.1A.1-004" "REQ-38133-8.1B.1-003" "REQ-38133-8.1B.1-004"]
def blerPercentCcaRedCap : Nat × Nat := (blerOutPercent, blerInPercent)

@[req "REQ-38133-8.1C.1-003" "REQ-38133-8.1C.1-004" "REQ-38133-8.1D.1-003" "REQ-38133-8.1D.1-004"]
def blerPercentNtnAtg : Nat × Nat := (blerOutPercent, blerInPercent)

/-- Maximum RLM-RS resources with shared spectrum access: FR1 and FR2-2. -/
def maxRlmResourcesCca : Nat → Option Nat
  | 8 => some 4
  | 64 => some 8
  | _ => none

@[req "REQ-38133-8.1A.1-005"]
def resourcesSupportedCca (lmax configured : Nat) : Bool :=
  match maxRlmResourcesCca lmax with
  | some n => configured ≤ n
  | none => false

/-- RedCap, NTN and ATG tables give the values of table 8.1.1-2. -/
@[req "REQ-38133-8.1B.1-005" "REQ-38133-8.1C.1-005" "REQ-38133-8.1D.1-005" "REQ-38133-8.1E.1-008"]
def resourcesSupportedVariant (lmax configured : Nat) : Bool := resourcesSupported lmax configured

/-! ## Evaluation periods -/

@[req "REQ-38133-8.1A.2.1-001"]
def ssbRequirementsApplyCca (withinActiveBwpForWholePeriod : Bool) : Bool :=
  withinActiveBwpForWholePeriod

@[req "REQ-38133-8.1A.2.2-001" "REQ-38133-8.1A.2.2-002" "REQ-38133-8.1B.2.2-001"
  "REQ-38133-8.1B.2.2-002"]
def evaluatedCcaRedCap (elapsedMs periodMs : Nat) : Bool := elapsedMs ≤ periodMs

@[req "REQ-38133-8.1C.2.2-001" "REQ-38133-8.1C.2.2-002" "REQ-38133-8.1D.2.2-001"
  "REQ-38133-8.1D.2.2-002"]
def evaluatedNtnAtg (elapsedMs periodMs : Nat) : Bool := elapsedMs ≤ periodMs

@[req "REQ-38133-8.1B.3.2-001" "REQ-38133-8.1B.3.2-002" "REQ-38133-8.1C.3.2-001"
  "REQ-38133-8.1C.3.2-002"]
def evaluatedCsiRedCapNtn (elapsedMs periodMs : Nat) : Bool := elapsedMs ≤ periodMs

@[req "REQ-38133-8.1D.3.2-001" "REQ-38133-8.1D.3.2-002"]
def evaluatedCsiAtg (elapsedMs periodMs : Nat) : Bool := elapsedMs ≤ periodMs

/-- `L_in,max`, the number of unavailable occasions allowed in an in-sync evaluation. -/
def lInMax (tDrxOrZeroMs tSsbMs : Nat) : Nat :=
  if 320 < tDrxOrZeroMs then 3 else if max tDrxOrZeroMs tSsbMs ≤ 40 then 7 else 5

/-- No in-sync indication when more occasions were unavailable. -/
@[req "REQ-38133-8.1A.2.2-003"]
def mayIndicateInSync (lIn tDrxOrZeroMs tSsbMs : Nat) : Bool := lIn ≤ lInMax tDrxOrZeroMs tSsbMs

/-! ## Measurement restrictions -/

@[req "REQ-38133-8.1A.2.3-001" "REQ-38133-8.1A.2.3-002" "REQ-38133-8.1B.2.3-001"
  "REQ-38133-8.1B.2.3-002"]
def ssbUnrestrictedCcaRedCap (sameScs diffNumerology : Bool) : Bool :=
  ssbUnrestricted sameScs diffNumerology

@[req "REQ-38133-8.1C.2.3-001" "REQ-38133-8.1C.2.3-002" "REQ-38133-8.1D.2.3-001"
  "REQ-38133-8.1D.2.3-002"]
def ssbUnrestrictedNtnAtg (sameScs diffNumerology : Bool) : Bool :=
  ssbUnrestricted sameScs diffNumerology

@[req "REQ-38133-8.1B.3.3-001" "REQ-38133-8.1B.3.3-002" "REQ-38133-8.1B.3.3-003"
  "REQ-38133-8.1B.3.3-004"]
def csiUnrestrictedRedCap (sameScsAsSsb diffNumerology : Bool) : Bool :=
  csiUnrestricted sameScsAsSsb diffNumerology

@[req "REQ-38133-8.1C.3.3-001" "REQ-38133-8.1C.3.3-002" "REQ-38133-8.1C.3.3-003"]
def csiUnrestrictedNtn (sameScsAsSsb diffNumerology : Bool) : Bool :=
  csiUnrestricted sameScsAsSsb diffNumerology

@[req "REQ-38133-8.1D.3.3-001" "REQ-38133-8.1D.3.3-002" "REQ-38133-8.1D.3.3-003"
  "REQ-38133-8.1D.3.3-004"]
def csiUnrestrictedAtg (sameScsAsSsb diffNumerology : Bool) : Bool :=
  csiUnrestricted sameScsAsSsb diffNumerology

@[req "REQ-38133-8.1B.3.3-005" "REQ-38133-8.1B.3.3-006" "REQ-38133-8.1C.3.3-004"
  "REQ-38133-8.1D.3.3-005"]
def csiWithCsiUnrestrictedVariant (sameSymbol : Bool) : Bool := csiWithCsiUnrestricted sameSymbol

/-- When CSI-RS measurements restrict each other, a longer period is expected but the
specification defines no requirement for it. -/
@[req "REQ-38133-8.1C.3.3-005"]
def longerCsiRlmPeriodRequirement : Option Nat := none

/-! ## Transitions -/

@[req "REQ-38133-8.1A.3-001" "REQ-38133-8.1A.3-002" "REQ-38133-8.1A.3-004" "REQ-38133-8.1A.3-005"]
theorem transition_cca (t f s : Nat) (h : s ≤ t) : transitionPeriodOk t s f s = true :=
  transitionPeriod_new t f s h

@[req "REQ-38133-8.1C.4-001" "REQ-38133-8.1C.4-002" "REQ-38133-8.1C.4-004" "REQ-38133-8.1C.4-005"]
theorem transition_ntn (t f s : Nat) (h : s ≤ t) : transitionPeriodOk t s f s = true :=
  transitionPeriod_new t f s h

@[req "REQ-38133-8.1A.3-003" "REQ-38133-8.1A.3-006" "REQ-38133-8.1C.4-003" "REQ-38133-8.1C.4-006"]
def transitionAppliesToVariant (s : Sync) : Bool := transitionAppliesTo s

@[req "REQ-38133-8.1C.4-007" "REQ-38133-8.1C.4-008"]
def tciTransitionPeriodNtn (first second : Nat) : Nat := tciTransitionPeriod first second

@[req "REQ-38133-8.1B.4-001" "REQ-38133-8.1B.4-002"]
def ssbSwitchPeriodRedCap (switchWithinPeriod : Bool) (first second : Nat) : Nat :=
  ssbSwitchPeriod switchWithinPeriod first second

/-! ## Indications and transmitter -/

@[req "REQ-38133-8.1A.4-001" "REQ-38133-8.1C.5-001"]
def txOffInTimeVariant (afterExpiryMs : Nat) : Bool := txOffInTime afterExpiryMs

/-- No CCA on serving carriers with CCA after T310 expired. -/
@[req "REQ-38133-8.1A.4-002"]
def mayPerformCca (t310Expired : Bool) : Bool := !t310Expired

@[req "REQ-38133-8.1A.5-001" "REQ-38133-8.1B.6-001" "REQ-38133-8.1C.6-001"]
def outOfSyncIndicationVariant (t : Thresholds) (snrs : List Int) : Bool :=
  outOfSyncIndication t snrs

@[req "REQ-38133-8.1A.5-003" "REQ-38133-8.1B.6-003" "REQ-38133-8.1C.6-003"]
def inSyncIndicationVariant (t : Thresholds) (snrs : List Int) : Bool := inSyncIndication t snrs

@[req "REQ-38133-8.1A.5-002" "REQ-38133-8.1A.5-004" "REQ-38133-8.1A.5-005" "REQ-38133-8.1B.6-002"]
def indicationProcessingCca : List String := indicationProcessing

@[req "REQ-38133-8.1B.6-004" "REQ-38133-8.1B.6-005" "REQ-38133-8.1C.6-002" "REQ-38133-8.1C.6-004"]
def indicationProcessingRedCapNtn : List String := indicationProcessing

@[req "REQ-38133-8.1C.6-005"]
def indicationProcessingNtn : List String := indicationProcessing

@[req "REQ-38133-8.1A.5-006" "REQ-38133-8.1B.6-006" "REQ-38133-8.1C.6-006"]
def indicationsSeparatedVariant (firstMs secondMs intervalMs : Nat) : Bool :=
  firstMs + intervalMs ≤ secondMs

@[req "REQ-38133-8.1A.5-007" "REQ-38133-8.1B.6-007" "REQ-38133-8.1C.6-007"]
def effectiveDrxVariant (t310Running : Bool) (drx : Option Nat) : Option Nat :=
  effectiveDrx t310Running drx

/-! ## Multiplexing with SIB1 -/

@[req "REQ-38133-8.1A.6.3-001" "REQ-38133-8.1B.7.3-001"]
theorem received_pattern3 : receivedOnRlmSymbols 3 = ["PDCCH", "PDSCH"] := rfl

@[req "REQ-38133-8.1A.6.3-002" "REQ-38133-8.1B.7.3-002"]
theorem received_pattern2 : receivedOnRlmSymbols 2 = ["PDSCH"] := rfl

/-! ## Clauses that apply other clauses -/

@[req "REQ-38133-8.1B.4-003" "REQ-38133-8.1B.5-001" "REQ-38133-8.1B.7-001" "REQ-38133-8.1B.7.1-001"]
def redCapDelegations : List (String × String) :=
  [("8.1B.4", "8.1.4"), ("8.1B.5", "8.1.5"), ("8.1B.7", "8.1.7"), ("8.1B.7.1", "8.1.7.1")]

@[req "REQ-38133-8.1D.4-001" "REQ-38133-8.1D.5-001"]
def atgDelegations : List (String × String) := [("8.1D.4", "8.1.4"), ("8.1D.5", "8.1.5")]

/-- Clause 8.1.6 applies only in NR standalone operation. -/
@[req "REQ-38133-8.1D.6-001"]
def atgIndicationsApply (nrStandalone : Bool) : Bool := nrStandalone

/-- Clause 8.1E.1: clause 8.1C.1 with the tables of 8.1E. -/
@[req "REQ-38133-8.1E.1-001" "REQ-38133-8.1E.1-002" "REQ-38133-8.1E.1-003" "REQ-38133-8.1E.1-004"]
def redCapNtnReplacements : List (String × String) :=
  [("8.1C", "8.1E"), ("8.1C.1-2", "8.1E.1-2"), ("8.1C.2.1-1", "8.1E.2.1-1")]

@[req "REQ-38133-8.1E.1-005" "REQ-38133-8.1E.1-006" "REQ-38133-8.1E.1-007"]
def redCapNtnTables : List (String × String) :=
  [("8.1C.2.1-2", "8.1E.2.1-2"), ("8.1C.3.1-1", "8.1E.3.1-1"), ("8.1C.3.1-2", "8.1E.3.1-2")]

/-- With 2 Rx the clause of 8.1C applies; with 1 Rx its FR1 requirements with another table. -/
@[req "REQ-38133-8.1E.2.2-001" "REQ-38133-8.1E.2.2-002" "REQ-38133-8.1E.2.2-003"]
def redCapNtnSsbTable (twoRx : Bool) : String := if twoRx then "8.1C.2.2" else "8.1E.2.2-1"

@[req "REQ-38133-8.1E.3.2-001" "REQ-38133-8.1E.3.2-002" "REQ-38133-8.1E.3.2-003"]
def redCapNtnCsiTable (twoRx : Bool) : String := if twoRx then "8.1C.3.2" else "8.1E.3.2-1"

/-- A collision of the CSI-RS with uplink transmission, as seen by an HD-FDD UE. -/
structure Collision where
  withUplink : Bool
  withPrach : Bool
  prioritiseUplink : Bool
  deriving DecidableEq, Repr

/-- HD-FDD with `ntn-Collision-RedCap`: no collision with PRACH, and no collision with other
uplink when the network prioritises the uplink. -/
@[req "REQ-38133-8.1E.3.2-004"]
def hdFddRequirementsApply (c : Collision) : Bool :=
  !c.withPrach && !(c.withUplink && c.prioritiseUplink)

@[req "REQ-38133-8.1E.2.3-001" "REQ-38133-8.1E.3.3-001" "REQ-38133-8.1E.4-001"
  "REQ-38133-8.1E.5-001"]
def redCapNtnDelegations : List (String × String) :=
  [("8.1E.2.3", "8.1C.2.3"), ("8.1E.3.3", "8.1C.3.3"), ("8.1E.4", "8.1C.4"), ("8.1E.5", "8.1C.5")]

@[req "REQ-38133-8.1E.6-001"]
def redCapNtnIndicationClause : String := "8.1C.6"

/-! ## Examples -/

example : lInMax 0 20 = 7 := by decide
example : lInMax 160 20 = 5 := by decide
example : lInMax 640 20 = 3 := by decide

end FiveGLean.TS38133.RadioLinkVariants
