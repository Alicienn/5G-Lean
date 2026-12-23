/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.BeamFailure

/-!
# TS 38.133 clauses 8.18 and 8.19: per TRP beam failure detection and pre-configured
measurement gaps

Clause 8.18 applies the rules of clause 8.5 to two failure detection sets. Clauses 8.19 and
8.19D give the delay after which a pre-configured measurement gap changes status.
-/

namespace FiveGLean.TS38133.MultiTrpBeamFailure

open BeamFailure

/-! ## General (clause 8.18.1) -/

@[req "REQ-38133-8.18.1-001" "REQ-38133-8.18.1-002" "REQ-38133-8.18.1-003"
  "REQ-38133-8.18.1-004"]
def detectsPerTrp (_c : Cell) : Bool := true

@[req "REQ-38133-8.18.1-005"]
def q0SetsAllowed (c : Cell) (periodicCsiRs : Bool) : Bool := q0ResourceAllowed c periodicCsiRs

@[req "REQ-38133-8.18.1-006" "REQ-38133-8.18.1-007"]
def failingPerTrp (qoutLr snr : Int) : Bool := failing qoutLr snr

@[req "REQ-38133-8.18.1-008"]
def candidatesPerTrp (qinLr : Int) (measured : List (Nat × Int)) : List (Nat × Int) :=
  candidates qinLr measured

/-! ## Evaluation and restrictions -/

@[req "REQ-38133-8.18.2.2-001" "REQ-38133-8.18.3.2-001"]
def failureEvaluatedPerTrp (elapsedMs periodMs : Nat) : Bool :=
  failureEvaluatedInTime elapsedMs periodMs

@[req "REQ-38133-8.18.3.2-002"]
def csiAppliesPerTrp (isActiveTciResource tciInfoGiven : Bool) : Bool :=
  csiRequirementsApply isActiveTciResource tciInfoGiven

@[req "REQ-38133-8.18.5.2-001" "REQ-38133-8.18.6.2-001"]
def candidateFoundPerTrp (qinLr rsrp : Int) (elapsedMs periodMs : Nat) : Bool :=
  candidateFoundInTime qinLr rsrp elapsedMs periodMs

@[req "REQ-38133-8.18.5.2-002" "REQ-38133-8.18.6.2-002"]
def cbdNoDrxTablePerTrp (drx : Option Nat) : Bool := cbdUsesNoDrxTable drx

@[req "REQ-38133-8.18.2.3-001" "REQ-38133-8.18.2.3-002" "REQ-38133-8.18.5.3-001"
  "REQ-38133-8.18.5.3-002"]
def ssbUnrestrictedPerTrp (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestrictedBeam sameScs simultaneous

/-- Resources of different sets are both measured. -/
@[req "REQ-38133-8.18.2.3-003" "REQ-38133-8.18.3.3-007" "REQ-38133-8.18.5.3-003"
  "REQ-38133-8.18.6.3-006"]
def differentSetsBothMeasured (differentSets : Bool) : Bool := differentSets

@[req "REQ-38133-8.18.2.3-004" "REQ-38133-8.18.5.3-004"]
def otherBandUnrestrictedPerTrp (independentBeamManagement : Bool) : Bool :=
  otherBandUnrestricted independentBeamManagement

@[req "REQ-38133-8.18.3.3-001" "REQ-38133-8.18.3.3-002" "REQ-38133-8.18.3.3-003"
  "REQ-38133-8.18.6.3-001"]
def csiUnrestrictedPerTrp (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.18.6.3-002" "REQ-38133-8.18.6.3-003"]
def csiCandidateUnrestrictedPerTrp (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.18.3.3-004" "REQ-38133-8.18.6.3-004"]
def csiPeriodRequiredPerTrp (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiPeriodRequiredBeam sameScsAsSsb simultaneous

@[req "REQ-38133-8.18.3.3-005" "REQ-38133-8.18.3.3-006" "REQ-38133-8.18.6.3-005"]
def csiWithCsiPerTrp (sameSymbol : Bool) : Bool := csiWithCsiUnrestrictedBeam sameSymbol

/-! ## Indication, recovery and SIB1 multiplexing -/

/-- The indication rules of clause 8.5.4 apply to each TRP's set. -/
@[req "REQ-38133-8.18.4-001"]
def instancesPerTrp (qoutLr : Int) (sets : List (List Int)) : List Bool :=
  sets.map (instanceIndicated qoutLr)

@[req "REQ-38133-8.18.7.1-001" "REQ-38133-8.18.7.1-002"]
def recoveryStartPerTrp (lrrConfigured : Bool) : RecoveryStart := recoveryStart lrrConfigured

/-- `T = T1 * ceil((T2 + D) / T1)` with `D = 2 ms`, one LRR configuration per failure set. -/
@[req "REQ-38133-8.18.7.2-001" "REQ-38133-8.18.7.2-002"]
def lrrSentPerTrp (elapsedMs t1 t2 : Nat) : Bool := lrrSentInTime elapsedMs t1 t2

@[req "REQ-38133-8.18.7.2-003"]
def lrrPeriod (set : Nat) (period1 period2 : Nat) : Nat := if set = 1 then period1 else period2

@[req "REQ-38133-8.18.7.2-004" "REQ-38133-8.18.7.2-005"]
def lrrBoundPerTrp (t1 evaluationMs : Nat) : Nat := lrrBoundMs t1 evaluationMs

@[req "REQ-38133-8.18.8.3-001" "REQ-38133-8.18.8.3-002" "REQ-38133-8.18.9.3-001"
  "REQ-38133-8.18.9.3-002"]
def receivedPerTrp (pattern : Nat) : List String := receivedOnMeasuredSymbols pattern

/-! ## Pre-configured measurement gaps (clauses 8.19 and 8.19D) -/

/-- A gap occasion as `[start, start + length)`. -/
structure Occasion where
  start : Nat
  length : Nat

def Occasion.covers (o : Occasion) (t : Nat) : Bool := decide (o.start ≤ t ∧ t < o.start + o.length)

/-- The time at which the status changes: at the end of the delay, or, if that lies in a gap
occasion, before the next occasion (the end of the current one). -/
def statusChangeAt (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  match occasion with
  | some o => if o.covers delayEnd then o.start + o.length else delayEnd
  | none => delayEnd

theorem change_not_early (t : Nat) (o : Option Occasion) : t ≤ statusChangeAt t o := by
  cases o with
  | none => exact Nat.le_refl t
  | some o =>
    simp only [statusChangeAt]
    split
    · next h =>
      simp only [Occasion.covers, decide_eq_true_eq] at h
      omega
    · exact Nat.le_refl t

@[req "REQ-38133-8.19.1-001" "REQ-38133-8.19D.1-001"]
def preMgSwitchInTime (elapsedMs delayMs : Nat) : Bool := decide (elapsedMs ≤ delayMs)

/-- The delay after a BWP switch; a status change inside a gap occasion is postponed. -/
@[req "REQ-38133-8.19.2.1-001" "REQ-38133-8.19.2.1-002" "REQ-38133-8.19.2.1-003"]
def bwpPreMgChange (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt delayEnd occasion

@[req "REQ-38133-8.19.3-001" "REQ-38133-8.19.3-002" "REQ-38133-8.19.3-003"]
def scellPreMgChange (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt delayEnd occasion

@[req "REQ-38133-8.19.4-001" "REQ-38133-8.19.4-002" "REQ-38133-8.19.4-003"]
def rrcPreMgChange (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt delayEnd occasion

/-- The ATG rules cover only FR1 standalone without DC or inter-RAT measurement. -/
@[req "REQ-38133-8.19D.2.1-001" "REQ-38133-8.19D.3-001"]
def atgPreMgApplies (fr1 standalone dcOrInterRat : Bool) : Bool := fr1 && standalone && !dcOrInterRat

/-- Within 5 ms of the BWP switch. -/
@[req "REQ-38133-8.19D.2.1-002" "REQ-38133-8.19D.2.1-003" "REQ-38133-8.19D.2.1-004"]
def atgBwpPreMgChange (switchEndMs : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt (switchEndMs + 5) occasion

@[req "REQ-38133-8.19D.3-002" "REQ-38133-8.19D.3-003" "REQ-38133-8.19D.3-004"]
def atgRrcPreMgChange (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt delayEnd occasion

@[req "REQ-38133-8.19D.4-001" "REQ-38133-8.19D.4-002" "REQ-38133-8.19D.4-003"]
def atgScellPreMgChange (delayEnd : Nat) (occasion : Option Occasion) : Nat :=
  statusChangeAt delayEnd occasion

example : statusChangeAt 12 (some ⟨10, 6⟩) = 16 := by decide
example : statusChangeAt 20 (some ⟨10, 6⟩) = 20 := by decide

end FiveGLean.TS38133.MultiTrpBeamFailure
