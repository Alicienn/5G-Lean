/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.RadioLinkMonitoring

/-!
# TS 38.133 clause 8.5: beam failure detection and candidate beam detection

SNR and RSRP values are integers in tenths of dB or dBm. Evaluation periods are inputs: the
period tables carry no requirement sentence.
-/

namespace FiveGLean.TS38133.BeamFailure

open RadioLinkMonitoring

/-! ## General (clause 8.5.1) -/

/-- The serving cells on which beam failure is detected. -/
inductive Cell | pcell | pscell | scell | deactivatedPscell
  deriving DecidableEq, Repr

@[req "REQ-38133-8.5.1-001" "REQ-38133-8.5.1-002" "REQ-38133-8.5.1-003"
  "REQ-38133-8.5.1-004"]
def detects (_c : Cell) : Bool := true

@[req "REQ-38133-8.5.1-005"]
def detectsOnDeactivatedPscell : Bool := detects .deactivatedPscell

/-- On an SCell the failure detection resources are periodic CSI-RS. -/
@[req "REQ-38133-8.5.1-006"]
def q0ResourceAllowed (c : Cell) (periodicCsiRs : Bool) : Bool := c != .scell || periodicCsiRs

/-- A resource is failing below `Qout_LR`. -/
@[req "REQ-38133-8.5.1-007"]
def failing (qoutLr snr : Int) : Bool := decide (snr < qoutLr)

/-- Block error rate that defines `Qout_LR`, in percent. -/
@[req "REQ-38133-8.5.1-009"]
def blerLrPercent : Nat := 10

/-- With two TCI states of an SFN CORESET a single SNR is derived. -/
@[req "REQ-38133-8.5.1-008"]
def linkEstimates (tciStates : Nat) (sfnScheme : Bool) : Nat :=
  RadioLinkMonitoring.linkEstimates tciStates sfnScheme

/-- Candidate beams reported to higher layers: L1-RSRP at least `Qin_LR`. -/
@[req "REQ-38133-8.5.1-010"]
def candidates (qinLr : Int) (measured : List (Nat × Int)) : List (Nat × Int) :=
  measured.filter fun p => decide (qinLr ≤ p.2)

theorem candidates_above (q : Int) (m : List (Nat × Int)) (p : Nat × Int)
    (h : p ∈ candidates q m) : q ≤ p.2 := by
  have := (List.mem_filter.1 h).2
  simpa using this

@[req "REQ-38133-8.5.1-011"]
def mayProvideTciInfo (scgDeactivated : Bool) : Bool := scgDeactivated

@[req "REQ-38133-8.5.1-012"]
def bfdTciStates (afterReconfiguration : Bool) (provided current : List Nat) : List Nat :=
  if afterReconfiguration then provided else current

@[req "REQ-38133-8.5.1.1-001"]
def defaultClause (ssb : Bool) : String := if ssb then "8.5.2.2" else "8.5.3.2"

@[req "REQ-38133-8.5.11-001"]
def assessesWithIdc (_idcSolution : Bool) : Bool := true

/-! ## Evaluation (clauses 8.5.2, 8.5.3, 8.5.5 and 8.5.6) -/

/-- A quality change is detected within the evaluation period. -/
def evaluatedInTime (elapsedMs periodMs : Nat) : Bool := decide (elapsedMs ≤ periodMs)

@[req "REQ-38133-8.5.2.2-001" "REQ-38133-8.5.2.4-001" "REQ-38133-8.5.3.2-001"
  "REQ-38133-8.5.3.4-001"]
def failureEvaluatedInTime (elapsedMs periodMs : Nat) : Bool := evaluatedInTime elapsedMs periodMs

/-- The measured candidate beam is at least `Qin_LR` and was found in time. -/
@[req "REQ-38133-8.5.5.2-001" "REQ-38133-8.5.6.2-001"]
def candidateFoundInTime (qinLr rsrp : Int) (elapsedMs periodMs : Nat) : Bool :=
  decide (qinLr ≤ rsrp) && evaluatedInTime elapsedMs periodMs

/-- With a DRX cycle of at most 320 ms the no DRX table applies. -/
@[req "REQ-38133-8.5.6.2-002"]
def cbdUsesNoDrxTable (drx : Option Nat) : Bool :=
  match drx with
  | none => true
  | some t => decide (t ≤ 320)

/-- The CSI-RS failure detection requirements do not apply to the CSI-RS of the active CORESET
TCI state when its TCI state information is not given. -/
@[req "REQ-38133-8.5.3.2-002"]
def csiRequirementsApply (isActiveTciResource tciInfoGiven : Bool) : Bool :=
  !isActiveTciResource || tciInfoGiven

@[req "REQ-38133-8.5.5.1-001"]
def odSsbCandidateDetection (odSsbIndicated ssbInActiveDlBwp : Bool) : Bool :=
  odSsbIndicated && ssbInActiveDlBwp

/-! ## Measurement restrictions -/

@[req "REQ-38133-8.5.2.3-001" "REQ-38133-8.5.2.3-002" "REQ-38133-8.5.5.3-001"
  "REQ-38133-8.5.5.3-002"]
def ssbUnrestrictedBeam (sameScs simultaneous : Bool) : Bool :=
  ssbUnrestricted sameScs simultaneous

/-- FR2 band pair with independent beam management: no restriction across bands. -/
@[req "REQ-38133-8.5.2.3-003" "REQ-38133-8.5.5.3-003"]
def otherBandUnrestricted (independentBeamManagement : Bool) : Bool := independentBeamManagement

@[req "REQ-38133-8.5.3.3-001" "REQ-38133-8.5.3.3-002" "REQ-38133-8.5.3.3-003"
  "REQ-38133-8.5.6.3-001"]
def csiUnrestrictedBeam (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestricted sameScsAsSsb simultaneous

@[req "REQ-38133-8.5.6.3-002" "REQ-38133-8.5.6.3-003"]
def csiUnrestrictedCandidate (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiUnrestrictedBeam sameScsAsSsb simultaneous

/-- A restricted CSI-RS measurement has no period requirement. -/
@[req "REQ-38133-8.5.3.3-004" "REQ-38133-8.5.6.3-004"]
def csiPeriodRequiredBeam (sameScsAsSsb simultaneous : Bool) : Bool :=
  csiPeriodRequired sameScsAsSsb simultaneous

@[req "REQ-38133-8.5.3.3-005" "REQ-38133-8.5.3.3-006" "REQ-38133-8.5.6.3-005"]
def csiWithCsiUnrestrictedBeam (sameSymbol : Bool) : Bool := csiWithCsiUnrestricted sameSymbol

/-! ## Failure instance indication (clause 8.5.4) -/

/-- An instance is indicated when every failure detection resource is below `Qout_LR`. -/
@[req "REQ-38133-8.5.4-001"]
def instanceIndicated (qoutLr : Int) (snrs : List Int) : Bool :=
  !snrs.isEmpty && snrs.all (failing qoutLr)

theorem no_instance_with_good_resource (q s : Int) (l : List Int) (h : s ∈ l) (hs : q ≤ s) :
    instanceIndicated q l = false := by
  have : l.all (failing q) = false := by
    rw [List.all_eq_false]
    exact ⟨s, h, by simp [failing]; omega⟩
  simp [instanceIndicated, this]

@[req "REQ-38133-8.5.4-002"]
def instanceEvaluationClause : String := "TS 38.213 clause 6"

/-- `T_Indication_interval_BFD` in ms; `tRs` is the shortest periodicity of the resources. -/
def indicationIntervalBfdMs (drx : Option Nat) (tRs : Nat) : Nat :=
  match drx with
  | none => max 2 tRs
  | some t => if t ≤ 320 then max (3 * t / 2) (3 * tRs / 2) else t

@[req "REQ-38133-8.5.4-003"]
def instancesSeparated (firstMs secondMs : Nat) (drx : Option Nat) (tRs : Nat) : Bool :=
  decide (firstMs + indicationIntervalBfdMs drx tRs ≤ secondMs)

/-! ## Multiplexing with SIB1 (clauses 8.5.7.3 and 8.5.8.3) -/

/-- What is received on the measured SSB symbols for the SIB1 multiplexing pattern. -/
@[req "REQ-38133-8.5.7.3-001" "REQ-38133-8.5.7.3-002" "REQ-38133-8.5.8.3-001"
  "REQ-38133-8.5.8.3-002"]
def receivedOnMeasuredSymbols (pattern : Nat) : List String := receivedOnRlmSymbols pattern

/-! ## Recovery request for SCells (clause 8.5.9) -/

/-- What the UE sends after beam failure on an SCell. -/
inductive RecoveryStart | schedulingRequest | preamble
  deriving DecidableEq, Repr

/-- A link recovery request configuration on PUCCH selects the scheduling request; the MAC CE
naming the failed SCell and its new candidate follows in both cases. -/
@[req "REQ-38133-8.5.9.1-001" "REQ-38133-8.5.9.1-002"]
def recoveryStart (lrrConfigured : Bool) : RecoveryStart :=
  if lrrConfigured then .schedulingRequest else .preamble

/-- `T = T1 * ceil((T2 + D) / T1)` with `D = 2 ms`; `T1` is the LRR period, `T2` the candidate
beam evaluation period. -/
def lrrBoundMs (t1 t2 : Nat) : Nat := t1 * ((t2 + 2 + t1 - 1) / t1)

@[req "REQ-38133-8.5.9.2-001"]
def lrrSentInTime (elapsedMs t1 t2 : Nat) : Bool := decide (elapsedMs ≤ lrrBoundMs t1 t2)

/-! ## Transitions (clause 8.5.10) -/

/-- DRX or resource configuration change: at least the shorter of the two periods for one
period of the new mode. -/
@[req "REQ-38133-8.5.10-001" "REQ-38133-8.5.10-003"]
def transitionOk (elapsedMs used first second : Nat) : Bool :=
  transitionPeriodOk elapsedMs used first second

@[req "REQ-38133-8.5.10-002" "REQ-38133-8.5.10-004"]
def afterTransitionOk (used second : Nat) : Bool := used == second

theorem transition_settles (t u f s : Nat) (h : s ≤ t) :
    transitionOk t u f s = afterTransitionOk u s := by
  have h' : ¬ t < s := by omega
  simp [transitionOk, transitionPeriodOk, afterTransitionOk, h']

@[req "REQ-38133-8.5.10-005"]
def tciChangePeriod (first second : Nat) : Nat := tciTransitionPeriod first second

@[req "REQ-38133-8.5.10-006" "REQ-38133-8.5.10-007"]
def ssbTypeSwitchPeriod (switchWithinPeriod : Bool) (first second : Nat) : Nat :=
  ssbSwitchPeriod switchWithinPeriod first second

example : lrrBoundMs 10 100 = 110 := by decide
example : indicationIntervalBfdMs (some 40) 20 = 60 := by decide

end FiveGLean.TS38133.BeamFailure
