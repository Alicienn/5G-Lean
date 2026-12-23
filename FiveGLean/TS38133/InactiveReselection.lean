/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.CellReselection

/-!
# TS 38.133 clause 5: requirements in RRC_INACTIVE state (other than positioning)

Most of clause 5 applies clauses of clause 4 or 6; those references are `delegations`. The rest
is modelled here. `T` (TS 38.304 clause 7.1), the eDRX configuration and the RSRP values are
inputs. The eDRX period tables are not transcribed. Times are in ms unless stated.
-/

namespace FiveGLean.TS38133.InactiveReselection

open CellReselection

/-! ## Clauses applying other clauses -/

@[req "REQ-38133-5.1.2.1-001" "REQ-38133-5.1.2.6-001" "REQ-38133-5.1.2.8-001" "REQ-38133-5.1.2.9-001"]
def delegations1 : List (String × String) :=
  [("5.1.2.1", "4.2.2.1"),
    ("5.1.2.6", "4.2.2.6"),
    ("5.1.2.8", "4.2.2.12"),
    ("5.1.2.9", "4.2.2.8")]

@[req "REQ-38133-5.1A.2.1-001" "REQ-38133-5.1A.2.2-001" "REQ-38133-5.1A.2.3-001" "REQ-38133-5.1A.2.4-001"]
def delegations2 : List (String × String) :=
  [("5.1A.2.1", "4.2A.2.1"),
    ("5.1A.2.2", "4.2A.2.2"),
    ("5.1A.2.3", "4.2A.2.3"),
    ("5.1A.2.4", "4.2A.2.4")]

@[req "REQ-38133-5.1A.2.5-001" "REQ-38133-5.1A.2.6-001" "REQ-38133-5.1A.2.7-001" "REQ-38133-5.1B.2.1-001"]
def delegations3 : List (String × String) :=
  [("5.1A.2.5", "4.2.2.5"),
    ("5.1A.2.6", "4.2A.2.6"),
    ("5.1A.2.7", "4.2.2.7"),
    ("5.1B.2.1", "4.2B.2.1")]

@[req "REQ-38133-5.1B.2.6-001" "REQ-38133-5.1B.2.7-001" "REQ-38133-5.1B.2.8-001" "REQ-38133-5.1C.2.1-001"]
def delegations4 : List (String × String) :=
  [("5.1B.2.6", "4.2B.2.6"),
    ("5.1B.2.7", "5.1.2.7"),
    ("5.1B.2.8", "4.2B.2.8"),
    ("5.1C.2.1", "4.2C.2.1")]

@[req "REQ-38133-5.1C.2.2-001" "REQ-38133-5.1C.2.3-001" "REQ-38133-5.1C.2.4-001" "REQ-38133-5.1C.2.5-001"]
def delegations5 : List (String × String) :=
  [("5.1C.2.2", "4.2C.2.2"),
    ("5.1C.2.3", "4.2C.2.3"),
    ("5.1C.2.4", "4.2C.2.4"),
    ("5.1C.2.5", "4.2C.2.5")]

@[req "REQ-38133-5.1C.2.6-001" "REQ-38133-5.1C.2.7-001" "REQ-38133-5.1C.2.8-001" "REQ-38133-5.1D.2.1-001"]
def delegations6 : List (String × String) :=
  [("5.1C.2.6", "4.2C.2.9"),
    ("5.1C.2.7", "4.2C.2.10"),
    ("5.1C.2.8", "4.2C.2.11"),
    ("5.1D.2.1", "4.2D.2.1")]

@[req "REQ-38133-5.1D.2.2-001" "REQ-38133-5.1D.2.3-001" "REQ-38133-5.1D.2.4-001" "REQ-38133-5.1D.2.5-001"]
def delegations7 : List (String × String) :=
  [("5.1D.2.2", "4.2D.2.2"),
    ("5.1D.2.3", "4.2D.2.3"),
    ("5.1D.2.4", "4.2D.2.4"),
    ("5.1D.2.5", "4.2D.2.5")]

@[req "REQ-38133-5.1D.2.6-001" "REQ-38133-5.1E.2.1-001" "REQ-38133-5.1E.2.5-001" "REQ-38133-5.1E.2.7-001"]
def delegations8 : List (String × String) :=
  [("5.1D.2.6", "4.2D.2.6"),
    ("5.1E.2.1", "4.2E.2.1"),
    ("5.1E.2.5", "4.2E.2.5"),
    ("5.1E.2.7", "4.2E.2.6")]

@[req "REQ-38133-5.1E.2.8-001" "REQ-38133-5.1E.2.9-001" "REQ-38133-5.2B.4-001" "REQ-38133-5.4.2-001"]
def delegations9 : List (String × String) :=
  [("5.1E.2.8", "4.2E.2.10"),
    ("5.1E.2.9", "4.2E.2.11"),
    ("5.2B.4", "5.5.4"),
    ("5.4.2", "4.4.2")]

@[req "REQ-38133-5.4.2.1-001" "REQ-38133-5.4.2.2-001" "REQ-38133-5.4.2.3-001" "REQ-38133-5.4.2.4-001"]
def delegations10 : List (String × String) :=
  [("5.4.2.1", "4.4.2.1"),
    ("5.4.2.2", "4.4.2.2"),
    ("5.4.2.3", "4.4.2.3"),
    ("5.4.2.4", "4.4.2.4")]

@[req "REQ-38133-5.5E.4-001" "REQ-38133-5.7.2-001" "REQ-38133-5.7.3-001" "REQ-38133-5.7B.2-001"]
def delegations11 : List (String × String) :=
  [("5.5E.4", "5.5.4"),
    ("5.7.2", "6.2.2.3"),
    ("5.7.3", "6.2.2.2"),
    ("5.7B.2", "6.2.2.3")]

@[req "REQ-38133-5.7B.3-001" "REQ-38133-5.7D-001" "REQ-38133-5.7E.2-001" "REQ-38133-5.7E.3-001"]
def delegations12 : List (String × String) :=
  [("5.7B.3", "6.2.2.2"),
    ("5.7D", "5.7"),
    ("5.7E.2", "6.2C.2.3"),
    ("5.7E.3", "6.2C.2.2")]

@[req "REQ-38133-5.8.3-001" "REQ-38133-5.9.2.2-001" "REQ-38133-5.9.2.3-001" "REQ-38133-5.9.2.3A-001"]
def delegations13 : List (String × String) :=
  [("5.8.3", "4.7.3"),
    ("5.9.2.2", "4.8.2.2"),
    ("5.9.2.3", "4.8.2.3"),
    ("5.9.2.3A", "4.8.2.3A")]

@[req "REQ-38133-5.9.2.4-001" "REQ-38133-5.9.2.4A-001"]
def delegations14 : List (String × String) :=
  [("5.9.2.4", "4.8.2.4"),
    ("5.9.2.4A", "4.8A.2.4")]

/-- All delegations of clause 5. -/
def delegations : List (String × String) :=
  delegations1 ++ delegations2 ++ delegations3 ++ delegations4 ++ delegations5 ++ delegations6 ++
  delegations7 ++ delegations8 ++ delegations9 ++ delegations10 ++ delegations11 ++
  delegations12 ++ delegations13 ++ delegations14

/-- The clause applied by a clause of clause 5, if it delegates. -/
def appliedClause (clause : String) : Option String := delegations.lookup clause

example : appliedClause "5.1A.2.4" = some "4.2A.2.4" := by decide

/-! ## Monitoring and neighbour lists (clauses 5.1.1, 5.1A.1 to 5.1E.1) -/

@[req "REQ-38133-5.1.1-001" "REQ-38133-5.1A.1-001" "REQ-38133-5.1C.1-001"
  "REQ-38133-5.1E.1-001"]
def mustMonitorInactive (campedNormally indicated : Bool) : Bool := campedNormally && indicated

@[req "REQ-38133-5.1D.1-001"]
def mustMonitorAtg (campedNormally indicatedNr : Bool) : Bool :=
  mustMonitorInactive campedNormally indicatedNr

@[req "REQ-38133-5.1.1-002" "REQ-38133-5.1A.1-002" "REQ-38133-5.1C.1-002"
  "REQ-38133-5.1E.1-002"]
def canIdentifyInactive (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentify carrierAndBandwidth neighbourList

@[req "REQ-38133-5.1D.1-002"]
def canIdentifyAtg (carrierAndBandwidth neighbourList : Bool) : Bool :=
  canIdentify carrierAndBandwidth neighbourList

/-- The NTN clauses apply to earth fixed, quasi-earth fixed and earth moving cells. -/
@[req "REQ-38133-5.1C.1-003" "REQ-38133-5.1E.1-003"]
def ntnDeployments : List String := ["earth fixed", "quasi-earth fixed", "earth moving"]

/-- Inter-frequency re-selection: the NTN clause when an NTN carrier is configured. -/
@[req "REQ-38133-5.1.1-003"]
def interFrequencyClause (ntnCarrier : Bool) : String :=
  if ntnCarrier then "5.1.2.8" else "5.1.2.4"

/-! ## Configuration cases -/

/-- eDRX situation of an inactive UE. `ranPtw` is true when eDRX by
`ran-ExtendedPagingCycleConfig` is configured and `eDRX-AllowedInactive` is in SIB1. -/
structure Edrx where
  idle : Bool
  ranPtw : Bool
  deriving DecidableEq, Repr

/-- Which requirements apply: those of the idle mode clause, or the tables of the inactive
clause for CN eDRX only or with a RAN paging time window. -/
inductive Regime | asIdle | cnEdrx | ranEdrx
  deriving DecidableEq, Repr

def regime (e : Edrx) : Regime :=
  if !e.idle then .asIdle else if e.ranPtw then .ranEdrx else .cnEdrx

@[req "REQ-38133-5.1.2.2-001" "REQ-38133-5.1.2.3-001" "REQ-38133-5.1B.2.2-001"
  "REQ-38133-5.1B.2.3-001"]
theorem regime_without_edrx (p : Bool) : regime ⟨false, p⟩ = .asIdle := rfl

@[req "REQ-38133-5.1B.2.4-001" "REQ-38133-5.1B.2.5-001" "REQ-38133-5.1E.2.2-001"
  "REQ-38133-5.1E.2.3-001"]
def redCapAppliesIdleClause (e : Edrx) : Bool := !e.idle

@[req "REQ-38133-5.1E.2.4-001"]
def redCapNtnInterAppliesIdle (e : Edrx) : Bool := redCapAppliesIdleClause e

/-! ## Serving cell -/

/-- `M1`: 2 when the SMTC period exceeds 20 ms and `T ≤ 0.64 s`. -/
@[req "REQ-38133-5.1.2.2-004" "REQ-38133-5.1.2.2-007" "REQ-38133-5.1B.2.2-004"
  "REQ-38133-5.1B.2.2-007"]
def m1T (smtcMs tMs : Nat) : Nat := if 20 < smtcMs ∧ tMs ≤ 640 then 2 else 1

@[req "REQ-38133-5.1E.2.2-004" "REQ-38133-5.1E.2.2-007"]
def m1TNtn (smtcMs tMs : Nat) : Nat := m1T smtcMs tMs

/-- The serving cell is evaluated at least once every `M1 · T` (FR1) or `N1 · T` (FR2). -/
def servingPeriodMs (fr2 : Bool) (n1v smtcMs tMs : Nat) : Nat :=
  if fr2 then n1v * tMs else m1T smtcMs tMs * tMs

@[req "REQ-38133-5.1.2.2-002" "REQ-38133-5.1.2.2-005" "REQ-38133-5.1B.2.2-002"
  "REQ-38133-5.1B.2.2-005"]
def servingEvaluatedInTime (fr2 : Bool) (n1v smtcMs tMs sinceMs : Nat) : Bool :=
  sinceMs ≤ servingPeriodMs fr2 n1v smtcMs tMs

@[req "REQ-38133-5.1E.2.2-002" "REQ-38133-5.1E.2.2-005"]
def servingEvaluatedInTimeNtn (smtcMs tMs sinceMs : Nat) : Bool :=
  servingEvaluatedInTime false 1 smtcMs tMs sinceMs

/-- `T` is the one of TS 38.304 clause 7.1. -/
@[req "REQ-38133-5.1.2.2-003" "REQ-38133-5.1.2.2-006" "REQ-38133-5.1B.2.2-003"
  "REQ-38133-5.1B.2.2-006"]
def tSource : String := "TS 38.304 7.1"

@[req "REQ-38133-5.1E.2.2-003" "REQ-38133-5.1E.2.2-006"]
def tSourceNtn : String := tSource

/-- At least two samples, two of them `T/2` apart. -/
@[req "REQ-38133-5.1.2.2-008" "REQ-38133-5.1.2.2-009" "REQ-38133-5.1B.2.2-008"
  "REQ-38133-5.1B.2.2-009"]
def servingFilterOk (samplesMs : List Nat) (tMs : Nat) : Bool := spacedOk samplesMs tMs

@[req "REQ-38133-5.1E.2.2-008" "REQ-38133-5.1E.2.2-009"]
def servingFilterOkNtn (samplesMs : List Nat) (tMs : Nat) : Bool := servingFilterOk samplesMs tMs

/-- After `N_serv` consecutive cycles failing `S` all neighbour cells are measured. -/
@[req "REQ-38133-5.1.2.2-010" "REQ-38133-5.1.2.2-011" "REQ-38133-5.1B.2.2-010"
  "REQ-38133-5.1B.2.2-011"]
def mustMeasureNeighbours (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureAllNeighbours failedCycles nServCycles

@[req "REQ-38133-5.1E.2.2-010"]
def mustMeasureNeighboursNtn (failedCycles nServCycles : Nat) : Bool :=
  mustMeasureNeighbours failedCycles nServCycles

/-- `T'` before cell selection: 10 s, or with eDRX one inactive eDRX cycle (FR1) or `N1` cycles
(FR2) if longer. -/
def selectionTimeMs (fr2 : Bool) (n1v : Nat) (edrxMs : Option Nat) : Nat :=
  match edrxMs with
  | none => 10000
  | some e => max 10000 (if fr2 then n1v * e else e)

@[req "REQ-38133-5.1.2.2-014" "REQ-38133-5.1.2.2-015" "REQ-38133-5.1.2.2-016"
  "REQ-38133-5.1.2.2-017"]
def startCellSelection (fr2 : Bool) (n1v : Nat) (edrxMs : Option Nat) (noCellForMs : Nat) : Bool :=
  selectionTimeMs fr2 n1v edrxMs ≤ noCellForMs

@[req "REQ-38133-5.1B.2.2-014" "REQ-38133-5.1E.2.2-013"]
def startCellSelectionRedCap (fr2 : Bool) (n1v : Nat) (edrxMs : Option Nat) (noCellForMs : Nat) :
    Bool :=
  startCellSelection fr2 n1v edrxMs noCellForMs

/-! ## Transitions between configurations -/

/-- The less stringent requirement applies during the transition interval. -/
@[req "REQ-38133-5.1.2.2-012" "REQ-38133-5.1.2.3-004" "REQ-38133-5.1.2.4-003"
  "REQ-38133-5.1.2.5-003"]
theorem transition_ge (a b : Nat) :
    a ≤ transitionRequirementMs a b ∧ b ≤ transitionRequirementMs a b :=
  transitionRequirement_ge a b

@[req "REQ-38133-5.1B.2.2-012" "REQ-38133-5.1B.2.3-004" "REQ-38133-5.1B.2.4-004"
  "REQ-38133-5.1B.2.5-004"]
def transitionRedCapMs (a b : Nat) : Nat := transitionRequirementMs a b

@[req "REQ-38133-5.1E.2.2-011" "REQ-38133-5.1E.2.3-003" "REQ-38133-5.1E.2.4-003"]
def transitionNtnMs (a b : Nat) : Nat := transitionRequirementMs a b

@[req "REQ-38133-5.1.2.2-013" "REQ-38133-5.1.2.3-005" "REQ-38133-5.1.2.4-004"
  "REQ-38133-5.1.2.5-004"]
def afterTransition (sinceMs first second : Nat) : Nat := requirementAt sinceMs first second

@[req "REQ-38133-5.1B.2.2-013" "REQ-38133-5.1B.2.3-005" "REQ-38133-5.1B.2.4-005"
  "REQ-38133-5.1B.2.5-005"]
def afterTransitionRedCap (sinceMs first second : Nat) : Nat := requirementAt sinceMs first second

@[req "REQ-38133-5.1E.2.2-012" "REQ-38133-5.1E.2.3-004" "REQ-38133-5.1E.2.4-004"]
def afterTransitionNtn (sinceMs first second : Nat) : Nat := requirementAt sinceMs first second

/-! ## Neighbour cell period tables (clauses 5.1.2.3 to 5.1.2.5 and 5.1B) -/

/-- Table numbers for CN eDRX (FR1, FR2) and RAN paging time window (FR1, FR2). -/
def periodTables (base : String) (r : Regime) : List String :=
  match r with
  | .asIdle => []
  | .cnEdrx => [base ++ "-1", base ++ "-2"]
  | .ranEdrx => [base ++ "-3", base ++ "-4"]

@[req "REQ-38133-5.1.2.3-002" "REQ-38133-5.1.2.3-003"]
def intraTables (r : Regime) : List String := periodTables "5.1.2.3" r

@[req "REQ-38133-5.1.2.4-001" "REQ-38133-5.1.2.4-002"]
def interTables (r : Regime) : List String := periodTables "5.1.2.4" r

/-- E-UTRAN tables; with a RAN paging time window clause 4.2B.2.5 applies. -/
@[req "REQ-38133-5.1.2.5-001" "REQ-38133-5.1.2.5-002"]
def eutraTable (r : Regime) : Option (String × String) :=
  match r with
  | .asIdle => none
  | .cnEdrx => some ("4.2.2.5", "5.1.2.5-1")
  | .ranEdrx => some ("4.2B.2.5", "5.1.2.5-2")

@[req "REQ-38133-5.1B.2.3-002" "REQ-38133-5.1B.2.3-003"]
def redCapIntraTables (r : Regime) : List String := periodTables "5.1B.2.3" r

@[req "REQ-38133-5.1B.2.4-002" "REQ-38133-5.1B.2.4-003"]
def redCapInterTables (r : Regime) : List String := periodTables "5.1B.2.4" r

@[req "REQ-38133-5.1B.2.5-002" "REQ-38133-5.1B.2.5-003"]
def redCapEutraTable (r : Regime) : Option String :=
  match r with
  | .asIdle => none
  | .cnEdrx => some "5.1B.2.5-1"
  | .ranEdrx => some "5.1B.2.5-2"

/-- Relaxed measurement tables with a RAN paging time window. -/
@[req "REQ-38133-5.1B.2.9-001" "REQ-38133-5.1B.2.10-001" "REQ-38133-5.1B.2.11-001"]
def relaxedRanTables : List (String × String) :=
  [("4.2B.2.9", "5.1B.2.9-3/4"), ("4.2B.2.10", "5.1B.2.10-3/4"), ("4.2B.2.11", "5.1B.2.11-2")]

@[req "REQ-38133-5.1E.2.3-002" "REQ-38133-5.1E.2.4-002"]
def redCapNtnTables (r : Regime) : List String :=
  match r with
  | .cnEdrx => ["5.1E.2.3-1", "5.1E.2.4-1"]
  | _ => []

/-! ## PRS measurement and carriers (clause 5.1.2.4) -/

/-- Without parallel support, PRS measurement adds one to the number of carriers or layers. -/
def withPrs (n : Nat) (prsConfigured parallelSupport : Bool) : Nat :=
  if prsConfigured && !parallelSupport then n + 1 else n

@[req "REQ-38133-5.1.2.4-005" "REQ-38133-5.1.2.4-006" "REQ-38133-5.1.2.4-007"]
def kCarrier (k : Nat) (prsConfigured parallelSupport : Bool) : Nat :=
  withPrs k prsConfigured parallelSupport

/-! ## Higher priority search (clauses 5.1.2.7 and 5.1E.2.6) -/

/-- `T_higher_priority_search` in seconds; `ptwCycles` is the number of RAN DRX cycles in a
RAN paging time window. -/
@[req "REQ-38133-5.1.2.7-001" "REQ-38133-5.1.2.7-002" "REQ-38133-5.1.2.7-003"
  "REQ-38133-5.1.2.7-004"]
def searchPeriodS (edrxMs : Option Nat) (ptwCycles nLayers : Nat) : Nat :=
  higherPrioritySearchS edrxMs ptwCycles nLayers false

@[req "REQ-38133-5.1.2.7-005" "REQ-38133-5.1.2.7-006"]
def searchPeriodPrsS (edrxMs : Option Nat) (ptwCycles nLayers : Nat)
    (prsConfigured parallelSupport : Bool) : Nat :=
  searchPeriodS edrxMs ptwCycles (withPrs nLayers prsConfigured parallelSupport)

/-- RedCap satellite access: eDRX cycles up to 10.24 s only. -/
@[req "REQ-38133-5.1E.2.6-001" "REQ-38133-5.1E.2.6-002" "REQ-38133-5.1E.2.6-003"]
def searchPeriodNtnRedCapS (edrxMs : Option Nat) (nLayers : Nat) : Nat :=
  higherPrioritySearchS edrxMs 1 nLayers false

/-! ## Small data transmission (clauses 5.2B and 5.5) -/

/-- The transmission is dropped without synchronisation to the serving cell. -/
@[req "REQ-38133-5.2B.2-001" "REQ-38133-5.5.2-001" "REQ-38133-5.5E.2-001"]
def dropSdt (synchronised : Bool) : Bool := !synchronised

/-- With an invalid RSRP the CG-SDT resources are not validated nor used. -/
@[req "REQ-38133-5.2B.3-001" "REQ-38133-5.5.3-001"]
def mayValidateCgSdt (rsrp1Valid rsrp2Valid : Bool) : Bool := rsrp1Valid && rsrp2Valid

/-- The initial CG-SDT transmission is not later than 640 ms after `T2`. -/
@[req "REQ-38133-5.2B.3-002" "REQ-38133-5.5.3-002" "REQ-38133-5.5E.3-001"]
def mayTransmitCgSdt (t2Ms occasionMs : Nat) : Bool := occasionMs ≤ t2Ms + 640

/-- Clause 5.5 applies to FR1 only, except 5.5.4.1. -/
@[req "REQ-38133-5.5D-001"]
def atgClause55Applies (fr2 : Bool) (clause : String) : Bool := !fr2 || clause == "5.5.4.1"

/-! ## Minimisation of drive tests (clause 5.3) -/

inductive MdtLog | measurements | establishmentFailure | linkFailure
  deriving DecidableEq, Repr

@[req "REQ-38133-5.3.1-001" "REQ-38133-5.3.1-002" "REQ-38133-5.3.1-003"
  "REQ-38133-5.3.1-004"]
def mdtLogs : List MdtLog := [.measurements, .establishmentFailure, .linkFailure]

@[req "REQ-38133-5.3C.1-001" "REQ-38133-5.3C.1-002" "REQ-38133-5.3C.1-003"
  "REQ-38133-5.3C.1-004"]
def mdtLogsNtn : List MdtLog := mdtLogs

/-- Clause 5.3D: the clauses of 5.3C with these replacements. -/
@[req "REQ-38133-5.3D.1-001" "REQ-38133-5.3D.1-002" "REQ-38133-5.3D.1-003"
  "REQ-38133-5.3D.1-004"]
def atgClause : String → String
  | "5.3C" => "5.3D"
  | "5.3C.2" => "5.3D.2"
  | "5.3C.3" => "5.3D.3"
  | c => c

@[req "REQ-38133-5.3D.1-005"]
def atgFailureClause : String → String
  | "5.3C.4" => "5.3D.4"
  | c => atgClause c

/-! ## Inactive mode CA/DC measurements and validity (clauses 5.4 and 5.8) -/

@[req "REQ-38133-5.4.1-001" "REQ-38133-5.4.1-002"]
def performsEarlyMeasurement (capability servingSupports inValidityArea : Bool) : Bool :=
  capability && servingSupports && inValidityArea

@[req "REQ-38133-5.8.1-001" "REQ-38133-5.8.1-002"]
def reportsValidated (emrCapability reselectionCapability : Bool) : Bool :=
  emrCapability || reselectionCapability

/-! ## Low power wake-up receiver (clause 5.9) -/

structure Criteria where
  monitoring : Bool
  offloading : Bool
  relaxation : Bool
  deriving DecidableEq, Repr

@[req "REQ-38133-5.9.1-001" "REQ-38133-5.9.1-002"]
def lpWusActions (c : Criteria) : Bool × Bool × Bool :=
  (c.monitoring, c.offloading, c.relaxation && !c.offloading)

/-- The relaxed neighbour clauses apply without idle eDRX and with the criterion fulfilled. -/
def lpRelaxedApplies (edrxIdle relaxationFulfilled : Bool) : Bool :=
  !edrxIdle && relaxationFulfilled

@[req "REQ-38133-5.9.2.5-001" "REQ-38133-5.9.2.5A-001" "REQ-38133-5.9.2.6-001"
  "REQ-38133-5.9.2.6A-001"]
def lpRelaxedClauses (edrxIdle relaxationFulfilled : Bool) : List String :=
  if lpRelaxedApplies edrxIdle relaxationFulfilled then
    ["4.8.2.5", "4.8.2.5A", "4.8.2.6", "4.8.2.6A"]
  else []

/-! ## Examples -/

example : servingPeriodMs false 1 40 320 = 640 := by decide
example : selectionTimeMs true 8 (some 10240) = 81920 := by decide
example : searchPeriodPrsS none 1 3 true false = 240 := by decide

end FiveGLean.TS38133.InactiveReselection
