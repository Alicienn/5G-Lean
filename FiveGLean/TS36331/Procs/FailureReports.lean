/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.13, 5.6.13a and 5.6.26: contents of the SCG and MCG
failure reports

Failure types, ordering of the measured cells and the further fields. The state
changes of the two procedures are in `FiveGLean/TS36331/LinkFailure.lean`.
-/

namespace FiveGLean.TS36331.Procs.FailureReports

/-! ## Ordering of measured cells -/

/-- A measured cell with the quantities that are available. -/
structure Cell where
  pci : Nat
  first : Option Int := none
  second : Option Int := none
  third : Option Int := none
  deriving Repr, DecidableEq

/-- The quantity a frequency is ordered by: the first available one of the
list (RSRP, RSRQ, SINR, or RSCP and EcN0 for UTRA). -/
def sortingQuantity (cells : List Cell) : Cell → Int :=
  if cells.any (·.first.isSome) then fun c => c.first.getD (-1000000)
  else if cells.any (·.second.isSome) then fun c => c.second.getD (-1000000)
  else fun c => c.third.getD (-1000000)

/-- The cells with the best one first. -/
@[req "REQ-36331-5.6.13.5-004" "REQ-36331-5.6.13.5-005" "REQ-36331-5.6.26.4-005"
  "REQ-36331-5.6.26.4-011"]
def bestFirst (cells : List Cell) : List Cell :=
  cells.mergeSort fun a b => decide (sortingQuantity cells b ≤ sortingQuantity cells a)

theorem bestFirst_sorted (l : List Cell) :
    (bestFirst l).Pairwise fun a b => sortingQuantity l b ≤ sortingQuantity l a := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Cell => decide (sortingQuantity l b ≤ sortingQuantity l a))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_iff] at *
      omega)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_iff]
      omega) l
  simpa only [bestFirst, decide_eq_true_iff] using h

/-- No measured cell is lost or added by the ordering. -/
theorem bestFirst_perm (l : List Cell) : (bestFirst l).Perm l := List.mergeSort_perm _ _

@[req "REQ-36331-5.6.13.5-012" "REQ-36331-5.6.26.4-012" "REQ-36331-5.6.26.4-013"]
def interRatResults (frequencies : List (Nat × List Cell)) : List (Nat × List Cell) :=
  (frequencies.filter fun f => !f.2.isEmpty).map fun f => (f.1, bestFirst f.2)

/-! ## The results per E-UTRA measurement object -/

/-- A `measObjectEUTRA` with a measurement identity. -/
structure MeasObject where
  frequency : Nat
  serving : Option Cell := none
  neighbours : List Cell := []
  deriving Repr, DecidableEq

structure FreqResult where
  frequency : Nat
  serving : Option Cell
  neighbours : List Cell
  deriving Repr, DecidableEq

/-- An entry per object with available results: the serving cell, if one is
associated, and the neighbours with the best first. -/
@[req "REQ-36331-5.6.13.5-001" "REQ-36331-5.6.13.5-002" "REQ-36331-5.6.13.5-003"
  "REQ-36331-5.6.13.5-006"]
def freqResults (objects : List MeasObject) : List FreqResult :=
  (objects.filter fun o => o.serving.isSome || !o.neighbours.isEmpty).map fun o =>
    ⟨o.frequency, o.serving, bestFirst o.neighbours⟩

@[req "REQ-36331-5.6.26.4-003" "REQ-36331-5.6.26.4-004" "REQ-36331-5.6.26.4-006"]
def mcgFreqResults (objects : List MeasObject) : List FreqResult := freqResults objects

/-- The location fields, when available. -/
structure Location where
  coordinates : Option Nat := none
  horizontalVelocity : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.13.5-007" "REQ-36331-5.6.13.5-013" "REQ-36331-5.6.13.5-014"]
def locationInfo (detailed : Option Location) : Location := detailed.getD {}

/-! ## SCG failure type (5.6.13.3, 5.6.13.4) -/

/-- What made the UE detect the SCG failure. -/
inductive ScgCause where
  | t313Expiry
  | randomAccess
  | rlcMaxRetransmissions
  | changeFailure
  | uplinkTimingDifference
  deriving Repr, DecidableEq

/-- The `failureType` of `SCGFailureInformation`. -/
inductive FailureType where
  | t313Expiry
  | randomAccessProblem
  | rlcMaxNumRetx
  | scgChangeFailure
  | maxUlTimingDiff
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.13.4-002" "REQ-36331-5.6.13.4-003" "REQ-36331-5.6.13.4-004"
  "REQ-36331-5.6.13.4-005"]
def radioLinkFailureType : ScgCause → FailureType
  | .t313Expiry => .t313Expiry
  | .randomAccess => .randomAccessProblem
  | .rlcMaxRetransmissions => .rlcMaxNumRetx
  | .changeFailure => .scgChangeFailure
  | .uplinkTimingDifference => .maxUlTimingDiff

@[req "REQ-36331-5.6.13.3-002" "REQ-36331-5.6.13.3-003" "REQ-36331-5.6.13.3-004"
  "REQ-36331-5.6.13.4-001"]
def scgFailureType (cause : ScgCause) : FailureType := radioLinkFailureType cause

theorem scgFailureType_injective (a b : ScgCause) (h : scgFailureType a = scgFailureType b) :
    a = b := by
  cases a <;> cases b <;> simp [scgFailureType, radioLinkFailureType] at h ⊢

/-- The contents of `SCGFailureInformation`. -/
structure ScgReport where
  failureType : FailureType
  servFreqList : List (Nat × Cell)
  neighCells : List Cell
  deriving Repr, DecidableEq

/-- The report lists the measured SCG serving cells and the best cells of the
other frequencies, best first, and is submitted to lower layers. -/
@[req "REQ-36331-5.6.13.3-001" "REQ-36331-5.6.13.3-005" "REQ-36331-5.6.13.3-006"
  "REQ-36331-5.6.13.3-007"]
def scgReport (cause : ScgCause) (scgCells : List (Nat × Option Cell)) (nonServing : List Cell) :
    ScgReport :=
  ⟨scgFailureType cause, scgCells.filterMap fun c => c.2.map (c.1, ·), bestFirst nonServing⟩

/-- On initiation in DC the SCG MAC is reset and the SCG transmission
suspended. -/
@[req "REQ-36331-5.6.13.2-001" "REQ-36331-5.6.13.2-003"]
def initiateScgFailure : List String := ["suspend SCG DRBs and split DRBs towards SCG",
  "reset SCG MAC", "stop T307", "send SCG failure information"]

/-! ## NR SCG failure (5.6.13a) -/

/-- A PSCell, by physical cell identity and carrier frequency. -/
abbrev PsCell := Nat × Nat

/-- What the UE knows about the last reconfiguration with sync of the SCG. -/
structure PsCellHistory where
  /-- When the last reconfiguration with sync was executed. -/
  executedAt : Nat
  target : PsCell
  source : Option PsCell := none
  deriving Repr, DecidableEq

structure NrScgReport where
  failureType : Nat
  failedPsCell : PsCell
  timeSinceFailure : Nat
  previousPsCell : Option PsCell
  perRaInfo : Option Nat
  deriving Repr, DecidableEq

/-- For a failed PSCell change or addition the failed cell is the target,
otherwise the PSCell in which the failure was declared; the previous PSCell is
given when the last reconfiguration with sync led into the failed one. -/
@[req "REQ-36331-5.6.13.5-009" "REQ-36331-5.6.13.5-016" "REQ-36331-5.6.13.5-017"
  "REQ-36331-5.6.13.5-018"]
def nrScgReport (failureType : Nat) (changeFailure : Bool) (current : PsCell)
    (h : PsCellHistory) (now : Nat) (raInfo : Option Nat) : NrScgReport :=
  let failed := if changeFailure then h.target else current
  { failureType := failureType
    failedPsCell := failed
    timeSinceFailure := now - h.executedAt
    previousPsCell := if h.target == failed then h.source else none
    perRaInfo := raInfo }

/-- In the other cases the report names the PSCell in which the failure was
declared, and the source of the change that led into it. -/
@[req "REQ-36331-5.6.13.5-019" "REQ-36331-5.6.13.5-020" "REQ-36331-5.6.13.5-021"]
theorem otherFailure_names_current (t : Nat) (h : PsCellHistory) (now : Nat)
    (ra : Option Nat) :
    let r := nrScgReport t false h.target h now ra
    r.failedPsCell = h.target ∧ r.previousPsCell = h.source ∧
      r.timeSinceFailure = now - h.executedAt := by
  simp [nrScgReport]

@[req "REQ-36331-5.6.13.5-010"]
theorem report_carries_failure_type (t : Nat) (b : Bool) (c : PsCell) (h : PsCellHistory)
    (now : Nat) (ra : Option Nat) : (nrScgReport t b c h now ra).failureType = t := rfl

/-- The random access information is given for a synchronisation failure, or a
random access problem while T304 was running. -/
@[req "REQ-36331-5.6.13.5-015"]
def includesPerRaInfo (supportsMro syncFailure randomAccessProblem t304Running : Bool) : Bool :=
  supportsMro && (syncFailure || (randomAccessProblem && t304Running))

/-! ## MCG failure information (5.6.26) -/

/-- The fast MCG link recovery needs AS security with SRB2 and a DRB. -/
@[req "REQ-36331-5.6.26.1-001"]
def mayRecoverMcg (connected securityActivated srb2AndDrb : Bool) : Bool :=
  connected && securityActivated && srb2AndDrb

/-- The steps on initiation. -/
@[req "REQ-36331-5.6.26.2-001" "REQ-36331-5.6.26.2-007" "REQ-36331-5.6.26.2-008"]
def initiateMcgFailure (cho cpc : Bool) : List String :=
  ["stop T310", "stop T312", "suspend MCG transmission except SRB0", "reset MCG MAC"] ++
    (if cho then ["stop CHO evaluation"] else []) ++
    (if cpc then ["stop CPC evaluation"] else []) ++ ["send MCG failure information"]

/-- What made the UE detect the MCG failure. -/
inductive McgCause where
  | t310Expiry
  | t312Expiry
  | randomAccess
  | rlcMaxRetransmissions
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.26.3-001" "REQ-36331-5.6.26.3-002" "REQ-36331-5.6.26.3-003"
  "REQ-36331-5.6.26.4-002"]
def mcgFailureType : McgCause → String
  | .t310Expiry => "t310-Expiry"
  | .t312Expiry => "t312-Expiry"
  | .randomAccess => "randomAccessProblem"
  | .rlcMaxRetransmissions => "rlc-MaxNumRetx"

@[req "REQ-36331-5.6.26.3-004" "REQ-36331-5.6.26.3-005" "REQ-36331-5.6.26.4-001"]
theorem mcgFailureType_injective (a b : McgCause) (h : mcgFailureType a = mcgFailureType b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (revert h; decide)

/-- The primary path of a split SRB1. -/
inductive Path where
  | mcg
  | scg
  deriving Repr, DecidableEq

/-- Without PDCP duplication a split SRB1 whose primary path is the MCG moves it
to the SCG. -/
@[req "REQ-36331-5.6.26.4-014"]
def primaryPathAfter (splitSrb1 duplication : Bool) (path : Path) : Path :=
  if splitSrb1 && !duplication then .scg else path

/-- T316 starts and the report goes on split SRB1, or embedded on SRB3. -/
@[req "REQ-36331-5.6.26.4-007"]
def submitMcgFailure (splitSrb1 : Bool) : List String :=
  ["start T316", if splitSrb1 then "SRB1" else "SRB3 in ULInformationTransferMRDC"]

/-- T316 expiry leads to connection re-establishment. -/
@[req "REQ-36331-5.6.26.5-001"]
def onT316 (expired : Bool) : Option String :=
  if expired then some "re-establishment" else none

end FiveGLean.TS36331.Procs.FailureReports
