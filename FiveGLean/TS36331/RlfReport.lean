/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.11.3 to 5.3.11.3b: the radio link failure report,
DAPS source failure, SCG and duplication failures

The declaration and the recovery are in `LinkFailure.lean`; here the content of
`VarRLF-Report` and the other failure events.
-/

namespace FiveGLean.TS36331.RlfReport

/-- A measured cell. -/
structure Meas where
  cell : Nat
  rsrp : Int
  rsrq : Int
  deriving Repr, DecidableEq

/-- How the last handover before the failure was done. -/
inductive LastHandover
  | intraEutra (previousCell elapsed : Nat)
  | fromUtra (previousCell elapsed : Nat)
  | fromNr (previousCell elapsed : Nat) (voiceFallback : Bool)
  deriving Repr, DecidableEq

/-- What the UE knows when the failure is detected. -/
structure Context where
  eplmns : List Nat
  nbIot : Bool := false
  serving : Meas
  /-- Measured neighbours, the PCell excluded. -/
  neighbours : List Meas := []
  location : Option (Nat × Option Nat) := none
  cellId : Option Nat := none
  physical : Nat × Nat := (0, 0)
  tac : Option Nat := none
  handover : Option LastHandover := none
  qci1Drb : Bool := false
  crnti : Nat := 0
  cause : Nat := 0
  wlan : List (Nat × Int) := []
  bluetooth : List (Nat × Int) := []
  deriving Repr, DecidableEq

/-- `VarRLF-Report`. -/
structure Report where
  plmns : List Nat
  lastServing : Meas
  neighbours : List Meas
  location : Option (Nat × Option Nat)
  failedCell : Nat ⊕ (Nat × Nat)
  tac : Option Nat
  handover : Option LastHandover
  qci1 : Bool
  isRlf : Bool
  crnti : Option Nat
  cause : Option Nat
  wlan : List (Nat × Int)
  bluetooth : List (Nat × Int)
  deriving Repr, DecidableEq

/-- Stronger first. -/
def byStrength {α : Type} (value : α → Int) (l : List α) : List α :=
  l.mergeSort fun a b => decide (value b ≤ value a)

/-- A fresh report replaces the stored one. -/
@[req "REQ-36331-5.3.11.3-005" "REQ-36331-5.3.11.3-006" "REQ-36331-5.3.11.3-007"
  "REQ-36331-5.3.11.3-008"]
def build (c : Context) : Report :=
  { plmns := c.eplmns, lastServing := c.serving
    neighbours := if c.nbIot then [] else byStrength (·.rsrp) c.neighbours
    location := c.location
    failedCell := match c.cellId with
      | some i => .inl i
      | none => .inr c.physical
    tac := if c.nbIot then none else c.tac
    handover := if c.nbIot then none else c.handover
    qci1 := !c.nbIot && c.qci1Drb
    isRlf := !c.nbIot
    crnti := if c.nbIot then none else some c.crnti
    cause := if c.nbIot then none else some c.cause
    wlan := if c.nbIot then [] else byStrength (·.2) c.wlan
    bluetooth := if c.nbIot then [] else byStrength (·.2) c.bluetooth }

/-- Location fields and the identity of the failed cell. -/
@[req "REQ-36331-5.3.11.3-027" "REQ-36331-5.3.11.3-028" "REQ-36331-5.3.11.3-029"
  "REQ-36331-5.3.11.3-030"]
theorem location_and_cell (c : Context) (i : Nat) (h : c.cellId = some i) :
    (build c).location = c.location ∧ (build c).failedCell = .inl i := by
  simp [build, h]

/-- The previous cell and the elapsed time depend on where the last handover
came from. -/
@[req "REQ-36331-5.3.11.3-031" "REQ-36331-5.3.11.3-032" "REQ-36331-5.3.11.3-033"
  "REQ-36331-5.3.11.3-034"]
theorem handover_kept (c : Context) (h : c.nbIot = false) :
    (build c).handover = c.handover := by
  simp [build, h]

/-- The NR source carries the voice fallback flag; the QCI 1 bearer, the failure
type, C-RNTI and cause are recorded except for NB-IoT. -/
@[req "REQ-36331-5.3.11.3-035" "REQ-36331-5.3.11.3-036" "REQ-36331-5.3.11.3-037"
  "REQ-36331-5.3.11.3-038"]
theorem rlf_fields (c : Context) (h : c.nbIot = false) :
    (build c).isRlf = true ∧ (build c).crnti = some c.crnti ∧
      (build c).cause = some c.cause ∧ (build c).qci1 = c.qci1Drb := by
  simp [build, h]

/-- NB-IoT stores none of the lists of other technologies. -/
@[req "REQ-36331-5.3.11.3-025" "REQ-36331-5.3.11.3-026" "REQ-36331-5.3.11.3-039"
  "REQ-36331-5.3.11.3-040"]
theorem nb_minimal (c : Context) (h : c.nbIot = true) :
    (build c).wlan = [] ∧ (build c).bluetooth = [] ∧ (build c).isRlf = false ∧
      (build c).crnti = none := by
  simp [build, h]

/-- The cause is also omitted for NB-IoT. -/
@[req "REQ-36331-5.3.11.3-041"]
theorem nb_no_cause (c : Context) (h : c.nbIot = true) : (build c).cause = none := by
  simp [build, h]

/-- The source connection of a DAPS handover fails while T304 runs. -/
structure SourceRlf where
  suspendDrbs : Bool
  resetMac : Bool
  releaseConnection : Bool
  deriving Repr, DecidableEq

/-- All three actions on the source MCG. -/
@[req "REQ-36331-5.3.11.3-016" "REQ-36331-5.3.11.3-017" "REQ-36331-5.3.11.3-018"
  "REQ-36331-5.3.11.3-019"]
def sourceFailure : SourceRlf := ⟨true, true, true⟩

/-- What an SCG radio link failure leads to. -/
inductive ScgOutcome
  /-- The SCG failure information procedure. -/
  | scgFailureInformation
  | reestablishment
  deriving Repr, DecidableEq

/-- Under NE-DC with suspended MCG transmission the UE re-establishes. -/
@[req "REQ-36331-5.3.11.3-010" "REQ-36331-5.3.11.3-011" "REQ-36331-5.3.11.3-012"]
def scgOutcome (dc mcgSuspended : Bool) : ScgOutcome :=
  if dc || !mcgSuspended then .scgFailureInformation else .reestablishment

/-- A retransmission limit reached on an SCell only reports duplication failure. -/
inductive Event
  | duplicationFailure
  | earlyOutOfSync
  | earlyInSync
  deriving Repr, DecidableEq

/-- What the UE sends for each event. -/
inductive Message
  | failureInformation
  | ueAssistanceInformation
  deriving Repr, DecidableEq

/-- The early out of sync and in sync events use assistance information. -/
@[req "REQ-36331-5.3.11.3-014" "REQ-36331-5.3.11.3-022" "REQ-36331-5.3.11.3-024"]
def message : Event → Message
  | .duplicationFailure => .failureInformation
  | .earlyOutOfSync => .ueAssistanceInformation
  | .earlyInSync => .ueAssistanceInformation

end FiveGLean.TS36331.RlfReport
