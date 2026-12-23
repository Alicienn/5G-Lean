/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.11.3:
the content of `VarRLF-Report`

The declaration and the recovery are in `LinkFailure.lean`, the other failure
events in `RlfActions.lean`.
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
  /-- Support of the radio link failure report for Inter-RAT MRO (UTRA). -/
  supportsUtraMro : Bool := true
  /-- Support of the radio link failure report for Inter-RAT MRO NR. -/
  supportsNrMro : Bool := true
  supportsVoiceFallbackReport : Bool := true
  supportsQci1Indication : Bool := true
  deriving Repr, DecidableEq

/-- `VarRLF-Report`. -/
structure Report where
  plmns : List Nat
  lastServing : Meas
  neighbours : List Meas
  location : Option (Nat × Option Nat)
  failedCell : Option (Nat ⊕ (Nat × Nat))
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

/-- An intra E-UTRA handover: the previous PCell and the time since. -/
@[req "REQ-36331-5.3.11.3-031" "REQ-36331-5.3.11.3-032"]
def keptIntra (previousCell elapsed : Nat) : Option LastHandover :=
  some (.intraEutra previousCell elapsed)

/-- A handover from UTRA, if the UE supports its report. -/
@[req "REQ-36331-5.3.11.3-033" "REQ-36331-5.3.11.3-034"]
def keptUtra (c : Context) (previousCell elapsed : Nat) : Option LastHandover :=
  if c.supportsUtraMro then some (.fromUtra previousCell elapsed) else none

/-- A handover from NR, if the UE supports its report, with the voice fallback
flag. -/
@[req "REQ-36331-5.3.11.3-035" "REQ-36331-5.3.11.3-036" "REQ-36331-5.3.11.3-037"]
def keptNr (c : Context) (previousCell elapsed : Nat) (voice : Bool) : Option LastHandover :=
  if c.supportsNrMro then
    some (.fromNr previousCell elapsed (voice && c.supportsVoiceFallbackReport))
  else none

/-- What is kept of the last handover. -/
def keptHandover (c : Context) : LastHandover → Option LastHandover
  | .intraEutra p e => keptIntra p e
  | .fromUtra p e => keptUtra c p e
  | .fromNr p e voice => keptNr c p e voice

/-- The WLAN and Bluetooth results by decreasing strength, and the location. -/
@[req "REQ-36331-5.3.11.3-025" "REQ-36331-5.3.11.3-026" "REQ-36331-5.3.11.3-027"
  "REQ-36331-5.3.11.3-028"]
def radioLogs (c : Context) :
    List (Nat × Int) × List (Nat × Int) × Option (Nat × Option Nat) :=
  (if c.nbIot then [] else byStrength (·.2) c.wlan,
    if c.nbIot then [] else byStrength (·.2) c.bluetooth, c.location)

/-- The failed PCell: its global identity, else the physical one, and its
tracking area. -/
@[req "REQ-36331-5.3.11.3-029" "REQ-36331-5.3.11.3-030"]
def failedPCell (c : Context) : Option (Nat ⊕ (Nat × Nat)) × Option Nat :=
  (match c.cellId with
    | some i => some (.inl i)
    | none => if c.nbIot then none else some (.inr c.physical),
    if c.nbIot then none else c.tac)

/-- `connectionFailureType`. -/
inductive FailureType
  | rlf
  deriving Repr, DecidableEq

/-- The failure type of a radio link failure, not set in NB-IoT. -/
@[req "REQ-36331-5.3.11.3-039"]
def connectionFailureType (c : Context) : Option FailureType :=
  if c.nbIot then none else some .rlf

/-- Failure type, C-RNTI and cause, none of them in NB-IoT. -/
@[req "REQ-36331-5.3.11.3-040" "REQ-36331-5.3.11.3-041"]
def failureType (c : Context) : Bool × Option Nat × Option Nat :=
  (!c.nbIot, if c.nbIot then none else some c.crnti, if c.nbIot then none else some c.cause)

/-- Whether a DRB with QCI 1 was established. -/
@[req "REQ-36331-5.3.11.3-038"]
def qci1Indication (c : Context) : Bool := !c.nbIot && c.supportsQci1Indication && c.qci1Drb

/-- The radio link failure information stored in `VarRLF-Report`, which
replaces any earlier one: EPLMNs, the last serving cell and the other measured
cells best first, with the parts above. NB-IoT stores a smaller set. -/
@[req "REQ-36331-5.3.11.3-005" "REQ-36331-5.3.11.3-006" "REQ-36331-5.3.11.3-007"
  "REQ-36331-5.3.11.3-008"]
def build (c : Context) : Report :=
  { plmns := c.eplmns, lastServing := c.serving
    neighbours :=
      if c.nbIot then []
      else byStrength (·.rsrp) (c.neighbours.filter fun m => m.cell != c.serving.cell)
    location := (radioLogs c).2.2
    failedCell := (failedPCell c).1
    tac := (failedPCell c).2
    handover := if c.nbIot then none else c.handover.bind (keptHandover c)
    qci1 := qci1Indication c
    isRlf := (failureType c).1
    crnti := (failureType c).2.1
    cause := (failureType c).2.2
    wlan := (radioLogs c).1
    bluetooth := (radioLogs c).2.1 }

/-- The PCell is not listed among the neighbours. -/
theorem pcell_excluded (c : Context) : ∀ m ∈ (build c).neighbours, m.cell ≠ c.serving.cell := by
  intro m h
  cases hn : c.nbIot
  · simp only [build, hn, Bool.false_eq_true, ite_false, byStrength] at h
    have := (List.mergeSort_perm _ _).mem_iff.mp h
    simpa using (List.mem_filter.mp this).2
  · simp [build, hn] at h

/-- NB-IoT stores no lists of other technologies, no C-RNTI and no cause. -/
theorem nb_minimal (c : Context) (h : c.nbIot = true) :
    (build c).wlan = [] ∧ (build c).bluetooth = [] ∧ (build c).isRlf = false ∧
      (build c).crnti = none ∧ (build c).cause = none := by
  simp [build, radioLogs, failureType, h]

end FiveGLean.TS36331.RlfReport
