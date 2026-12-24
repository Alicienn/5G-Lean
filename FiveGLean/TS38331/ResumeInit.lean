/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.AccessControl

/-!
# TS 38.331 clause 5.3.13.2: access category and cause of a resume

The access category and resume cause by trigger, and what barring does. The
releases from the stored context and the defaults applied are in `Resume`; the
timers are those of the UE machine.
-/

namespace FiveGLean.TS38331.ResumeInit

open FiveGLean.Spec

/-! ## Access category and cause -/

inductive Trigger where
  /-- Paging, a resume indication or multicast reception. -/
  | network
  | upperLayers
  | rnaUpdate
  | srsPositioning
  | reselectionWithValidityArea
  deriving Repr, DecidableEq

structure Request where
  trigger : Trigger
  emergency : Bool := false
  afterMpsRedirect : Bool := false
  upperCategory : Option Nat := none
  upperCause : String := "mo-Data"
  /-- The resume is for multicast reception. -/
  multicast : Bool := false
  /-- The Access Identities and redirect history of the access attempt. -/
  attempt : Uac.Attempt := {}
  deriving Repr, DecidableEq

structure Choice where
  category : Option Nat := none
  cause : Option String := none
  deriving Repr, DecidableEq

/-- The choice for SRS positioning: emergency takes category 2, otherwise the
dedicated cause. -/
@[req "REQ-38331-5.3.13.2-008" "REQ-38331-5.3.13.2-009" "REQ-38331-5.3.13.2-010"]
def srsChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" }
  else { cause := some "srs-PosConfigOrActivationReq" }

@[req "REQ-38331-5.3.13.2-007" "REQ-38331-5.3.13.2-011"]
def upperChoice (r : Request) : Choice :=
  if r.afterMpsRedirect then
    { category := r.upperCategory, cause := some "mps-PriorityAccess" }
  else { category := r.upperCategory, cause := some r.upperCause }

@[req "REQ-38331-5.3.13.2-012" "REQ-38331-5.3.13.2-013" "REQ-38331-5.3.13.2-014"]
def rnaChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" } else { category := some 8 }

@[req "REQ-38331-5.3.13.2-018" "REQ-38331-5.3.13.2-019" "REQ-38331-5.3.13.2-020"
  "REQ-38331-5.3.13.2-021"]
def reselectionChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" }
  else { category := some 8, cause := some "srs-PosConfigOrActivationReq" }

@[req "REQ-38331-5.3.13.2-003" "REQ-38331-5.3.13.2-005"]
def choice (r : Request) : Choice :=
  match r.trigger with
  | .network => { category := some 0 }
  | .upperLayers => upperChoice r
  | .rnaUpdate => rnaChoice r.emergency
  | .srsPositioning => if r.afterMpsRedirect then upperChoice r else srsChoice r.emergency
  | .reselectionWithValidityArea => reselectionChoice r.emergency

structure Outcome where
  proceed : Bool
  pendingRnaUpdate : Bool
  deriving Repr, DecidableEq

/-- What unified access control looks at in the cell. -/
structure CellUac where
  sib1 : Uac.Sib1Uac := {}
  state : Uac.State := {}
  rand : Fin 100 := 0
  timerRand : Fin 100 := 0
  deriving Repr, DecidableEq

/-- The category that unified access control is run with: the selected one for
paging, a resume indication, multicast and an RNA update, the one of upper
layers when they triggered the resume. -/
def uacCategory (r : Request) : Option Nat :=
  match r.trigger with
  | .upperLayers | .srsPositioning => r.upperCategory
  | .network | .rnaUpdate => (choice r).category
  | .reselectionWithValidityArea => none

/-- The unified access control of 5.3.14 for this resume, with the barring
state it leaves and whether the attempt is allowed. -/
@[req "REQ-38331-5.3.13.2-004" "REQ-38331-5.3.13.2-005"]
def performUac (r : Request) (cell : CellUac) : Uac.State × Bool :=
  match uacCategory r with
  | some c => Uac.apply cell.sib1 cell.state c r.multicast r.attempt cell.rand cell.timerRand
  | none => (cell.state, true)

/-- A barred RNA update stays pending; a barred access ends the procedure. -/
@[req "REQ-38331-5.3.13.2-015" "REQ-38331-5.3.13.2-016" "REQ-38331-5.3.13.2-017"
  "REQ-38331-5.3.13.2-089"]
def accessControl (r : Request) (cell : CellUac) : Outcome :=
  if (performUac r cell).2 then { proceed := true, pendingRnaUpdate := false }
  else { proceed := false, pendingRnaUpdate := r.trigger == .rnaUpdate }

theorem rna_pending_only_when_barred (r : Request) (cell : CellUac)
    (h : (accessControl r cell).pendingRnaUpdate = true) :
    (performUac r cell).2 = false ∧ r.trigger = .rnaUpdate := by
  unfold accessControl at h
  split at h
  · simp at h
  · rename_i b
    exact ⟨by simpa using b, by simpa using h⟩

/-- After barring of Access Category 8 or 2 is alleviated, a pending RNA update
resumes the connection when upper layers do not ask for it. -/
@[req "REQ-38331-5.3.13.8-003"]
def rnaUpdateAfterAlleviation (category : Nat) (upperLayersRequest pendingRnaUpdate : Bool) :
    Option String :=
  if (category == 8 || category == 2) && !upperLayersRequest && pendingRnaUpdate then
    some "rna-Update"
  else none

theorem emergency_uses_category_two (r : Request) (e : r.emergency = true)
    (m : r.afterMpsRedirect = false) (t : r.trigger ≠ .network) (u : r.trigger ≠ .upperLayers) :
    (choice r).category = some 2 := by
  unfold choice
  cases k : r.trigger <;> simp_all [rnaChoice, srsChoice, reselectionChoice]

/-! ## Examples -/

#guard choice { trigger := .rnaUpdate } = { category := some 8 }
#guard accessControl { trigger := .rnaUpdate } {} =
  { proceed := true, pendingRnaUpdate := false }
#guard accessControl { trigger := .network } { state := { t302 := true } } =
  { proceed := true, pendingRnaUpdate := false }
#guard accessControl { trigger := .rnaUpdate }
  { sib1 := { infoSets := [{ factor := 0, time := 4 }], common := some [(8, 1)] } } =
  { proceed := false, pendingRnaUpdate := true }

end FiveGLean.TS38331.ResumeInit
