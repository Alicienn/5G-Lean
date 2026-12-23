/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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
  barred : Bool := false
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

/-- A barred RNA update stays pending; a barred access ends the procedure. -/
@[req "REQ-38331-5.3.13.2-015" "REQ-38331-5.3.13.2-016" "REQ-38331-5.3.13.2-017"
  "REQ-38331-5.3.13.2-089"]
def accessControl (r : Request) : Outcome :=
  if r.barred then { proceed := false, pendingRnaUpdate := r.trigger == .rnaUpdate }
  else { proceed := true, pendingRnaUpdate := false }

theorem rna_pending_only_when_barred (r : Request) (h : (accessControl r).pendingRnaUpdate = true) :
    r.barred = true ∧ r.trigger = .rnaUpdate := by
  unfold accessControl at h
  split at h
  · rename_i b
    exact ⟨b, by simpa using h⟩
  · simp at h

theorem emergency_uses_category_two (r : Request) (e : r.emergency = true)
    (m : r.afterMpsRedirect = false) (t : r.trigger ≠ .network) (u : r.trigger ≠ .upperLayers) :
    (choice r).category = some 2 := by
  unfold choice
  cases k : r.trigger <;> simp_all [rnaChoice, srsChoice, reselectionChoice]

/-! ## Examples -/

#guard choice { trigger := .rnaUpdate } = { category := some 8 }
#guard accessControl { trigger := .rnaUpdate, barred := true } =
  { proceed := false, pendingRnaUpdate := true }

end FiveGLean.TS38331.ResumeInit
