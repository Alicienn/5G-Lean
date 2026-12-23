/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# The Handover Restriction List and CS Fallback (clauses 8.3.1, 8.3.4, 8.4.2, 9.2.1.22)

Which roaming and access restrictions the eNB applies when it selects the target of a mobility
action.
-/

namespace FiveGLean.TS36413

/-- The `Handover Restriction List` IE (the parts that restrict targets). -/
structure Restrictions where
  servingPlmn : Nat
  equivalentPlmns : List Nat := []
  forbiddenTas : List Nat := []
  forbiddenLas : List Nat := []
  forbiddenRats : List Nat := []
  deriving DecidableEq, Repr

/-- The `CS Fallback Indicator` IE with the `Additional CS Fallback Indicator`. -/
inductive CsFallback where
  | absent
  | required
  /-- "CS Fallback High Priority" with the additional indicator absent. -/
  | highPriority
  /-- "CS Fallback High Priority" with the additional indicator "no restriction". -/
  | highPriorityNoRestriction
  deriving DecidableEq, Repr

/-- The situation in which the eNB selects a mobility target. -/
structure RestrictionContext where
  stored : Option Restrictions
  /-- One of the E-RABs has a particular ARP value (TS 23.401). -/
  particularArp : Bool := false
  csfb : CsFallback := .absent
  /-- A suitable target exists when the stored list is applied. -/
  suitableTarget : Bool := true

/-- The restrictions that apply: none without a list, none when an E-RAB has a particular ARP
value, none for high priority CS Fallback with "no restriction", and for high priority CS
Fallback without the additional indicator, none when the list leaves no suitable target. -/
@[req "REQ-36413-8.3.1.2-026" "REQ-36413-8.3.1.2-027" "REQ-36413-8.3.1.2-028"]
def applicable (c : RestrictionContext) : Option Restrictions :=
  match c.stored with
  | none => none
  | some r =>
    if c.particularArp then none
    else match c.csfb with
      | .highPriorityNoRestriction => none
      | .highPriority => if c.suitableTarget then some r else none
      | _ => some r

/-- Without a Handover Restriction List there is no roaming and no access restriction. -/
@[req "REQ-36413-8.4.2.2-005" "REQ-36413-8.6.2.2-008"]
theorem no_list_no_restriction (c : RestrictionContext) (h : c.stored = none) :
    applicable c = none := by
  simp [applicable, h]

/-- A particular ARP value lifts the restrictions. -/
@[req "REQ-36413-8.4.2.2-003"]
theorem particular_arp_unrestricted (c : RestrictionContext) (h : c.particularArp = true) :
    applicable c = none := by
  unfold applicable
  split <;> simp [h]

/-- With high priority CS Fallback the list is applied only if it leaves a target; with "no
restriction" never. -/
@[req "REQ-36413-8.3.1.2-029" "REQ-36413-8.3.1.2-030" "REQ-36413-8.3.4.2-013"]
theorem csfb_high_priority (c : RestrictionContext) (r : Restrictions) (h : c.stored = some r)
    (hp : c.particularArp = false) :
    (c.csfb = .highPriorityNoRestriction → applicable c = none) ∧
    (c.csfb = .highPriority → c.suitableTarget = false → applicable c = none) ∧
    (c.csfb = .highPriority → c.suitableTarget = true → applicable c = some r) := by
  refine ⟨fun hc => ?_, fun hc ht => ?_, fun hc ht => ?_⟩
  · simp [applicable, h, hp, hc]
  · simp [applicable, h, hp, hc, ht]
  · simp [applicable, h, hp, hc, ht]

/-- A cell of a possible mobility target. -/
structure TargetCell where
  plmn : Nat
  tac : Nat
  lac : Nat := 0
  rat : Nat := 0
  deriving DecidableEq, Repr

/-- Whether the applicable restrictions allow the target. -/
@[req "REQ-36413-8.3.1.2-024" "REQ-36413-8.4.2.2-004"
  "REQ-36413-8.6.2.2-005" "REQ-36413-8.6.2.2-006"]
def targetAllowed (c : RestrictionContext) (t : TargetCell) : Bool :=
  match applicable c with
  | none => true
  | some r =>
    (t.plmn == r.servingPlmn || r.equivalentPlmns.contains t.plmn) &&
      !r.forbiddenTas.contains t.tac && !r.forbiddenLas.contains t.lac &&
      !r.forbiddenRats.contains t.rat

/-- The SCG of dual connectivity is selected with the same restrictions. -/
@[req "REQ-36413-8.6.2.2-007" "REQ-36413-8.4.4.2-039"
  "REQ-36413-8.4.4.2-040" "REQ-36413-8.4.4.2-041"]
def selectScg (c : RestrictionContext) (cells : List TargetCell) : List TargetCell :=
  cells.filter (targetAllowed c)

/-- A target for a subsequent mobility action is chosen among the allowed cells. With high
priority CS Fallback without the additional indicator the eNB may use the list. -/
@[req "REQ-36413-8.3.1.2-025" "REQ-36413-8.3.4.2-009"]
def selectTarget (c : RestrictionContext) (cells : List TargetCell) : Option TargetCell :=
  cells.find? (targetAllowed c)

theorem selected_allowed (c : RestrictionContext) (cells : List TargetCell) (t : TargetCell)
    (h : selectTarget c cells = some t) : targetAllowed c t = true := by
  simpa using List.find?_some h

/-- A received list overwrites the previously stored one. -/
@[req "REQ-36413-9.2.1.22-001"]
def storeRestrictions (stored received : Option Restrictions) : Option Restrictions :=
  received.orElse fun _ => stored

theorem received_overwrites (stored : Option Restrictions) (r : Restrictions) :
    storeRestrictions stored (some r) = some r := rfl

end FiveGLean.TS36413
