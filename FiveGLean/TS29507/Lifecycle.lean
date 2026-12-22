/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Notify

/-!
# TS 29.507 clauses 4.2.5 and 5.3: lifecycle of the Individual AM Policy Association

The PCF holds the associations in a store; creation, update, read and deletion are transitions of
that store. The AMF side records how a termination request leads to the deletion.
-/

namespace FiveGLean.TS29507.Lifecycle

open FiveGLean.Spec FiveGLean.TS29507

/-- The stored associations, by identifier, with the next free identifier. -/
structure Store where
  next : Nat := 0
  entries : List (Nat × Create.Association) := []

/-- The identifiers in use. -/
def Store.ids (s : Store) : List Nat := s.entries.map Prod.fst

/-- All identifiers are below the next one to assign. -/
def Store.Wf (s : Store) : Prop := ∀ i ∈ s.ids, i < s.next

/-- A request to the PCF. -/
inductive Op where
  | create (request : Create.Request)
  | read (polAssoId : Nat)
  | update (polAssoId : Nat) (request : Update.UpdateRequest)
  | delete (polAssoId : Nat)

/-- The answer of the PCF. -/
inductive Reply where
  | created (polAssoId : Nat)
  | ok
  | noContent
  | error (error : AppError)
  deriving DecidableEq, Repr

/-- The association with a given identifier. -/
def Store.find (s : Store) (id : Nat) : Option Create.Association :=
  (s.entries.find? fun e => e.1 == id).map Prod.snd

/-- One step of the PCF: deletion removes the association and answers 204; an unknown identifier
gives 404 "POLICY_ASSOCIATION_NOT_FOUND". -/
@[req "REQ-29507-4.2.5-005" "REQ-29507-4.2.5-006" "REQ-29507-4.2.5-007"]
def step (d : Create.PcfData) (s : Store) : Op → Store × Reply
  | .create r =>
    match Create.handle d s.next r with
    | .created id a => ({ next := s.next + 1, entries := (id, a) :: s.entries }, .created id)
    | .rejected e => (s, .error e)
  | .read id =>
    if (s.find id).isSome then (s, .ok) else (s, .error .policyAssociationNotFound)
  | .update id q =>
    match s.find id with
    | none => (s, .error .policyAssociationNotFound)
    | some a =>
      match Update.handle d a.request q with
      | .ok b => ({ s with entries := s.entries.map fun e =>
          if e.1 == id then (id, b) else e }, .ok)
      | .redirect _ => (s, .ok)
      | .rejected e => (s, .error e)
  | .delete id =>
    if (s.find id).isSome then
      ({ s with entries := s.entries.filter fun e => e.1 != id }, .noContent)
    else (s, .error .policyAssociationNotFound)

theorem Store.find_eq_none (s : Store) (id : Nat) (h : id ∉ s.ids) : s.find id = none := by
  unfold Store.find
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he
  simp only [beq_iff_eq]
  intro hc
  exact h (List.mem_map.mpr ⟨e, he, hc⟩)

/-- After a deletion, the association is gone. -/
theorem delete_removes (d : Create.PcfData) (s : Store) (id : Nat) :
    id ∉ (step d s (.delete id)).1.ids := by
  simp only [step]
  split
  · simp [Store.ids]
  · rename_i h
    intro hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact h (by
      simp only [Store.find, Option.isSome_map, List.find?_isSome]
      exact ⟨e, he, by simp⟩)

/-- Deleting twice gives 404 the second time. -/
theorem delete_twice (d : Create.PcfData) (s : Store) (id : Nat) :
    (step d (step d s (.delete id)).1 (.delete id)).2 = .error .policyAssociationNotFound := by
  have h := Store.find_eq_none _ _ (delete_removes d s id)
  generalize (step d s (.delete id)).1 = t at h
  simp [step, h]

/-- A created association gets a fresh identifier and the store stays well formed. -/
theorem create_fresh (d : Create.PcfData) (s : Store) (r : Create.Request) (id : Nat)
    (hw : s.Wf) (h : (step d s (.create r)).2 = .created id) :
    id ∉ s.ids ∧ (step d s (.create r)).1.Wf := by
  unfold step at h ⊢
  cases hc : Create.handle d s.next r with
  | rejected e => simp [hc] at h
  | created i a =>
    have hi := (Create.created_known hc).2
    simp only [hc, Reply.created.injEq] at h ⊢
    subst h hi
    refine ⟨fun hm => Nat.lt_irrefl _ (hw _ hm), ?_⟩
    intro j hj
    simp only [Store.ids, List.map_cons, List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hw j hj)

/-! ## The AMF side -/

/-- Why the AMF deletes the association. -/
structure DeleteCause where
  /-- The UE context is terminated (de-registration...). -/
  contextTerminated : Bool := false
  /-- The UE moved to EPS and has no non-3GPP access to the 5GC. -/
  movedToEpsOnly : Bool := false
  /-- The UDM sets the indicator to disabled (non-roaming). -/
  indicatorDisabled : Bool := false
  /-- The old AMF, at relocation: the resource URI is not transferred. -/
  uriNotTransferred : Bool := false
  /-- The old AMF, at relocation: the new AMF does not reuse the resource. -/
  notReused : Bool := false

/-- The AMF requests the deletion in each of these cases. -/
@[req "REQ-29507-4.2.5-001" "REQ-29507-4.2.5-002" "REQ-29507-4.2.5-003"]
def mustDelete (c : DeleteCause) : Bool :=
  c.contextTerminated || c.movedToEpsOnly || c.indicatorDisabled || c.uriNotTransferred ||
    c.notReused

/-- The resource URI of an association. -/
@[req "REQ-29507-4.2.5-004"]
def deleteUri (apiRoot polAssoId : String) : String :=
  apiRoot ++ "/npcf-am-policy-control/v1/policies/" ++ polAssoId

/-- The AMF context of an association after a termination request. -/
structure AmfContext where
  policiesApplied : Bool
  contextKept : Bool
  deletePending : Bool

/-- After processing a termination request the AMF drops the association context, keeps applying
the provisioned policies and invokes the deletion. -/
@[req "REQ-29507-4.2.4.3-006"]
def onTerminate (c : AmfContext) : AmfContext :=
  { c with contextKept := false, deletePending := true }

theorem terminate_keeps_policies (c : AmfContext) :
    (onTerminate c).policiesApplied = c.policiesApplied := rfl

#guard mustDelete { movedToEpsOnly := true } && !mustDelete {}

end FiveGLean.TS29507.Lifecycle
