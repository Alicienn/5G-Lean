/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Retrieve UE Context and Partial UE Context Transfer (TS 38.423 clauses 8.2.4, 8.2.12, 8.2.13)

The old NG-RAN node holds suspended UE contexts. A new node asks for one; the old node
answers with the context, a failure or (RACH-based SDT without relocation) a partial
context transfer. The radio check of the request (integrity protection) is an input.
-/

namespace FiveGLean.TS38423.Context

/-- A UE context held by the old node. -/
structure UeCtx where
  id : Nat
  /-- The old node has decided to end the SDT session. -/
  sdtEnding : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- A RETRIEVE UE CONTEXT REQUEST as the old node sees it. -/
structure Request where
  contextId : Nat
  integrityValid : Bool
  /-- The request is for a RACH-based small data transmission. -/
  rachSdt : Bool := false
  deriving Repr, Inhabited

/-- What the old node decides about an identified and verified request. -/
inductive Decision where
  | provide
  | refuse
  /-- Keep the context, serve SDT without relocation. -/
  | keepSdt
  deriving DecidableEq, Repr, Inhabited

/-- The answer of the old node. -/
inductive Answer where
  | response
  | failure
  | partialTransfer
  deriving DecidableEq, Repr, Inhabited

/-- The context identified by the request and verified by its integrity protection. -/
def verified (store : List UeCtx) (r : Request) : Option UeCtx :=
  if r.integrityValid then store.find? (·.id == r.contextId) else none

/-- The old node answers a retrieval request. An unidentified or unverified UE, a refusal
and an SDT session being ended lead to a failure; a node keeping a RACH SDT context may
continue with a partial context transfer. -/
@[req "REQ-38423-8.2.4.2-001" "REQ-38423-8.2.4.3-001" "REQ-38423-8.2.4.3-005"
  "REQ-38423-8.2.4.3-006"]
def retrieve (store : List UeCtx) (r : Request) (d : Decision) : Answer :=
  match verified store r with
  | none => .failure
  | some c =>
      if c.sdtEnding then .failure
      else match d with
        | .provide => .response
        | .refuse => .failure
        | .keepSdt => if r.rachSdt then .partialTransfer else .failure

/-- A context is provided only to a UE identified and verified. -/
theorem response_verified (store : List UeCtx) (r : Request) (d : Decision)
    (h : retrieve store r d = .response) :
    r.integrityValid = true ∧ ∃ c ∈ store, c.id = r.contextId := by
  unfold retrieve at h
  cases hv : verified store r with
  | none => simp [hv] at h
  | some c =>
      unfold verified at hv
      split at hv
      next hi =>
        have hm := List.mem_of_find?_eq_some hv
        have hid := List.find?_some hv
        exact ⟨hi, c, hm, by simpa using hid⟩
      next => simp at hv

/-- A request with a wrong integrity protection always fails. -/
theorem invalid_integrity_fails (store : List UeCtx) (r : Request) (d : Decision)
    (h : r.integrityValid = false) : retrieve store r d = .failure := by
  simp [retrieve, verified, h]

/-- RETRIEVE UE CONTEXT CONFIRM for a context that does not exist is ignored. -/
@[req "REQ-38423-8.2.12.4-001"]
def confirm (store : List UeCtx) (contextId : Nat) : List UeCtx :=
  if store.any (·.id == contextId) then store.filter (·.id != contextId) else store

theorem confirm_unknown (store : List UeCtx) (i : Nat) (h : ∀ c ∈ store, c.id ≠ i) :
    confirm store i = store := by
  have : store.any (·.id == i) = false := by
    simpa only [List.any_eq_false, beq_iff_eq] using h
  simp [confirm, this]

/-- The new node's answer to a PARTIAL UE CONTEXT TRANSFER. -/
inductive PartialAnswer where
  | acknowledge
  | failure
  deriving DecidableEq, Repr, Inhabited

/-- The new node accepts the SDT session without anchor relocation, or fails the transfer. -/
@[req "REQ-38423-8.2.13.2-001" "REQ-38423-8.2.13.3-001"]
def partialTransfer (canAccept : Bool) : PartialAnswer :=
  if canAccept then .acknowledge else .failure

end FiveGLean.TS38423.Context
