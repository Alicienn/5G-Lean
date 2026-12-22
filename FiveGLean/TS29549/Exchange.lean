/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29549.Framework

/-!
# TS 29.549 clause 5: the request and response exchange of a service operation

The service operations of clause 5 share one shape: a consumer sends an HTTP
request, the SEAL server checks that the consumer is authorized, processes the
request, and answers with a success status, a redirection or an error. This
module makes that shape executable; `Procedures/` instantiates it once per
service operation.
-/

namespace FiveGLean.TS29549

/-- What a successful operation does to the server state. -/
inductive Effect
  | create | read | update | delete | execute | notify
  deriving DecidableEq, Repr, Inhabited

/-- Static description of one service operation. -/
structure Exchange where
  initiator : String
  responder : String
  methods : List Method
  /-- Data types that the request body may carry. -/
  bodies : List String := []
  /-- Success status codes, the preferred one first. -/
  success : List Nat
  effect : Effect
  deriving Repr, Inhabited

/-- An HTTP error status (4xx or 5xx). -/
abbrev ErrorStatus := { n : Nat // 400 ≤ n }

/-- What the responder learns while handling one request. -/
structure Incoming where
  method : Method
  authorized : Bool
  /-- Error met while processing, if any. -/
  failure : Option ErrorStatus := none
  /-- Redirection target and whether it is permanent. -/
  redirect : Option (String × Bool) := none
  /-- The responder has nothing to put in the response body. -/
  noContent : Bool := false

/-- The answer: status code, `Location` header and applied effect. -/
structure Reply where
  status : Nat
  location : Option String := none
  applied : Option Effect := none
  deriving Repr, DecidableEq

/-- Status of a successful answer. -/
def Exchange.successStatus (x : Exchange) (noContent : Bool) : Nat :=
  if noContent && x.success.contains 204 then 204 else x.success.headD 200

/-- Handling of one request by the responder. -/
def Exchange.serve (x : Exchange) (r : Incoming) : Reply :=
  if !x.methods.contains r.method then { status := 405 }
  else if !r.authorized then { status := 403 }
  else match r.redirect with
    | some (uri, permanent) =>
      { status := if permanent then 308 else 307, location := some uri }
    | none => match r.failure with
      | some e => { status := e.val }
      | none => { status := x.successStatus r.noContent, applied := some x.effect }

/-- A request that is not authorized is rejected and changes nothing. -/
theorem Exchange.serve_unauthorized (x : Exchange) (r : Incoming) (h : r.authorized = false) :
    400 ≤ (x.serve r).status ∧ (x.serve r).applied = none := by
  unfold Exchange.serve
  split
  · exact ⟨by decide, rfl⟩
  · simp [h]

/-- A processing error yields an error status and changes nothing. -/
theorem Exchange.serve_failure (x : Exchange) (r : Incoming) (e : ErrorStatus)
    (hf : r.failure = some e) (hr : r.redirect = none) :
    400 ≤ (x.serve r).status ∧ (x.serve r).applied = none := by
  unfold Exchange.serve
  split
  · exact ⟨by decide, rfl⟩
  · split
    · exact ⟨by decide, rfl⟩
    · simp [hr, hf, e.property]

/-- An authorized request that meets no error succeeds with the effect. -/
theorem Exchange.serve_success (x : Exchange) (r : Incoming) (hm : r.method ∈ x.methods)
    (ha : r.authorized = true) (hf : r.failure = none) (hr : r.redirect = none) :
    x.serve r = { status := x.successStatus r.noContent, applied := some x.effect } := by
  simp [Exchange.serve, hm, ha, hf, hr]

/-- A redirected request answers 307 or 308 with the alternative URI. -/
theorem Exchange.serve_redirect (x : Exchange) (r : Incoming) (uri : String) (p : Bool)
    (hm : r.method ∈ x.methods) (ha : r.authorized = true)
    (hr : r.redirect = some (uri, p)) :
    ((x.serve r).status = 307 ∨ (x.serve r).status = 308) ∧
      (x.serve r).location = some uri ∧ (x.serve r).applied = none := by
  cases p <;> simp [Exchange.serve, hm, ha, hr]

/-- An effect is applied only for an authorized request. -/
theorem Exchange.applied_authorized (x : Exchange) (r : Incoming) (e : Effect)
    (h : (x.serve r).applied = some e) : r.authorized = true ∧ e = x.effect := by
  unfold Exchange.serve at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i ha
      split at h
      · simp at h
      · split at h
        · simp at h
        · exact ⟨by simpa using ha, by simpa using h.symm⟩

end FiveGLean.TS29549
