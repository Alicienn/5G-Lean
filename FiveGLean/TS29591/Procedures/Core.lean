/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core

/-!
# TS 29.591 clause 4: what the service operations of the NEF have in common

The screening of a request, the individual resources and the notifications are those of
`FiveGLean.TS29558`. Here: request bodies with their mandatory attributes, the answers that carry
a representation, and the replies to an update.
-/

namespace FiveGLean.TS29591.Procs

open FiveGLean.TS29558
open FiveGLean.TS29122.Procs (Store Doc)

/-- The attributes of a request body. -/
abbrev Body := Doc

/-- Whether the body carries the attribute. -/
def carries (b : Body) (a : String) : Bool := (b.lookup a).isSome

/-- Whether the body carries every listed attribute. -/
def carriesAll (b : Body) (as : List String) : Bool := as.all (carries b)

/-- Whether the body carries at least one of the listed attributes. -/
def carriesAny (b : Body) (as : List String) : Bool := as.any (carries b)

/-- Adding an attribute never makes a mandatory one disappear. -/
theorem carries_cons (b : Body) (a x v : String) (h : carries b a = true) :
    carries ((x, v) :: b) a = true := by
  unfold carries at h ⊢
  simp only [List.lookup_cons]
  cases a == x
  · exact h
  · rfl

/-- A body with all mandatory attributes stays valid when an optional one is added. -/
theorem carriesAll_cons (b : Body) (as : List String) (x v : String)
    (h : carriesAll b as = true) : carriesAll ((x, v) :: b) as = true := by
  unfold carriesAll at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun a ha => carries_cons b a x v (h a ha)

/-- A response with the representation that it carries. -/
structure Answer (β : Type) where
  reply : Reply
  body : Option β := none
  deriving Repr

/-- The answer to an update: `200 OK` with the representation, or `204 No Content`. -/
def updated {β : Type} (withBody : Bool) (b : β) : Answer β :=
  if withBody then { reply := ok200, body := some b } else { reply := noContent }

theorem updated_ok {β : Type} (w : Bool) (b : β) : (updated w b).reply.ok = true := by
  cases w <;> rfl

/-- An answer that relays an error of another network function, with its application error. -/
def relay (status : Nat) (cause : Option String) : Reply := { status, cause }

/-- What another network function answered to the request of the NEF. -/
inductive Upstream (α : Type) where
  | accepted (value : α)
  | refused (status : { n : Nat // 400 ≤ n }) (cause : Option String)
  deriving Repr

/-- A relayed error is never a success. -/
theorem relay_refused_not_ok (s : { n : Nat // 400 ≤ n }) (c : Option String) :
    (relay s.val c).ok = false := by
  have h := s.property
  exact decide_eq_false (show ¬(s.val < 300) by omega)

/-- A `GET`, `POST`, `PUT`, `PATCH` or `DELETE` request on the API `name` for a resource. -/
def apiRequest (method : FiveGLean.TS29549.Method) (name path : String)
    (body : Option String := none) : HttpReq :=
  { method, uri := name ++ "/v1/" ++ path, body }

end FiveGLean.TS29591.Procs
