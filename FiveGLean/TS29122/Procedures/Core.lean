/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29122.Framework

/-!
# TS 29.122 clause 4.4: what the procedures have in common

Almost every procedure of clause 4.4 runs the same steps: the SCEF checks authorization, quota
and rate, checks that the parameters are within the ranges of operator policy, interacts with a
core network function, and only on success changes its resources. These steps are modelled once
here; the other modules of this folder use them.
-/

namespace FiveGLean.TS29122.Procs

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.Optional (MergePatch mergeDoc mergeDoc_null)

/-! ## Resources -/

/-- The individual resources of one collection, by identifier. -/
abbrev Store (α : Type) := List (String × α)

namespace Store

variable {α : Type}

/-- The resource with an identifier. -/
def get (s : Store α) (id : String) : Option α := (s.find? (·.1 == id)).map Prod.snd

/-- Remove a resource. -/
def del (s : Store α) (id : String) : Store α := s.filter (·.1 != id)

/-- Create or replace a resource. -/
def put (s : Store α) (id : String) (a : α) : Store α := (id, a) :: s.del id

theorem get_put (s : Store α) (id : String) (a : α) : (s.put id a).get id = some a := by
  simp [get, put]

theorem get_del (s : Store α) (id : String) : (s.del id).get id = none := by
  have h : (s.del id).find? (·.1 == id) = none := by
    rw [List.find?_eq_none]
    intro e he
    have := (List.mem_filter.mp he).2
    simpa using this
  simp [get, h]

end Store

/-! ## Answers -/

/-- `201 Created` with a `Location` header. -/
def created : Answer := .success 201 true

/-- `200 OK`. -/
def ok200 : Answer := .success 200 false

/-- `204 No Content`. -/
def noContent : Answer := .success 204 false

/-- A `200 OK` when there is something to return, `204 No Content` otherwise. -/
def okOrNoContent (hasContent : Bool) : Answer := if hasContent then ok200 else noContent

/-- Whether a status code acknowledges a notification. -/
def acknowledges (status : Nat) : Bool := status == 200 || status == 204

/-! ## Admission of a request -/

/-- The checks a SCEF runs before it touches a resource. -/
structure Gate where
  authorized : Bool := true
  quotaExceeded : Bool := false
  rateExceeded : Bool := false
  deriving Repr, DecidableEq

/-- The answer refusing a request: authorization first, then quota, then rate.
`unauthorized` is the status code that the procedure names for a failed authorization. -/
def Gate.refusal (g : Gate) (unauthorized : Nat := 403) : Option Answer :=
  if !g.authorized then some (.failed unauthorized)
  else if g.quotaExceeded then some (.rejected 403 "QUOTA_EXCEEDED")
  else if g.rateExceeded then some (.failed 429)
  else none

theorem Gate.refusal_none (g : Gate) (u : Nat) :
    g.refusal u = none ↔
      g.authorized = true ∧ g.quotaExceeded = false ∧ g.rateExceeded = false := by
  cases g with
  | mk a q r => cases a <;> cases q <;> cases r <;> simp [Gate.refusal]

/-! ## Core network interaction -/

/-- A request that a core network function has to accept first: on an error the resources are
left as they are and the SCS/AS receives the corresponding failure. -/
def afterBackend {α : Type} (b : Backend) (s : Store α) (change : Store α → Store α)
    (ok : Answer) : Store α × Answer :=
  match b with
  | .success => (change s, ok)
  | .error st (some c) => (s, .relayed st c)
  | .error st none => (s, .failed st)

theorem afterBackend_error {α : Type} (st : Nat) (c : Option String) (s : Store α)
    (f : Store α → Store α) (a : Answer) : (afterBackend (.error st c) s f a).1 = s := by
  cases c <;> rfl

theorem afterBackend_success {α : Type} (s : Store α) (f : Store α → Store α) (a : Answer) :
    afterBackend .success s f a = (f s, a) := rfl

/-! ## Ranges defined by operator policy -/

/-- A numeric parameter of a request and the range that operator policy allows. -/
structure Param where
  name : String
  value : Nat
  low : Nat
  high : Nat
  deriving Repr, DecidableEq

/-- Whether the value is within the range. -/
def Param.ok (p : Param) : Bool := p.low ≤ p.value && p.value ≤ p.high

/-- The closest value within the range. -/
def Param.clamp (p : Param) : Param := { p with value := max p.low (min p.value p.high) }

theorem Param.clamp_ok (p : Param) (h : p.low ≤ p.high) : p.clamp.ok = true := by
  unfold Param.ok Param.clamp
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (Nat.le_max_left _ _),
    decide_eq_true (Nat.max_le.mpr ⟨h, Nat.min_le_right _ _⟩)⟩

/-- The names of the parameters out of range. -/
def outOfRange (ps : List Param) : List String := (ps.filter (!·.ok)).map (·.name)

/-- What the operator does with parameters out of range. -/
inductive RangePolicy where
  | reject
  | modify
  deriving Repr, DecidableEq

/-- Parameters out of range are either rejected with `403` and `PARAMETER_OUT_OF_RANGE`, the
offending ones listed in `invalidParams`, or replaced by values within the range. -/
@[req "REQ-29122-4.4.2.2.1-020", req "REQ-29122-4.4.2.2.1-021",
  req "REQ-29122-4.4.2.2.1-022", req "REQ-29122-4.4.2.2.1-023"]
def checkRanges (policy : RangePolicy) (ps : List Param) :
    Except (Answer × List String) (List Param) :=
  if outOfRange ps = [] then .ok ps
  else match policy with
    | .reject => .error (.rejected 403 "PARAMETER_OUT_OF_RANGE", outOfRange ps)
    | .modify => .ok (ps.map fun p => if p.ok then p else p.clamp)

/-- Modifying never leaves a parameter out of range when the ranges are not empty. -/
theorem checkRanges_modify_ok (ps : List Param) (h : ∀ p ∈ ps, p.low ≤ p.high) :
    ∃ qs, checkRanges .modify ps = .ok qs ∧ ∀ q ∈ qs, q.ok = true := by
  unfold checkRanges
  by_cases he : outOfRange ps = []
  · refine ⟨ps, by rw [ite_eq_left he], fun q hq => ?_⟩
    simp only [outOfRange, List.map_eq_nil_iff, List.filter_eq_nil_iff] at he
    simpa using he q hq
  · refine ⟨_, by rw [ite_eq_right he], fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    by_cases hok : p.ok = true
    · rw [ite_eq_left hok]; exact hok
    · rw [ite_eq_right hok]; exact p.clamp_ok (h p hp)

/-! ## Attributes of a resource -/

/-- The attributes of a resource and their values. -/
abbrev Doc := List (String × String)

/-- Whether none of the listed attributes differs between two representations. -/
def unchanged (keys : List String) (old new : Doc) : Bool :=
  keys.all fun k => old.lookup k == new.lookup k

/-- A partial update in JSON Merge Patch: an attribute that the patch does not name is kept,
`null` removes it and a value replaces it. -/
def applyPatch (old : Doc) (patch : MergePatch String String) : Doc := mergeDoc old patch

theorem applyPatch_null (old : Doc) (patch : MergePatch String String) (k : String)
    (h : patch.lookup k = some none) : (applyPatch old patch).lookup k = none :=
  mergeDoc_null old patch k h

end FiveGLean.TS29122.Procs
