/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.Framework

/-!
# TS 38.331 clause 10: generic error handling

Values and fields the receiver does not comprehend, missing mandatory fields
with their propagation up the nesting levels, and abstract syntax errors.
-/

namespace FiveGLean.TS38331.ErrHandling

open FiveGLean.Spec
open FiveGLean.TS38331.Framework (LogicalChannel)

/-! ## Comprehension (10.1) -/

structure ValueSpace where
  known : List Nat
  spare : List Nat := []
  /-- Spare values the specification gives a behaviour. -/
  spareWithBehaviour : List Nat := []
  deriving Repr, DecidableEq

/-- A value is comprehended if the receiver's version defines it, spare values
only when a behaviour is given to them. -/
@[req "REQ-38331-10.1-001" "REQ-38331-10.1-002" "REQ-38331-10.1-003"]
def comprehends (s : ValueSpace) (v : Nat) : Bool :=
  s.known.contains v || (s.spare.contains v && s.spareWithBehaviour.contains v)

theorem plain_spare_not_comprehended (s : ValueSpace) (v : Nat) (h₁ : v ∉ s.known)
    (h₂ : v ∉ s.spareWithBehaviour) : comprehends s v = false := by
  simp [comprehends, h₁, h₂]

@[req "REQ-38331-10.1-004" "REQ-38331-10.1-005"]
def comprehendsField (spareOrReserved behaviourGiven : Bool) : Bool :=
  !spareOrReserved || behaviourGiven

/-! ## Protocol errors (10.2, 10.3, 10.5) -/

/-- What the UE does with a received message: one that cannot be decoded is
ignored, so nothing changes. -/
def onDecode {S M : Type} (handle : M → S → S) (state : S) : Option M → S
  | none => state
  | some m => handle m state

/-- The channels on which a message with invalid abstract syntax is ignored
by this rule: all but DCCH and SCCH. -/
def ignoresInvalidSyntax : LogicalChannel → Bool
  | .dcch | .scch => false
  | _ => true

/-- The state after a message with invalid abstract syntax: unchanged on the
listed channels, where the message is ignored; nothing is stated for DCCH and
SCCH. -/
@[req "REQ-38331-10.2-001" "REQ-38331-10.2-002"]
def onInvalidSyntax {S : Type} (channel : LogicalChannel) (state : S) : Option S :=
  if ignoresInvalidSyntax channel then some state else none

inductive Treatment (α : Type) where
  | useDefault (d : α)
  | asAbsent
  /-- A mandatory field: handled by 10.4. -/
  | mandatoryAbsent
  deriving Repr, DecidableEq

/-- A field value the UE does not comprehend: the default if there is one,
else the field is treated as absent. -/
@[req "REQ-38331-10.3-001" "REQ-38331-10.3-002" "REQ-38331-10.3-003"
  "REQ-38331-10.3-004"]
def notComprehendedValue {α : Type} (default? : Option α) (optional : Bool) : Treatment α :=
  match default? with
  | some d => .useDefault d
  | none => if optional then .asAbsent else .mandatoryAbsent

/-- A field that the UE does not comprehend is left out; the rest of the message
is treated as usual, as if that field was absent. -/
@[req "REQ-38331-10.5-001" "REQ-38331-10.5-002"]
def withoutNotComprehended {α : Type} (comprehended : α → Bool) (fields : List α) : List α :=
  fields.filter comprehended

theorem later_fields_kept {α : Type} (p : α → Bool) (before after : List α) (x : α)
    (h : x ∈ after) (hx : p x = true) : x ∈ withoutNotComprehended p (before ++ after) :=
  List.mem_filter.mpr ⟨List.mem_append_right _ h, hx⟩

/-! ## Missing mandatory fields (10.4) -/

/-- The nesting of a message: leaves (fine or in error), sequences whose
members are mandatory or optional, and lists. -/
inductive Field where
  | leaf (ok : Bool)
  | seq (members : List (Bool × Field))
  | list (entries : List Field)

mutual
/-- `none` if the error reaches this level: an erroneous mandatory member makes
its parent erroneous, an erroneous optional member or list entry is dropped. -/
def clean : Field → Option Field
  | .leaf ok => if ok then some (.leaf true) else none
  | .seq ms => (cleanMembers ms).map .seq
  | .list es => some (.list (cleanEntries es))
def cleanMembers : List (Bool × Field) → Option (List (Bool × Field))
  | [] => some []
  | (mandatory, f) :: rest =>
    match clean f with
    | some f' => (cleanMembers rest).map ((mandatory, f') :: ·)
    | none => if mandatory then none else cleanMembers rest
def cleanEntries : List Field → List Field
  | [] => []
  | f :: rest =>
    match clean f with
    | some f' => f' :: cleanEntries rest
    | none => cleanEntries rest
end

mutual
theorem clean_stable : ∀ (f g : Field), clean f = some g → clean g = some g
  | .leaf ok, g, h => by
    cases ok <;> simp [clean] at h
    subst h
    rfl
  | .seq ms, g, h => by
    simp only [clean, Option.map_eq_some_iff] at h
    obtain ⟨ms', hms, rfl⟩ := h
    simp [clean, cleanMembers_stable ms ms' hms]
  | .list es, g, h => by
    simp only [clean, Option.some.injEq] at h
    subst h
    simp [clean, cleanEntries_stable es]
theorem cleanMembers_stable : ∀ (ms ms' : List (Bool × Field)),
    cleanMembers ms = some ms' → cleanMembers ms' = some ms'
  | [], ms', h => by
    simp [cleanMembers] at h
    subst h
    rfl
  | (mandatory, f) :: rest, ms', h => by
    simp only [cleanMembers] at h
    split at h
    · rename_i f' hf
      obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [cleanMembers, clean_stable f f' hf, cleanMembers_stable rest rest' hr]
    · split at h
      · cases h
      · exact cleanMembers_stable rest ms' h
theorem cleanEntries_stable : ∀ (es : List Field), cleanEntries (cleanEntries es) = cleanEntries es
  | [] => rfl
  | f :: rest => by
    cases hf : clean f with
    | none => simp [cleanEntries, hf, cleanEntries_stable rest]
    | some f' => simp [cleanEntries, hf, clean_stable f f' hf, cleanEntries_stable rest]
end

/-- The channels on which the nested handling of a missing mandatory field
applies: on DCCH, CCCH and SCCH the behaviour is unspecified. -/
@[req "REQ-38331-10.4-001"]
def nestedHandlingApplies : LogicalChannel → Bool
  | .dcch | .ccch | .ccch1 | .scch => false
  | _ => true

/-- An entry of a list in error is dropped, an erroneous field makes its parent
erroneous up to the message level, where the message is ignored (`none`). -/
@[req "REQ-38331-10.4-005" "REQ-38331-10.4-002" "REQ-38331-10.4-003"
  "REQ-38331-10.4-004"]
def received (message : Field) : Option Field := clean message

/-- What is accepted needs no more cleaning: the error handling reaches a fixed
point. -/
theorem received_is_fixed_point (m c : Field) (h : received m = some c) : received c = some c :=
  clean_stable m c h

/-- An optional member in error is dropped, a mandatory one propagates. -/
theorem mandatory_error_propagates (rest : List (Bool × Field)) :
    clean (.seq ((true, .leaf false) :: rest)) = none := by
  simp [clean, cleanMembers]

/-- Neither an extension addition group nor a traditional non-critical
extension is a level of its own: their members are members of the enclosing
sequence. -/
@[req "REQ-38331-10.4-006" "REQ-38331-10.4-007" "REQ-38331-10.4-008"
  "REQ-38331-10.4-009"]
def withExtension (base extension : List (Bool × Field)) : Field := .seq (base ++ extension)

@[req "REQ-38331-10.4-010"]
theorem extension_error_reaches_entry (base ext : List (Bool × Field))
    (h : cleanMembers ext = none) : clean (withExtension base ext) = none := by
  have key : cleanMembers (base ++ ext) = none := by
    induction base with
    | nil => simpa using h
    | cons m ms ih =>
      obtain ⟨mandatory, f⟩ := m
      simp only [List.cons_append, cleanMembers]
      split
      · simp [ih]
      · split
        · rfl
        · exact ih
  simp [withExtension, clean, key]

end FiveGLean.TS38331.ErrHandling
