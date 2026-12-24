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
@[req "REQ-38331-10.2-002"]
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
@[req "REQ-38331-10.3-002"]
def notComprehendedValue {α : Type} (default? : Option α) (optional : Bool) : Treatment α :=
  match default? with
  | some d => .useDefault d
  | none => if optional then .asAbsent else .mandatoryAbsent

/-- A field that the UE does not comprehend is left out; the rest of the message
is treated as usual, as if that field was absent. -/
@[req "REQ-38331-10.5-002"]
def withoutNotComprehended {α : Type} (comprehended : α → Bool) (fields : List α) : List α :=
  fields.filter comprehended

theorem later_fields_kept {α : Type} (p : α → Bool) (before after : List α) (x : α)
    (h : x ∈ after) (hx : p x = true) : x ∈ withoutNotComprehended p (before ++ after) :=
  List.mem_filter.mpr ⟨List.mem_append_right _ h, hx⟩

/-! ## Missing mandatory fields (10.4) -/

/-- How a member of a sequence is declared in the ASN.1. -/
inductive Presence where
  | mandatory
  | optional
  /-- The member has a default value. -/
  | defaulted
  deriving Repr, DecidableEq

/-- The nesting of a message. A leaf that is not `ok` is a field that is absent
or not comprehended. -/
inductive Field where
  | leaf (ok : Bool)
  /-- The default value of the ASN.1. -/
  | default
  | seq (members : List (Presence × Field))
  | list (entries : List Field)

mutual
/-- Whether a mandatory field is missing somewhere inside this field, not
counting the lists nested in it, which drop their own entries. -/
def missesMandatory : Field → Bool
  | .leaf _ => false
  | .default => false
  | .seq ms => membersMissMandatory ms
  | .list _ => false
def membersMissMandatory : List (Presence × Field) → Bool
  | [] => false
  | (presence, f) :: rest =>
    (match f with
      | .leaf false => presence == .mandatory
      | _ => missesMandatory f) || membersMissMandatory rest
end

mutual
/-- `none` if this field has to be considered not comprehended: a mandatory
member in that state puts its parent in the same state, an optional one is
treated as absent and a defaulted one takes its default value. A list loses the
entries that contain a missing mandatory field, at any depth. -/
def clean : Field → Option Field
  | .leaf ok => if ok then some (.leaf true) else none
  | .default => some .default
  | .seq ms => (cleanMembers ms).map .seq
  | .list es => some (.list (cleanEntries es))
def cleanMembers : List (Presence × Field) → Option (List (Presence × Field))
  | [] => some []
  | (presence, f) :: rest =>
    match clean f with
    | some f' => (cleanMembers rest).map ((presence, f') :: ·)
    | none =>
      match presence with
      | .mandatory => none
      | .optional => cleanMembers rest
      | .defaulted => (cleanMembers rest).map ((presence, .default) :: ·)
def cleanEntries : List Field → List Field
  | [] => []
  | f :: rest =>
    if missesMandatory f then cleanEntries rest
    else
      match clean f with
      | some f' => f' :: cleanEntries rest
      | none => cleanEntries rest
end

mutual
/-- A field that survives the error handling misses no mandatory field. -/
theorem clean_complete : ∀ (f g : Field), clean f = some g → missesMandatory g = false
  | .leaf ok, g, h => by
    cases ok <;> simp [clean] at h
    subst h
    rfl
  | .default, g, h => by
    simp only [clean, Option.some.injEq] at h
    subst h
    rfl
  | .seq ms, g, h => by
    simp only [clean, Option.map_eq_some_iff] at h
    obtain ⟨ms', hms, rfl⟩ := h
    simpa [missesMandatory] using cleanMembers_complete ms ms' hms
  | .list es, g, h => by
    simp only [clean, Option.some.injEq] at h
    subst h
    rfl
theorem cleanMembers_complete : ∀ (ms ms' : List (Presence × Field)),
    cleanMembers ms = some ms' → membersMissMandatory ms' = false
  | [], ms', h => by
    simp only [cleanMembers, Option.some.injEq] at h
    subst h
    rfl
  | (presence, f) :: rest, ms', h => by
    simp only [cleanMembers] at h
    split at h
    · rename_i f' hf
      obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have h₁ := clean_complete f f' hf
      have h₂ := cleanMembers_complete rest rest' hr
      cases f' with
      | leaf ok =>
        cases ok
        · cases f with
          | leaf b => cases b <;> simp [clean] at hf
          | default => simp [clean] at hf
          | seq _ => simp [clean] at hf
          | list _ => simp [clean] at hf
        · simp [membersMissMandatory, missesMandatory, h₂]
      | default => simp [membersMissMandatory, missesMandatory, h₂]
      | seq _ => simp_all [membersMissMandatory]
      | list _ => simp [membersMissMandatory, missesMandatory, h₂]
    · split at h
      · cases h
      · exact cleanMembers_complete rest ms' h
      · obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [membersMissMandatory, missesMandatory, cleanMembers_complete rest rest' hr]
end

mutual
theorem clean_stable : ∀ (f g : Field), clean f = some g → clean g = some g
  | .leaf ok, g, h => by
    cases ok <;> simp [clean] at h
    subst h
    rfl
  | .default, g, h => by
    simp only [clean, Option.some.injEq] at h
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
theorem cleanMembers_stable : ∀ (ms ms' : List (Presence × Field)),
    cleanMembers ms = some ms' → cleanMembers ms' = some ms'
  | [], ms', h => by
    simp only [cleanMembers, Option.some.injEq] at h
    subst h
    rfl
  | (presence, f) :: rest, ms', h => by
    simp only [cleanMembers] at h
    split at h
    · rename_i f' hf
      obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [cleanMembers, clean_stable f f' hf, cleanMembers_stable rest rest' hr]
    · split at h
      · cases h
      · exact cleanMembers_stable rest ms' h
      · obtain ⟨rest', hr, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [cleanMembers, clean, cleanMembers_stable rest rest' hr]
theorem cleanEntries_stable : ∀ (es : List Field), cleanEntries (cleanEntries es) = cleanEntries es
  | [] => rfl
  | f :: rest => by
    cases hm : missesMandatory f with
    | true => simp [cleanEntries, hm, cleanEntries_stable rest]
    | false =>
      cases hf : clean f with
      | none => simp [cleanEntries, hm, hf, cleanEntries_stable rest]
      | some f' =>
        simp [cleanEntries, hm, hf, clean_complete f f' hf, clean_stable f f' hf,
          cleanEntries_stable rest]
end

/-- The channels on which the nested handling of a missing mandatory field
applies: on DCCH, CCCH and SCCH the behaviour is unspecified. -/
def nestedHandlingApplies : LogicalChannel → Bool
  | .dcch | .ccch | .ccch1 | .scch => false
  | _ => true

/-- Reception of a message with missing mandatory fields. The outer `none` is
the unspecified behaviour of DCCH, CCCH and SCCH; elsewhere the error climbs the
levels, and the inner `none` is the message being ignored. -/
@[req "REQ-38331-10.4-003" "REQ-38331-10.4-004" "REQ-38331-10.4-005"]
def received (channel : LogicalChannel) (message : Field) : Option (Option Field) :=
  if nestedHandlingApplies channel then some (clean message) else none

/-- What is accepted needs no more cleaning: the error handling reaches a fixed
point. -/
theorem received_is_fixed_point (ch : LogicalChannel) (m c : Field)
    (h : received ch m = some (some c)) : received ch c = some (some c) := by
  unfold received at h ⊢
  cases hn : nestedHandlingApplies ch
  · simp [hn] at h
  · simp only [hn, ite_true, Option.some.injEq] at h ⊢
    exact clean_stable m c h

/-! ## Not comprehended values without a default (10.3) -/

/-- What the UE holds for an optional field whose value it does not comprehend
and that has no default value: the field is handled as absent, so its need code
applies (`specified` is what the field description asks for under Need S). The
outer `none` is another case of 10.3: a default value or a mandatory field. -/
@[req "REQ-38331-10.3-003"]
def heldAfterNotComprehended {α : Type} (origin : Framework.Origin) (need : Framework.Need)
    (default? held specified : Option α) (optional : Bool) : Option (Option α) :=
  match notComprehendedValue default? optional with
  | .asAbsent => some (Framework.onAbsent origin need held specified)
  | _ => none

#guard heldAfterNotComprehended .dedicated .m none (some 1) none true == some (some 1)
#guard heldAfterNotComprehended .dedicated .r none (some 1) none true == some (none : Option Nat)
#guard heldAfterNotComprehended .dedicated .r (some 0) (some 1) none true == none

/-- A mandatory field whose value the UE does not comprehend and that has no
default value is handled as absent by the rules of 10.4: it is a missing
mandatory member of its sequence, and the result is that of `received`. The
outer `none` is another case of 10.3: a default value or an optional field. -/
@[req "REQ-38331-10.3-004"]
def receivedWithNotComprehended {α : Type} (channel : LogicalChannel)
    (default? : Option α) (optional : Bool) (before after : List (Presence × Field)) :
    Option (Option (Option Field)) :=
  match notComprehendedValue default? optional with
  | .mandatoryAbsent =>
    some (received channel (.seq (before ++ (.mandatory, .leaf false) :: after)))
  | _ => none

#guard (receivedWithNotComprehended (α := Nat) .bcch none false [] []).map
  (·.map Option.isNone) == some (some true)
#guard (receivedWithNotComprehended (α := Nat) .dcch none false [] []).map Option.isNone ==
  some true
#guard (receivedWithNotComprehended .bcch (some 1) false [] []).isNone
#guard (receivedWithNotComprehended (α := Nat) .bcch none true [] []).isNone

theorem cleanEntries_skip (entry : Field) (before after : List Field)
    (h : missesMandatory entry = true) :
    cleanEntries (before ++ entry :: after) = cleanEntries (before ++ after) := by
  induction before with
  | nil => simp [cleanEntries, h]
  | cons f fs ih => simp [cleanEntries, ih]

/-- Where the nested handling applies, a received list is treated as if the entry
missing a mandatory field was absent. -/
@[req "REQ-38331-10.4-002"]
theorem entry_in_error_removed (channel : LogicalChannel)
    (hc : nestedHandlingApplies channel = true) (entry : Field) (before after : List Field)
    (h : missesMandatory entry = true) :
    received channel (.list (before ++ entry :: after)) =
      received channel (.list (before ++ after)) := by
  simp [received, hc, clean, cleanEntries_skip entry before after h]

/-- A missing mandatory member makes its parent not comprehended. -/
theorem mandatory_error_propagates (rest : List (Presence × Field)) :
    clean (.seq ((.mandatory, .leaf false) :: rest)) = none := by
  simp [clean, cleanMembers]

/-- Neither an extension addition group nor a traditional non-critical
extension is a level of its own: their members are members of the enclosing
sequence. -/
@[req "REQ-38331-10.4-007" "REQ-38331-10.4-009"]
def withExtension (base extension : List (Presence × Field)) : Field := .seq (base ++ extension)

theorem membersMissMandatory_append (a b : List (Presence × Field)) :
    membersMissMandatory (a ++ b) = (membersMissMandatory a || membersMissMandatory b) := by
  induction a with
  | nil => simp [membersMissMandatory]
  | cons m ms ih =>
    obtain ⟨presence, f⟩ := m
    simp [membersMissMandatory, ih, Bool.or_assoc]

/-- A mandatory field missing in an extension addition group removes the whole
list entry, not only the group. -/
@[req "REQ-38331-10.4-008"]
theorem extension_error_removes_entry (base ext : List (Presence × Field))
    (rest : List Field) (h : membersMissMandatory ext = true) :
    cleanEntries (withExtension base ext :: rest) = cleanEntries rest := by
  have : missesMandatory (withExtension base ext) = true := by
    simp [withExtension, missesMandatory, membersMissMandatory_append, h]
  simp [cleanEntries, this]

/-- A mandatory field missing in a traditional non-critical extension makes the
whole block not comprehended. -/
@[req "REQ-38331-10.4-010"]
theorem extension_error_reaches_block (base ext : List (Presence × Field))
    (h : cleanMembers ext = none) : clean (withExtension base ext) = none := by
  have key : cleanMembers (base ++ ext) = none := by
    induction base with
    | nil => simpa using h
    | cons m ms ih =>
      obtain ⟨presence, f⟩ := m
      simp only [List.cons_append, cleanMembers]
      split
      · simp [ih]
      · split <;> simp [ih]
  simp [withExtension, clean, key]

end FiveGLean.TS38331.ErrHandling
