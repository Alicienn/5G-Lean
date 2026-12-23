/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause
import FiveGLean.TS29274.Registry

/-!
# TS 29.274 message and grouped IE tables, and IE level error handling

A message or grouped IE is a table of rows (IE type, instance, presence,
multiplicity). The receiver processing of clauses 7.7.6 to 7.7.10 is a
computable function of the table, of the conditions the receiver can verify and
of the received IEs.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

/-- Presence requirement column "P" (clause 6.1.1). -/
inductive Presence where
  | mandatory | conditional | conditionalOptional | optional
  deriving DecidableEq, Repr

/-- One table row. -/
structure Row where
  ieType : Nat
  inst : Nat
  presence : Presence
  /-- Whether several instances with the same type and instance form a list. -/
  multiple : Bool := false
  deriving DecidableEq, Repr

/-- A message or grouped IE table. -/
abbrev Table := List Row

/-- Whether an IE is the one described by a row: the instance separates the
parameters of one message that share an IE type. -/
@[req "REQ-29274-8.2.1-001"]
def Row.matches (r : Row) (ie : Ie) : Bool := ie.type == r.ieType && ie.inst == r.inst

/-- Presence rules for members of a grouped IE whose own row has a given
presence (clause 6.1.1). -/
@[req "REQ-29274-6.1.1-012" "REQ-29274-6.1.1-013" "REQ-29274-6.1.1-014" "REQ-29274-6.1.1-015"]
def embeddedPresence (group member : Presence) : Presence :=
  match group, member with
  | .mandatory, m => m
  | .conditional, .mandatory => .conditional
  | .conditional, m => m
  | .conditionalOptional, .mandatory => .conditionalOptional
  | .conditionalOptional, .conditional => .conditionalOptional
  | .conditionalOptional, m => m
  | .optional, _ => .optional

@[req "REQ-29274-6.1.1-016"]
theorem embeddedPresence_optional (m : Presence) : embeddedPresence .optional m = .optional := by
  cases m <;> rfl

/-- What a receiver knows about the message it checks. -/
structure Receiver where
  /-- Whether a conditional row (by position) is known to be required. -/
  cond : Nat → Bool := fun _ => false
  /-- Semantic validity of an IE value, including the absence of reserved
  values. -/
  valid : Ie → Bool := fun _ => true

/-- Type and instance of an offending IE. -/
abbrev Offending := Nat × Nat

/-- Result of the IE level checks of a message. -/
structure Checked where
  /-- IEs handed to the application, in received order. -/
  ies : List Ie
  /-- Error to report: cause value and offending IE. -/
  error : Option (Nat × Offending) := none
  deriving Repr

/-- Whether the table has a row for this type and instance. -/
def Table.expects (t : Table) (ie : Ie) : Bool := t.any (·.matches ie)

/-- Keep the IEs the table expects: unknown types and unexpected instances are
silently discarded. -/
@[req "REQ-29274-7.7.1-005" "REQ-29274-7.7.9-002" "REQ-29274-7.7.9-003"]
def Table.filterExpected (t : Table) (ies : List Ie) : List Ie := ies.filter t.expects

/-- A repeated IE that the table does not allow to repeat counts only once, at
its first appearance. -/
@[req "REQ-29274-7.7.10-001" "REQ-29274-7.7.10-002"]
def Table.dropRepeats (t : Table) : List Ie → List Offending → List Ie
  | [], _ => []
  | ie :: rest, seen =>
    let many := t.any fun r => r.matches ie && r.multiple
    if !many && seen.contains (ie.type, ie.inst) then t.dropRepeats rest seen
    else ie :: t.dropRepeats rest ((ie.type, ie.inst) :: seen)

/-- Fixed octets of a fixed or extendable IE type. -/
def minimumLength (type : Nat) : Nat :=
  match ieType? type with
  | some r =>
    if r.lengthClass = .fixed ∨ r.lengthClass = .extendable then r.octets.getD 0 else 0
  | none => 0

/-- A fixed or extendable IE shorter than its fixed octets is erroneous. -/
def Ie.lengthOk (ie : Ie) : Bool := decide (minimumLength ie.type ≤ ie.content.length)

/-- Extra octets of a fixed length IE are discarded. Extendable IEs keep theirs
for their decoder, which ignores unknown trailing octets. -/
@[req "REQ-29274-7.7.7-002"]
def Ie.trim (ie : Ie) : Ie :=
  match ieType? ie.type with
  | some r =>
    if r.lengthClass = .fixed then
      { ie with content := ie.content.take (r.octets.getD ie.content.length) }
    else ie
  | none => ie

/-- Position of the first required row (mandatory, or conditional with a
verified condition) for which no IE was received. -/
def Table.missing? (t : Table) (p : Presence) (required : Nat → Bool) (ies : List Ie) :
    Option Offending :=
  (t.zipIdx.find? fun (r, i) => r.presence == p && required i && !ies.any r.matches).map
    fun (r, _) => (r.ieType, r.inst)

/-- Whether an erroneous IE must be reported: it belongs to a mandatory row, or
to a conditional row whose condition the receiver verified. -/
def Table.mustReport (t : Table) (rc : Receiver) (ie : Ie) : Bool :=
  t.zipIdx.any fun (r, i) =>
    r.matches ie && (r.presence == .mandatory || (r.presence == .conditional && rc.cond i))

/-- IE level checks in decreasing priority: missing mandatory IE, missing
conditional IE, invalid length, semantically incorrect value. Erroneous IEs
that need no report are treated as absent. -/
@[req "REQ-29274-7.7.6-001" "REQ-29274-7.7.6-007" "REQ-29274-7.7.6-008" "REQ-29274-7.7.7-003"]
def Table.check (t : Table) (rc : Receiver) (received : List Ie) : Checked :=
  let ies := t.dropRepeats (t.filterExpected received) []
  let good := (ies.filter fun ie => ie.lengthOk && rc.valid ie).map Ie.trim
  match t.missing? .mandatory (fun _ => true) ies with
  | some o => { ies := good, error := some (CauseValue.mandatoryIeMissing, o) }
  | none =>
    match t.missing? .conditional rc.cond ies with
    | some o => { ies := good, error := some (CauseValue.conditionalIeMissing, o) }
    | none =>
      match ies.find? fun ie => !ie.lengthOk && t.mustReport rc ie with
      | some ie => { ies := good, error := some (CauseValue.invalidLength, (ie.type, ie.inst)) }
      | none =>
        match ies.find? fun ie => !rc.valid ie && t.mustReport rc ie with
        | some ie =>
          { ies := good, error := some (CauseValue.mandatoryIeIncorrect, (ie.type, ie.inst)) }
        | none => { ies := good }

/-- The Cause IE of the rejecting response, naming the offending IE. -/
@[req "REQ-29274-6.1.1-002" "REQ-29274-7.7.8-004" "REQ-29274-8.4-010"]
def Checked.rejectCause (c : Checked) : Option Cause :=
  c.error.map fun (value, offending) => { value, offending := some offending }

/-- An absent optional IE never causes an error. -/
theorem Table.missing_optional_ignored (t : Table) (rc : Receiver)
    (h : ∀ r ∈ t, r.presence = .optional ∨ r.presence = .conditionalOptional) :
    (t.check rc []).error = none := by
  have key : ∀ (p : Presence), p ≠ .optional → p ≠ .conditionalOptional → ∀ req,
      t.missing? p req [] = none := by
    intro p h1 h2 req
    unfold Table.missing?
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro x hx
    have hr : x.1 ∈ t := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨r, i⟩ := x
    rcases h r hr with e | e <;> simp [e, h1.symm, h2.symm]
  simp [Table.check, Table.filterExpected, Table.dropRepeats,
    key .mandatory (by decide) (by decide), key .conditional (by decide) (by decide)]

/-- Every IE handed to the application was expected by the table. -/
theorem Table.filterExpected_expects (t : Table) (ies : List Ie) (ie : Ie)
    (h : ie ∈ t.filterExpected ies) : t.expects ie = true := by
  unfold Table.filterExpected at h
  exact (List.mem_filter.mp h).2

/-- Only the absence of a mandatory or conditional element is ever reported:
an absent optional element triggers no error. -/
@[req "REQ-29274-6.1.1-007" "REQ-29274-7.7.6-013"]
theorem Table.missing_error_not_optional (t : Table) (rc : Receiver) (received : List Ie)
    (cause : Nat) (o : Offending) (h : (t.check rc received).error = some (cause, o))
    (hc : cause = CauseValue.mandatoryIeMissing ∨ cause = CauseValue.conditionalIeMissing) :
    ∃ r ∈ t, (r.presence = .mandatory ∨ r.presence = .conditional) ∧ (r.ieType, r.inst) = o := by
  have key : ∀ p required ies o', t.missing? p required ies = some o' →
      ∃ r ∈ t, r.presence = p ∧ (r.ieType, r.inst) = o' := by
    intro p required ies o' hm
    unfold Table.missing? at hm
    rw [Option.map_eq_some_iff] at hm
    obtain ⟨⟨r, i⟩, hf, ho⟩ := hm
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨r, List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hf), hp.1.1, ho⟩
  have h1 : CauseValue.invalidLength ≠ cause := by
    rcases hc with e | e <;> subst e <;> decide
  have h2 : CauseValue.mandatoryIeIncorrect ≠ cause := by
    rcases hc with e | e <;> subst e <;> decide
  unfold Table.check at h
  dsimp only at h
  split at h
  next o' hm =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨r, hr, hp, ho⟩ := key _ _ _ _ hm
    exact ⟨r, hr, .inl hp, ho.trans h.2⟩
  next =>
    split at h
    next o' hm =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨r, hr, hp, ho⟩ := key _ _ _ _ hm
      exact ⟨r, hr, .inr hp, ho.trans h.2⟩
    next =>
      split at h
      next =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact absurd h.1 h1
      next =>
        split at h
        next =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact absurd h.1 h2
        next => simp at h

/-- An element shorter than its fixed octets is discarded and, when it has to be
reported, "Invalid length" is returned with its type and instance. -/
@[req "REQ-29274-7.7.7-005"]
theorem Table.check_short (t : Table) (rc : Receiver) (received : List Ie) (ie : Ie)
    (hm : t.missing? .mandatory (fun _ => true)
      (t.dropRepeats (t.filterExpected received) []) = none)
    (hc : t.missing? .conditional rc.cond (t.dropRepeats (t.filterExpected received) []) = none)
    (hi : ie ∈ t.dropRepeats (t.filterExpected received) [])
    (hs : ie.lengthOk = false) (hr : t.mustReport rc ie = true) :
    (∀ kept ∈ (t.check rc received).ies, kept.lengthOk = true) ∧
      ∃ bad ∈ t.dropRepeats (t.filterExpected received) [], bad.lengthOk = false ∧
        (t.check rc received).error = some (CauseValue.invalidLength, (bad.type, bad.inst)) := by
  have trimmed : ∀ x : Ie, x.lengthOk = true → x.trim.lengthOk = true := by
    intro x hx
    unfold Ie.trim
    split
    next r e =>
      split
      next hf =>
        simp only [Ie.lengthOk, minimumLength, e, hf, true_or, ite_true,
          decide_eq_true_eq, List.length_take] at hx ⊢
        cases ho : r.octets with
        | none => simp
        | some n => simp only [ho, Option.getD_some] at hx ⊢; omega
      next => exact hx
    next => exact hx
  have found : ((t.dropRepeats (t.filterExpected received) []).find?
      fun x => !x.lengthOk && t.mustReport rc x).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨ie, hi, by simp [hs, hr]⟩
  obtain ⟨bad, hb⟩ := Option.isSome_iff_exists.1 found
  have hbs := List.find?_some hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbs
  have result : t.check rc received =
      { ies := ((t.dropRepeats (t.filterExpected received) []).filter
          fun x => x.lengthOk && rc.valid x).map Ie.trim,
        error := some (CauseValue.invalidLength, (bad.type, bad.inst)) } := by
    simp only [Table.check, hm, hc, hb]
  rw [result]
  refine ⟨?_, bad, List.mem_of_find?_eq_some hb, hbs.1, rfl⟩
  intro kept hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
  have := (List.mem_filter.1 hx).2
  simp only [Bool.and_eq_true] at this
  exact trimmed x this.1

end FiveGLean.TS29274
