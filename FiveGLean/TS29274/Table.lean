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
@[req "REQ-29274-6.1.1-003" "REQ-29274-6.1.1-006" "REQ-29274-6.1.1-009"]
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

/-- Whether an IE is the one described by a row. -/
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
@[req "REQ-29274-7.7.1-005" "REQ-29274-7.7.9-001" "REQ-29274-7.7.9-002" "REQ-29274-7.7.9-003"]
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
@[req "REQ-29274-7.7.7-003" "REQ-29274-7.7.7-005"]
def Ie.lengthOk (ie : Ie) : Bool := decide (minimumLength ie.type ≤ ie.content.length)

/-- Extra octets of a fixed length IE are discarded. Extendable IEs keep theirs
for their decoder, which ignores unknown trailing octets. -/
@[req "REQ-29274-7.7.7-002" "REQ-29274-7.7.7-004" "REQ-29274-8.1-004"]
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
@[req "REQ-29274-7.7.1-010" "REQ-29274-7.7.6-001" "REQ-29274-7.7.6-007"
  "REQ-29274-7.7.6-008"]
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
@[req "REQ-29274-6.1.1-002" "REQ-29274-7.7.6-002" "REQ-29274-7.7.7-001"
  "REQ-29274-7.7.8-004"]
def Checked.rejectCause (c : Checked) : Option Cause :=
  c.error.map fun (value, offending) => { value, offending := some offending }

/-- An absent optional IE never causes an error. -/
@[req "REQ-29274-7.7.6-013" "REQ-29274-6.1.1-007"]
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

end FiveGLean.TS29274
