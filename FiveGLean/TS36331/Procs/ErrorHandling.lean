/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.7 and 5.9: generic error handling and RN reconfiguration

The nested handling of values and fields the UE does not comprehend, as a
function on the tree of a message, with the theorem that a message accepted on a
dedicated channel misses no mandatory field.
-/

namespace FiveGLean.TS36331.Procs.ErrorHandling

/-! ## What is not comprehended (5.7.1) -/

/-- How a received value relates to the UE's version of the transfer syntax. -/
inductive ValueKind where
  | defined
  | unknownExtension
  | spareOrReserved (behaviourDefined : Bool)
  deriving Repr, DecidableEq

/-- A value is not comprehended when it is an unknown extension, or spare or
reserved without a defined behaviour. -/
@[req "REQ-36331-5.7.1-001" "REQ-36331-5.7.1-002" "REQ-36331-5.7.1-003"]
def comprehendedValue : ValueKind → Bool
  | .defined => true
  | .unknownExtension => false
  | .spareOrReserved b => b

/-- The same for a field defined as spare or reserved. -/
@[req "REQ-36331-5.7.1-004" "REQ-36331-5.7.1-005"]
def comprehendedField (spare behaviourDefined : Bool) : Bool := !spare || behaviourDefined

/-! ## The message tree -/

/-- A field of a received message. -/
inductive Field where
  /-- A value; `none` when absent, `some false` when not comprehended. -/
  | leaf (mandatory hasDefault : Bool) (value : Option Bool)
  /-- A field with sub-fields. -/
  | group (mandatory : Bool) (children : List Field)
  /-- A SEQUENCE OF entries, each with its fields. -/
  | list (entries : List (List Field))

/-- The fields of a message as the UE takes them: values, the default in place
of a value, groups and lists. -/
inductive Accepted where
  | value
  | default
  | group (children : List Accepted)
  | list (entries : List (List Accepted))

mutual
/-- Handle one field: `none` when a mandatory field is missing or not
comprehended, so the parent is affected; `some none` when the field is treated
as absent. A comprehended value is kept, a value with a default takes the
default, an optional field is dropped, a list drops the faulty entries and a
faulty optional parent is dropped. -/
@[req "REQ-36331-5.7.3-001" "REQ-36331-5.7.3-002" "REQ-36331-5.7.3-003"
  "REQ-36331-5.7.3-004"]
def handle : Field → Option (Option Accepted)
  | .leaf mandatory hasDefault v =>
    match v with
    | some true => some (some .value)
    | some false =>
      if hasDefault then some (some .default) else if mandatory then none else some none
    | none => if mandatory then none else some none
  | .group mandatory children =>
    match handleAll children with
    | some c => some (some (.group c))
    | none => if mandatory then none else some none
  | .list entries => some (some (.list (handleEntries entries)))

/-- Handle the fields of one level: fails when one of them fails. -/
def handleAll : List Field → Option (List Accepted)
  | [] => some []
  | f :: rest =>
    match handle f, handleAll rest with
    | some (some a), some as => some (a :: as)
    | some none, some as => some as
    | _, _ => none

/-- Handle the entries of a list, leaving out those that fail. -/
def handleEntries : List (List Field) → List (List Accepted)
  | [] => []
  | e :: rest =>
    match handleAll e with
    | some a => a :: handleEntries rest
    | none => handleEntries rest
end

mutual
/-- A mandatory field is absent, or treated as absent, somewhere in the field.
A value that has a default is not missing. -/
def Field.missing : Field → Bool
  | .leaf mandatory hasDefault v =>
    mandatory && (v == none || (v == some false && !hasDefault))
  | .group _ children => missingAny children
  | .list entries => missingInEntries entries

def missingAny : List Field → Bool
  | [] => false
  | f :: rest => f.missing || missingAny rest

def missingInEntries : List (List Field) → Bool
  | [] => false
  | e :: rest => missingAny e || missingInEntries rest
end

/-- On DCCH and CCCH a missing mandatory field makes the UE ignore the message;
on the other channels the nested handling applies, and the message is ignored
only when the error reaches its top level. -/
@[req "REQ-36331-5.7.4-001" "REQ-36331-5.7.4-002" "REQ-36331-5.7.4-006"]
def receive (dedicated : Bool) (message : List Field) : Option (List Accepted) :=
  if dedicated && missingAny message then none else handleAll message

/-- A list entry with a missing mandatory field is left out, the rest of the
list stays. -/
@[req "REQ-36331-5.7.4-003"]
theorem faulty_entry_dropped (e : List Field) (rest : List (List Field))
    (h : handleAll e = none) : handleEntries (e :: rest) = handleEntries rest := by
  simp [handleEntries, h]

/-- A faulty sub-field makes the parent not comprehended, and the handling
continues one level up. -/
@[req "REQ-36331-5.7.4-004" "REQ-36331-5.7.4-005"]
theorem faulty_child_reaches_parent (mandatory : Bool) (children : List Field)
    (h : handleAll children = none) :
    handle (.group mandatory children) = if mandatory then none else some none := by
  simp [handle, h]

/-- Extension addition groups and traditional non-critical extensions are not
levels of their own: their fields belong to the level that holds them. -/
@[req "REQ-36331-5.7.4-007" "REQ-36331-5.7.4-008" "REQ-36331-5.7.4-010"]
def inlineExtension (base extension : List Field) : List Field := base ++ extension

theorem extension_error_hits_level (base ext : List Field) (h : handleAll ext = none) :
    handleAll (inlineExtension base ext) = none := by
  unfold inlineExtension
  induction base with
  | nil => simpa using h
  | cons f rest ih =>
    rw [List.cons_append]
    simp only [handleAll, ih]
    rcases handle f with _ | (_ | _) <;> rfl

/-- A message accepted on a dedicated channel has no missing mandatory field. -/
theorem dedicated_accepts_no_missing_mandatory (m : List Field) (a : List Accepted)
    (h : receive true m = some a) : missingAny m = false := by
  unfold receive at h
  split at h
  · cases h
  · next hf => simpa using hf

/-- A value the UE does not comprehend does not lose the message when the field
has a default. -/
theorem default_value_is_used_on_dedicated (mandatory : Bool) :
    receive true [.leaf mandatory true (some false)] = some [.default] := by
  cases mandatory <;> rfl

/-! ## Invalid syntax and unknown fields (5.7.2, 5.7.5) -/

/-- The logical channels RRC messages are received on. -/
inductive Channel where
  | bcch
  | brBcch
  | pcch
  | ccch
  | mcch
  | scMcch
  | sbcch
  | dcch
  deriving Repr, DecidableEq

/-- A message on BCCH, BR-BCCH, PCCH, CCCH, MCCH, SC-MCCH or SBCCH with an
invalid abstract syntax is ignored; the rule says nothing of DCCH. -/
@[req "REQ-36331-5.7.2-001" "REQ-36331-5.7.2-002"]
def ignoresForSyntax (channel : Channel) (validSyntax : Bool) : Bool :=
  !validSyntax && channel != .dcch

/-- A field the UE does not comprehend and everything after it is treated as
absent. -/
@[req "REQ-36331-5.7.5-001" "REQ-36331-5.7.5-002"]
def comprehendedPrefix {α : Type} (comprehends : α → Bool) (fields : List α) : List α :=
  fields.takeWhile comprehends

theorem comprehendedPrefix_is_prefix {α : Type} (c : α → Bool) (l : List α) :
    comprehendedPrefix c l <+: l := List.takeWhile_prefix _

/-! ## RN reconfiguration (5.9) -/

/-- E-UTRAN reconfigures an RN only after security activation. -/
@[req "REQ-36331-5.9.1.2-001"]
def mayReconfigureRn (connected securityActivated : Bool) : Bool := connected && securityActivated

/-- The contents of `RNReconfiguration`. -/
structure RnReconfiguration where
  sib1 : Bool := false
  sib2 : Bool := false
  subframeConfig : Bool := false
  rpdcchConfig : Bool := false
  deriving Repr, DecidableEq

inductive RnAction where
  | actOnSib1
  | actOnSib2
  | configureSubframes
  | configureRpdcch
  | submitComplete
  deriving Repr, DecidableEq

/-- The RN acts on the included parts and confirms. -/
@[req "REQ-36331-5.9.1.3-002" "REQ-36331-5.9.1.3-003" "REQ-36331-5.9.1.3-004"]
def onRnReconfiguration (m : RnReconfiguration) : List RnAction :=
  (if m.sib1 then [.actOnSib1] else []) ++ (if m.sib2 then [.actOnSib2] else []) ++
    (if m.subframeConfig then [.configureSubframes] else []) ++
    (if m.subframeConfig && m.rpdcchConfig then [.configureRpdcch] else []) ++ [.submitComplete]

/-- `rpdcch-Config` is applied when it comes with `rn-SubframeConfig`. -/
@[req "REQ-36331-5.9.1.3-005"]
theorem rpdcch_configured (m : RnReconfiguration) :
    .configureRpdcch ∈ onRnReconfiguration m ↔
      m.subframeConfig = true ∧ m.rpdcchConfig = true := by
  rcases m with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [onRnReconfiguration]

@[req "REQ-36331-5.9.1.3-006"]
theorem complete_is_always_last (m : RnReconfiguration) :
    (onRnReconfiguration m).getLast? = some .submitComplete := by
  simp [onRnReconfiguration]

end FiveGLean.TS36331.Procs.ErrorHandling
