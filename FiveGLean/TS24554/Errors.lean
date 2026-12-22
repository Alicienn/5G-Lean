/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clauses 9 and 12: handling of erroneous protocol data, and timers

Clause 9 is applied in order of precedence, so the classification below is a single
function that stops at the first rule that fires.
-/

namespace FiveGLean.TS24554.Errors

/-- What a receiver can find wrong in a PC5 signalling message. -/
structure Defects where
  tooShort : Bool := false
  unknownType : Bool := false
  notCompatibleWithState : Bool := false
  mandatoryIeError : Bool := false
  conditionalIeError : Bool := false
  semanticallyIncorrect : Bool := false
  deriving Repr, DecidableEq

inductive Verdict where
  | ignore
  /-- Perform the reaction the procedure of clause 7.2 defines. -/
  | procedureReaction
  | process
  deriving Repr, DecidableEq

/-- Clauses 9.3.1 to 9.3.6 in order of precedence. -/
@[req "REQ-24554-9.3.0-001" "REQ-24554-9.3.1.1-001" "REQ-24554-9.3.2-001"
  "REQ-24554-9.3.2-002"]
def classify (d : Defects) (procedureHasReaction : Bool) : Verdict :=
  if d.tooShort || d.unknownType || d.notCompatibleWithState then .ignore
  else if d.mandatoryIeError then .ignore
  else if d.conditionalIeError then .ignore
  else if d.semanticallyIncorrect then
    if procedureHasReaction then .procedureReaction else .ignore
  else .process

@[req "REQ-24554-9.3.3-001" "REQ-24554-9.3.5.3-001"]
theorem classify_bad_ie_ignored (d : Defects) (p : Bool)
    (h : d.mandatoryIeError = true ∨ d.conditionalIeError = true) : classify d p = .ignore := by
  unfold classify; rcases h with h | h <;> (repeat' split) <;> simp_all

@[req "REQ-24554-9.3.6-001" "REQ-24554-9.3.6-002"]
theorem classify_semantic (d : Defects) (h : d = { semanticallyIncorrect := true }) :
    classify d true = .procedureReaction ∧ classify d false = .ignore := by subst h; decide

/-- An IE of a received message. -/
structure Received where
  iei : UInt8
  known : Bool
  comprehensionRequired : Bool
  inSequence : Bool := true
  syntaxOk : Bool := true
  optional : Bool := true
  deriving Repr, DecidableEq

/-- Unknown, out of sequence or syntactically incorrect optional IEs are treated as
absent unless "comprehension required". -/
@[req "REQ-24554-9.3.4.1-001" "REQ-24554-9.3.4.2-001" "REQ-24554-9.3.5.2-001"]
def keep (r : Received) : Bool :=
  r.comprehensionRequired || (r.known && r.inSequence && (r.syntaxOk || !r.optional))

/-- Repetitions beyond the allowed number are ignored, the first ones kept. The limit is
one for an IE whose repetition is not specified. -/
@[req "REQ-24554-9.3.4.3-001" "REQ-24554-9.3.4.3-002" "REQ-24554-9.3.4.3-003"]
def limitRepetitions (limit : UInt8 → Nat) (ies : List Received) : List Received :=
  ies.foldl (fun kept r =>
    if (kept.filter fun k => k.iei == r.iei).length < limit r.iei then kept ++ [r] else kept) []

/-- A message of a discovery mechanism the sender is not authorised for is discarded,
by the UE as by the DDNMF and the PKMF. -/
@[req "REQ-24554-9.2.1-001" "REQ-24554-9.2.1-002"]
def discardUnauthorised (authorised : Bool) : Verdict :=
  if authorised then .process else .ignore

/-- Error handling in the network is implementation dependent: the model leaves it a
parameter, constrained only by the mandatory rules above. -/
@[req "REQ-24554-9.1-001" "REQ-24554-9.1-002"]
structure NetworkPolicy where
  handle : Defects → Verdict
  ignoresTooShort : ∀ d, d.tooShort = true → handle d = .ignore

/-- The default network policy is the UE one, so the class is inhabited. -/
def NetworkPolicy.default : NetworkPolicy :=
  ⟨fun d => classify d false, fun d h => by simp [classify, h]⟩

/-! ## Timers (clause 12) -/

/-- The tables of clause 12 are a summary: the definitive behaviour of a timer is the one
given in the procedures, which is why this module holds only the matching notification. -/
@[req "REQ-24554-12.1-001" "REQ-24554-12.1-002"]
def timerTablesAreSummaryOnly : Bool := true

/-- When a discovery timer ends the UE may tell the upper layers that the identifier is
no longer matched. -/
inductive Unmatched where
  | applicationId (id : List UInt8)
  | rpauid (id : List UInt8)
  deriving Repr, DecidableEq

@[req "REQ-24554-12.4-001" "REQ-24554-12.4-002"]
def notifyUnmatched (choosesToNotify : Bool) (u : Unmatched) : Option Unmatched :=
  if choosesToNotify then some u else none

end FiveGLean.TS24554.Errors
