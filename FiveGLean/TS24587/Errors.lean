/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24007.Message

/-!
# TS 24.587 clause 6A: erroneous PC5 signalling protocol data

The converter merges clause 6A into clause 6.2.8, so its requirement identifiers carry that
clause number. The checks are applied in order of precedence; the IEs of a message are
classified with the rules of TS 24.007 (module `TS24007.Message`).
-/

namespace FiveGLean.TS24587.Errors

open FiveGLean.TS24007 (IEKind comprehensionRequired)

/-- What a receiver can find wrong in a PC5 signalling message. -/
structure Defects where
  tooShort : Bool := false
  unknownType : Bool := false
  notCompatibleWithState : Bool := false
  /-- An "imperative message part" or "missing mandatory IE" error, a syntactically incorrect
  mandatory IE, or an unknown or out of sequence IE coded "comprehension required". -/
  mandatoryIeError : Bool := false
  /-- A missing or unexpected conditional IE, or a syntactically incorrect one. -/
  conditionalIeError : Bool := false
  semanticallyIncorrect : Bool := false
  deriving Repr, DecidableEq

inductive Verdict where
  | ignore
  /-- Perform the reaction that the procedure of clause 6.1 foresees. -/
  | procedureReaction
  | process
  deriving Repr, DecidableEq

/-- The handling by the UE, the rules applied in order of precedence. -/
@[req "REQ-24587-6.2.8-014" "REQ-24587-6.2.8-017" "REQ-24587-6.2.8-018"
  "REQ-24587-6.2.8-019"]
def handle (d : Defects) (procedureHasReaction : Bool) : Verdict :=
  if d.tooShort || d.unknownType || d.notCompatibleWithState then .ignore
  else if d.mandatoryIeError then .ignore
  else if d.conditionalIeError then .ignore
  else if d.semanticallyIncorrect then
    if procedureHasReaction then .procedureReaction else .ignore
  else .process

@[req "REQ-24587-6.2.8-020" "REQ-24587-6.2.8-033"]
theorem bad_ie_ignored (d : Defects) (p : Bool)
    (h : d.mandatoryIeError = true ∨ d.conditionalIeError = true) : handle d p = .ignore := by
  unfold handle; rcases h with h | h <;> (repeat' split) <;> simp_all

@[req "REQ-24587-6.2.8-037" "REQ-24587-6.2.8-038"]
theorem semantic_errors (d : Defects) (h : d = { semanticallyIncorrect := true }) :
    handle d true = .procedureReaction ∧ handle d false = .ignore := by subst h; decide

/-- An IE of a received message, as the receiver sees it. -/
structure Received where
  iei : UInt8
  kind : IEKind
  known : Bool
  inSequence : Bool := true
  syntaxOk : Bool := true
  optional : Bool := true
  deriving Repr, DecidableEq

def Received.required (r : Received) : Bool := comprehensionRequired r.kind r.iei

/-- Unknown, out of sequence and syntactically incorrect optional IEs are treated as absent,
unless the IE is coded "comprehension required". Both UEs of a link run this function, the
peer UE being asked to take the same approach. -/
@[req "REQ-24587-6.2.8-023" "REQ-24587-6.2.8-024" "REQ-24587-6.2.8-025"
  "REQ-24587-6.2.8-031"]
def keep (r : Received) : Bool :=
  r.required || (r.known && r.inSequence && (r.syntaxOk || !r.optional))

/-- An unknown or out of sequence IE coded "comprehension required", or a syntactically
incorrect mandatory IE, is an error of the whole message. -/
def messageError (ies : List Received) : Bool :=
  ies.any fun r => (r.required && (!r.known || !r.inSequence)) || (!r.optional && !r.syntaxOk)

/-- The message handling on a list of IEs: a message error ignores the message, else the IEs
that are kept are processed. -/
def receiveIes (ies : List Received) : Option (List Received) :=
  if messageError ies then none else some (ies.filter keep)

/-- What remains of a processed message is known or "comprehension required". -/
@[req "REQ-24587-6.2.8-026"]
theorem receiveIes_drops_unknown (ies out : List Received) (h : receiveIes ies = some out) :
    ∀ r ∈ out, r.known = true ∨ r.required = true := by
  unfold receiveIes at h
  split at h
  · simp at h
  · cases h
    intro r hr
    simp only [List.mem_filter, keep, Bool.or_eq_true, Bool.and_eq_true] at hr
    rcases hr.2 with h | h
    · exact .inr h
    · exact .inl h.1.1

/-- Repetitions beyond the number allowed by clause 8.4 are ignored, keeping the first ones.
The limit is one for an IE whose repetition is not specified. -/
@[req "REQ-24587-6.2.8-027" "REQ-24587-6.2.8-028" "REQ-24587-6.2.8-029"]
def limitRepetitions (limit : UInt8 → Nat) (ies : List Received) : List Received :=
  ies.foldl (fun kept r =>
    if (kept.filter fun k => k.iei == r.iei).length < limit r.iei then kept ++ [r] else kept) []

/-- The peer UE's handling is implementation dependent; it must still ignore what is too
short, and it takes the same approach as the UE for the other defects. -/
@[req "REQ-24587-6.2.8-015" "REQ-24587-6.2.8-016" "REQ-24587-6.2.8-030"
  "REQ-24587-6.2.8-032"]
structure PeerPolicy where
  handle : Defects → Verdict
  ignoresTooShort : ∀ d, d.tooShort = true → handle d = .ignore

/-- The strongly recommended behaviour: the peer handles errors as the UE does. -/
def PeerPolicy.recommended : PeerPolicy :=
  ⟨fun d => Errors.handle d false, fun d h => by simp [Errors.handle, h]⟩

/-- On an erroneous message the peer may try to treat it or ignore it. -/
inductive PeerAction where
  | tryToTreat | ignore
  deriving Repr, DecidableEq

@[req "REQ-24587-6.2.8-021" "REQ-24587-6.2.8-022" "REQ-24587-6.2.8-035"
  "REQ-24587-6.2.8-036"]
def peerActionAllowed (d : Defects) (_ : PeerAction) : Bool :=
  d.mandatoryIeError || d.conditionalIeError

/-- With a conditional IE error the peer may do either, the UE only ignores. -/
@[req "REQ-24587-6.2.8-034"]
theorem peer_choice (d : Defects) (h : d.conditionalIeError = true) :
    peerActionAllowed d .tryToTreat = true ∧ peerActionAllowed d .ignore = true ∧
    handle d false = .ignore := by
  refine ⟨by simp [peerActionAllowed, h], by simp [peerActionAllowed, h],
    bad_ie_ignored d false (.inr h)⟩

/-- The recommended peer ignores a semantically incorrect message without a foreseen
reaction, as the UE does. -/
@[req "REQ-24587-6.2.8-039"]
theorem recommended_peer_semantic :
    PeerPolicy.recommended.handle { semanticallyIncorrect := true } = .ignore := by decide

end FiveGLean.TS24587.Errors
