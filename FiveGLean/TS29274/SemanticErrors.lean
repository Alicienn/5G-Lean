/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Cause

/-!
# Missing and semantically invalid information elements (clauses 7.7.1, 7.7.3,
# 7.7.6 and 7.7.8)

What a receiver does when a response lacks an element or an element carries an
invalid value. Which elements are mandatory, conditional or verifiable comes
from the message tables, so it is an input here.
-/

namespace FiveGLean.TS29274.SemanticErrors

open FiveGLean.Spec FiveGLean.TS29274

/-- What the receiver does besides processing the message. -/
structure Action where
  notifyUpper : Bool := false
  log : Bool := false
  /-- Cause of a rejection sent back. -/
  cause : Option Nat := none
  deriving DecidableEq, Repr

/-! ## Forward compatibility -/

/-- A new optional or conditional-optional element, possibly of a new type, is
skipped by a receiver that does not know it. -/
@[req "REQ-29274-7.7.1-002" "REQ-29274-7.7.1-003" "REQ-29274-7.7.1-004"]
def knownOnly (known : List Nat) (ieTypes : List Nat) : List Nat := ieTypes.filter known.contains

theorem knownOnly_ignores_new (k ts : List Nat) (t : Nat) (h : t ∉ k) : t ∉ knownOnly k ts := by
  simp [knownOnly, h]

/-- A protocol error is logged, with the erroneous message. -/
@[req "REQ-29274-7.7.1-006"]
def onProtocolError : Action := { log := true }

/-! ## Presence requirements -/

/-- A "Mandatory" element is always present, a "Conditional" one when its
condition holds. -/
@[req "REQ-29274-7.7.1-007" "REQ-29274-7.7.1-008" "REQ-29274-6.1.1-004"
  "REQ-29274-6.1.1-011"]
def presenceOk (mandatory conditionMet present : Bool) : Bool :=
  !(mandatory || conditionMet) || present

/-- A conditional element that the receiver cannot do without aborts the
procedure; others are handled as optional ones. -/
@[req "REQ-29274-6.1.1-005" "REQ-29274-6.1.1-008" "REQ-29274-6.1.1-010"]
def abortOnMissing (absolutelyNecessary present : Bool) : Bool := absolutelyNecessary && !present

theorem abortOnMissing_optional (p : Bool) : abortOnMissing false p = false := rfl

/-! ## Missing elements in a response (clause 7.7.6) -/

/-- "Mandatory IE missing" received in a response is reported upwards. -/
@[req "REQ-29274-7.7.6-003"]
def onCauseReceived (cause : Nat) : Action :=
  { notifyUpper := cause == CauseValue.mandatoryIeMissing }

/-- A response without rejection cause is checked for missing mandatory and,
where the receiver can tell, conditional elements. -/
@[req "REQ-29274-7.7.6-004" "REQ-29274-7.7.6-005" "REQ-29274-7.7.6-009"
  "REQ-29274-7.7.6-010"]
def checkResponse (rejected missingMandatory missingConditional : Bool) : Action :=
  if rejected then {}
  else
    let bad := missingMandatory || missingConditional
    { notifyUpper := bad, log := bad }

theorem checkResponse_rejected (a b : Bool) : checkResponse true a b = {} := rfl

/-- A node forwarding a response with a mandatory element missing sends the
rejection cause "Invalid Reply from remote peer". -/
@[req "REQ-29274-7.7.6-006"]
def forwardedCause (forwards missingMandatory : Bool) : Option Nat :=
  if forwards && missingMandatory then some CauseValue.invalidReplyFromRemotePeer else none

/-- An absent Indication IE, or one with no applicable flag set, is no reason to
reject. -/
@[req "REQ-29274-7.7.6-011" "REQ-29274-7.7.6-012"]
def indicationRejects (_indication : Option (List Bool)) (otherReason : Bool) : Bool :=
  otherReason

theorem indicationRejects_absent : indicationRejects none false = false := rfl

/-! ## Semantically invalid values (clause 7.7.8) -/

/-- Invalid value in a mandatory or verifiable conditional element of a request
(not an Echo Request): discard and answer "Mandatory IE incorrect"; in a
response, notify the upper layer. -/
@[req "REQ-29274-7.7.8-001" "REQ-29274-7.7.8-002"]
def onInvalidValue (isRequest isEcho : Bool) : Action :=
  if isEcho then { log := true }
  else if isRequest then { log := true, cause := some CauseValue.mandatoryIeIncorrect }
  else { notifyUpper := true, log := true }

/-- How an element's value is classed. -/
inductive Value where
  | ok | reserved | spare | outOfRange
  deriving DecidableEq, Repr

/-- A reserved value is invalid and logged; spare values and spare fields are
ignored. -/
@[req "REQ-29274-7.7.8-003" "REQ-29274-7.7.8-005" "REQ-29274-7.7.8-007"]
def invalid : Value → Bool
  | .reserved | .outOfRange => true
  | .ok | .spare => false

/-- Elements kept of a message: optional ones with an invalid value are treated
as absent and the rest is processed. -/
@[req "REQ-29274-7.7.8-006" "REQ-29274-7.7.8-008"]
def keptOptional {α : Type} (ies : List (α × Value)) : List α :=
  (ies.filter (!invalid ·.2)).map (·.1)

theorem keptOptional_spare {α : Type} (a : α) : keptOptional [(a, .spare)] = [a] := rfl

/-! ## Inconsistent length of piggybacked messages (clause 7.7.3) -/

/-- Response returned when the two lengths do not add up to the datagram: the
one answering the piggybacked request, for a Create Session Response (33) with
Create Bearer Request and a Create Bearer Response (96) with Modify Bearer
Request. -/
@[req "REQ-29274-7.7.3-004" "REQ-29274-7.7.3-005" "REQ-29274-7.7.3-006"]
def piggybackLengthError (first : Nat) : Option (Nat × Nat) :=
  if first = 33 then some (96, CauseValue.invalidOverallLength)
  else if first = 96 then some (35, CauseValue.invalidOverallLength)
  else none

end FiveGLean.TS29274.SemanticErrors
