/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header

/-!
# TS 29.244 clause 7.6: handling of unknown, unexpected and erroneous messages

The receiver is a total function from a classified message to an action.
-/

namespace FiveGLean.TS29244.ErrorHandling

/-- Cause values the receiver puts in an error response. -/
inductive ErrorCause where
  | invalidLength
  | mandatoryIeMissing
  | conditionalIeMissing
  | mandatoryIeIncorrect
  deriving DecidableEq, Repr

/-- What the receiver does. -/
inductive Action where
  /-- Discard without further processing. -/
  | silentlyDiscard
  /-- Answer with a Version Not Supported Response and discard. -/
  | versionNotSupported
  /-- Send an error response naming the offending IE type, if any. -/
  | errorResponse (cause : ErrorCause) (offendingIe : Option Nat)
  /-- Stop retransmitting the request, tell the application layer, discard. -/
  | stopRetransmitAndNotify
  /-- Process the message. -/
  | process
  deriving DecidableEq, Repr

/-- Facts established while parsing a received message. -/
structure Parsed where
  isRequest : Bool
  isHeartbeat : Bool := false
  versionSupported : Bool := true
  headerComplete : Bool := true
  lengthConsistent : Bool := true
  knownType : Bool := true
  /-- Defined for this interface and direction, or a response to an outstanding request. -/
  expected : Bool := true
  missingMandatory : Option Nat := none
  missingConditional : Option Nat := none
  invalidLengthIe : Option Nat := none
  incorrectIe : Option Nat := none
  /-- A response whose cause rejects the request. -/
  rejectionCause : Bool := false
  deriving DecidableEq, Repr

/-- Reaction to a fault found in a request or a response. -/
def fault (p : Parsed) (cause : ErrorCause) (ie : Option Nat) : Action :=
  if p.isRequest then .errorResponse cause ie else .stopRetransmitAndNotify

/-- Receiver procedure of clause 7.6, in the order of the checks. -/
def receive (p : Parsed) : Action :=
  if !p.headerComplete then .silentlyDiscard
  else if !p.versionSupported then .versionNotSupported
  else if !p.lengthConsistent then fault p .invalidLength none
  else if !p.knownType then .silentlyDiscard
  else if !p.expected then .silentlyDiscard
  else if p.rejectionCause && !p.isRequest then .process
  else match p.missingMandatory, p.missingConditional, p.invalidLengthIe, p.incorrectIe with
    | some t, _, _, _ => if p.isHeartbeat then .silentlyDiscard else fault p .mandatoryIeMissing (some t)
    | none, some t, _, _ => fault p .conditionalIeMissing (some t)
    | none, none, some t, _ => if p.isHeartbeat then .silentlyDiscard else fault p .invalidLength (some t)
    | none, none, none, some t => fault p .mandatoryIeIncorrect (some t)
    | none, none, none, none => .process

/-- An unsupported version is answered and the message discarded. -/
@[req "REQ-29244-7.6.2-001"]
theorem receive_version (p : Parsed) (hh : p.headerComplete = true) (hv : p.versionSupported = false) :
    receive p = .versionNotSupported := by simp [receive, hh, hv]

/-- A message shorter than its header is silently discarded. -/
@[req "REQ-29244-7.6.3-001" "REQ-29244-7.6.1-001"]
theorem receive_short (p : Parsed) (h : p.headerComplete = false) : receive p = .silentlyDiscard := by
  simp [receive, h]

/-- An inconsistent length is answered with Invalid Length for requests, and
stops retransmission for responses. -/
@[req "REQ-29244-7.6.3-002" "REQ-29244-7.6.3-003" "REQ-29244-7.6.1-008"]
theorem receive_length (p : Parsed) (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = false) :
    receive p = if p.isRequest then .errorResponse .invalidLength none
      else .stopRetransmitAndNotify := by simp [receive, fault, hh, hv, hl]

/-- Unknown and unexpected messages are discarded. -/
@[req "REQ-29244-7.6.4-001" "REQ-29244-7.6.5-001" "REQ-29244-7.6.5-002"]
theorem receive_unexpected (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (hl : p.lengthConsistent = true)
    (h : p.knownType = false ∨ p.expected = false) : receive p = .silentlyDiscard := by
  rcases h with h | h <;> simp [receive, hh, hv, hl, h]

/-- A request without a mandatory IE is answered with its type. -/
@[req "REQ-29244-7.6.6-001" "REQ-29244-7.6.6-002" "REQ-29244-7.6.6-004" "REQ-29244-7.6.6-005"]
theorem receive_mandatory_missing (t : Nat) (req : Bool) :
    receive { isRequest := req, missingMandatory := some t } =
      if req then .errorResponse .mandatoryIeMissing (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- A request without a mandatory IE is diagnosed as "Mandatory IE missing". -/
@[req "REQ-29244-7.2.3.2-024"]
theorem diagnoses_mandatory_missing (t : Nat) :
    receive { isRequest := true, missingMandatory := some t } =
      .errorResponse .mandatoryIeMissing (some t) := by
  simp [receive_mandatory_missing]

/-- A missing verifiable conditional IE is reported the same way. -/
@[req "REQ-29244-7.6.6-006" "REQ-29244-7.6.6-007" "REQ-29244-7.6.6-008" "REQ-29244-7.6.6-009"]
theorem receive_conditional_missing (t : Nat) (req : Bool) :
    receive { isRequest := req, missingConditional := some t } =
      if req then .errorResponse .conditionalIeMissing (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- An IE with an invalid length in a request is reported. -/
@[req "REQ-29244-7.6.7-001"]
theorem receive_invalid_ie_length (t : Nat) :
    receive { isRequest := true, invalidLengthIe := some t } =
      .errorResponse .invalidLength (some t) := rfl

/-- A semantically invalid mandatory value rejects the request; in a response the
upper layer is notified. -/
@[req "REQ-29244-7.6.8-001" "REQ-29244-7.6.8-002" "REQ-29244-7.6.8-004"]
theorem receive_incorrect (t : Nat) (req : Bool) :
    receive { isRequest := req, incorrectIe := some t } =
      if req then .errorResponse .mandatoryIeIncorrect (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- A response rejecting the request needs no further IE. -/
@[req "REQ-29244-7.6.6-010"]
theorem receive_rejection (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (hl : p.lengthConsistent = true) (hk : p.knownType = true)
    (he : p.expected = true) (hr : p.rejectionCause = true) (hq : p.isRequest = false) :
    receive p = .process := by simp [receive, hh, hv, hl, hk, he, hr, hq]

/-- Receiving a Mandatory IE missing response notifies the upper layer. -/
@[req "REQ-29244-7.6.6-003"]
def notifyUpperLayer (cause : ErrorCause) : Bool := cause == .mandatoryIeMissing

/-- Value classes of an IE value. -/
inductive ValueClass where
  | valid | reserved | spare | outOfRange
  deriving DecidableEq, Repr

/-- Reserved and out-of-range values invalidate an IE; spare values are ignored. -/
@[req "REQ-29244-7.6.8-003" "REQ-29244-7.6.8-005" "REQ-29244-7.6.8-007"]
def invalidates : ValueClass → Bool
  | .valid => false
  | .reserved => true
  | .spare => false
  | .outOfRange => true

/-- An invalid optional IE is treated as absent. -/
@[req "REQ-29244-7.6.8-006" "REQ-29244-7.6.8-008" "REQ-29244-7.6.6-011"]
def optionalValue {α : Type} (value : Option (α × ValueClass)) : Option α :=
  (value.filter fun v => !invalidates v.2).map (·.1)

/-- IEs not defined for the message are dropped and the rest is processed. -/
@[req "REQ-29244-7.6.9-001" "REQ-29244-7.6.9-002" "REQ-29244-7.6.1-005"]
def definedIes (defined : List Nat) (ies : List (Nat × List UInt8)) : List (Nat × List UInt8) :=
  ies.filter fun ie => defined.contains ie.1

/-- Adding an IE type the receiver does not know changes nothing: senders may
safely add new optional IEs. -/
@[req "REQ-29244-7.6.1-002" "REQ-29244-7.6.1-003" "REQ-29244-7.6.1-004"]
theorem definedIes_new (defined : List Nat) (ies : List (Nat × List UInt8)) (t : Nat)
    (v : List UInt8) (h : defined.contains t = false) :
    definedIes defined (ies ++ [(t, v)]) = definedIes defined ies := by
  simp only [definedIes, List.filter_append, List.filter_cons, List.filter_nil, h,
    Bool.false_eq_true, ite_false, List.append_nil]

/-- Only the permitted number of repetitions of an IE type is handled, from the first. -/
@[req "REQ-29244-7.6.10-001" "REQ-29244-7.6.10-002"]
def handledRepetitions {α : Type} (allowed : Nat) (occurrences : List α) : List α :=
  occurrences.take allowed

/-- With no repetition specified only the first occurrence counts. -/
theorem handledRepetitions_single {α : Type} (x : α) (xs : List α) :
    handledRepetitions 1 (x :: xs) = [x] := by simp [handledRepetitions]

/-- Detected protocol errors are logged and may be counted, then handled as above. -/
@[req "REQ-29244-7.6.1-006" "REQ-29244-7.6.1-007"]
def logged (errors : Nat) (a : Action) : Nat := if a = .process then errors else errors + 1

/-! ## Presence of information elements (clause 7.2.3) -/

/-- Contents of an error response: a rejection at message level carries only the
Cause plus Node ID, Offending IE, load, overload and Failed Rule ID. -/
@[req "REQ-29244-7.2.3.2-020" "REQ-29244-7.2.3.2-021" "REQ-29244-7.2.3.2-022"]
def rejectionIeAllowed (ieType : Nat) : Bool := [19, 60, 40, 51, 54, 114].contains ieType

/-- A grouped IE whose own Cause reports failure may omit its other IEs. -/
@[req "REQ-29244-7.2.3.2-023"]
def groupedOthersOptional (groupAccepted : Bool) : Bool := !groupAccepted

/-- An IE that an earlier protocol version does not know is handled as optional. -/
@[req "REQ-29244-7.2.3.2-010" "REQ-29244-7.2.3.2-013" "REQ-29244-7.2.3.2-016"]
def effectivelyOptional (senderSupports : Bool) : Bool := !senderSupports

/-- A conditional IE is mandatory only when critical for the receiver, and the
errors of embedded IEs are handled like those of top level ones. -/
@[req "REQ-29244-7.2.3.2-017" "REQ-29244-7.2.3.2-019"]
def conditionalEnforced (conditionMet critical : Bool) : Bool := conditionMet && critical

/-- Grouped IE types of the same content but different purposes are distinct. -/
@[req "REQ-29244-7.2.3.3-003" "REQ-29244-7.2.3.3-004"]
def groupedPurposesDistinct (types : List Nat) : Bool := decide types.Nodup

/-- The SEID identifies one session endpoint in the receiving entity. -/
@[req "REQ-29244-7.2.2.4.1-020"]
def seidIdentifies (sessions : List Nat) (seid : Nat) : Bool := sessions.count seid == 1

/-- Octets are sent in network order, most significant first. -/
@[req "REQ-29244-7.1-001"]
def networkOrder (hi lo : UInt8) : List UInt8 := [hi, lo]

end FiveGLean.TS29244.ErrorHandling
