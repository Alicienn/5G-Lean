/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.Session.Table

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
  else if !p.knownType then .silentlyDiscard
  else if !p.expected then .silentlyDiscard
  else if !p.lengthConsistent then fault p .invalidLength none
  else if p.rejectionCause && !p.isRequest then .process
  else match p.missingMandatory, p.missingConditional, p.invalidLengthIe, p.incorrectIe with
    | some t, _, _, _ => if p.isHeartbeat && p.isRequest then .silentlyDiscard else fault p .mandatoryIeMissing (some t)
    | none, some t, _, _ => fault p .conditionalIeMissing (some t)
    | none, none, some t, _ => if p.isHeartbeat && p.isRequest then .silentlyDiscard else fault p .invalidLength (some t)
    | none, none, none, some t => fault p .mandatoryIeIncorrect (some t)
    | none, none, none, none => .process

/-- Detected protocol errors are logged and may be counted, then handled as above. -/
def logged (errors : Nat) (a : Action) : Nat := if a = .process then errors else errors + 1

/-- What a PFCP entity does besides handling an erroneous message. -/
inductive ReplyEffect where
  | stopRetransmissions
  | notifyApplication
  deriving DecidableEq, Repr

/-- An erroneous reply to an outstanding message stops its retransmissions and is notified to
the application layer, whatever else is done with it, silent discard included. -/
@[req "REQ-29244-7.6.1-008"]
def erroneousReplyEffects (p : Parsed) (replyToOutstanding : Bool) : List ReplyEffect :=
  if replyToOutstanding && receive p != .process then
    [.stopRetransmissions, .notifyApplication]
  else []

/-- An unsupported version is answered and the message discarded. -/
@[req "REQ-29244-7.6.2-001"]
theorem receive_version (p : Parsed) (hh : p.headerComplete = true) (hv : p.versionSupported = false) :
    receive p = .versionNotSupported := by simp [receive, hh, hv]

/-- A message shorter than its header is silently discarded. -/
@[req "REQ-29244-7.6.3-001"]
theorem receive_short (p : Parsed) (h : p.headerComplete = false) : receive p = .silentlyDiscard := by
  simp [receive, h]

/-- An inconsistent length is answered with Invalid Length for requests, and
stops retransmission for responses. -/
theorem receive_length (p : Parsed) (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hk : p.knownType = true) (he : p.expected = true) (hl : p.lengthConsistent = false) :
    receive p = if p.isRequest then .errorResponse .invalidLength none
      else .stopRetransmitAndNotify := by simp [receive, fault, hh, hv, hk, he, hl]

/-- Unknown and unexpected messages are discarded. -/
@[req "REQ-29244-7.6.4-001" "REQ-29244-7.6.5-002"]
theorem receive_unexpected (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (h : p.knownType = false ∨ p.expected = false) :
    receive p = .silentlyDiscard := by
  rcases h with h | h <;> simp [receive, hh, hv, h]

/-- A request without a mandatory IE is answered with its type. -/
theorem receive_mandatory_missing (t : Nat) (req : Bool) :
    receive { isRequest := req, missingMandatory := some t } =
      if req then .errorResponse .mandatoryIeMissing (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- A response without a mandatory IE and without a rejection cause stops the
retransmissions and is reported to the application, the Heartbeat Response included. -/
@[req "REQ-29244-7.6.6-005"]
theorem receive_response_mandatory_missing (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hr : p.rejectionCause = false) (hq : p.isRequest = false)
    (hm : p.missingMandatory = some t) (errors : Nat) :
    receive p = .stopRetransmitAndNotify ∧ logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hr, hq, hm]

/-- A request without a mandatory IE is diagnosed as "Mandatory IE missing". -/
@[req "REQ-29244-8.2.1-009"]
theorem diagnoses_mandatory_missing (t : Nat) :
    receive { isRequest := true, missingMandatory := some t } =
      .errorResponse .mandatoryIeMissing (some t) := by
  simp [receive_mandatory_missing]

/-- A missing verifiable conditional IE is reported the same way. -/
theorem receive_conditional_missing (t : Nat) (req : Bool) :
    receive { isRequest := req, missingConditional := some t } =
      if req then .errorResponse .conditionalIeMissing (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- An IE with an invalid length in a request is reported. -/
@[req "REQ-29244-7.6.7-001" "REQ-29244-8.2.1-011"]
theorem receive_invalid_ie_length (t : Nat) :
    receive { isRequest := true, invalidLengthIe := some t } =
      .errorResponse .invalidLength (some t) := rfl

/-- A semantically invalid mandatory value rejects the request; in a response the
upper layer is notified. -/
@[req "REQ-29244-7.6.8-004" "REQ-29244-8.2.1-012"]
theorem receive_incorrect (t : Nat) (req : Bool) :
    receive { isRequest := req, incorrectIe := some t } =
      if req then .errorResponse .mandatoryIeIncorrect (some t) else .stopRetransmitAndNotify := by
  cases req <;> rfl

/-- A response rejecting the request needs no further IE. -/
theorem receive_rejection (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (hl : p.lengthConsistent = true) (hk : p.knownType = true)
    (he : p.expected = true) (hr : p.rejectionCause = true) (hq : p.isRequest = false) :
    receive p = .process := by simp [receive, hh, hv, hl, hk, he, hr, hq]

/-- Receiving a response: one that passes the checks and carries the cause "Mandatory IE
missing" is also told to the upper layer. -/
@[req "REQ-29244-7.6.6-003"]
def receiveResponse (p : Parsed) (cause : Option ErrorCause) : Action :=
  if receive p = .process ∧ p.isRequest = false ∧ cause = some .mandatoryIeMissing then
    .stopRetransmitAndNotify
  else receive p

/-- Value classes of an IE value. -/
inductive ValueClass where
  | valid | reserved | spare | outOfRange
  deriving DecidableEq, Repr

/-- Reserved and out-of-range values invalidate an IE; spare values are ignored. -/
@[req "REQ-29244-7.6.8-005" "REQ-29244-7.6.8-007"]
def invalidates : ValueClass → Bool
  | .valid => false
  | .reserved => true
  | .spare => false
  | .outOfRange => true

/-- An invalid optional IE is treated as absent. -/
@[req "REQ-29244-7.6.8-006" "REQ-29244-7.6.8-008"]
def optionalValue {α : Type} (value : Option (α × ValueClass)) : Option α :=
  (value.filter fun v => !invalidates v.2).map (·.1)

/-- IEs not defined for the message are dropped and the rest is processed. -/
@[req "REQ-29244-7.6.9-002" "REQ-29244-7.6.1-005"]
def definedIes (defined : List Nat) (ies : List (Nat × List UInt8)) : List (Nat × List UInt8) :=
  ies.filter fun ie => defined.contains ie.1

/-- Unexpected IEs are dropped, and one error is logged for each of them. -/
@[req "REQ-29244-7.6.9-001"]
def discardUnexpectedIes (defined : List Nat) (ies : List (Nat × List UInt8)) (errors : Nat) :
    List (Nat × List UInt8) × Nat :=
  (definedIes defined ies, errors + ies.countP fun ie => !defined.contains ie.1)

/-- Adding an IE type the receiver does not know changes nothing: senders may
safely add new optional IEs. -/
@[req "REQ-29244-7.6.1-003" "REQ-29244-7.6.1-004"]
theorem definedIes_new (defined : List Nat) (ies : List (Nat × List UInt8)) (t : Nat)
    (v : List UInt8) (h : defined.contains t = false) :
    definedIes defined (ies ++ [(t, v)]) = definedIes defined ies := by
  simp only [definedIes, List.filter_append, List.filter_cons, List.filter_nil, h,
    Bool.false_eq_true, ite_false, List.append_nil]

/-- Only the permitted number of repetitions of an IE type is handled, from the first. -/
@[req "REQ-29244-7.6.10-002"]
def handledRepetitions {α : Type} (allowed : Nat) (occurrences : List α) : List α :=
  occurrences.take allowed

/-- With no repetition specified only the first occurrence counts. -/
theorem handledRepetitions_single {α : Type} (x : α) (xs : List α) :
    handledRepetitions 1 (x :: xs) = [x] := by simp [handledRepetitions]

/-! ## Logging of the errors -/

/-- A request of an inconsistent length is logged and answered with "Invalid length". -/
@[req "REQ-29244-7.6.3-002"]
theorem request_length_logged (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (hk : p.knownType = true) (he : p.expected = true)
    (hl : p.lengthConsistent = false) (hq : p.isRequest = true) (errors : Nat) :
    receive p = .errorResponse .invalidLength none ∧
      logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hk, he, hl, hq]

/-- A response of an inconsistent length is logged, stops the retransmissions and is
reported to the application. -/
@[req "REQ-29244-7.6.3-003"]
theorem response_length_logged (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (hk : p.knownType = true) (he : p.expected = true)
    (hl : p.lengthConsistent = false) (hq : p.isRequest = false) (errors : Nat) :
    receive p = .stopRetransmitAndNotify ∧ logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hk, he, hl, hq]

/-- An unexpected request is silently discarded and logged. -/
@[req "REQ-29244-7.6.5-001"]
theorem unexpected_request_logged (p : Parsed) (hh : p.headerComplete = true)
    (hv : p.versionSupported = true) (he : p.expected = false) (errors : Nat) :
    receive p = .silentlyDiscard ∧ logged errors (receive p) = errors + 1 := by
  simp [receive, logged, hh, hv, he]

/-- A request other than a Heartbeat Request that lacks a mandatory IE is logged and
answered with the type of the IE. -/
@[req "REQ-29244-7.6.6-002"]
theorem request_mandatory_missing_logged (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hq : p.isRequest = true) (hb : p.isHeartbeat = false)
    (hm : p.missingMandatory = some t) (errors : Nat) :
    receive p = .errorResponse .mandatoryIeMissing (some t) ∧
      logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hq, hb, hm]

/-- A request that lacks a verifiable conditional IE is logged and answered with the
type of the IE. -/
@[req "REQ-29244-7.6.6-007"]
theorem request_conditional_missing_logged (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hq : p.isRequest = true) (hm : p.missingMandatory = none)
    (hc : p.missingConditional = some t) (errors : Nat) :
    receive p = .errorResponse .conditionalIeMissing (some t) ∧
      logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hq, hm, hc]

/-- A response without a rejection cause that lacks a verifiable conditional IE stops
the retransmissions, is reported to the application and logged. -/
@[req "REQ-29244-7.6.6-009"]
theorem response_conditional_missing_logged (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hr : p.rejectionCause = false) (hq : p.isRequest = false)
    (hm : p.missingMandatory = none) (hc : p.missingConditional = some t) (errors : Nat) :
    receive p = .stopRetransmitAndNotify ∧ logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hr, hq, hm, hc]

/-- A request with a semantically invalid mandatory value is discarded, logged and
answered with the type of the IE. -/
@[req "REQ-29244-7.6.8-001"]
theorem request_incorrect_logged (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hq : p.isRequest = true) (hm : p.missingMandatory = none)
    (hc : p.missingConditional = none) (hi : p.invalidLengthIe = none)
    (hx : p.incorrectIe = some t) (errors : Nat) :
    receive p = .errorResponse .mandatoryIeIncorrect (some t) ∧
      logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hq, hm, hc, hi, hx]

/-- A response with a semantically invalid mandatory value is reported to the upper
layer and logged. -/
theorem response_incorrect_logged (p : Parsed) (t : Nat)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hr : p.rejectionCause = false) (hq : p.isRequest = false)
    (hm : p.missingMandatory = none) (hc : p.missingConditional = none)
    (hi : p.invalidLengthIe = none) (hx : p.incorrectIe = some t) (errors : Nat) :
    receive p = .stopRetransmitAndNotify ∧ logged errors (receive p) = errors + 1 := by
  simp [receive, fault, logged, hh, hv, hl, hk, he, hr, hq, hm, hc, hi, hx]

/-! ## Presence of information elements (clause 7.2.3) -/

/-- Contents of a response: when the cause rejects the request (64 and above), only the Cause,
the Node ID and the Offending IE, and in session related messages also Load Control, Overload
Control and Failed Rule ID. -/
def responseIeAllowed (cause : Nat) (sessionRelated : Bool) (ieType : Nat) : Bool :=
  decide (cause < 64) || [19, 60, 40].contains ieType ||
    (sessionRelated && [51, 54, 114].contains ieType)

/-- A grouped IE whose own Cause reports failure may omit its other IEs. -/
def groupedOthersOptional (groupAccepted : Bool) : Bool := !groupAccepted

/-- An IE that an earlier protocol version does not know is handled as optional. -/
def effectivelyOptional (senderSupports : Bool) : Bool := !senderSupports

/-- A conditional IE is mandatory only when critical for the receiver, and the
errors of embedded IEs are handled like those of top level ones. -/
def conditionalEnforced (conditionMet critical : Bool) : Bool := conditionMet && critical

/-- Grouped IE types of the same content but different purposes are distinct. -/
def groupedPurposesDistinct (types : List Nat) : Bool := decide types.Nodup

/-- Octets are sent in network order, most significant first. -/
def networkOrder (hi lo : UInt8) : List UInt8 := [hi, lo]

/-! ## Presence checks on the received IE types -/

open FiveGLean.TS29244.Session (Iface Table Row)

/-- Type of the first mandatory IE of the table that the received message lacks. -/
def missingMandatoryIe (t : Table) (i : Iface) (ies : List Nat) : Option Nat :=
  ((t.missing i (fun _ => false) ies).find? (·.presence == .mandatory)).map (·.ieType)

/-- Type of the first conditional IE that the received message lacks, among those whose
condition the receiver can verify and finds met. -/
def missingConditionalIe (t : Table) (i : Iface) (verifiable cond : Nat → Bool)
    (ies : List Nat) : Option Nat :=
  ((t.missing i (fun n => verifiable n && cond n) ies).find?
    (·.presence == .conditional)).map (·.ieType)

/-- A PFCP entity checks the mandatory IEs of the Request or Response it receives, and the
conditional ones when it has enough information, before processing it. A response with a
rejection cause is exempt (`receive`). -/
@[req "REQ-29244-7.6.6-001" "REQ-29244-7.6.6-004" "REQ-29244-7.6.6-006" "REQ-29244-7.6.6-008"]
def checkedReceive (p : Parsed) (t : Table) (i : Iface) (verifiable cond : Nat → Bool)
    (ies : List Nat) : Action :=
  receive { p with
    missingMandatory := missingMandatoryIe t i ies
    missingConditional := missingConditionalIe t i verifiable cond ies }

/-- A message that lacks a mandatory IE is not processed: the receiver aborts the procedure.
Only a response with a rejection cause is exempt from the check (`receive`). -/
@[req "REQ-29244-7.2.3.2-003"]
theorem missing_mandatory_ie_aborts (p : Parsed) (t : Table) (i : Iface)
    (verifiable cond : Nat → Bool) (ies : List Nat) (m : Nat)
    (hm : missingMandatoryIe t i ies = some m)
    (hr : p.isRequest = true ∨ p.rejectionCause = false) :
    checkedReceive p t i verifiable cond ies ≠ .process := by
  unfold checkedReceive receive fault
  simp only [hm]
  repeat' split
  all_goals simp_all

/-- A receiver aborts for a missing conditional IE only with enough information: when it can
verify the condition and finds it met, the message is not processed, and when it can verify no
condition, no conditional IE is reported missing. -/
@[req "REQ-29244-7.2.3.2-007"]
theorem missing_conditional_ie_aborts_with_information (p : Parsed) (t : Table) (i : Iface)
    (verifiable cond : Nat → Bool) (ies : List Nat) :
    (∀ m, missingConditionalIe t i verifiable cond ies = some m →
      p.isRequest = true ∨ p.rejectionCause = false →
      checkedReceive p t i verifiable cond ies ≠ .process) ∧
    ((∀ n, verifiable n = false) → missingConditionalIe t i verifiable cond ies = none) := by
  constructor
  · intro m hm hr
    unfold checkedReceive receive fault
    simp only [hm]
    repeat' split
    all_goals simp_all
  · intro hv
    unfold missingConditionalIe
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro row hrow hpres
    simp only [Table.missing, List.mem_map, List.mem_filter] at hrow
    obtain ⟨q, ⟨_, hq⟩, rfl⟩ := hrow
    have hc : q.1.presence = .conditional := by simpa using hpres
    simp [Row.required, hc, hv] at hq

/-- A response with the cause "Mandatory IE missing" names the type of the missing IE. -/
@[req "REQ-29244-7.2.3.2-004"]
theorem mandatory_missing_names_ie (p : Parsed) (ie : Option Nat)
    (h : receive p = .errorResponse .mandatoryIeMissing ie) :
    ∃ t, ie = some t ∧ p.missingMandatory = some t := by
  unfold receive fault at h
  repeat' split at h
  all_goals simp_all
  all_goals exact ⟨_, Eq.symm ‹some _ = ie›⟩

/-- A response with the cause "Conditional IE missing" names the type of the missing IE. -/
@[req "REQ-29244-7.2.3.2-008"]
theorem conditional_missing_names_ie (p : Parsed) (ie : Option Nat)
    (h : receive p = .errorResponse .conditionalIeMissing ie) :
    ∃ t, ie = some t ∧ p.missingConditional = some t := by
  unfold receive fault at h
  repeat' split at h
  all_goals simp_all
  all_goals exact ⟨_, Eq.symm ‹some _ = ie›⟩

/-- The receiver of a Request or of a Response diagnoses the error when it detects that a
mandatory IE is not present: the Request is answered with "Mandatory IE missing", and for a
Response the retransmissions stop and the application is notified. -/
@[req "REQ-29244-7.2.3.2-024"]
theorem absent_mandatory_ie_diagnosed (p : Parsed) (t : Table) (i : Iface)
    (verifiable cond : Nat → Bool) (ies : List Nat) (m : Nat)
    (hm : missingMandatoryIe t i ies = some m)
    (hh : p.headerComplete = true) (hv : p.versionSupported = true)
    (hl : p.lengthConsistent = true) (hk : p.knownType = true) (he : p.expected = true)
    (hr : p.rejectionCause = false) (hb : p.isHeartbeat = false) :
    checkedReceive p t i verifiable cond ies =
      if p.isRequest then .errorResponse .mandatoryIeMissing (some m)
      else .stopRetransmitAndNotify := by
  simp [checkedReceive, receive, fault, hm, hh, hv, hl, hk, he, hr, hb]

/-- A Response with a semantically invalid mandatory or verifiable conditional IE: the upper
layer is told that a message with this sequence number was received and the error is logged,
whether or not the cause of the response rejects the request.
The result is the notified sequence number and the new error count. -/
@[req "REQ-29244-7.6.8-002"]
def incorrectResponseOutcome (p : Parsed) (sequence errors : Nat) : Option Nat × Nat :=
  if !p.isRequest && p.incorrectIe.isSome then (some sequence, errors + 1)
  else (none, errors)

end FiveGLean.TS29244.ErrorHandling
