/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header
import FiveGLean.TS29274.Table
import FiveGLean.TS29274.Reliability

/-!
# TS 29.274 message level error handling (clauses 7.7.2 to 7.7.5)

The receiver screens a datagram before its IEs are checked: version, length,
message type and whether the message is expected.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

/-- Kind of a message type, from Table 6.1-1. -/
def isRequestType (t : Nat) : Bool := (msgType? t).any (·.initial)

/-- What the receiver knows when screening a message. -/
structure ScreenContext where
  /-- Whether this node is on an interface and direction for which the initial
  message is defined. -/
  expectedInitial : Nat → Bool
  /-- Whether a request is outstanding for this sequence number. -/
  outstanding : Nat → Bool
  supportsV1 : Bool := false

/-- Screening verdict. -/
inductive Verdict where
  /-- Silently discard, logging the event when `log`. -/
  | discard (log : Bool)
  | sendVersionNotSupported
  /-- Answer a request with this cause value. -/
  | reject (msgType seq cause : Nat)
  /-- A reply that is discarded after the retransmissions were stopped. -/
  | discardReply (seq : Nat)
  /-- Go on with IE level processing. -/
  | accept (msg : Message)
  deriving DecidableEq, Repr

/-- Version handling: higher versions get an indication, GTPv0 and unsupported
GTPv1 are discarded. -/
@[req "REQ-29274-7.7.2-001" "REQ-29274-7.7.2-002" "REQ-29274-7.7.2-003"]
def screenVersion (supportsV1 : Bool) (v : Nat) : Option Verdict :=
  if v = version then none
  else if version < v then some .sendVersionNotSupported
  else if v = 1 ∧ supportsV1 then none
  else some (.discard false)

/-- Echo Request. -/
def echoRequestType : Nat := 1

/-- Message type, sequence number and verdict for a length error. -/
@[req "REQ-29274-7.7.3-002" "REQ-29274-7.7.3-003"]
def lengthError (ctx : ScreenContext) (h : Header) : Verdict :=
  if h.msgType = echoRequestType then .discard true
  else if isRequestType h.msgType then .reject h.msgType h.seq CauseValue.invalidLength
  else if ctx.outstanding h.seq then .discardReply h.seq
  else .discard true

/-- An unexpected message is discarded; a triggered request answering a command
may still be handled. -/
@[req "REQ-29274-7.7.5-001" "REQ-29274-7.7.5-002" "REQ-29274-7.7.5-003"]
def screenExpected (ctx : ScreenContext) (m : Message) : Verdict :=
  let h := m.header
  let ty := msgType? h.msgType
  if ty.any (fun t => t.initial && !t.triggered) then
    if ctx.expectedInitial h.msgType then .accept m else .discard true
  else if ctx.outstanding h.seq then .accept m
  else if isRequestType h.msgType then
    if seqIsCommand h.seq || ctx.expectedInitial h.msgType then .accept m else .discard true
  else .discard true

/-- Screen one message: too short, wrong version, wrong length, unknown type,
unexpected. -/
@[req "REQ-29274-7.7.3-001" "REQ-29274-7.7.4-001" "REQ-29274-7.7.1-001"]
def screen (ctx : ScreenContext) (bs : List UInt8) : Verdict :=
  match Header.decode bs with
  | .error (.version v) =>
    (screenVersion ctx.supportsV1 v).getD (.discard false)
  | .error .tooShort => .discard false
  | .ok (h, _, _) =>
    match Message.decode bs with
    | .error .invalidLength => lengthError ctx h
    | .error _ => lengthError ctx h
    | .ok (m, []) =>
      if (msgType? h.msgType).isNone then .discard false else screenExpected ctx m
    | .ok (m, _ :: _) =>
      if h.piggyback then
        if (msgType? h.msgType).isNone then .discard false else screenExpected ctx m
      else lengthError ctx h

/-- A version number above 2 is answered, whatever the rest of the datagram. -/
theorem screenVersion_higher (s : Bool) (v : Nat) (h : version < v) :
    screenVersion s v = some .sendVersionNotSupported := by
  unfold screenVersion
  rw [ite_eq_right (by omega), ite_eq_left h]

/-- A reply to an outstanding request that is in error stops the retransmissions
and is reported to the application. -/
@[req "REQ-29274-7.7.1-011"]
def onErroneousReply (s : TxState) (seq : Nat) : TxState × List TxOut :=
  if s.outstanding seq then
    ((s.receiveReply seq).1, [.stopT3 seq, .failed seq])
  else (s, [])

/-- The bytes after a Version Not Supported Indication header: none. -/
@[req "REQ-29274-7.7.1-009"]
def versionNotSupportedIndication (seq : Nat := 0) : Message :=
  { header := { msgType := 3, seq } }

theorem versionNotSupportedIndication_wf : (versionNotSupportedIndication).wf = true := by
  decide

/-! ## Piggybacked messages (clause 7.7.0) -/

/-- Order of processing: the triggered response first, then the piggybacked
initial message, independently. A failed default bearer establishment discards
the piggybacked dedicated bearer message; an error in the latter leaves the
former untouched. -/
@[req "REQ-29274-7.7.0-001" "REQ-29274-7.7.0-002" "REQ-29274-7.7.0-003"
  "REQ-29274-7.7.0-004"]
def processPiggyback {α : Type} (first : Message → α) (accepted : α → Bool)
    (second : Message → α) (d : Datagram) : α × Option α :=
  let a := first d.first
  (a, if accepted a then d.piggybacked.map second else none)

theorem processPiggyback_first_independent {α : Type} (f : Message → α) (ok : α → Bool)
    (g g' : Message → α) (d : Datagram) :
    (processPiggyback f ok g d).1 = (processPiggyback f ok g' d).1 := rfl

end FiveGLean.TS29274
