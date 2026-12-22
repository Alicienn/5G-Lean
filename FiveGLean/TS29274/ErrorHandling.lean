/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header
import FiveGLean.TS29274.Table
import FiveGLean.TS29274.Reliability
import FiveGLean.TS29274.SemanticErrors

/-!
# TS 29.274 message level error handling (clauses 7.7.2 to 7.7.5)

The receiver screens a datagram before its IEs are checked: version, message
type, lengths (of the messages and of their IEs) and whether the message is
expected.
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
  /-- A GTPv1 message, for the GTPv1 entity of the node. -/
  | handToGtpv1
  | sendVersionNotSupported
  /-- Answer a request of this type with this cause, naming the offending IE
  (type and instance) when it can be told. -/
  | reject (msgType seq cause : Nat) (offending : Option (Nat × Nat) := none)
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
  else if v = 1 ∧ supportsV1 then some .handToGtpv1
  else some (.discard false)

/-- Echo Request. -/
def echoRequestType : Nat := 1

/-- Verdict for a message whose Length field disagrees with the datagram: a
request is answered, a reply is discarded. -/
@[req "REQ-29274-7.7.3-002" "REQ-29274-7.7.3-003"]
def lengthError (ctx : ScreenContext) (h : Header) : Verdict :=
  if isRequestType h.msgType then .reject h.msgType h.seq CauseValue.invalidLength
  else if ctx.outstanding h.seq then .discardReply h.seq
  else .discard true

/-! ## Information elements that do not fit (clause 7.7.7) -/

/-- The longest sequence of whole IEs, and the octets after it. -/
def decodePrefixFuel : Nat → List UInt8 → List Ie × List UInt8
  | 0, bs => ([], bs)
  | fuel + 1, bs =>
    match Ie.decode bs with
    | none => ([], bs)
    | some (ie, r) => (ie :: (decodePrefixFuel fuel r).1, (decodePrefixFuel fuel r).2)

/-- The whole IEs at the start of a message body. -/
def decodePrefix (bs : List UInt8) : List Ie × List UInt8 := decodePrefixFuel bs.length bs

/-- Type and instance of the IE whose Length exceeds what is left of the
message, when its header is there. -/
def offendingIe (body : List UInt8) : Option (Nat × Nat) :=
  match (decodePrefix body).2 with
  | t :: _ :: _ :: i :: _ => some (t.toNat, i.toNat % 16)
  | _ => none

/-- A request with an IE of invalid length is answered with "Invalid length"
and the type and instance of that IE; a reply is discarded. -/
@[req "REQ-29274-7.7.7-001" "REQ-29274-7.7.1-011"]
def ieLengthError (ctx : ScreenContext) (h : Header) (body : List UInt8) : Verdict :=
  if isRequestType h.msgType then
    .reject h.msgType h.seq CauseValue.invalidLength (offendingIe body)
  else if ctx.outstanding h.seq then .discardReply h.seq
  else .discard true

/-! ## The whole datagram -/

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

/-- Whether the octets after a message with P = 1 are exactly one message with
P = 0. -/
def piggybackConsistent (rest : List UInt8) : Bool :=
  match Header.decode rest with
  | .ok (h, len, r) =>
    !h.piggyback && decide (h.tailLength ≤ len) && decide (r.length = len - h.tailLength)
  | .error _ => false

/-- The two lengths of a piggybacked pair do not add up to the datagram: the
piggybacked request is answered with "Invalid overall length ...", when its
header can be read. -/
@[req "REQ-29274-7.7.3-004" "REQ-29274-7.7.3-005" "REQ-29274-7.7.3-006"]
def overallLengthError (first : Header) (rest : List UInt8) : Verdict :=
  match SemanticErrors.piggybackLengthError first.msgType, Header.decode rest with
  | some (_, cause), .ok (h, _, _) => .reject h.msgType h.seq cause
  | _, _ => .discard true

/-- Screen a datagram: too short, wrong version, unknown type, wrong length,
IE that does not fit, unexpected. An Echo Request is always answered: the IEs
in error are ignored. -/
@[req "REQ-29274-7.7.3-001" "REQ-29274-7.7.4-001" "REQ-29274-7.7.1-001"]
def screen (ctx : ScreenContext) (bs : List UInt8) : Verdict :=
  match Header.decode bs with
  | .error (.version v) => (screenVersion ctx.supportsV1 v).getD (.discard false)
  | .error .tooShort => .discard false
  | .ok (h, len, r) =>
    if (msgType? h.msgType).isNone then .discard false
    else if h.msgType = echoRequestType then
      .accept { header := h, ies := (decodePrefix (r.take (len - h.tailLength))).1 }
    else if len < h.tailLength ∨ r.length < len - h.tailLength then
      if h.piggyback then .discard true else lengthError ctx h
    else
      let body := r.take (len - h.tailLength)
      let rest := r.drop (len - h.tailLength)
      if h.piggyback ∧ piggybackConsistent rest = false then overallLengthError h rest
      else if h.piggyback = false ∧ rest ≠ [] then lengthError ctx h
      else
        match decodeIes body with
        | none => ieLengthError ctx h body
        | some ies => screenExpected ctx { header := h, ies }

/-- A version number above 2 is answered, whatever the rest of the datagram. -/
theorem screenVersion_higher (s : Bool) (v : Nat) (h : version < v) :
    screenVersion s v = some .sendVersionNotSupported := by
  unfold screenVersion
  rw [ite_eq_right (by omega), ite_eq_left h]

/-- An Echo Request with a readable header is never rejected or discarded,
whatever its IEs: the path is not declared failed because of them. -/
theorem screen_echo_accepted (ctx : ScreenContext) (bs r : List UInt8) (h : Header) (len : Nat)
    (hd : Header.decode bs = .ok (h, len, r)) (ht : h.msgType = echoRequestType) :
    ∃ ies, screen ctx bs = .accept { header := h, ies } := by
  have known : (msgType? echoRequestType).isNone = false := by decide
  exact ⟨_, by simp only [screen, hd, ht, known, Bool.false_eq_true, ite_false, ite_true]; rfl⟩

/-- A well-formed message that is not an Echo Request reaches the check on
whether it is expected. -/
theorem screen_encode (ctx : ScreenContext) (m : Message) (hw : m.wf = true)
    (hk : (msgType? m.header.msgType).isNone = false) (he : m.header.msgType ≠ echoRequestType)
    (hp : m.header.piggyback = false) : screen ctx m.encode = screenExpected ctx m := by
  simp only [Message.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨hh, hi⟩, hl⟩ := hw
  have d := Header.decode_encode m.header m.length (encodeIes m.ies) hh hl
  have e : m.length - m.header.tailLength = (encodeIes m.ies).length := by
    unfold Message.length; omega
  have n1 : ¬ (m.length < m.header.tailLength ∨
      (encodeIes m.ies).length < m.length - m.header.tailLength) := by
    unfold Message.length at *; omega
  simp only [screen, Message.encode, d, hk, he, ite_false, Bool.false_eq_true]
  rw [ite_eq_right n1]
  simp [e, hp, decodeIes_encode m.ies hi]

/-- No piggybacked message at all is inconsistent with P = 1. -/
theorem piggybackConsistent_nil : piggybackConsistent [] = false := rfl

private theorem decodePrefixFuel_encode (l : List Ie) (tail : List UInt8)
    (h : l.all Ie.wf = true) (ht : Ie.decode tail = none) :
    ∀ fuel, l.length ≤ fuel → decodePrefixFuel fuel (encodeIes l ++ tail) = (l, tail) := by
  induction l with
  | nil => intro fuel _; cases fuel <;> simp [encodeIes, decodePrefixFuel, ht]
  | cons x xs ih =>
    intro fuel hf
    simp only [List.all_cons, Bool.and_eq_true] at h
    have d : Ie.decode (x.encode ++ (encodeIes xs ++ tail)) = some (x, encodeIes xs ++ tail) :=
      Ie.decode_encode x _ h.1
    have e : encodeIes (x :: xs) ++ tail = x.encode ++ (encodeIes xs ++ tail) := by
      simp [encodeIes]
    match fuel, hf with
    | n + 1, hf =>
      rw [e]
      simp only [decodePrefixFuel, d, ih h.2 n (by simpa using hf)]

private theorem length_le_encodeIes (l : List Ie) : l.length ≤ (encodeIes l).length := by
  induction l with
  | nil => simp [encodeIes]
  | cons x xs ih =>
    have : 1 ≤ x.encode.length := by simp [Ie.encode]
    simp only [encodeIes, List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
    omega

/-- Whole IEs are read back, and what does not fit is left over. -/
theorem decodePrefix_encode (l : List Ie) (tail : List UInt8) (h : l.all Ie.wf = true)
    (ht : Ie.decode tail = none) : decodePrefix (encodeIes l ++ tail) = (l, tail) :=
  decodePrefixFuel_encode l tail h ht _
    (Nat.le_trans (length_le_encodeIes l) (by simp))

/-- An IE announcing more octets than remain is named as the offending IE. -/
theorem offendingIe_truncated (l : List Ie) (t l1 l2 i : UInt8) (x : List UInt8)
    (h : l.all Ie.wf = true) (hx : x.length < l1.toNat * 256 + l2.toNat) :
    offendingIe (encodeIes l ++ t :: l1 :: l2 :: i :: x) = some (t.toNat, i.toNat % 16) := by
  have ht : Ie.decode (t :: l1 :: l2 :: i :: x) = none := by simp [Ie.decode, hx]
  simp [offendingIe, decodePrefix_encode l _ h ht]

/-- A reply to an outstanding message that is in error stops the
retransmissions and is reported to the application. -/
@[req "REQ-29274-7.7.1-011"]
def onErroneousReply (s : TxState) (seq : Nat) : TxState × List TxOut :=
  if s.pending.any (·.seq == seq) then
    ({ s with pending := s.pending.filter (·.seq != seq) }, [.stopT3 seq, .failed seq])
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
