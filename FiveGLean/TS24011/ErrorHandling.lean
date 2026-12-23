/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24011.Cp
import FiveGLean.TS24011.Rp

/-!
# TS 24.011 clause 9: unknown, unforeseen and erroneous protocol data

The reaction of the mobile station (the network may do the same) to a received CP or RP
message, from what the decoder found and the state of the transaction.
-/

namespace FiveGLean.TS24011

open FiveGLean.Core FiveGLean.TS24007

/-! ## CP protocol -/

/-- What the receiver does with a CM message. -/
inductive CpReaction where
  | ignore
  /-- Ignore the message and send CP-ERROR with this cause and transaction identifier. -/
  | reject (ti : TI) (cause : CpCause)
  /-- Ignore the message and go to the idle state. -/
  | toIdle
  /-- Hand the message to the SMC entity. -/
  | process
  deriving DecidableEq, Repr

/-- The circumstances of the reception. -/
structure CpContext where
  /-- The received identifier belongs to an active transfer. -/
  active : Bool
  /-- A connection exists on which to answer. -/
  connection : Bool
  /-- The transfer is already seen as successful. -/
  completed : Bool
  /-- The message is consistent with the protocol state. -/
  consistent : Bool
  /-- The contents are consistent with the resources and the procedures. -/
  semanticallyCorrect : Bool
  deriving DecidableEq, Repr

/-- Answer with CP-ERROR when a connection exists, and ignore otherwise. -/
def rejectIf (connection : Bool) (ti : TI) (cause : CpCause) : CpReaction :=
  if connection then .reject ti cause else .ignore

/-- The reaction of a mobile station. -/
def cpReaction (c : CpContext) : CpReceived → CpReaction
  | .tooShort => .ignore
  | .ignored => .ignore
  | .unknownType ti => rejectIf c.connection ti .messageTypeNonExistent
  | .badMandatory ti isCpError =>
    if isCpError || c.completed then .toIdle
    else rejectIf c.connection ti .invalidMandatoryInformation
  | .message m =>
    match m.body with
    | .error _ => if !c.active then .ignore else if c.semanticallyCorrect then .process else .toIdle
    | .ack =>
      if !c.active then rejectIf c.connection m.ti .invalidTransactionIdentifier
      else if !c.consistent then rejectIf c.connection m.ti .messageNotCompatibleWithState
      else if c.semanticallyCorrect then .process
      else if c.completed then .toIdle
      else rejectIf c.connection m.ti .semanticallyIncorrect
    | .data _ =>
      if !c.active && m.ti.flag then .ignore
      else if !c.consistent then rejectIf c.connection m.ti .messageNotCompatibleWithState
      else if c.semanticallyCorrect then .process
      else if c.completed then .toIdle
      else rejectIf c.connection m.ti .semanticallyIncorrect

/-- A CP-ERROR, correct or not, is never answered with a CP-ERROR: no error loop. -/
@[req "REQ-24011-9.2.2-003" "REQ-24011-9.2.4-004" "REQ-24011-9.2.5-004"]
theorem cpError_never_rejected (c : CpContext) (ti : TI) (cause : CpCause) :
    (∀ t x, cpReaction c (.message ⟨ti, .error cause⟩) ≠ .reject t x) ∧
    (∀ t x, cpReaction c (.badMandatory ti true) ≠ .reject t x) := by
  obtain ⟨a, b, d, e, f⟩ := c
  cases a <;> cases f <;> simp [cpReaction]

/-- A CP-ACK for an unknown transaction is answered with cause 81 on the same
identifier. -/
@[req "REQ-24011-9.2.2-002" "REQ-24011-9.2.2-005"]
theorem ack_unknown_transaction (c : CpContext) (ti : TI) (h : c.active = false)
    (hc : c.connection = true) :
    cpReaction c (.message ⟨ti, .ack⟩) = .reject ti .invalidTransactionIdentifier := by
  simp [cpReaction, rejectIf, h, hc]

/-- A CP-DATA of an unknown transaction with the flag set is ignored. -/
@[req "REQ-24011-9.2.2-004"]
theorem data_unknown_flagged (c : CpContext) (v : Nat) (r : Bytes) (h : c.active = false) :
    cpReaction c (.message ⟨⟨true, v⟩, .data r⟩) = .ignore := by
  simp [cpReaction, h]

/-- An unknown message type gets cause 97, an inconsistent message cause 98. -/
@[req "REQ-24011-9.2.3-001" "REQ-24011-9.2.3-002" "REQ-24011-9.2.3-003"]
theorem unknown_and_inconsistent (c : CpContext) (ti : TI) (hc : c.connection = true)
    (ha : c.active = true) (hs : c.consistent = false) :
    cpReaction c (.unknownType ti) = .reject ti .messageTypeNonExistent ∧
    cpReaction c (.message ⟨ti, .ack⟩) = .reject ti .messageNotCompatibleWithState := by
  simp [cpReaction, rejectIf, hc, ha, hs]

/-- A wrong mandatory element: cause 96 while the transfer is not successful, silence and
idle afterwards. -/
@[req "REQ-24011-9.2.4-001" "REQ-24011-9.2.4-002" "REQ-24011-9.2.4-003"
  "REQ-24011-9.2.4-005"]
theorem bad_mandatory (c : CpContext) (ti : TI) (hc : c.connection = true) :
    cpReaction c (.badMandatory ti false) =
      if c.completed then .toIdle else .reject ti .invalidMandatoryInformation := by
  simp [cpReaction, rejectIf, hc]

/-- Semantically wrong contents: cause 95 while the transfer is not successful, silence
and idle afterwards. -/
@[req "REQ-24011-9.2.5-001" "REQ-24011-9.2.5-002" "REQ-24011-9.2.5-003"
  "REQ-24011-9.2.5-005"]
theorem semantically_incorrect (c : CpContext) (ti : TI) (r : Bytes)
    (hc : c.connection = true) (ha : c.active = true) (hs : c.consistent = true)
    (hm : c.semanticallyCorrect = false) :
    cpReaction c (.message ⟨ti, .data r⟩) =
      if c.completed then .toIdle else .reject ti .semanticallyIncorrect := by
  simp [cpReaction, rejectIf, hc, ha, hs, hm]

/-! ## RP protocol -/

/-- What the receiver does with a relay layer message. -/
inductive RpReaction where
  | ignore
  /-- Ignore the message and send RP-ERROR with this reference and cause. -/
  | reject (reference : UInt8) (cause : Nat)
  /-- Treat it as an RP-ERROR with cause 111, no diagnostic and no user data. -/
  | treatAsProtocolError (reference : UInt8)
  /-- Ignore it and abort the CM connection (part of a mobile terminated transfer). -/
  | abortConnection
  | process
  deriving DecidableEq, Repr

structure RpContext where
  /-- Reference of the active transfer, `none` in the idle state. -/
  active : Option UInt8
  connection : Bool
  /-- The active transfer is mobile terminated. -/
  mobileTerminated : Bool
  consistent : Bool
  semanticallyCorrect : Bool
  deriving DecidableEq, Repr

def rpRejectIf (connection : Bool) (reference : UInt8) (cause : Nat) : RpReaction :=
  if connection then .reject reference cause else .ignore

/-- The reaction of a mobile station. -/
def rpReaction (c : RpContext) : RpReceived → RpReaction
  | .tooShort => .ignore
  | .reserved mr => rpRejectIf c.connection mr 97
  | .badMandatory mr wasError =>
    if wasError then .treatAsProtocolError mr else rpRejectIf c.connection mr 96
  | .message m =>
    match m.body with
    | .error .. =>
      if c.active ≠ some m.reference then
        if c.mobileTerminated then .abortConnection else .ignore
      else if !c.consistent then
        if c.mobileTerminated then .abortConnection else .ignore
      else if c.semanticallyCorrect then .process
      else .treatAsProtocolError m.reference
    | .ack _ =>
      if c.active ≠ some m.reference then rpRejectIf c.connection m.reference 81
      else if !c.consistent then rpRejectIf c.connection m.reference 98
      else if c.semanticallyCorrect then .process
      else rpRejectIf c.connection m.reference 95
    | .data .. =>
      if c.active.isSome && c.active ≠ some m.reference then
        rpRejectIf c.connection m.reference 81
      else if !c.consistent then rpRejectIf c.connection m.reference 98
      else if c.semanticallyCorrect then .process
      else rpRejectIf c.connection m.reference 95
    | .smma =>
      if !c.consistent then rpRejectIf c.connection m.reference 98
      else if c.semanticallyCorrect then .process
      else rpRejectIf c.connection m.reference 95

/-- An RP-ERROR, correct or not, is never answered with an RP-ERROR. -/
@[req "REQ-24011-9.3.2-002" "REQ-24011-9.3.3-003"]
theorem rpError_never_rejected (c : RpContext) (mr : UInt8) (cause : Fin 128)
    (diag : Option UInt8) (t : Option Bytes) :
    (∀ r x, rpReaction c (.message ⟨mr, .error cause diag t⟩) ≠ .reject r x) ∧
    (∀ r x, rpReaction c (.badMandatory mr true) ≠ .reject r x) := by
  refine ⟨fun r x => ?_, fun r x => ?_⟩
  · simp only [rpReaction]
    split
    · split <;> simp
    · split
      · split <;> simp
      · split <;> simp
  · simp [rpReaction]

/-- An RP-ACK for an unknown reference gets cause 81. -/
@[req "REQ-24011-9.3.2-001" "REQ-24011-9.3.2-007"]
theorem rpAck_unknown_reference (c : RpContext) (mr : UInt8) (t : Option Bytes)
    (h : c.active ≠ some mr) (hc : c.connection = true) :
    rpReaction c (.message ⟨mr, .ack t⟩) = .reject mr 81 := by
  simp [rpReaction, rpRejectIf, h, hc]

/-- A discarded RP-ERROR of a mobile terminated transaction aborts the CM connection. -/
@[req "REQ-24011-9.3.2-003" "REQ-24011-9.3.3-004"]
theorem rpError_discarded_mt (c : RpContext) (mr : UInt8) (cause : Fin 128)
    (diag : Option UInt8) (t : Option Bytes) (h : c.active ≠ some mr ∨ c.consistent = false)
    (hm : c.mobileTerminated = true) :
    rpReaction c (.message ⟨mr, .error cause diag t⟩) = .abortConnection := by
  by_cases ha : c.active = some mr
  · have hc : c.consistent = false := h.resolve_left (not_not_intro ha)
    simp [rpReaction, ha, hc, hm]
  · simp [rpReaction, ha, hm]

/-- While a transfer is active, an RP-DATA with another reference gets cause 81, one of the
two reactions clause 9.3.2 allows. -/
@[req "REQ-24011-9.3.2-004" "REQ-24011-9.3.2-005" "REQ-24011-9.3.2-006"]
theorem rpData_other_reference (c : RpContext) (mr r : UInt8) (o d : Option RpAddress)
    (t : Bytes) (ha : c.active = some r) (h : r ≠ mr) (hc : c.connection = true) :
    rpReaction c (.message ⟨mr, .data o d t⟩) = .reject mr 81 := by
  have : ¬ some r = some mr := fun e => h (Option.some.inj e)
  simp [rpReaction, rpRejectIf, ha, this, hc]

/-- A reserved message type indicator gets cause 97; an inconsistent message cause 98. -/
@[req "REQ-24011-9.3.3-001" "REQ-24011-9.3.3-002" "REQ-24011-9.3.3-005"]
theorem reserved_and_inconsistent (c : RpContext) (mr : UInt8) (t : Option Bytes)
    (hc : c.connection = true) (ha : c.active = some mr) (hs : c.consistent = false) :
    rpReaction c (.reserved mr) = .reject mr 97 ∧
    rpReaction c (.message ⟨mr, .ack t⟩) = .reject mr 98 := by
  simp [rpReaction, rpRejectIf, hc, ha, hs]

/-- A wrong mandatory element: cause 96 for RP-DATA and RP-ACK; a wrong RP-ERROR counts
as one with cause 111. -/
@[req "REQ-24011-9.3.4-001" "REQ-24011-9.3.4-002" "REQ-24011-9.3.4-003"
  "REQ-24011-9.3.4-004"]
theorem rp_bad_mandatory (c : RpContext) (mr : UInt8) (hc : c.connection = true) :
    rpReaction c (.badMandatory mr false) = .reject mr 96 ∧
    rpReaction c (.badMandatory mr true) = .treatAsProtocolError mr := by
  simp [rpReaction, rpRejectIf, hc]

/-- Semantically wrong contents: cause 95, or treat an RP-ERROR as cause 111. -/
@[req "REQ-24011-9.3.5-001" "REQ-24011-9.3.5-002" "REQ-24011-9.3.5-003"]
theorem rp_semantically_incorrect (c : RpContext) (mr : UInt8) (t : Option Bytes)
    (cause : Fin 128) (diag : Option UInt8) (hc : c.connection = true)
    (ha : c.active = some mr) (hs : c.consistent = true) (hm : c.semanticallyCorrect = false) :
    rpReaction c (.message ⟨mr, .ack t⟩) = .reject mr 95 ∧
    rpReaction c (.message ⟨mr, .error cause diag t⟩) = .treatAsProtocolError mr := by
  simp [rpReaction, rpRejectIf, hc, ha, hs, hm]

/-- A format error in an RP-DATA or RP-SMMA that the receiver can act on: RP-ERROR with a
cause, the connection released, and the entity idle. -/
@[req "REQ-24011-6.3.4-001" "REQ-24011-9.3-001"]
def formatErrorActions (reference : UInt8) (cause : Nat) : RpReaction × Bool × Bool :=
  (.reject reference cause, true, true)

/-! ## Cause values of RP-ERROR (clause 8.2.5.4) -/

/-- The kind of transfer attempt the RP-ERROR answers. -/
inductive TransferKind where
  | mobileOriginated
  | mobileTerminated
  | memoryNotification
  deriving DecidableEq, Repr

/-- The causes of table 8.4, by part. -/
@[req "REQ-24011-8.2.5.4-001" "REQ-24011-8.2.5.4-003" "REQ-24011-8.2.5.4-005"]
def causeTable : TransferKind → List Nat
  | .mobileOriginated =>
    [1, 8, 10, 11, 21, 27, 28, 29, 30, 38, 41, 42, 47, 50, 69, 81, 95, 96, 97, 98, 99, 111, 127]
  | .mobileTerminated => [22, 81, 95, 96, 97, 98, 99, 111]
  | .memoryNotification => [30, 38, 41, 42, 47, 69, 95, 96, 97, 98, 99, 111, 127]

/-- What a value outside the table stands for: temporary failure, or protocol error in a
mobile terminated attempt. -/
def defaultCause : TransferKind → Nat
  | .mobileOriginated => 41
  | .mobileTerminated => 111
  | .memoryNotification => 41

/-- The cause a received value stands for. -/
@[req "REQ-24011-8.2.5.4-002" "REQ-24011-8.2.5.4-004"]
def interpretCause (k : TransferKind) (v : Nat) : Nat :=
  if v ∈ causeTable k then v else defaultCause k

theorem interpretCause_mem (k : TransferKind) (v : Nat) : interpretCause k v ∈ causeTable k := by
  unfold interpretCause
  split
  · assumption
  · cases k <;> decide

/-- Whether a cause of a memory available notification is temporary, and so worth a
retransmission. -/
def temporaryCause (v : Nat) : Bool :=
  [38, 41, 42, 47].contains (interpretCause .memoryNotification v)

/-- The diagnostic field is carried in both directions, and the MSC forwards it. -/
@[req "REQ-24011-8.2.5.3-001"]
def forwardedDiagnostic (diagnostic : Option UInt8) : Option UInt8 := diagnostic

end FiveGLean.TS24011
