/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Segmentation

/-!
# TS 37.355 clauses 5.4 and 5.5: error detection, Error and Abort

`detect` follows the error detection procedure of clause 5.4.3 step by step. Its main property,
`no_error_answers_error`, is that two endpoints cannot bounce Error messages back and forth: an
LPP Error or Abort message is never answered with an Error.
-/

namespace FiveGLean.TS37355.Errors

open FiveGLean.Spec FiveGLean.TS37355.Segmentation

/-- What the error is, as returned to the sender. -/
inductive Cause where
  | headerError
  | bodyError
  | unexpectedType
  | segmentMismatch
  deriving DecidableEq, Repr

/-- What a receiver knows about a message when it starts looking for errors: whether it could be
decoded, the type and transaction it could read, and what else it can tell. -/
structure Incoming where
  decodable : Bool
  type : Option MsgType
  transaction : Option TransactionId
  duplicate : Bool := false
  segmentation : Option SegInfo := none
  /-- Some requested information is not supported. -/
  unsupported : Bool := false
  deriving DecidableEq, Repr

/-- The state relevant to error detection: the message types valid in the ongoing procedure of a
transaction, and the type of the message segments stored for it. -/
structure Context where
  ongoing : TransactionId → Option (List MsgType)
  stored : TransactionId → Option MsgType

/-- What the receiver does. -/
inductive Action where
  | returnError (transaction : Option TransactionId) (cause : Cause)
  | abortProcedure (transaction : TransactionId)
  | discardStored (transaction : TransactionId)
  | discardMessage
  | storeSegment
  | process
  | answerWithAvailable (reportUnsupported : Bool)
  deriving DecidableEq, Repr

/-- Error and Abort messages are valid in any ongoing procedure. -/
def validType (types : List MsgType) (t : MsgType) : Bool :=
  t == .error || t == .abort || types.contains t

/-- True when the message is, as far as it can be told, an Error or an Abort. -/
def isErrorOrAbort : Option MsgType → Bool
  | some .error => true
  | some .abort => true
  | _ => false

/-- Drops the stored segments of the transaction of a segmented message, if there are any. -/
def dropStored (c : Context) (m : Incoming) : List Action :=
  match m.transaction with
  | some t => if m.segmentation.isSome && (c.stored t).isSome then [.discardStored t] else []
  | none => []

/-- A message that could not be decoded: an Error is returned unless it is itself an Error or
Abort, stored segments of the transaction are dropped and the message is discarded. -/
@[req "REQ-37355-5.4.3-002" "REQ-37355-5.4.3-003" "REQ-37355-5.4.3-004"]
def undecodable (c : Context) (m : Incoming) : List Action :=
  if isErrorOrAbort m.type then [.discardMessage]
  else
    .returnError m.transaction (if m.type.isNone then .headerError else .bodyError) ::
      (dropStored c m ++ [.discardMessage])

/-- The invalid message type of an ongoing procedure, if the message is one. -/
def invalidFor (c : Context) (m : Incoming) : Option TransactionId :=
  match m.transaction, m.type with
  | some t, some ty =>
    match c.ongoing t with
    | some types => if validType types ty then none else some t
    | none => none
  | _, _ => none

/-- A message of a type that is invalid for the state of an ongoing procedure: the procedure is
aborted, an Error is returned and the message and any stored segments are discarded. -/
@[req "REQ-37355-5.4.3-006" "REQ-37355-5.4.3-007" "REQ-37355-5.4.3-008"
  "REQ-37355-5.4.3-009"]
def invalidState (c : Context) (m : Incoming) (t : TransactionId) : List Action :=
  .abortProcedure t :: .returnError (some t) .unexpectedType ::
    (dropStored c m ++ [.discardMessage])

/-- What is done once the message is complete: requests with unsupported parts are answered with
what is available, and for assistance data and location information the unsupported parts are
reported. -/
@[req "REQ-37355-5.4.3-014" "REQ-37355-5.4.3-015"]
def complete (m : Incoming) : List Action :=
  if m.unsupported then
    match m.type with
    | some .requestCapabilities => [.answerWithAvailable false]
    | some .requestAssistanceData => [.answerWithAvailable true]
    | some .requestLocationInformation => [.answerWithAvailable true]
    | _ => [.process]
  else [.process]

/-- A segmented message: a type differing from the stored one is an error and drops everything;
a segment with more to come is stored; the last one continues detection on the whole. -/
@[req "REQ-37355-5.4.3-010" "REQ-37355-5.4.3-011" "REQ-37355-5.4.3-012"
  "REQ-37355-5.4.3-013"]
def segmented (c : Context) (m : Incoming) (t : TransactionId) (info : SegInfo) : List Action :=
  if (c.stored t).any (fun s => m.type != some s) then
    [.returnError (some t) .segmentMismatch, .discardMessage, .discardStored t]
  else
    match info with
    | .moreMessagesOnTheWay => [.storeSegment]
    | .noMoreMessages => complete m

/-- The error detection procedure for any received message. -/
@[req "REQ-37355-5.4.3-001" "REQ-37355-5.4.3-005"]
def detect (c : Context) (m : Incoming) : List Action :=
  if !m.decodable then undecodable c m
  else if m.duplicate then [.discardMessage]
  else match invalidFor c m with
    | some t => invalidState c m t
    | none =>
      match m.segmentation, m.transaction with
      | some info, some t => segmented c m t info
      | _, _ => complete m

/-- A duplicate is discarded and nothing else happens. -/
@[req "REQ-37355-5.4.3-005"]
theorem duplicate_only_discards (c : Context) (m : Incoming) (hd : m.decodable = true)
    (h : m.duplicate = true) : detect c m = [.discardMessage] := by
  simp [detect, hd, h]

/-- An Error or Abort message is never answered with an Error, so two endpoints cannot exchange
errors forever. These messages carry no segmentation information. -/
@[req "REQ-37355-5.4.3-002"]
theorem no_error_answers_error (c : Context) (m : Incoming) (h : isErrorOrAbort m.type = true)
    (hs : m.segmentation = none) (t : Option TransactionId) (cause : Cause) :
    Action.returnError t cause ∉ detect c m := by
  have hinv : invalidFor c m = none := by
    unfold invalidFor
    split
    · rename_i tr ty ht hty
      rw [hty] at h
      split
      · rename_i types _
        have : validType types ty = true := by
          cases ty <;> simp [isErrorOrAbort] at h <;> simp [validType]
        simp [this]
      · rfl
    · rfl
  have hc : complete m = [.process] := by
    unfold complete
    cases hm : m.type with
    | none => simp
    | some ty =>
      rw [hm] at h
      cases ty <;> simp [isErrorOrAbort] at h <;> simp
  unfold detect
  split
  · simp [undecodable, h]
  · split
    · simp
    · simp [hinv, hs, hc]

/-- An Error is returned at most once for a message. -/
theorem at_most_one_error (c : Context) (m : Incoming) :
    ((detect c m).filter fun a => match a with | .returnError .. => true | _ => false).length
      ≤ 1 := by
  have hdrop : ∀ a ∈ dropStored c m, ∀ t cause, a ≠ .returnError t cause := by
    intro a ha t cause
    unfold dropStored at ha
    split at ha
    · split at ha <;> simp_all
    · simp at ha
  have hfil : (dropStored c m).filter (fun a => match a with
      | .returnError .. => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    cases a <;> simp
    exact absurd rfl (hdrop _ ha _ _)
  have hcomp : (complete m).filter (fun a => match a with
      | .returnError .. => true | _ => false) = [] := by
    unfold complete
    split
    · split <;> rfl
    · rfl
  unfold detect
  split
  · unfold undecodable
    split
    · simp
    · simp [hfil]
  · split
    · simp
    · split
      · simp [invalidState, hfil]
      · split
        · unfold segmented
          split
          · simp
          · split
            · simp
            · simp [hcomp]
        · simp [hcomp]

/-! ## Receiving Error and Abort -/

/-- The procedures an endpoint has ongoing, by transaction. -/
abbrev Procedures := List TransactionId

/-- A received Error aborts the procedure of its transaction identifier, if it carries one. -/
@[req "REQ-37355-5.4.4-001" "REQ-37355-5.4.4-002"]
def onError (p : Procedures) : Option TransactionId → Procedures
  | some t => p.filter (· != t)
  | none => p

/-- After an Error the device may restart the aborted procedure, taking the returned error into
account. -/
@[req "REQ-37355-5.4.4-003" "REQ-37355-5.4.4-004"]
def restart (p : Procedures) (again : Option TransactionId) : Procedures :=
  match again with
  | some t => t :: p
  | none => p

/-- A received Abort aborts the procedure of its transaction identifier. -/
@[req "REQ-37355-5.5.3-001" "REQ-37355-5.5.3-002"]
def onAbort (p : Procedures) (t : TransactionId) : Procedures := p.filter (· != t)

theorem onAbort_removes (p : Procedures) (t : TransactionId) : t ∉ onAbort p t := by
  simp [onAbort]

theorem onAbort_keeps (p : Procedures) {t u : TransactionId} (h : u ∈ p) (hne : u ≠ t) :
    u ∈ onAbort p t := by
  simp [onAbort, h, hne]

end FiveGLean.TS37355.Errors
