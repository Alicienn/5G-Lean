/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clause 9: handling of race conditions on a policy association

Terms are relative to the service: the NF consumer (for example the SMF) and the NF producer
(the PCF). A transaction is ongoing while its response is outstanding. The procedures are
optional and are negotiated with the "PendingTransaction" feature.
-/

namespace FiveGLean.TS29513.Race

open FiveGLean.Spec

inductive Role where
  | consumer | producer
  deriving DecidableEq, Repr

/-- The kind of an incoming request on an existing policy association. -/
inductive RequestKind where
  | modification
  /-- Termination initiated by the sender of the request. -/
  | termination
  deriving DecidableEq, Repr

/-- The state of the recipient NF for one policy association. -/
structure State where
  role : Role
  /-- Number of transactions with an outstanding response. -/
  ongoing : Nat
  deriving DecidableEq, Repr

/-- What the recipient does with an incoming request. -/
inductive Action where
  | process
  /-- "400 Bad Request" with cause "PENDING_TRANSACTION". -/
  | rejectPending
  /-- Keep the request until the ongoing transaction completes or the wait expires. -/
  | wait
  /-- Acknowledge now, finish the termination after the current transaction. -/
  | ackThenTerminate
  | terminateNow
  deriving DecidableEq, Repr

/-- The procedure is used only when both sides advertise "PendingTransaction". -/
@[req "REQ-29513-9.2-001"]
def negotiated (own peer : List String) : Bool :=
  own.contains "PendingTransaction" && peer.contains "PendingTransaction"

/-- Recipient behaviour. `safe` is the recipient's judgement that the request cannot create a
mismatch; `waits` is the producer's choice between rejecting and waiting. -/
@[req "REQ-29513-9.2-002" "REQ-29513-9.2-003" "REQ-29513-9.2-004" "REQ-29513-9.2-005"]
def onRequest (s : State) (k : RequestKind) (safe waits : Bool) : Action :=
  match k, s.role with
  | .termination, .producer => .terminateNow
  | .termination, .consumer => .ackThenTerminate
  | .modification, role =>
    if s.ongoing = 0 || safe then .process
    else match role with
      | .consumer => .rejectPending
      | .producer => if waits then .wait else .rejectPending

/-- With no ongoing transaction, a modification is processed normally. -/
theorem onRequest_idle (r : Role) (safe waits : Bool) :
    onRequest ⟨r, 0⟩ .modification safe waits = .process := by
  simp [onRequest]

/-- A consumer never processes an unsafe modification while a transaction is ongoing. -/
theorem consumer_rejects_concurrent (n : Nat) (waits : Bool) :
    onRequest ⟨.consumer, n + 1⟩ .modification false waits = .rejectPending := by
  simp [onRequest]

/-- A termination initiated by the consumer is handled by the producer immediately. -/
@[req "REQ-29513-9.2-014"]
theorem producer_terminates_immediately (n : Nat) (safe waits : Bool) :
    onRequest ⟨.producer, n⟩ .termination safe waits = .terminateNow := rfl

/-- How the producer's wait ends. -/
inductive WaitOutcome where
  | completed | expired
  deriving DecidableEq, Repr

/-- After the wait: process on the updated association, or reject. -/
@[req "REQ-29513-9.2-006"]
def onWaitEnd : WaitOutcome → Action
  | .completed => .process
  | .expired => .rejectPending

/-- A consumer handling a termination request from the producer. -/
structure Termination where
  acknowledged : Bool
  currentDone : Bool
  deriving DecidableEq, Repr

/-- The HTTP status of the immediate acknowledgement. -/
@[req "REQ-29513-9.2-012"]
def acknowledgeStatus : Nat := 204

/-- The consumer completes the termination (for example sends the delete request) only after
the current transaction was acknowledged or rejected. -/
@[req "REQ-29513-9.2-013"]
def mayCompleteTermination (t : Termination) : Bool :=
  t.acknowledged && t.currentDone

/-! ### Retries -/

/-- A request that was rejected with "PENDING_TRANSACTION". -/
structure Rejected where
  /-- The side that sent the rejected request. -/
  sender : Role
  stillNeeded : Bool
  attempts : Nat
  /-- The producer has already answered the consumer's re-attempted request. -/
  answeredRetry : Bool
  deriving DecidableEq, Repr

/-- Whether the sender re-attempts. The consumer retries; a producer that had itself rejected
a consumer request waits until it has answered the consumer's retry; `limit` bounds the number
of attempts. `collided` states that the producer had rejected a request from the consumer. -/
@[req "REQ-29513-9.2-007" "REQ-29513-9.2-008" "REQ-29513-9.2-009" "REQ-29513-9.2-010"]
def mayRetry (limit : Nat) (collided : Bool) (r : Rejected) : Bool :=
  r.attempts < limit &&
    match r.sender with
    | .consumer => true
    | .producer => r.stillNeeded && (!collided || r.answeredRetry)

/-- When both requests collided, the two sides never retry at the same time. -/
theorem no_simultaneous_retry (limit : Nat) (p : Rejected) (hp : p.sender = .producer)
    (h : p.answeredRetry = false) : mayRetry limit true p = false := by
  simp [mayRetry, hp, h]

/-- Retries are finite. -/
theorem retry_bounded (limit : Nat) (c : Bool) (r : Rejected) (h : mayRetry limit c r = true) :
    r.attempts < limit := by
  simp only [mayRetry, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Clause 9.1: messages may be delivered out of order, for example through an HTTP proxy, so
the arrival order of two requests is any permutation of the sending order. -/
@[req "REQ-29513-9.1-001" "REQ-29513-9.1-002"]
def possibleArrivals {α : Type} (first second : α) : List (List α) :=
  [[first, second], [second, first]]

/-- Without the procedure, last writer wins and the two arrival orders can disagree. -/
theorem out_of_order_diverges :
    (possibleArrivals 1 2).map (fun l => l.getLast?) = [some 2, some 1] := by
  decide

/-- The requests that the recipient has to treat as described (any termination is handled
apart from the general rules). -/
@[req "REQ-29513-9.2-011"]
def handledApart : RequestKind → Bool
  | .termination => true
  | .modification => false

end FiveGLean.TS29513.Race
