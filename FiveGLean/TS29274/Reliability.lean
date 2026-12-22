/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header

/-!
# TS 29.274 reliable delivery (clause 7.6)

An executable transaction layer for one path (local address and port, peer
address). Outstanding initial messages are held until a reply with the same
sequence number arrives or the retransmissions are exhausted. Received requests
are remembered so that a retransmission gets the same reply.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec

/-- Sequence numbers are 3 octets. -/
def seqModulus : Nat := 2 ^ 24

/-- Most significant bit of the sequence number. -/
@[req "REQ-29274-7.6-012" "REQ-29274-7.6-014"]
def seqIsCommand (s : Nat) : Bool := decide (2 ^ 23 ≤ s)

/-- Sequence number of a message: commands, and everything they trigger, have
the most significant bit set; other requests have it clear. -/
def seqFor (isCommand : Bool) (counter : Nat) : Nat :=
  counter % 2 ^ 23 + if isCommand then 2 ^ 23 else 0

@[req "REQ-29274-7.6-012" "REQ-29274-7.6-014"]
theorem seqFor_msb (b : Bool) (n : Nat) : seqIsCommand (seqFor b n) = b := by
  cases b <;> simp [seqIsCommand, seqFor] <;> omega

theorem seqFor_lt (b : Bool) (n : Nat) : seqFor b n < seqModulus := by
  cases b <;> simp [seqFor, seqModulus] <;> omega

/-- A Command never collides with a request that no command triggered. -/
theorem seqFor_command_ne_request (n m : Nat) : seqFor true n ≠ seqFor false m := by
  intro h
  have := congrArg seqIsCommand h
  rw [seqFor_msb, seqFor_msb] at this
  cases this

/-- A triggered message copies the sequence number of the message it replies to. -/
@[req "REQ-29274-7.6-003" "REQ-29274-7.6-010" "REQ-29274-7.6-013"]
def replyTo (req : Header) (msgType : Nat) (teid : Option Nat) : Header :=
  { msgType, teid, seq := req.seq }

/-- Timer and counter settings, implementation dependent and possibly
different per procedure. -/
@[req "REQ-29274-7.6-017"]
structure ReliabilityParams where
  t3Response : Nat
  n3Requests : Nat
  deriving DecidableEq, Repr

/-- An outstanding initial message: the whole datagram as first sent. -/
structure Pending where
  seq : Nat
  datagram : List UInt8
  retries : Nat := 0
  params : ReliabilityParams
  /-- Echo failures are path management, not an upper-layer report. -/
  isEcho : Bool := false
  deriving DecidableEq, Repr

/-- A received request with the reply already sent for it. -/
structure Answered where
  seq : Nat
  reply : List UInt8
  deriving DecidableEq, Repr

/-- State of the transaction layer of one path. -/
structure TxState where
  counter : Nat := 0
  pending : List Pending := []
  answered : List Answered := []
  deriving DecidableEq, Repr

/-- Outputs of the transaction layer. -/
inductive TxOut where
  | send (datagram : List UInt8)
  /-- Start (or restart) T3-RESPONSE for a sequence number. -/
  | startT3 (seq duration : Nat)
  | stopT3 (seq : Nat)
  /-- Deliver a reply or a new request to the application. -/
  | deliver (seq : Nat)
  /-- The transfer failed; the upper layer is informed. -/
  | failed (seq : Nat)
  deriving DecidableEq, Repr

/-- Whether a sequence number is already outstanding. -/
def TxState.outstanding (s : TxState) (seq : Nat) : Bool := s.pending.any (·.seq == seq)

/-- Send an initial message that expects a reply. `build` produces the datagram
from the assigned sequence number. Nothing is sent when the number is still
outstanding, so numbers of outstanding initial messages stay unique. -/
@[req "REQ-29274-7.6-004" "REQ-29274-7.6-005" "REQ-29274-7.6-006" "REQ-29274-7.6-015"]
def TxState.sendInitial (s : TxState) (p : ReliabilityParams) (isCommand isEcho : Bool)
    (build : Nat → List UInt8) : TxState × List TxOut :=
  let seq := seqFor isCommand s.counter
  if s.outstanding seq then ({ s with counter := s.counter + 1 }, [])
  else
    let d := build seq
    ({ s with counter := s.counter + 1,
              pending := { seq, datagram := d, params := p, isEcho } :: s.pending },
     [.send d, .startT3 seq p.t3Response])

/-- T3-RESPONSE expiry: retransmit the identical datagram (for a piggybacked
request this is the whole original packet) while fewer than N3-REQUESTS retries
were made, else give up and tell the upper layer. -/
@[req "REQ-29274-7.6-001" "REQ-29274-7.6-002" "REQ-29274-7.6-016" "REQ-29274-7.6-021"]
def TxState.expire (s : TxState) (seq : Nat) : TxState × List TxOut :=
  match s.pending.find? (·.seq == seq) with
  | none => (s, [])
  | some p =>
    if p.retries < p.params.n3Requests then
      ({ s with pending := s.pending.map fun q =>
          if q.seq == seq then { q with retries := q.retries + 1 } else q },
       [.send p.datagram, .startT3 seq p.params.t3Response])
    else
      ({ s with pending := s.pending.filter (·.seq != seq) },
       if p.isEcho then [] else [.failed seq])

/-- A reply arrives: it is delivered once, and a reply without a matching
outstanding message is discarded. -/
@[req "REQ-29274-7.6-007" "REQ-29274-7.6-019" "REQ-29274-7.6-020"]
def TxState.receiveReply (s : TxState) (seq : Nat) : TxState × List TxOut :=
  if s.outstanding seq then
    ({ s with pending := s.pending.filter (·.seq != seq) }, [.stopT3 seq, .deliver seq])
  else (s, [])

/-- A request arrives: a retransmission gets the recorded reply again. -/
@[req "REQ-29274-7.6-018" "REQ-29274-7.6-011"]
def TxState.receiveRequest (s : TxState) (seq : Nat) : TxState × List TxOut :=
  match s.answered.find? (·.seq == seq) with
  | some a => (s, [.send a.reply])
  | none => (s, [.deliver seq])

/-- Send the reply to a request and remember it. The first reply wins. -/
def TxState.sendReply (s : TxState) (seq : Nat) (reply : List UInt8) : TxState × List TxOut :=
  match s.answered.find? (·.seq == seq) with
  | some a => (s, [.send a.reply])
  | none => ({ s with answered := { seq, reply } :: s.answered }, [.send reply])

/-- Once answered, every retransmitted request gets the same reply, which for
a piggybacked response is the same piggybacked datagram. -/
@[req "REQ-29274-7.6-018" "REQ-29274-7.6-011"]
theorem TxState.retransmission_gets_same_reply (s : TxState) (seq : Nat) (reply : List UInt8)
    (h : s.answered.find? (·.seq == seq) = none) :
    ((s.sendReply seq reply).1.receiveRequest seq).2 = [.send reply] := by
  simp [TxState.sendReply, h, TxState.receiveRequest]

/-- A duplicated reply is discarded. -/
theorem TxState.duplicate_reply_discarded (s : TxState) (seq : Nat) :
    ((s.receiveReply seq).1.receiveReply seq).2 = [] := by
  have gone : (s.pending.filter (·.seq != seq)).any (·.seq == seq) = false := by
    simp [List.any_eq_false, List.mem_filter]
  unfold TxState.receiveReply
  cases h : s.outstanding seq
  · simp [h]
  · simp [TxState.outstanding, gone]

/-- A retransmission is the datagram first sent. -/
theorem TxState.expire_resends (s : TxState) (seq : Nat) (p : Pending)
    (h : s.pending.find? (·.seq == seq) = some p) (hr : p.retries < p.params.n3Requests) :
    (s.expire seq).2 = [.send p.datagram, .startT3 seq p.params.t3Response] := by
  simp [TxState.expire, h, hr]

end FiveGLean.TS29274
