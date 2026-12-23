/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header

/-!
# TS 29.274 reliable delivery (clause 7.6)

An executable transaction layer for one path (local address and port, peer
address).

* A message that expects a reply is held until a reply that answers it arrives,
  or until it has been sent `N3-REQUESTS + 1` times.
* A received message that needs a reply is remembered byte for byte. A
  retransmission gets the recorded reply again, or nothing while the reply is
  still being prepared. A different message that reuses a sequence number is a
  new message.
* A triggered message that needs a reply itself (a Context Response, or a
  request triggered by a command) is retransmitted like any other message, and a
  duplicate of it gets the recorded acknowledgement again.

How long received messages are remembered is left to the implementation
(`TxState.forget`).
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

/-! ## Which messages expect a reply -/

/-- Initial messages that have no Triggered message (clause 4.2.5): Downlink
Data Notification Failure Indication, Trace Session Activation and
Deactivation, Stop Paging Indication, Configuration Transfer Tunnel, CS Paging
Indication, RAN Information Relay and ISR Status Indication. -/
def withoutReply : List Nat := [70, 71, 72, 73, 141, 151, 152, 157]

/-- Whether a message is an initial message (Table 6.1-1). Requests triggered by
a command are both initial and triggered. -/
def isInitialType (t : Nat) : Bool := (msgType? t).any (·.initial)

/-- Whether a message must be answered. A Context Response is answered by a
Context Acknowledge only when it accepts. -/
def expectsReply (msgType : Nat) (accepted : Bool := true) : Bool :=
  if msgType = 131 then accepted
  else isInitialType msgType && !withoutReply.contains msgType

/-- Pairs (reply, message it answers). Commands are answered by the requests
they trigger or by a failure indication. -/
def replyPairs : List (Nat × Nat) :=
  [(2, 1), (33, 32), (35, 34), (37, 36), (39, 38), (41, 40),
   (65, 64), (67, 66), (69, 68), (95, 68), (97, 64), (97, 68), (99, 66), (99, 68),
   (96, 95), (98, 97), (100, 99), (102, 101), (104, 103),
   (129, 128), (131, 130), (132, 131), (134, 133), (136, 135), (138, 137), (140, 139),
   (150, 149), (154, 153), (156, 155), (159, 158), (161, 160), (163, 162), (165, 164),
   (167, 166), (169, 168), (171, 170), (177, 176), (180, 179), (201, 200), (212, 211),
   (232, 231), (234, 233), (236, 235)]

/-- Whether a message of type `reply` answers one of type `sent`. A Version Not
Supported Indication answers anything. -/
def answersType (reply sent : Nat) : Bool := reply == 3 || replyPairs.contains (reply, sent)

/-- Every message type that expects a reply has a message that answers it. -/
theorem every_expected_reply_exists :
    msgTypes.all (fun t => !expectsReply t.code || msgTypes.any (fun r => answersType r.code t.code))
      = true := by decide

/-! ## State -/

/-- Timer and counter settings, implementation dependent and possibly
different per procedure. -/
@[req "REQ-29274-7.6-017"]
structure ReliabilityParams where
  t3Response : Nat
  n3Requests : Nat
  deriving DecidableEq, Repr

/-- A message awaiting its reply: the whole datagram as first sent. -/
structure Pending where
  seq : Nat
  msgType : Nat
  datagram : List UInt8
  retries : Nat := 0
  params : ReliabilityParams
  /-- The sequence number was drawn from our counter, rather than copied from
  the peer's message. -/
  own : Bool := true
  deriving DecidableEq, Repr

/-- A received message that needs a reply, with the reply once sent. -/
structure Received where
  datagram : List UInt8
  reply : Option (List UInt8) := none
  deriving DecidableEq, Repr

/-- State of the transaction layer of one path. -/
structure TxState where
  counter : Nat := 0
  pending : List Pending := []
  received : List Received := []
  deriving DecidableEq, Repr

/-- Outputs of the transaction layer. -/
inductive TxOut where
  | send (datagram : List UInt8)
  /-- Start (or restart) T3-RESPONSE for a sequence number. -/
  | startT3 (seq duration : Nat)
  | stopT3 (seq : Nat)
  /-- Deliver a reply or a new message to the application. -/
  | deliver (seq : Nat)
  /-- The transfer failed; the upper layer is informed. -/
  | failed (seq : Nat)
  /-- The sequence number is still in use: the message stays queued. -/
  | deferred
  deriving DecidableEq, Repr

/-- Whether one of our own sequence numbers is still outstanding. -/
def TxState.outstanding (s : TxState) (seq : Nat) : Bool :=
  s.pending.any (fun p => p.own && p.seq == seq)

/-- The messages that a reply of type `t` with number `seq` answers. -/
def answeredBy (t seq : Nat) (p : Pending) : Bool := p.seq == seq && answersType t p.msgType

/-! ## Operations -/

/-- Send an initial message with the next sequence number. `build` produces the
datagram from that number. A message that expects no reply is sent once and not
held. A number still outstanding is not reused. -/
@[req "REQ-29274-7.6-001" "REQ-29274-7.6-004" "REQ-29274-7.6-006" "REQ-29274-7.6-015"]
def TxState.sendInitial (s : TxState) (p : ReliabilityParams) (msgType : Nat)
    (isCommand : Bool) (build : Nat → List UInt8) : TxState × List TxOut :=
  let seq := seqFor isCommand s.counter
  if !expectsReply msgType then ({ s with counter := s.counter + 1 }, [.send (build seq)])
  else if s.outstanding seq then ({ s with counter := s.counter + 1 }, [.deferred])
  else
    ({ s with counter := s.counter + 1,
              pending := { seq, msgType, datagram := build seq, params := p } :: s.pending },
     [.send (build seq), .startT3 seq p.t3Response])

/-- T3-RESPONSE expiry: retransmit the identical datagram (for a piggybacked
request this is the whole original packet) while fewer than N3-REQUESTS retries
were made, else give up and, unless it was an Echo Request, tell the upper
layer. -/
@[req "REQ-29274-7.6-002" "REQ-29274-7.6-016" "REQ-29274-7.6-021"]
def TxState.expire (s : TxState) (seq msgType : Nat) : TxState × List TxOut :=
  let key (q : Pending) := q.seq == seq && q.msgType == msgType
  match s.pending.find? key with
  | none => (s, [])
  | some p =>
    if p.retries < p.params.n3Requests then
      ({ s with pending := s.pending.map fun q =>
          if key q then { q with retries := q.retries + 1 } else q },
       [.send p.datagram, .startT3 seq p.params.t3Response])
    else
      ({ s with pending := s.pending.filter (!key ·) },
       if msgType = 1 then [] else [.failed seq])

/-- Remember a received message, so that a retransmission of it is recognised. -/
def TxState.remember (s : TxState) (datagram : List UInt8) : TxState :=
  { s with received := { datagram } :: s.received }

/-- Drop the memory of a received message. -/
def TxState.forget (s : TxState) (datagram : List UInt8) : TxState :=
  { s with received := s.received.filter (·.datagram != datagram) }

/-- A message arrives. A retransmission gets the recorded reply. A reply to an
outstanding message stops its timer and is delivered once. An initial message is
delivered. Any other reply is discarded. -/
@[req "REQ-29274-7.6-007" "REQ-29274-7.6-019" "REQ-29274-7.6-020"]
def TxState.receive (s : TxState) (msgType seq : Nat) (datagram : List UInt8)
    (accepted : Bool := true) : TxState × List TxOut :=
  match s.received.find? (·.datagram == datagram) with
  | some r => (s, r.reply.toList.map .send)
  | none =>
    let keep (t : TxState) := if expectsReply msgType accepted then t.remember datagram else t
    if s.pending.any (answeredBy msgType seq) then
      (keep { s with pending := s.pending.filter (!answeredBy msgType seq ·) },
       [.stopT3 seq, .deliver seq])
    else if isInitialType msgType then (keep s, [.deliver seq])
    else (s, [])

/-- Send the reply to a received message and record it: the first reply wins.
A reply that expects a reply itself is held and retransmitted. -/
@[req "REQ-29274-7.6-018" "REQ-29274-7.6-011"]
def TxState.respond (s : TxState) (request : List UInt8) (seq replyType : Nat)
    (accepted : Bool) (p : ReliabilityParams) (reply : List UInt8) : TxState × List TxOut :=
  match s.received.find? (·.datagram == request) with
  | none => (s, [])
  | some r =>
    match r.reply with
    | some old => (s, [.send old])
    | none =>
      let s' := { s with received := s.received.map fun q =>
                    if q.datagram == request then { q with reply := some reply } else q }
      if expectsReply replyType accepted then
        ({ s' with pending :=
              { seq, msgType := replyType, datagram := reply, params := p, own := false }
                :: s'.pending },
         [.send reply, .startT3 seq p.t3Response])
      else (s', [.send reply])

/-! ## Retransmitted and duplicated messages -/

/-- While a reply is being prepared, a retransmission is not delivered again. -/
theorem TxState.duplicate_in_progress (s : TxState) (t seq : Nat) (d : List UInt8) (a : Bool)
    (h : s.received.find? (·.datagram == d) = some { datagram := d }) :
    (s.receive t seq d a).2 = [] := by
  simp [TxState.receive, h]

/-- Once answered, every retransmitted message gets the same reply, which for a
piggybacked response is the same piggybacked datagram. -/
@[req "REQ-29274-7.6-018" "REQ-29274-7.6-011"]
theorem TxState.retransmission_gets_same_reply (s : TxState) (seq : Nat) (req rep : List UInt8)
    (p : ReliabilityParams) (hfresh : s.received.find? (·.datagram == req) = none)
    (hpend : s.pending.any (answeredBy 32 seq) = false) :
    let s1 := (s.receive 32 seq req).1
    let s2 := (s1.respond req seq 33 true p rep).1
    (s2.receive 32 seq req).2 = [.send rep] := by
  have he : expectsReply 32 = true := by decide
  have hi : isInitialType 32 = true := by decide
  have hr : expectsReply 33 = false := by decide
  simp [TxState.receive, TxState.respond, TxState.remember, hfresh, hpend, he, hi, hr]

/-- A message that reuses a sequence number but differs in any octet is new:
it is delivered. -/
theorem TxState.reused_number_delivered (s : TxState) (t seq : Nat) (d : List UInt8) (a : Bool)
    (hfresh : s.received.find? (·.datagram == d) = none)
    (hpend : s.pending.any (answeredBy t seq) = false) (hi : isInitialType t = true) :
    (s.receive t seq d a).2 = [.deliver seq] := by
  simp [TxState.receive, hfresh, hpend, hi]

/-- A duplicated reply that needs no reply is discarded. -/
@[req "REQ-29274-7.6-019" "REQ-29274-7.6-020"]
theorem TxState.duplicate_reply_discarded (s : TxState) (t seq : Nat) (d : List UInt8)
    (ht : isInitialType t = false) (hr : expectsReply t = false)
    (hfresh : s.received.find? (·.datagram == d) = none) :
    ((s.receive t seq d).1.receive t seq d).2 = [] := by
  have gone : (s.pending.filter (!answeredBy t seq ·)).any (answeredBy t seq) = false := by
    simp [List.any_eq_false]
  unfold TxState.receive
  cases h : s.pending.any (answeredBy t seq)
  · simp [hfresh, h, ht]
  · simp [hfresh, hr, gone, ht]

/-- A duplicated reply that needs a reply, such as an accepting Context
Response, gets the recorded acknowledgement again: a lost acknowledgement is
repaired. -/
@[req "REQ-29274-7.6-018" "REQ-29274-7.6-019"]
theorem TxState.duplicate_context_response_acknowledged (s : TxState) (seq : Nat)
    (res ack : List UInt8) (p : ReliabilityParams)
    (hpend : s.pending.any (answeredBy 131 seq) = true)
    (hfresh : s.received.find? (·.datagram == res) = none) :
    let s1 := (s.receive 131 seq res).1
    let s2 := (s1.respond res seq 132 true p ack).1
    (s2.receive 131 seq res).2 = [.send ack] := by
  have he : expectsReply 131 = true := by decide
  have ha : expectsReply 132 = false := by decide
  simp [TxState.receive, TxState.respond, TxState.remember, hfresh, hpend, he, ha]

/-! ## Retransmission bound -/

/-- `n` successive expiries of the timer of one message. -/
def TxState.expireTimes (s : TxState) (seq msgType : Nat) : Nat → TxState × List TxOut
  | 0 => (s, [])
  | n + 1 =>
    let r := s.expire seq msgType
    let rest := r.1.expireTimes seq msgType n
    (rest.1, r.2 ++ rest.2)

/-- Outputs of `n` retransmissions. -/
def retransmissions (p : Pending) : Nat → List TxOut
  | 0 => []
  | n + 1 => .send p.datagram :: .startT3 p.seq p.params.t3Response :: retransmissions p n

private theorem expire_single (c : Nat) (p : Pending) (rc : List Received)
    (h : p.retries < p.params.n3Requests) :
    TxState.expire ⟨c, [p], rc⟩ p.seq p.msgType =
      (⟨c, [{ p with retries := p.retries + 1 }], rc⟩,
       [.send p.datagram, .startT3 p.seq p.params.t3Response]) := by
  simp [TxState.expire, h]

/-- A message with `n3` allowed retries is retransmitted exactly `n3` times,
identically, and then reported as failed (an Echo Request is not reported): it
is sent `N3-REQUESTS + 1` times in all. -/
@[req "REQ-29274-7.6-001" "REQ-29274-7.6-002" "REQ-29274-7.6-021"]
theorem TxState.gives_up_after_n3 (c : Nat) (p : Pending) (rc : List Received) (k : Nat)
    (h : p.retries + k = p.params.n3Requests) :
    TxState.expireTimes ⟨c, [p], rc⟩ p.seq p.msgType (k + 1) =
      (⟨c, [], rc⟩,
       retransmissions p k ++ if p.msgType = 1 then [] else [.failed p.seq]) := by
  induction k generalizing p with
  | zero =>
    have hn : ¬ p.retries < p.params.n3Requests := by omega
    simp [TxState.expireTimes, TxState.expire, hn, retransmissions]
  | succ k ih =>
    have hl : p.retries < p.params.n3Requests := by omega
    have step := expire_single c p rc hl
    have := ih { p with retries := p.retries + 1 } (by simp; omega)
    rw [TxState.expireTimes, step]
    simp only [retransmissions] at this ⊢
    have same : ∀ n, retransmissions { p with retries := p.retries + 1 } n =
        retransmissions p n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih' => simp [retransmissions, ih']
    simp only [this, same]
    rfl

/-! ## Uniqueness of outstanding sequence numbers -/

/-- The sequence numbers drawn from our counter that are still outstanding. -/
def TxState.ownSeqs (s : TxState) : List Nat := (s.pending.filter (·.own)).map (·.seq)

theorem TxState.outstanding_iff (s : TxState) (seq : Nat) :
    s.outstanding seq = true ↔ seq ∈ s.ownSeqs := by
  simp only [TxState.outstanding, TxState.ownSeqs, List.any_eq_true, List.mem_map,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨q, hq, ho, hs⟩ => ⟨q, ⟨hq, ho⟩, hs⟩, fun ⟨q, ⟨hq, ho⟩, hs⟩ => ⟨q, hq, ho, hs⟩⟩

private theorem ownSeqs_filter_nodup {l : List Pending} (f : Pending → Bool)
    (h : ((l.filter (·.own)).map (·.seq)).Nodup) :
    (((l.filter f).filter (·.own)).map (·.seq)).Nodup :=
  h.sublist ((List.filter_sublist.filter _).map _)

private theorem ownSeqs_map (f : Pending → Pending) (l : List Pending)
    (hf : ∀ q, (f q).own = q.own ∧ (f q).seq = q.seq) :
    ((l.map f).filter (·.own)).map (·.seq) = (l.filter (·.own)).map (·.seq) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.filter_cons, (hf q).1]
    cases q.own <;> simp [(hf q).2, ih]

/-- Sending keeps the outstanding numbers unique. -/
@[req "REQ-29274-7.6-005"]
theorem TxState.sendInitial_nodup (s : TxState) (p : ReliabilityParams) (t : Nat) (c : Bool)
    (build : Nat → List UInt8) (h : s.ownSeqs.Nodup) :
    (s.sendInitial p t c build).1.ownSeqs.Nodup := by
  unfold TxState.sendInitial
  dsimp only
  split
  · exact h
  · split
    · exact h
    · rename_i hn
      rw [Bool.not_eq_true] at hn
      have : seqFor c s.counter ∉ s.ownSeqs := by
        rw [← TxState.outstanding_iff, hn]; decide
      simp only [TxState.ownSeqs] at this h ⊢
      simpa using ⟨by simpa using this, h⟩

/-- Receiving keeps them unique. -/
theorem TxState.receive_nodup (s : TxState) (t seq : Nat) (d : List UInt8) (a : Bool)
    (h : s.ownSeqs.Nodup) : (s.receive t seq d a).1.ownSeqs.Nodup := by
  unfold TxState.receive
  split
  · exact h
  · dsimp only
    split
    · split
      all_goals exact ownSeqs_filter_nodup _ h
    · split
      · split
        all_goals exact h
      · exact h

/-- Replying keeps them unique: a number copied from the peer is not ours. -/
theorem TxState.respond_nodup (s : TxState) (req : List UInt8) (seq t : Nat) (a : Bool)
    (p : ReliabilityParams) (rep : List UInt8) (h : s.ownSeqs.Nodup) :
    (s.respond req seq t a p rep).1.ownSeqs.Nodup := by
  unfold TxState.respond
  split
  · exact h
  · split
    · exact h
    · dsimp only
      split
      · simpa [TxState.ownSeqs] using h
      · exact h

/-- Expiring keeps them unique. -/
theorem TxState.expire_nodup (s : TxState) (seq t : Nat) (h : s.ownSeqs.Nodup) :
    (s.expire seq t).1.ownSeqs.Nodup := by
  unfold TxState.expire
  dsimp only
  split
  · exact h
  · split
    · dsimp only [TxState.ownSeqs] at h ⊢
      rw [ownSeqs_map _ _ (fun q => by split <;> exact ⟨rfl, rfl⟩)]
      exact h
    · exact ownSeqs_filter_nodup _ h

/-! ## Delivery over a lossy link -/

/-- What the link loses in one round: the request, then the reply. -/
structure Round where
  requestLost : Bool
  replyLost : Bool
  deriving DecidableEq, Repr

/-- Both directions work in this round. -/
def Round.ok (r : Round) : Bool := !r.requestLost && !r.replyLost

/-- The two ends of an exchange of one Create Session Request. -/
structure Link where
  sender : TxState
  receiver : TxState
  /-- Times the request was delivered to the receiving application. -/
  delivered : Nat := 0
  /-- The sender has the response. -/
  answered : Bool := false
  /-- The sender reported failure. -/
  failed : Bool := false
  deriving Repr

/-- One round: the request (if it arrives) is received and answered at once; the
response (if it arrives) reaches the sender; otherwise the sender's timer
expires. Nothing happens once the sender is done. -/
def Link.step (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8) (l : Link)
    (r : Round) : Link :=
  if l.answered || l.failed then l
  else
    let l1 : Link :=
      if r.requestLost then l
      else
        let got := l.receiver.receive 32 seq req
        if got.2 = [.deliver seq] then
          { l with receiver := (got.1.respond req seq 33 true p rep).1,
                   delivered := l.delivered + 1 }
        else { l with receiver := got.1 }
    if r.requestLost || r.replyLost then
      let e := l1.sender.expire seq 32
      { l1 with sender := e.1, failed := e.2.contains (.failed seq) }
    else { l1 with sender := (l1.sender.receive 33 seq rep).1, answered := true }

/-- The sender has just sent the request. -/
def Link.start (p : ReliabilityParams) (seq : Nat) (req : List UInt8) : Link :=
  { sender := { pending := [{ seq, msgType := 32, datagram := req, params := p }] },
    receiver := {} }

/-- The link after the listed rounds. -/
def Link.run (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8) (rs : List Round) : Link :=
  rs.foldl (Link.step p seq req rep) (Link.start p seq req)

/-- The request as held after `k` retransmissions. -/
private def held (p : ReliabilityParams) (seq : Nat) (req : List UInt8) (k : Nat) : Pending :=
  { seq := seq, msgType := 32, datagram := req, params := p, retries := k }

/-- The state of the exchange after `k` rounds that all failed: the request is
still held, and the receiver has either seen nothing or recorded its reply. -/
private def Waiting (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8) (k : Nat)
    (l : Link) : Prop :=
  l.sender = { pending := [held p seq req k] } ∧
  l.answered = false ∧ l.failed = false ∧
  ((l.receiver = {} ∧ l.delivered = 0) ∨
   (l.receiver = { received := [{ datagram := req, reply := some rep }] } ∧ l.delivered = 1))

/-- What the receiving end does with an arriving request. -/
private theorem receiver_step (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8)
    (rc : TxState) (dl : Nat)
    (h : (rc = {} ∧ dl = 0) ∨
      (rc = { received := [{ datagram := req, reply := some rep }] } ∧ dl = 1)) :
    (if (rc.receive 32 seq req).2 = [.deliver seq] then
        (((rc.receive 32 seq req).1.respond req seq 33 true p rep).1, dl + 1)
      else ((rc.receive 32 seq req).1, dl)) =
      ({ received := [{ datagram := req, reply := some rep }] }, 1) := by
  have he : expectsReply 32 = true := by decide
  have hi : isInitialType 32 = true := by decide
  have hr : expectsReply 33 = false := by decide
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [TxState.receive, TxState.respond, TxState.remember, he, hi, hr]
  · simp [TxState.receive]

private theorem step_waiting (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8)
    (k : Nat) (l : Link) (r : Round) (hw : Waiting p seq req rep k l) (hk : k ≤ p.n3Requests) :
    (r.ok = true → (Link.step p seq req rep l r).answered = true ∧
        (Link.step p seq req rep l r).delivered = 1 ∧
        (Link.step p seq req rep l r).failed = false) ∧
    (r.ok = false → k < p.n3Requests → Waiting p seq req rep (k + 1)
        (Link.step p seq req rep l r)) ∧
    (r.ok = false → k = p.n3Requests → (Link.step p seq req rep l r).failed = true ∧
        (Link.step p seq req rep l r).answered = false ∧
        (Link.step p seq req rep l r).delivered ≤ 1) := by
  obtain ⟨hs, ha, hf, hr⟩ := hw
  obtain ⟨sd, rc, dl, an, fl⟩ := l
  subst hs ha hf
  have got := receiver_step p seq req rep rc dl hr
  have again : ∀ j < p.n3Requests,
      TxState.expire { pending := [held p seq req j] } seq 32 =
        ({ pending := [held p seq req (j + 1)] }, [.send req, .startT3 seq p.t3Response]) := by
    intro j hj; simp [TxState.expire, held, hj]
  have last : TxState.expire { pending := [held p seq req p.n3Requests] } seq 32 =
      ({}, [.failed seq]) := by
    simp [TxState.expire, held]
  have rcv : (TxState.receive { pending := [held p seq req k] } 33 seq rep).1 = {} := by
    have h1 : expectsReply 33 = false := by decide
    have h2 : answeredBy 33 seq (held p seq req k) = true := by
      simp [answeredBy, answersType, replyPairs, held]
    simp [TxState.receive, h1, h2]
  obtain ⟨lost1, lost2⟩ := r
  simp only at hr
  refine ⟨fun hok => ?_, fun hno hlt => ?_, fun hno hlast => ?_⟩
  · simp only [Round.ok, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨rfl, rfl⟩ := hok
    simp only [Link.step, Bool.or_self, Bool.false_eq_true, ite_false]
    split <;> rename_i hd
    · rw [ite_eq_left hd] at got
      obtain ⟨-, h2⟩ := Prod.ext_iff.mp got
      exact ⟨trivial, h2, rfl⟩
    · rw [ite_eq_right hd] at got
      obtain ⟨-, h2⟩ := Prod.ext_iff.mp got
      exact ⟨trivial, h2, rfl⟩
  · have hno' : (lost1 || lost2) = true := by
      cases lost1 <;> cases lost2 <;> simp [Round.ok] at hno ⊢
    cases lost1
    · have h2 : lost2 = true := by simpa using hno'
      subst h2
      simp only [Link.step, Bool.or_self, Bool.false_eq_true, ite_false, Bool.or_true,
        ite_true]
      split <;> rename_i hd
      · rw [ite_eq_left hd] at got
        obtain ⟨g1, g2⟩ := Prod.ext_iff.mp got
        dsimp only at g1 g2
        refine ⟨?_, rfl, ?_, .inr ⟨g1, g2⟩⟩
        · simp [again k hlt]
        · simp [again k hlt]
      · rw [ite_eq_right hd] at got
        obtain ⟨g1, g2⟩ := Prod.ext_iff.mp got
        dsimp only at g1 g2
        refine ⟨?_, rfl, ?_, .inr ⟨g1, g2⟩⟩
        · simp [again k hlt]
        · simp [again k hlt]
    · simp only [Link.step, Bool.or_self, Bool.false_eq_true, ite_false, ite_true,
        Bool.true_or]
      refine ⟨?_, rfl, ?_, hr⟩
      · simp [again k hlt]
      · simp [again k hlt]
  · subst hlast
    have hno' : (lost1 || lost2) = true := by
      cases lost1 <;> cases lost2 <;> simp [Round.ok] at hno ⊢
    cases lost1
    · have h2 : lost2 = true := by simpa using hno'
      subst h2
      simp only [Link.step, Bool.or_self, Bool.false_eq_true, ite_false, Bool.or_true,
        ite_true]
      split <;> rename_i hd
      · rw [ite_eq_left hd] at got
        obtain ⟨-, g2⟩ := Prod.ext_iff.mp got
        dsimp only at g2
        exact ⟨by simp [last], rfl, show dl + 1 ≤ 1 by omega⟩
      · rw [ite_eq_right hd] at got
        obtain ⟨-, g2⟩ := Prod.ext_iff.mp got
        dsimp only at g2
        exact ⟨by simp [last], rfl, show dl ≤ 1 by omega⟩
    · simp only [Link.step, Bool.or_self, Bool.false_eq_true, ite_false, ite_true,
        Bool.true_or]
      have : dl ≤ 1 := by rcases hr with ⟨-, h0⟩ | ⟨-, h0⟩ <;> omega
      exact ⟨by simp [last], by simp, this⟩

private theorem run_done (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8)
    (rs : List Round) (l : Link) (h : (l.answered || l.failed) = true) :
    rs.foldl (Link.step p seq req rep) l = l := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [Link.step, h, ih]

private theorem run_waiting (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8)
    (rs : List Round) (k : Nat) (l : Link) (hw : Waiting p seq req rep k l)
    (hk : k + rs.length = p.n3Requests + 1) :
    let out := rs.foldl (Link.step p seq req rep) l
    (rs.any Round.ok = true → out.answered = true ∧ out.delivered = 1 ∧ out.failed = false) ∧
    (rs.any Round.ok = false → 0 < rs.length →
      out.failed = true ∧ out.answered = false ∧ out.delivered ≤ 1) := by
  induction rs generalizing k l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons] at hk
    have hk' : k ≤ p.n3Requests := by omega
    obtain ⟨s1, s2, s3⟩ := step_waiting p seq req rep k l r hw hk'
    simp only [List.foldl_cons, List.any_cons]
    cases hok : r.ok
    · simp only [Bool.false_or, List.length_cons]
      by_cases hlast : k = p.n3Requests
      · have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrs
        exact ⟨fun h => by simp at h, fun _ _ => s3 hok hlast⟩
      · have := ih (k + 1) _ (s2 hok (by omega)) (by omega)
        refine ⟨this.1, fun hn _ => this.2 hn (by omega)⟩
    · have d := s1 hok
      rw [run_done p seq req rep rs _ (by simp [d.1])]
      exact ⟨fun _ => d, fun h => by simp at h⟩

/-- Reliable delivery under bounded loss. Over `N3-REQUESTS + 1` rounds: if the
request and the response both get through in at least one round, the sender gets
the response and the request is delivered to the application exactly once, even
when earlier responses were lost; if no round succeeds, the sender reports
failure and the request was delivered at most once. -/
@[req "REQ-29274-7.6-001" "REQ-29274-7.6-018" "REQ-29274-7.6-021"]
theorem Link.reliable (p : ReliabilityParams) (seq : Nat) (req rep : List UInt8)
    (rs : List Round) (h : rs.length = p.n3Requests + 1) :
    (rs.any Round.ok = true →
      (Link.run p seq req rep rs).answered = true ∧
      (Link.run p seq req rep rs).delivered = 1 ∧
      (Link.run p seq req rep rs).failed = false) ∧
    (rs.any Round.ok = false →
      (Link.run p seq req rep rs).failed = true ∧
      (Link.run p seq req rep rs).answered = false ∧
      (Link.run p seq req rep rs).delivered ≤ 1) := by
  have w : Waiting p seq req rep 0 (Link.start p seq req) :=
    ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  have := run_waiting p seq req rep rs 0 _ w (by omega)
  exact ⟨this.1, fun hn => this.2 hn (by omega)⟩

#guard (Link.run ⟨3, 2⟩ 1 [1] [2] [⟨false, true⟩, ⟨true, false⟩, ⟨false, false⟩]).delivered == 1
#guard (Link.run ⟨3, 2⟩ 1 [1] [2] [⟨false, true⟩, ⟨true, false⟩, ⟨true, false⟩]).failed

end FiveGLean.TS29274
