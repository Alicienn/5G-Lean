/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.TS37355.Wire

/-!
# TS 37.355 clause 4.3: LPP reliable transport

Duplicate detection, acknowledgement and retransmission (stop and wait) for the control plane
solution.

The executable parts are `stamp` (what the sender puts in a message), `receive` (what the
receiver does with one) and `forget` (when sequence numbers are deleted). The closed system
`protocol` runs a sender and a receiver over two channels that lose and duplicate messages but
do not reorder them, as the clause assumes. Its theorems are the point of the mechanism:

* `delivered_in_order`: the receiver processes messages 0, 1, 2, ... each exactly once;
* `confirmed_delivered`: a message that the sender considers acknowledged was processed;
* `transmissions_bounded`: a message is sent at most four times (once, then three
  retransmissions), after which the sender aborts.

Sequence numbers have 8 bits, so they are only distinct within a window of 256 messages
(see AMB-3735502); the proofs hold for any number of messages.
-/

namespace FiveGLean.TS37355.Transport

open FiveGLean.Spec FiveGLean.Core

/-! ## The receiver -/

/-- The most recently received sequence number of a location session. -/
@[req "REQ-37355-4.3.2-003"]
structure Receiver where
  last : Option (Fin 256) := none
  deriving DecidableEq, Repr, Inhabited

/-- What a receiver can read of an incoming message before decoding the body. -/
structure Received where
  seq : Option (Fin 256)
  ackRequested : Bool := false
  bodyDecodable : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- What the receiver does: the acknowledgement it returns and whether it processes the
message. -/
structure Verdict where
  ackIndicator : Option (Fin 256)
  process : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A message carrying the last received sequence number is discarded, any other is processed.
An acknowledgement is returned whenever it was requested, also for duplicates and for bodies that
cannot be decoded, with the sequence number of the received message. -/
@[req "REQ-37355-4.3.2-004" "REQ-37355-4.3.2-005" "REQ-37355-4.3.3.2-001"
  "REQ-37355-4.3.3.2-002"]
def receive (r : Receiver) (m : Received) : Receiver × Verdict :=
  ({ last := m.seq.or r.last },
    { ackIndicator := if m.ackRequested then m.seq else none,
      process := !(m.seq.isSome && m.seq == r.last) })

/-- A message with the sequence number last received is discarded. -/
@[req "REQ-37355-4.3.2-004"]
theorem duplicate_discarded (n : Fin 256) (m : Received) (h : m.seq = some n) :
    (receive ⟨some n⟩ m).2.process = false := by
  simp [receive, h]

/-- A message without a sequence number is processed. -/
@[req "REQ-37355-4.3.2-005"]
theorem unnumbered_processed (r : Receiver) (m : Received) (h : m.seq = none) :
    (receive r m).2.process = true ∧ (receive r m).1 = r := by
  simp [receive, h]

/-- The acknowledgement repeats the sequence number, whether or not the body can be decoded and
whether or not the message is a duplicate. -/
@[req "REQ-37355-4.3.4.2-001" "REQ-37355-4.3.4.2-003"]
theorem acknowledged_anyway (r : Receiver) (n : Fin 256) (decodable : Bool) :
    (receive r ⟨some n, true, decodable⟩).2.ackIndicator = some n := by
  simp [receive]

/-! ## The sender -/

/-- Sequence numbers of the same direction increase by one, modulo 256. -/
@[req "REQ-37355-4.3.2-002"]
def seqOf (k : Nat) : Fin 256 := Fin.ofNat 256 k

/-- Messages less than 256 apart have distinct sequence numbers. -/
@[req "REQ-37355-4.3.2-002"]
theorem seqOf_window {i j : Nat} (h : i < j) (h' : j < i + 256) : seqOf i ≠ seqOf j := by
  intro e
  have := congrArg Fin.val e
  simp only [seqOf, Fin.ofNat] at this
  omega

/-- The sequence number the sender puts on a message. A message with a body carries one in the
control plane solution and asks for an acknowledgement; a message without a body carries neither
(see AMB-3735501). -/
@[req "REQ-37355-4.3.2-001" "REQ-37355-4.3.3.1-002" "REQ-37355-6.2-003"
  "REQ-37355-6.2-004"]
def stamp (controlPlane wantAck : Bool) (n : Fin 256) (m : Msg) : Msg :=
  if controlPlane && m.body.isSome then
    { m with sequenceNumber := some n,
             ack := if wantAck then some ⟨true, m.ack.bind (·.indicator)⟩ else m.ack }
  else
    { m with sequenceNumber := none, ack := m.ack.map fun a => { a with requested := false } }

/-- A request for acknowledgement always comes with a sequence number. -/
@[req "REQ-37355-4.3.3.1-002"]
theorem stamp_ack_has_seq (cp w : Bool) (n : Fin 256) (m : Msg)
    (hr : (stamp cp w n m).ack.map (·.requested) = some true) :
    (stamp cp w n m).sequenceNumber.isSome := by
  unfold stamp at hr ⊢
  split
  · rfl
  · rename_i hc
    rw [ite_eq_right hc] at hr
    cases hm : m.ack with
    | none => simp [hm] at hr
    | some a => simp [hm] at hr

/-- A message that only acknowledges another has no body and no sequence number of its own. -/
@[req "REQ-37355-4.3.3.1-003" "REQ-37355-6.2-005"]
def ackOnly (n : Fin 256) : Msg := { ack := some ⟨false, some n⟩ }

/-- An acknowledgement may also travel with a body. -/
@[req "REQ-37355-4.3.3.1-001" "REQ-37355-4.3.3.1-003"]
def piggyback (n : Fin 256) (m : Msg) : Msg :=
  { m with ack := some ⟨(m.ack.map (·.requested)).getD false, some n⟩ }

/-- The transaction identifier of a message without a body is ignored. -/
@[req "REQ-37355-6.2-001"]
def effectiveTransaction (m : Msg) : Option TransactionId :=
  if m.body.isSome then m.transaction else none

theorem effectiveTransaction_ackOnly (n : Fin 256) (t : Option TransactionId) :
    effectiveTransaction { ackOnly n with transaction := t } = none := rfl

/-- The retransmission timeout, in milliseconds: the choice of the sender implementation, never
less than 250 ms. -/
@[req "REQ-37355-4.3.4.1-001"]
def timeoutMs (choice : Nat) : Nat := max 250 choice

@[req "REQ-37355-4.3.4.1-001"]
theorem timeout_at_least (c : Nat) : 250 ≤ timeoutMs c := Nat.le_max_left ..

/-- For NB-IoT the timeout may grow with the coverage enhancement level of the UE. -/
@[req "REQ-37355-4.3.4.1-002"]
def nbIotTimeoutMs (perLevel coverageLevel : Nat) : Nat := timeoutMs (perLevel * (coverageLevel + 1))

/-- The retransmissions allowed after the first transmission. -/
def maxRetransmissions : Nat := 3

/-! ## Deletion of the sequence numbers -/

/-- The two endpoints of a location session. -/
inductive Role where
  | server
  | target
  deriving DecidableEq, Repr

/-- The sequence numbers kept for one location session: the last one sent and the receiver's. -/
structure SeqState where
  sent : Option (Fin 256) := none
  receiver : Receiver := {}
  deriving DecidableEq, Repr

/-- A server forgets the sequence numbers when the session ends; a target after 10 minutes
without activity. -/
@[req "REQ-37355-4.3.2-006"]
def forget (role : Role) (sessionTerminated : Bool) (idleSeconds : Nat) (s : SeqState) :
    SeqState :=
  match role with
  | .server => if sessionTerminated then {} else s
  | .target => if 600 ≤ idleSeconds then {} else s

/-- A support statement for reliable transport. -/
structure Support where
  duplicateDetection : Bool
  acknowledgement : Bool
  retransmission : Bool
  deriving DecidableEq, Repr

/-- A UE that implements LPP for the control plane supports all three parts. -/
@[req "REQ-37355-4.3.1-001"]
def controlPlaneUeSupport : Support := ⟨true, true, true⟩

/-! ## The closed system -/

/-- A sender and a receiver linked by two channels. `idx` numbers the message the sender is
working on, `tries` counts its transmissions, `data` holds the indices of the messages in flight
and `acks` the indices being acknowledged, oldest first. `delivered` records the indices the
receiver processed. -/
structure Net where
  idx : Nat := 0
  tries : Nat := 0
  aborted : Bool := false
  data : List Nat := []
  acks : List Nat := []
  rcv : Receiver := {}
  delivered : List Nat := []
  deriving Repr

/-- The events of the system. -/
inductive Event where
  | transmit
  | abort
  | loseData (i : Nat)
  | loseAck (i : Nat)
  | duplicateData
  | receiveData (bodyDecodable : Bool)
  | receiveAck
  deriving DecidableEq, Repr

/-- One step of the system; `none` when the event cannot happen. -/
def step (s : Net) : Event → Option Net
  | .transmit =>
    if s.aborted = false ∧ s.tries ≤ maxRetransmissions then
      some { s with data := s.data ++ [s.idx], tries := s.tries + 1 }
    else none
  | .abort =>
    if s.aborted = false ∧ s.tries = maxRetransmissions + 1 then
      some { s with aborted := true }
    else none
  | .loseData i => some { s with data := s.data.eraseIdx i }
  | .loseAck i => some { s with acks := s.acks.eraseIdx i }
  | .duplicateData =>
    match s.data with
    | [] => none
    | k :: rest => some { s with data := k :: k :: rest }
  | .receiveData d =>
    match s.data with
    | [] => none
    | k :: rest =>
      let out := receive s.rcv ⟨some (seqOf k), true, d⟩
      some { s with
        data := rest
        rcv := out.1
        acks := s.acks ++ [k]
        delivered := if out.2.process then s.delivered ++ [k] else s.delivered }
  | .receiveAck =>
    match s.acks with
    | [] => none
    | a :: rest =>
      if s.aborted = false ∧ 0 < s.tries ∧ seqOf a = seqOf s.idx then
        some { s with acks := rest, idx := s.idx + 1, tries := 0 }
      else some { s with acks := rest }

/-- The system as a labelled transition system. -/
@[req "REQ-37355-4.3.4.2-002" "REQ-37355-4.3.4.2-004"]
def protocol : LTS Net Event where
  Init s := s = {}
  Step s e s' := step s e = some s'

/-! ## Invariant -/

/-- What holds in every reachable state. -/
structure Good (s : Net) : Prop where
  tries_le : s.tries ≤ maxRetransmissions + 1
  delivered_eq : s.delivered = List.range s.delivered.length
  last_eq : s.rcv.last =
    if s.delivered.length = 0 then none else some (seqOf (s.delivered.length - 1))
  idx_le : s.idx ≤ s.delivered.length
  le_succ : s.delivered.length ≤ s.idx + 1
  data_sorted : s.data.Pairwise (· ≤ ·)
  data_bounds : ∀ k ∈ s.data, s.delivered.length ≤ k + 1 ∧ k ≤ s.idx
  acks_sorted : s.acks.Pairwise (· ≤ ·)
  acks_bounds : ∀ k ∈ s.acks, s.idx ≤ k + 1 ∧ k < s.delivered.length

theorem good_init : Good {} := by
  constructor <;> simp [maxRetransmissions]

theorem good_step {s s' : Net} {e : Event} (g : Good s) (h : step s e = some s') : Good s' := by
  have hrange := g.delivered_eq
  cases e with
  | transmit =>
    simp only [step] at h
    split at h
    · rename_i hc
      cases h
      exact { g with
        tries_le := Nat.succ_le_succ hc.2
        data_sorted := by
          refine List.pairwise_append.2 ⟨g.data_sorted, by simp, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          exact hb ▸ (g.data_bounds a ha).2
        data_bounds := by
          intro k hk
          rcases List.mem_append.1 hk with hk | hk
          · exact g.data_bounds k hk
          · simp only [List.mem_singleton] at hk
            subst hk
            exact ⟨g.le_succ, Nat.le_refl _⟩ }
    · cases h
  | abort =>
    simp only [step] at h
    split at h
    · cases h
      exact { g with }
    · cases h
  | loseData i =>
    cases h
    exact { g with
      data_sorted := g.data_sorted.sublist (List.eraseIdx_sublist ..)
      data_bounds := fun k hk => g.data_bounds k ((List.eraseIdx_sublist ..).subset hk) }
  | loseAck i =>
    cases h
    exact { g with
      acks_sorted := g.acks_sorted.sublist (List.eraseIdx_sublist ..)
      acks_bounds := fun k hk => g.acks_bounds k ((List.eraseIdx_sublist ..).subset hk) }
  | duplicateData =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i k rest hd
      cases h
      have hs := g.data_sorted
      have hb := g.data_bounds
      rw [hd] at hs hb
      exact { g with
        data_sorted := by
          refine List.pairwise_cons.2 ⟨fun a ha => ?_, hs⟩
          rcases List.mem_cons.1 ha with ha | ha
          · exact ha ▸ Nat.le_refl _
          · exact (List.pairwise_cons.1 hs).1 a ha
        data_bounds := by
          intro a ha
          rcases List.mem_cons.1 ha with ha | ha
          · exact ha ▸ hb k List.mem_cons_self
          · exact hb a ha }
  | receiveData d =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i k rest hd
      cases h
      have hs := g.data_sorted
      have hb := g.data_bounds
      rw [hd] at hs hb
      obtain ⟨hk1, hk2⟩ := hb k List.mem_cons_self
      have hrest := List.pairwise_cons.1 hs
      have h1 := g.idx_le
      have h2 := g.le_succ
      by_cases hdup : k + 1 = s.delivered.length
      · -- a copy of the message already processed
        have hlast : s.rcv.last = some (seqOf k) := by
          rw [g.last_eq, ite_eq_right (by omega)]
          congr 2
          omega
        have hrcv : s.rcv = ⟨some (seqOf k)⟩ := congrArg Receiver.mk hlast
        have hr : receive s.rcv ⟨some (seqOf k), true, d⟩ =
            (s.rcv, ⟨some (seqOf k), false⟩) := by
          rw [hrcv]
          simp [receive]
        simp only [hr, Bool.false_eq_true, ite_false]
        exact { g with
          data_sorted := hrest.2
          data_bounds := fun a ha => hb a (List.mem_cons_of_mem _ ha)
          acks_sorted := by
            refine List.pairwise_append.2 ⟨g.acks_sorted, by simp, fun a ha b hb' => ?_⟩
            simp only [List.mem_singleton] at hb'
            have := (g.acks_bounds a ha).2
            omega
          acks_bounds := by
            intro a ha
            rcases List.mem_append.1 ha with ha | ha
            · exact g.acks_bounds a ha
            · simp only [List.mem_singleton] at ha
              show s.idx ≤ a + 1 ∧ a < s.delivered.length
              exact ⟨by omega, by omega⟩ }
      · -- the next message
        have hk : k = s.delivered.length := by omega
        have hfresh : (some (seqOf k) == s.rcv.last) = false := by
          rw [g.last_eq]
          split
          · rfl
          · have : seqOf (s.delivered.length - 1) ≠ seqOf k :=
              seqOf_window (by omega) (by omega)
            simpa using this.symm
        have hp : (receive s.rcv ⟨some (seqOf k), true, d⟩).2.process = true := by
          simp only [receive, Option.isSome_some, Bool.true_and, hfresh, Bool.not_false]
        have hl : (receive s.rcv ⟨some (seqOf k), true, d⟩).1 = ⟨some (seqOf k)⟩ := rfl
        simp only [hp, hl, ite_true]
        have hlen : (s.delivered ++ [k]).length = k + 1 := by simp [hk]
        refine ⟨g.tries_le, ?_, ?_, ?_, ?_, hrest.2, ?_, ?_, ?_⟩
        · show s.delivered ++ [k] = List.range (s.delivered ++ [k]).length
          rw [hlen, List.range_succ, hk, ← hrange]
        · show some (seqOf k) =
            if (s.delivered ++ [k]).length = 0 then none
            else some (seqOf ((s.delivered ++ [k]).length - 1))
          simp [hlen]
        · show s.idx ≤ (s.delivered ++ [k]).length
          omega
        · show (s.delivered ++ [k]).length ≤ s.idx + 1
          omega
        · intro a ha
          show (s.delivered ++ [k]).length ≤ a + 1 ∧ a ≤ s.idx
          have := hrest.1 a ha
          exact ⟨by omega, (hb a (List.mem_cons_of_mem _ ha)).2⟩
        · refine List.pairwise_append.2 ⟨g.acks_sorted, by simp, fun a ha b hb' => ?_⟩
          simp only [List.mem_singleton] at hb'
          have := (g.acks_bounds a ha).2
          omega
        · intro a ha
          show s.idx ≤ a + 1 ∧ a < (s.delivered ++ [k]).length
          rcases List.mem_append.1 ha with ha | ha
          · have := g.acks_bounds a ha
            omega
          · simp only [List.mem_singleton] at ha
            omega
  | receiveAck =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i a rest ha
      have hs := g.acks_sorted
      have hb := g.acks_bounds
      rw [ha] at hs hb
      have hrest := List.pairwise_cons.1 hs
      split at h
      · rename_i hc
        cases h
        obtain ⟨ha1, ha2⟩ := hb a List.mem_cons_self
        have h1 := g.idx_le
        have h2 := g.le_succ
        have hai : a = s.idx := by
          rcases Nat.lt_trichotomy a s.idx with hlt | heq | hgt
          · exact absurd hc.2.2 (seqOf_window hlt (by omega))
          · exact heq
          · omega
        exact { g with
          tries_le := Nat.zero_le _
          idx_le := show s.idx + 1 ≤ s.delivered.length by omega
          le_succ := show s.delivered.length ≤ s.idx + 1 + 1 by omega
          data_bounds := fun k hk =>
            ⟨(g.data_bounds k hk).1, Nat.le_succ_of_le (g.data_bounds k hk).2⟩
          acks_sorted := hrest.2
          acks_bounds := by
            intro b hb'
            have := hrest.1 b hb'
            exact ⟨show s.idx + 1 ≤ b + 1 by omega, (hb b (List.mem_cons_of_mem _ hb')).2⟩ }
      · cases h
        exact { g with
          acks_sorted := hrest.2
          acks_bounds := fun b hb' => hb b (List.mem_cons_of_mem _ hb') }

theorem good_inductive : protocol.Inductive Good where
  init s h := by
    cases h
    exact good_init
  step _ _ _ g h := good_step g h

/-- The receiver processes the messages in order, each exactly once, whatever is lost or
duplicated on the way. -/
@[req "REQ-37355-4.3.2-004" "REQ-37355-4.3.4.2-002"]
theorem delivered_in_order {s : Net} (h : protocol.Reachable s) :
    s.delivered = List.range s.delivered.length ∧ s.delivered.Nodup := by
  have g := good_inductive.reachable h
  refine ⟨g.delivered_eq, ?_⟩
  rw [g.delivered_eq]
  exact List.nodup_range

/-- A message that the sender has moved past was processed by the receiver. -/
@[req "REQ-37355-4.3.3.2-001" "REQ-37355-4.3.3.2-002"]
theorem confirmed_delivered {s : Net} (h : protocol.Reachable s) {j : Nat} (hj : j < s.idx) :
    j ∈ s.delivered := by
  have g := good_inductive.reachable h
  rw [g.delivered_eq, List.mem_range]
  exact Nat.lt_of_lt_of_le hj g.idx_le

/-- A message is transmitted at most four times: once and three retransmissions. -/
@[req "REQ-37355-4.3.4.2-004" "REQ-37355-4.3.4.2-005"]
theorem transmissions_bounded {s : Net} (h : protocol.Reachable s) : s.tries ≤ 4 :=
  (good_inductive.reachable h).tries_le

/-- After the third retransmission without acknowledgement the sender can only give up, and a
sender that gave up never transmits again. -/
@[req "REQ-37355-4.3.4.2-005"]
theorem abort_is_final {s s' : Net} {e : Event} (ha : s.aborted = true)
    (h : step s e = some s') :
    s'.aborted = true ∧ s'.idx = s.idx ∧ s'.tries = s.tries ∧ e ≠ .transmit := by
  cases e with
  | transmit => simp [step, ha] at h
  | abort => simp [step, ha] at h
  | loseData i => cases h; exact ⟨ha, rfl, rfl, by simp⟩
  | loseAck i => cases h; exact ⟨ha, rfl, rfl, by simp⟩
  | duplicateData =>
    simp only [step] at h
    split at h
    · cases h
    · cases h
      exact ⟨ha, rfl, rfl, by simp⟩
  | receiveData d =>
    simp only [step] at h
    split at h
    · cases h
    · cases h
      exact ⟨ha, rfl, rfl, by simp⟩
  | receiveAck =>
    simp only [step] at h
    split at h
    · cases h
    · rw [ite_eq_right (by simp [ha])] at h
      cases h
      exact ⟨ha, rfl, rfl, by simp⟩

/-- Runs the system on a list of events. -/
def run : Net → List Event → Option Net
  | s, [] => some s
  | s, e :: l => (step s e).bind (run · l)

-- A lost message is retransmitted and then processed once, a lost acknowledgement leads to a
-- duplicate that is discarded but acknowledged again.
#guard (run {} [.transmit, .loseData 0, .transmit, .receiveData true, .loseAck 0, .transmit,
  .receiveData true, .receiveAck, .transmit, .receiveData true, .receiveAck]).map
    (fun s => (s.idx, s.delivered)) == some (2, [0, 1])
-- After three retransmissions without acknowledgement the sender aborts.
#guard (run {} [.transmit, .transmit, .transmit, .transmit, .abort]).map (·.aborted) == some true
#guard (run {} [.transmit, .transmit, .transmit, .transmit, .transmit]).isNone

end FiveGLean.TS37355.Transport
