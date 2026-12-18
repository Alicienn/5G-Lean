/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Compose

/-!
# Two peers over an unordered, duplicating, lossy channel

`Machine.connect` links two peers by FIFO channels that may lose messages. Many lower layers
give weaker guarantees: HARQ processes of MAC deliver RLC PDUs out of order, a retransmitted PDU
may reach the peer twice, and a PDU may be delayed for an arbitrary time. `Machine.connectBag`
models the weakest channel: every message ever sent stays available, and the schedule may
deliver any of them, at any time, any number of times, or never.

* `BagNet`: the states of the two peers and the logs of the messages sent and delivered in
  each direction. The log of sent messages *is* the channel: a message is never removed from
  it.
* `BagInput`: an input from the environment of either peer, or the delivery of the `k`-th
  message ever sent in one direction (`deliverAB k`, `deliverBA k`).
* `Machine.connectBag`: the composed machine. Loss (a message never delivered), duplication
  (delivered twice), reordering and unbounded delay are all choices of the input sequence, so
  a property proved for every input sequence holds for every schedule and every channel
  behaviour.
* `bagInv_stable`, `bag_recv_sent`: every delivered message was sent.

The FIFO lossy link of `Machine.connect` is a special case (deliver the messages in order,
each at most once).
-/

namespace FiveGLean.Core

/-- The state of two peers linked by an unordered channel: their states and the logs of all
messages sent and delivered in each direction. -/
structure BagNet (σa σb mab mba : Type) where
  a : σa
  b : σb
  /-- Every message sent from `a` to `b`, oldest first. Messages are never removed. -/
  sentAB : List mab
  /-- Every message sent from `b` to `a`, oldest first. -/
  sentBA : List mba
  /-- The messages delivered to `b`, in delivery order (observation only). -/
  recvAB : List mab
  /-- The messages delivered to `a`, in delivery order (observation only). -/
  recvBA : List mba

/-- A scheduling step of two peers linked by an unordered channel. -/
inductive BagInput (ιa ιb : Type) where
  /-- An input from the environment of peer `a`. -/
  | envA (i : ιa)
  /-- An input from the environment of peer `b`. -/
  | envB (i : ιb)
  /-- Deliver (a copy of) the `k`-th message ever sent from `a` to `b`. -/
  | deliverAB (k : Nat)
  /-- Deliver (a copy of) the `k`-th message ever sent from `b` to `a`. -/
  | deliverBA (k : Nat)
  deriving Repr, DecidableEq

namespace Machine

variable {σa σb ιa ιb οa οb mab mba : Type}

/-- Connect two peers by an unordered, duplicating, lossy channel. The peers have the same
interface as for `connect`. Delivering an index that was never sent has no effect. -/
def connectBag (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) :
    Machine (BagNet σa σb mab mba) (BagInput ιa ιb) (οa ⊕ οb) where
  init := ⟨A.init, B.init, [], [], [], []⟩
  step n
    | .envA i =>
      let r := A.step n.a (.inr i)
      ({ n with a := r.1, sentAB := n.sentAB ++ peerMsgs r.2 }, (envOuts r.2).map .inl)
    | .envB i =>
      let r := B.step n.b (.inr i)
      ({ n with b := r.1, sentBA := n.sentBA ++ peerMsgs r.2 }, (envOuts r.2).map .inr)
    | .deliverAB k =>
      match n.sentAB[k]? with
      | none => (n, [])
      | some x =>
        let r := B.step n.b (.inl x)
        ({ n with b := r.1, recvAB := n.recvAB ++ [x], sentBA := n.sentBA ++ peerMsgs r.2 },
          (envOuts r.2).map .inr)
    | .deliverBA k =>
      match n.sentBA[k]? with
      | none => (n, [])
      | some x =>
        let r := A.step n.a (.inl x)
        ({ n with a := r.1, recvBA := n.recvBA ++ [x], sentAB := n.sentAB ++ peerMsgs r.2 },
          (envOuts r.2).map .inl)

/-- Channel invariant: every delivered message was sent. -/
def BagInv (n : BagNet σa σb mab mba) : Prop :=
  (∀ x ∈ n.recvAB, x ∈ n.sentAB) ∧ ∀ x ∈ n.recvBA, x ∈ n.sentBA

theorem bagInv_stable (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) : (connectBag A B).Stable BagInv := by
  rintro n i ⟨h₁, h₂⟩
  cases i with
  | envA i =>
    exact ⟨fun x hx => List.mem_append_left _ (h₁ x hx), h₂⟩
  | envB i =>
    exact ⟨h₁, fun x hx => List.mem_append_left _ (h₂ x hx)⟩
  | deliverAB k =>
    simp only [connectBag]
    cases hk : n.sentAB[k]? with
    | none => exact ⟨h₁, h₂⟩
    | some y =>
      refine ⟨?_, fun x hx => List.mem_append_left _ (h₂ x hx)⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h₁ x hx
      · rw [List.mem_singleton.mp hx]; exact List.mem_of_getElem? hk
  | deliverBA k =>
    simp only [connectBag]
    cases hk : n.sentBA[k]? with
    | none => exact ⟨h₁, h₂⟩
    | some y =>
      refine ⟨fun x hx => List.mem_append_left _ (h₁ x hx), ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h₂ x hx
      · rw [List.mem_singleton.mp hx]; exact List.mem_of_getElem? hk

/-- After any schedule, every message delivered by the unordered channel was sent. -/
theorem bag_recv_sent (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (is : List (BagInput ιa ιb)) :
    let n := ((connectBag A B).run (connectBag A B).init is).1
    (∀ x ∈ n.recvAB, x ∈ n.sentAB) ∧ ∀ x ∈ n.recvBA, x ∈ n.sentBA :=
  invariant (P := BagInv) ⟨by simp [connectBag], by simp [connectBag]⟩ (bagInv_stable A B) is

/-- The log of sent messages only grows: it is the channel content, never consumed. -/
theorem connectBag_sent_prefix (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (n : BagNet σa σb mab mba) (i : BagInput ιa ιb) :
    n.sentAB <+: ((connectBag A B).step n i).1.sentAB ∧
      n.sentBA <+: ((connectBag A B).step n i).1.sentBA := by
  cases i with
  | envA i => exact ⟨List.prefix_append _ _, List.prefix_refl _⟩
  | envB i => exact ⟨List.prefix_refl _, List.prefix_append _ _⟩
  | deliverAB k =>
    simp only [connectBag]
    cases n.sentAB[k]? with
    | none => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    | some y => exact ⟨List.prefix_refl _, List.prefix_append _ _⟩
  | deliverBA k =>
    simp only [connectBag]
    cases n.sentBA[k]? with
    | none => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    | some y => exact ⟨List.prefix_append _ _, List.prefix_refl _⟩

end Machine

end FiveGLean.Core
