/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS

/-!
# Composition of machines

* `Machine.par`: asynchronous (interleaving) product. Each input is addressed to
  one of the two machines.
* `Machine.sync`: synchronous product. Both machines react to the same input.
* `Machine.cascade`: serial composition. The outputs of the first machine are
  the inputs of the second (for example a protocol layer feeding the layer
  below it).
* `Machine.connect`: two peers (a UE and a network function, two RAN nodes)
  connected by a pair of FIFO channels, one per direction, which are reliable
  or lossy. The scheduling of the system (which peer acts, when a message in
  flight is delivered or lost) is chosen by the input sequence, so a property
  proved for every input sequence holds for every schedule and every loss
  pattern.
-/

namespace FiveGLean.Core

namespace Machine

variable {σ₁ σ₂ ι ι₁ ι₂ ο₁ ο₂ : Type}

/-- Asynchronous product: each input is consumed by exactly one machine. -/
def par (m₁ : Machine σ₁ ι₁ ο₁) (m₂ : Machine σ₂ ι₂ ο₂) :
    Machine (σ₁ × σ₂) (ι₁ ⊕ ι₂) (ο₁ ⊕ ο₂) where
  init := (m₁.init, m₂.init)
  step s
    | .inl i => let r := m₁.step s.1 i; ((r.1, s.2), r.2.map .inl)
    | .inr i => let r := m₂.step s.2 i; ((s.1, r.1), r.2.map .inr)

/-- Synchronous product: both machines consume every input; the outputs of the
first machine come before those of the second. -/
def sync (m₁ : Machine σ₁ ι ο₁) (m₂ : Machine σ₂ ι ο₂) : Machine (σ₁ × σ₂) ι (ο₁ ⊕ ο₂) where
  init := (m₁.init, m₂.init)
  step s i :=
    let r₁ := m₁.step s.1 i
    let r₂ := m₂.step s.2 i
    ((r₁.1, r₂.1), r₁.2.map .inl ++ r₂.2.map .inr)

/-- Serial composition: every output of `m₁` is fed, in order, to `m₂`. -/
def cascade (m₁ : Machine σ₁ ι₁ ο₁) (m₂ : Machine σ₂ ο₁ ο₂) : Machine (σ₁ × σ₂) ι₁ ο₂ where
  init := (m₁.init, m₂.init)
  step s i :=
    let r₁ := m₁.step s.1 i
    let r₂ := m₂.run s.2 r₁.2
    ((r₁.1, r₂.1), r₂.2)

/-- Running a cascade is running the first machine, then the second machine on
all the outputs of the first. -/
theorem cascade_run (m₁ : Machine σ₁ ι₁ ο₁) (m₂ : Machine σ₂ ο₁ ο₂) (s : σ₁ × σ₂)
    (is : List ι₁) :
    (m₁.cascade m₂).run s is =
      (((m₁.run s.1 is).1, (m₂.run s.2 (m₁.run s.1 is).2).1),
        (m₂.run s.2 (m₁.run s.1 is).2).2) := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [run_cons, ih]
    simp only [cascade, run_cons (m := m₁), run_append]

/-- Invariants of the components give an invariant of the asynchronous
product. -/
theorem par_stable {m₁ : Machine σ₁ ι₁ ο₁} {m₂ : Machine σ₂ ι₂ ο₂} {P₁ : σ₁ → Prop}
    {P₂ : σ₂ → Prop} (h₁ : m₁.Stable P₁) (h₂ : m₂.Stable P₂) :
    (m₁.par m₂).Stable (fun s => P₁ s.1 ∧ P₂ s.2) := by
  rintro ⟨s₁, s₂⟩ (i | i) ⟨hs₁, hs₂⟩
  · exact ⟨h₁ s₁ i hs₁, hs₂⟩
  · exact ⟨hs₁, h₂ s₂ i hs₂⟩

/-- Invariants of the components give an invariant of the synchronous
product. -/
theorem sync_stable {m₁ : Machine σ₁ ι ο₁} {m₂ : Machine σ₂ ι ο₂} {P₁ : σ₁ → Prop}
    {P₂ : σ₂ → Prop} (h₁ : m₁.Stable P₁) (h₂ : m₂.Stable P₂) :
    (m₁.sync m₂).Stable (fun s => P₁ s.1 ∧ P₂ s.2) := by
  rintro ⟨s₁, s₂⟩ i ⟨hs₁, hs₂⟩
  exact ⟨h₁ s₁ i hs₁, h₂ s₂ i hs₂⟩

end Machine

/-! ## Two peers over FIFO channels -/

/-- Reliability of the channels of a link. -/
inductive LinkKind where
  /-- No message is lost: a message leaves the channel only by being delivered,
  in the order sent. (Liveness, i.e. that delivery eventually happens, is a
  property of the schedule and is not assumed.) -/
  | reliable
  /-- Messages may additionally be lost (never reordered or duplicated). -/
  | lossy
  deriving Repr, DecidableEq

/-- The state of two connected peers: their states, the messages in flight in
each direction (oldest first), and the logs of all messages sent and delivered
in each direction. The logs are observation variables: they do not influence
the behaviour and serve to state channel properties. -/
structure Net (σa σb mab mba : Type) where
  a : σa
  b : σb
  /-- In flight from `a` to `b`. -/
  ab : List mab
  /-- In flight from `b` to `a`. -/
  ba : List mba
  sentAB : List mab
  recvAB : List mab
  sentBA : List mba
  recvBA : List mba

/-- A scheduling step of two connected peers. -/
inductive NetInput (ιa ιb : Type) where
  /-- An input from the environment of peer `a` (user action, tick, ...). -/
  | envA (i : ιa)
  /-- An input from the environment of peer `b`. -/
  | envB (i : ιb)
  /-- Deliver the oldest message in flight from `a` to `b`. -/
  | deliverAB
  /-- Deliver the oldest message in flight from `b` to `a`. -/
  | deliverBA
  /-- Lose the oldest message in flight from `a` to `b` (lossy links only). -/
  | loseAB
  /-- Lose the oldest message in flight from `b` to `a` (lossy links only). -/
  | loseBA
  deriving Repr, DecidableEq

/-- Messages to the peer among the outputs of a peer. -/
def peerMsgs {m ο : Type} (os : List (m ⊕ ο)) : List m :=
  os.filterMap fun | .inl x => some x | .inr _ => none

/-- Outputs to the environment among the outputs of a peer. -/
def envOuts {m ο : Type} (os : List (m ⊕ ο)) : List ο :=
  os.filterMap fun | .inl _ => none | .inr o => some o

namespace Machine

variable {σa σb ιa ιb οa οb mab mba : Type}

/-- Connect two peers. Peer `a` receives messages from `b` (`.inl`) and inputs
from its environment (`.inr`), and emits messages to `b` (`.inl`) and outputs
to its environment (`.inr`); symmetrically for `b`. Messages emitted by a peer
are appended to the channel towards the other peer. Losing a message on a
reliable link has no effect. Delivering from an empty channel has no effect.

Losing only the oldest message in flight is not a restriction: together with
the free choice of when to deliver, it can drop any subset of the messages sent
while delivering the others in order. Reordering, duplication and capacity
limits are not modelled by `connect`; a model that needs them composes the
peers with an explicit channel machine. The two peers have independent clocks:
the ticks of each are inputs from its environment, so every relative timing is
covered. -/
def connect (kind : LinkKind) (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) :
    Machine (Net σa σb mab mba) (NetInput ιa ιb) (οa ⊕ οb) where
  init := ⟨A.init, B.init, [], [], [], [], [], []⟩
  step n
    | .envA i =>
      let r := A.step n.a (.inr i)
      ({ n with a := r.1, ab := n.ab ++ peerMsgs r.2, sentAB := n.sentAB ++ peerMsgs r.2 },
        (envOuts r.2).map .inl)
    | .envB i =>
      let r := B.step n.b (.inr i)
      ({ n with b := r.1, ba := n.ba ++ peerMsgs r.2, sentBA := n.sentBA ++ peerMsgs r.2 },
        (envOuts r.2).map .inr)
    | .deliverAB =>
      match n.ab with
      | [] => (n, [])
      | x :: rest =>
        let r := B.step n.b (.inl x)
        ({ n with b := r.1, ab := rest, recvAB := n.recvAB ++ [x],
                  ba := n.ba ++ peerMsgs r.2, sentBA := n.sentBA ++ peerMsgs r.2 },
          (envOuts r.2).map .inr)
    | .deliverBA =>
      match n.ba with
      | [] => (n, [])
      | x :: rest =>
        let r := A.step n.a (.inl x)
        ({ n with a := r.1, ba := rest, recvBA := n.recvBA ++ [x],
                  ab := n.ab ++ peerMsgs r.2, sentAB := n.sentAB ++ peerMsgs r.2 },
          (envOuts r.2).map .inl)
    | .loseAB =>
      match kind with
      | .reliable => (n, [])
      | .lossy => ({ n with ab := n.ab.drop 1 }, [])
    | .loseBA =>
      match kind with
      | .reliable => (n, [])
      | .lossy => ({ n with ba := n.ba.drop 1 }, [])

/-- Channel invariant of a reliable link: every message sent has been delivered
or is still in flight, in the order it was sent (no loss, no reordering, no
duplication). -/
def ReliableInv (n : Net σa σb mab mba) : Prop :=
  n.recvAB ++ n.ab = n.sentAB ∧ n.recvBA ++ n.ba = n.sentBA

/-- Channel invariant of a lossy link: the messages delivered followed by those
still in flight form a subsequence of the messages sent (losses only, no
reordering, no duplication). -/
def LossyInv (n : Net σa σb mab mba) : Prop :=
  (n.recvAB ++ n.ab).Sublist n.sentAB ∧ (n.recvBA ++ n.ba).Sublist n.sentBA

theorem reliableInv_stable (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) :
    (connect .reliable A B).Stable ReliableInv := by
  rintro n i ⟨h₁, h₂⟩
  cases i with
  | envA i => exact ⟨by simp [connect, ← h₁], h₂⟩
  | envB i => exact ⟨h₁, by simp [connect, ← h₂]⟩
  | deliverAB =>
    simp only [connect]
    cases hab : n.ab with
    | nil => exact ⟨h₁, h₂⟩
    | cons x rest =>
      rw [hab] at h₁
      exact ⟨by simp [← h₁], by simp [← h₂]⟩
  | deliverBA =>
    simp only [connect]
    cases hba : n.ba with
    | nil => exact ⟨h₁, h₂⟩
    | cons x rest =>
      rw [hba] at h₂
      exact ⟨by simp [← h₁], by simp [← h₂]⟩
  | loseAB => exact ⟨h₁, h₂⟩
  | loseBA => exact ⟨h₁, h₂⟩

theorem lossyInv_stable (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) :
    (connect .lossy A B).Stable LossyInv := by
  rintro n i ⟨h₁, h₂⟩
  cases i with
  | envA i =>
    refine ⟨?_, h₂⟩
    simp only [connect, ← List.append_assoc]
    exact h₁.append (List.Sublist.refl _)
  | envB i =>
    refine ⟨h₁, ?_⟩
    simp only [connect, ← List.append_assoc]
    exact h₂.append (List.Sublist.refl _)
  | deliverAB =>
    simp only [connect]
    cases hab : n.ab with
    | nil => exact ⟨h₁, h₂⟩
    | cons x rest =>
      rw [hab] at h₁
      refine ⟨by simpa using h₁, ?_⟩
      simp only [← List.append_assoc]
      exact h₂.append (List.Sublist.refl _)
  | deliverBA =>
    simp only [connect]
    cases hba : n.ba with
    | nil => exact ⟨h₁, h₂⟩
    | cons x rest =>
      rw [hba] at h₂
      refine ⟨?_, by simpa using h₂⟩
      simp only [← List.append_assoc]
      exact h₁.append (List.Sublist.refl _)
  | loseAB =>
    refine ⟨?_, h₂⟩
    simp only [connect]
    exact ((List.Sublist.refl _).append (List.drop_sublist 1 _)).trans h₁
  | loseBA =>
    refine ⟨h₁, ?_⟩
    simp only [connect]
    exact ((List.Sublist.refl _).append (List.drop_sublist 1 _)).trans h₂

/-- On a reliable link, after any schedule, the messages received by each peer
are a prefix of the messages sent to it, in order. -/
theorem reliable_recv_prefix (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (is : List (NetInput ιa ιb)) :
    let n := ((connect .reliable A B).run (connect .reliable A B).init is).1
    n.recvAB <+: n.sentAB ∧ n.recvBA <+: n.sentBA := by
  have h := invariant (P := ReliableInv) ⟨rfl, rfl⟩ (reliableInv_stable A B) is
  exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩

/-- On a lossy link, after any schedule, the messages received by each peer
form a subsequence of the messages sent to it. -/
theorem lossy_recv_sublist (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa))
    (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb)) (is : List (NetInput ιa ιb)) :
    let n := ((connect .lossy A B).run (connect .lossy A B).init is).1
    n.recvAB.Sublist n.sentAB ∧ n.recvBA.Sublist n.sentBA := by
  have h := invariant (P := LossyInv) ⟨List.Sublist.refl _, List.Sublist.refl _⟩
    (lossyInv_stable A B) is
  exact ⟨(List.sublist_append_left _ _).trans h.1, (List.sublist_append_left _ _).trans h.2⟩

end Machine

end FiveGLean.Core
