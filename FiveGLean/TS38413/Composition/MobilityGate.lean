/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.MobilityProps
import FiveGLean.TS38413.Iface.Types

/-!
# The interface precondition of the mobility group

The mobility procedures (clause 8.4) are UE-associated procedures: they presuppose a successful NG
Setup (clause 8.7.1), that is, the interface phase `NgPhase.up`. `gate M` is a machine wrapper that
tracks the phase of the interface (`FiveGLean.TS38413.Iface.NgPhase`, fed by the node of the
interface group, see `GInv.s1` and `AInv.s2` of `Composition/NodeInv`) and forwards an input to the
inner machine `M` only when the phase is `up`; otherwise the input is dropped: no state change and
no output. The theorems show that the gated machines do not process any message, environment input
or tick before the NG Setup: they stay in their initial state and emit nothing.
-/

namespace FiveGLean.TS38413.Composition.Mob

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-- Inputs of a gated machine: a report of the phase of the interface, or an input of the inner
machine. -/
inductive GateIn (ι : Type) where
  | phase (p : Iface.NgPhase)
  | inner (i : ι)

/-- Forward the inputs to `M` only in phase `up`. -/
def gate {σ ι ο : Type} (M : Machine σ ι ο) : Machine (Iface.NgPhase × σ) (GateIn ι) ο where
  init := (.down, M.init)
  step s
    | .phase p => ((p, s.2), [])
    | .inner i =>
      if s.1 = .up then
        let r := M.step s.2 i
        ((s.1, r.1), r.2)
      else (s, [])

/-- A gated peer: the messages and the environment inputs are gated alike. -/
def gatePeer {σ m m' ι ο : Type} (M : Machine σ (m ⊕ ι) (m' ⊕ ο)) :
    Machine (Iface.NgPhase × σ) (m ⊕ GateIn ι) (m' ⊕ ο) :=
  (gate M).comap fun
    | .inl x => .inner (.inl x)
    | .inr (.phase p) => .phase p
    | .inr (.inner i) => .inner (.inr i)

/-- Outside phase `up`, an input of the inner machine is dropped. -/
theorem gate_drops {σ ι ο : Type} (M : Machine σ ι ο) (s : Iface.NgPhase × σ) (i : ι)
    (h : s.1 ≠ .up) : (gate M).step s (.inner i) = (s, []) := by
  simp [gate, h]

/-- The inner machine moves, or emits, only in phase `up`. -/
theorem gate_processed {σ ι ο : Type} (M : Machine σ ι ο) (s : Iface.NgPhase × σ) (i : ι)
    (h : (gate M).step s (.inner i) ≠ (s, [])) : s.1 = .up := by
  by_cases hn : s.1 = .up
  · exact hn
  · exact absurd (gate_drops M s i hn) h

/-- A phase report never moves the inner machine and never emits. -/
theorem gate_phase {σ ι ο : Type} (M : Machine σ ι ο) (s : Iface.NgPhase × σ) (p : Iface.NgPhase) :
    (gate M).step s (.phase p) = ((p, s.2), []) := rfl

/-- Before the interface was ever reported `up`, the gated machine is in its initial state, and has
emitted nothing. -/
theorem gate_before_up {σ ι ο : Type} (M : Machine σ ι ο) (is : List (GateIn ι))
    (hno : ∀ i ∈ is, i ≠ .phase .up) :
    ∀ s : Iface.NgPhase × σ, s.1 ≠ .up → s.2 = M.init →
      ((gate M).run s is).1.2 = M.init ∧ ((gate M).run s is).2 = [] := by
  induction is with
  | nil => intro s _ h; exact ⟨h, rfl⟩
  | cons i is ih =>
    intro s hs h
    have hno' : ∀ j ∈ is, j ≠ .phase .up := fun j hj => hno j (List.mem_cons_of_mem _ hj)
    cases i with
    | phase p =>
      have hp : p ≠ .up := fun hp => hno _ (List.mem_cons_self ..) (by rw [hp])
      have := ih hno' (p, s.2) hp h
      simpa [Machine.run, gate] using this
    | inner i =>
      rw [Machine.run, gate_drops M s i hs]
      simpa using ih hno' s hs h

/-- The gated NG-RAN node of the mobility group. -/
def gGated (cfg : Cfg) (A R : Nat) (ord : ExpiryOrder GTimer) := gatePeer (gPeer cfg A R ord)

/-- The gated AMF of the mobility group. -/
def aGated (cfg : Cfg) (A R P : Nat) := gatePeer (amf cfg A R P)

/-- The gated mobility machines connected over a link. -/
def gatedLink (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer) :=
  Machine.connect kind (gGated cg A R ord) (aGated ca A R P)

/-- Scheduling input that reports the phase `up` to one of the two nodes. -/
def reportsUp {ιa ιb : Type} : NetInput (GateIn ιa) (GateIn ιb) → Prop
  | .envA (.phase .up) => True
  | .envB (.phase .up) => True
  | _ => False

/-- The state of the gated machines before the NG Setup: both are in their initial state, in a
phase other than `up`, and nothing was ever sent, delivered or lost. -/
def Pristine {σa σb m m' : Type} (ia : σa) (ib : σb) (n : Net (Iface.NgPhase × σa) (Iface.NgPhase × σb) m m') :
    Prop :=
  n.a.1 ≠ .up ∧ n.a.2 = ia ∧ n.b.1 ≠ .up ∧ n.b.2 = ib ∧ n.ab = [] ∧ n.ba = [] ∧
    n.sentAB = [] ∧ n.recvAB = [] ∧ n.sentBA = [] ∧ n.recvBA = []

/-- The scheduling inputs of the gated machines. -/
abbrev GatedInput := NetInput (GateIn (TInput GnbEnv)) (GateIn AmfEnv)

theorem pristine_step {σa σb m m' ιa ιb οa οb : Type} (kind : LinkKind) (ia : σa) (ib : σb)
    (A : Machine σa (m' ⊕ ιa) (m ⊕ οa)) (B : Machine σb (m ⊕ ιb) (m' ⊕ οb))
    (n : Net (Iface.NgPhase × σa) (Iface.NgPhase × σb) m m') (i : NetInput (GateIn ιa) (GateIn ιb))
    (hn : ¬ reportsUp i) (h : Pristine ia ib n) :
    Pristine ia ib ((Machine.connect kind (gatePeer A) (gatePeer B)).step n i).1 ∧
      ((Machine.connect kind (gatePeer A) (gatePeer B)).step n i).2 = [] := by
  obtain ⟨ha, ha2, hb, hb2, hab, hba, h1, h2, h3, h4⟩ := h
  cases i with
  | envA e =>
    cases e with
    | phase p =>
      have hp : p ≠ .up := fun hp => hn (by rw [hp]; trivial)
      simp [Machine.connect, gatePeer, gate, Machine.comap, Pristine, peerMsgs, envOuts, *]
    | inner e =>
      simp [Machine.connect, gatePeer, gate, Machine.comap, Pristine, peerMsgs, envOuts, ha, *]
  | envB e =>
    cases e with
    | phase p =>
      have hp : p ≠ .up := fun hp => hn (by rw [hp]; trivial)
      simp [Machine.connect, gatePeer, gate, Machine.comap, Pristine, peerMsgs, envOuts, *]
    | inner e =>
      simp [Machine.connect, gatePeer, gate, Machine.comap, Pristine, peerMsgs, envOuts, hb, *]
  | deliverAB => simp [Machine.connect, Pristine, hab, *]
  | deliverBA => simp [Machine.connect, Pristine, hba, *]
  | loseAB => cases kind <;> simp [Machine.connect, Pristine, hab, *]
  | loseBA => cases kind <;> simp [Machine.connect, Pristine, hba, *]

theorem pristine_run {σa σb m m' ιa ιb οa οb : Type} (kind : LinkKind) (ia : σa) (ib : σb)
    (A : Machine σa (m' ⊕ ιa) (m ⊕ οa)) (B : Machine σb (m ⊕ ιb) (m' ⊕ οb))
    (is : List (NetInput (GateIn ιa) (GateIn ιb))) (hno : ∀ i ∈ is, ¬ reportsUp i)
    (n : Net (Iface.NgPhase × σa) (Iface.NgPhase × σb) m m') (h : Pristine ia ib n) :
    Pristine ia ib ((Machine.connect kind (gatePeer A) (gatePeer B)).run n is).1 ∧
      ((Machine.connect kind (gatePeer A) (gatePeer B)).run n is).2 = [] := by
  induction is generalizing n with
  | nil => exact ⟨h, rfl⟩
  | cons i is ih =>
    have hs := pristine_step kind ia ib A B n i (hno i (List.mem_cons_self ..)) h
    have := ih (fun j hj => hno j (List.mem_cons_of_mem _ hj)) _ hs.1
    simp only [Machine.run, hs.2, List.nil_append]
    exact this

/-- **The interface precondition.** For every schedule (reliable or lossy links, environment
inputs, ticks, deliveries, losses) in which neither node is told that the interface is `up`, the
gated mobility machines never process a handover message or any other input: the NG-RAN node (all
three roles: source, target, path switch) and the AMF stay in their initial states, no message is
ever sent, and nothing is output to the environment. -/
theorem gated_mobility_idle (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    (is : List GatedInput) (hno : ∀ i ∈ is, ¬ reportsUp i) :
    Pristine (gPeer cg A R ord).init (amf ca A R P).init
      ((gatedLink kind cg ca A R P ord).run (gatedLink kind cg ca A R P ord).init is).1 ∧
    ((gatedLink kind cg ca A R P ord).run (gatedLink kind cg ca A R P ord).init is).2 = [] :=
  pristine_run kind _ _ (gPeer cg A R ord) (amf ca A R P) is hno _
    ⟨by simp [gatedLink, Machine.connect, gGated, gatePeer, gate, Machine.comap], rfl, by simp [gatedLink, Machine.connect, aGated, gatePeer, gate, Machine.comap], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In particular the source, target and path switch roles of the NG-RAN node are idle, and the AMF
has no handover in progress, before the NG Setup. -/
theorem gated_mobility_roles_idle (kind : LinkKind) (cg ca : Cfg) (A R P : Nat)
    (ord : ExpiryOrder GTimer) (is : List GatedInput) (hno : ∀ i ∈ is, ¬ reportsUp i) :
    let n := ((gatedLink kind cg ca A R P ord).run (gatedLink kind cg ca A R P ord).init is).1
    n.a.2.st.src = .idle ∧ n.a.2.st.tgt = .idle ∧ n.a.2.st.ps = .idle ∧ n.ab = [] ∧ n.ba = [] := by
  intro n
  have h := (gated_mobility_idle kind cg ca A R P ord is hno).1
  obtain ⟨_, h2, _, _, hab, hba, _⟩ := h
  refine ⟨?_, ?_, ?_, hab, hba⟩ <;> rw [h2] <;> rfl

end FiveGLean.TS38413.Composition.Mob
