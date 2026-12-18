/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.UeContextAcc
import FiveGLean.TS38413.Composition.Setup

/-!
# The interface precondition of the UE context group: a gate on the NG interface phase

The procedures of clause 8.3 are UE-associated: they presuppose a working NG interface (NG Setup
done, clause 8.7.1). `Gated m free` wraps a machine of the group with the phase of the interface
instance, the type `Iface.NgPhase` of `Iface/Types.lean`:

* the phase is an input of the wrapper (`GEnv.phase`), driven by the node that runs the NG Setup
  procedure (`Iface.gnb` or `Iface.amf`);
* a message, or an environment input that is not `free` (a clock tick is free), reaches the group
  machine only when the phase is `.up`; otherwise it is dropped and nothing is sent (the interface
  machine owns the reaction to a message received before NG Setup, see
  `Composition.delivery_before_setup_is_noop`).

`GState.processed` is a ghost record: the phase seen by every input that the group machine
processed. `gated_processed_up` says it only ever contains `.up`; `gated_never_before_setup` says
that no such input was processed before the interface was up for the first time.
-/

namespace FiveGLean.TS38413.Composition.UeCtx

open FiveGLean.ASN1 FiveGLean.Spec FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.UeContext
open FiveGLean.TS38413.Iface (NgPhase)

/-- Environment inputs of a gated machine: a phase change of the interface, or an input of the
wrapped machine. -/
inductive GEnv (E : Type) where
  | phase (p : NgPhase)
  | env (e : E)

/-- State of a gated machine. -/
structure GState (σ : Type) where
  phase : NgPhase := .down
  inner : σ
  /-- The interface was `.up` at some time. -/
  everUp : Bool := false
  /-- Ghost: the phase seen by each input of the wrapped machine that was processed (the inputs
  that are `free` are not recorded). -/
  processed : List NgPhase := []

/-- Wrap a machine of the group with the interface gate. -/
def Gated {σ E O : Type} (m : Machine σ (NgMsg ⊕ E) (NgMsg ⊕ O)) (free : E → Bool) :
    Machine (GState σ) (NgMsg ⊕ GEnv E) (NgMsg ⊕ O) where
  init := { inner := m.init }
  step g
    | .inl x =>
      if g.phase == .up then
        let r := m.step g.inner (.inl x)
        ({ g with inner := r.1, processed := g.phase :: g.processed }, r.2)
      else (g, [])
    | .inr (.phase p) => ({ g with phase := p, everUp := g.everUp || p == .up }, [])
    | .inr (.env e) =>
      if free e then
        let r := m.step g.inner (.inr e)
        ({ g with inner := r.1 }, r.2)
      else if g.phase == .up then
        let r := m.step g.inner (.inr e)
        ({ g with inner := r.1, processed := g.phase :: g.processed }, r.2)
      else (g, [])

/-- The clock tick of the NG-RAN node is the only free input. -/
def gnbFree : GnbEnv → Bool
  | .tick => true
  | _ => false

/-- The gated NG-RAN node. -/
def gatedGnb (cfg : GnbCfg) (ord : ExpiryOrder Tm) :=
  Gated (gnb cfg ord) gnbFree

/-- The gated AMF (no free input). -/
def gatedAmf (ca : Params) :=
  Gated (amf ca) (fun _ => false)

section Gate

variable {σ E O : Type} (m : Machine σ (NgMsg ⊕ E) (NgMsg ⊕ O)) (free : E → Bool)

/-- A message received while the interface is not `.up` changes nothing and sends nothing. -/
theorem gated_msg_dropped (g : GState σ) (x : NgMsg) (h : g.phase ≠ .up) :
    (Gated m free).step g (.inl x) = (g, []) := by
  simp [Gated, h]

/-- An input that is not free is dropped while the interface is not `.up`. -/
theorem gated_env_dropped (g : GState σ) (e : E) (hf : free e = false) (h : g.phase ≠ .up) :
    (Gated m free).step g (.inr (.env e)) = (g, []) := by
  simp [Gated, h, hf]

/-- Every input processed by the wrapped machine was processed with the interface `.up`. -/
theorem gated_processed_stable :
    (Gated m free).Stable (fun g => ∀ p ∈ g.processed, p = .up) := by
  intro g i hg
  cases i with
  | inl x =>
    simp only [Gated]
    split
    · rename_i h
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simpa using h
      · exact hg p hp
    · exact hg
  | inr e =>
    cases e with
    | phase p => exact hg
    | env e =>
      simp only [Gated]
      split
      · exact hg
      · split
        · rename_i _ h
          intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · simpa using h
          · exact hg p hp
        · exact hg

/-- If the interface was never `.up`, nothing was processed. -/
theorem gated_never_up_stable :
    (Gated m free).Stable (fun g => g.everUp = false → g.phase ≠ .up ∧ g.processed = []) := by
  intro g i hg
  cases i with
  | inl x =>
    simp only [Gated]
    split
    · rename_i h
      intro he
      have := hg he
      simp at h
      exact absurd h this.1
    · exact hg
  | inr e =>
    cases e with
    | phase p =>
      simp only [Gated]
      intro he
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
      refine ⟨he.2, (hg he.1).2⟩
    | env e =>
      simp only [Gated]
      split
      · exact hg
      · split
        · rename_i _ h
          intro he
          have := hg he
          simp at h
          exact absurd h this.1
        · exact hg

end Gate

/-- Gated machines never process a request before the interface is up: along every run, every
input processed by the wrapped machine saw the phase `.up`. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gated_processed_up {σ E O : Type} (m : Machine σ (NgMsg ⊕ E) (NgMsg ⊕ O)) (free : E → Bool)
    (is : List (NgMsg ⊕ GEnv E)) :
    ∀ p ∈ ((Gated m free).run (Gated m free).init is).1.processed, p = .up :=
  Machine.invariant (P := fun g : GState σ => ∀ p ∈ g.processed, p = NgPhase.up) (by simp [Gated])
    (gated_processed_stable m free) is

/-- Before the interface was up for the first time, no input was processed and the wrapped machine
is in its initial state. -/
theorem gated_never_before_setup {σ E O : Type} (m : Machine σ (NgMsg ⊕ E) (NgMsg ⊕ O))
    (free : E → Bool) (is : List (NgMsg ⊕ GEnv E)) :
    ((Gated m free).run (Gated m free).init is).1.everUp = false →
      ((Gated m free).run (Gated m free).init is).1.processed = [] :=
  fun h => (Machine.invariant (P := fun g : GState σ => g.everUp = false → g.phase ≠ NgPhase.up ∧ g.processed = [])
    (by simp [Gated]) (gated_never_up_stable m free) is h).2

/-- The gated node machines of the group. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gated_gnb_processed_up (cfg : GnbCfg) (ord : ExpiryOrder Tm)
    (is : List (NgMsg ⊕ GEnv GnbEnv)) :
    ∀ p ∈ ((gatedGnb cfg ord).run (gatedGnb cfg ord).init is).1.processed, p = .up :=
  gated_processed_up _ _ is

@[req "REQ-38413-8.7.1.1-001"]
theorem gated_amf_processed_up (ca : Params) (is : List (NgMsg ⊕ GEnv AmfEnv)) :
    ∀ p ∈ ((gatedAmf ca).run (gatedAmf ca).init is).1.processed, p = .up :=
  gated_processed_up _ _ is

/-- The gated NG-RAN node and AMF connected by two channels. -/
def gatedLink (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm) (ca : Params) :=
  Machine.connect kind (gatedGnb cg ord) (gatedAmf ca)

/-- Over every schedule of the connected gated machines (environment inputs including phase
changes, deliveries, losses), every request or other input processed by either UE context machine
was processed with the interface phase `.up`. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gated_link_processed_up (kind : LinkKind) (cg : GnbCfg) (ord : ExpiryOrder Tm)
    (ca : Params) (is : List (NetInput (GEnv GnbEnv) (GEnv AmfEnv))) :
    let n := ((gatedLink kind cg ord ca).run (gatedLink kind cg ord ca).init is).1
    (∀ p ∈ n.a.processed, p = .up) ∧ (∀ p ∈ n.b.processed, p = .up) := by
  have hA := gated_processed_stable (gnb cg ord) gnbFree
  have hB := gated_processed_stable (amf ca) (fun _ => false)
  refine Machine.invariant (m := gatedLink kind cg ord ca)
    (P := fun n => (∀ p ∈ n.a.processed, p = .up) ∧ (∀ p ∈ n.b.processed, p = .up))
    (by simp [gatedLink, Machine.connect, gatedGnb, gatedAmf, Gated]) ?_ is
  intro n i hn
  cases i with
  | envA e => exact ⟨hA _ _ hn.1, hn.2⟩
  | envB e => exact ⟨hn.1, hB _ _ hn.2⟩
  | deliverAB =>
    simp only [gatedLink, Machine.connect]
    cases hab : n.ab with
    | nil => simpa [hab] using hn
    | cons x rest => exact ⟨hn.1, hB _ _ hn.2⟩
  | deliverBA =>
    simp only [gatedLink, Machine.connect]
    cases hba : n.ba with
    | nil => simpa [hba] using hn
    | cons x rest => exact ⟨hA _ _ hn.1, hn.2⟩
  | loseAB =>
    simp only [gatedLink, Machine.connect]
    cases kind <;> simpa using hn
  | loseBA =>
    simp only [gatedLink, Machine.connect]
    cases kind <;> simpa using hn

/-- The phase fed to a gate is the phase of an interface node: when the gate of the NG-RAN node
tracks the phase of the NG-RAN node of the Iface composition, a gate that is `.up` has seen an
NG SETUP RESPONSE delivered to the node, accepted by an AMF that received the NG SETUP REQUEST. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gate_up_needs_ng_setup (kind : LinkKind) (cg : Iface.GnbCfg) (ca : Iface.AmfCfg)
    {n : NgNet} (hn : (Iface.link kind cg ca).toLTS.Reachable n) {σ : Type} (g : GState σ)
    (hsync : g.phase = n.a.phase) (hup : g.phase = .up) :
    (∃ r ∈ n.recvBA, IsSetupResp r) ∧ (∃ o ∈ n.sentBA, IsSetupResp o) ∧
      ∃ q ∈ n.sentAB, IsSetupReq q :=
  gnb_up_needs_setup kind cg ca hn (hsync ▸ hup)

end FiveGLean.TS38413.Composition.UeCtx
