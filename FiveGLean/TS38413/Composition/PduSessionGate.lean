/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.PduSession
import FiveGLean.TS38413.Iface.Types

/-!
# The interface precondition of the PDU session group: the gate

Clause 8.2 procedures are UE-associated procedures of the NG interface: they exist only after the
NG Setup (clause 8.7.1) made the interface `up`. The PDU session machines of `PduSession/` model
one UE-associated logical connection and know nothing about the interface phase. The *gate*
`gate m` is a wrapper of any such machine `m` that

* keeps the interface phase (`Iface.NgPhase`, the type of the NG interface machines of
  `Iface/Types.lean`), set by the input `GateIn.phase`;
* hands a received NGAP message to the inner machine only when the phase is `.up`; otherwise it
  refuses the message (`GateOut.refused`), the inner state is unchanged and nothing is sent;
* records every message handed to the inner machine together with the phase at that time
  (`GateSt.log`, an observation variable that does not influence the behaviour).

`gate_log_up` and `gated_net_log_up`: in every reachable state of a gated machine, and of the two
gated machines connected by `Machine.connect` (every link kind, every schedule, every sequence of
phase changes), every message processed (in particular every request) was received when the phase
was `.up`. `gate_inner_reachable`: the gate only restricts: the state of the inner machine is always
a reachable state of the ungated machine, so every invariant of the group holds for the gated
machines. `PduSessionJoint.lean` replaces the phase input by the phase of the NG interface machines.
-/

namespace FiveGLean.TS38413.Composition.Pdu

open FiveGLean.Core FiveGLean.TS38413.PduSession

/-- Non-message inputs of a gated machine: an input of the inner machine, or a change of the
interface phase. -/
inductive GateIn (ι : Type) where
  | env (i : ι)
  | phase (p : Iface.NgPhase)

/-- Outputs of a gated machine: an output of the inner machine, or the report that a message was
refused because the interface is not `up`. -/
inductive GateOut (ο : Type) where
  | inner (o : ο)
  | refused (ep : EP) (kind : MsgKind)

/-- State of a gated machine. -/
structure GateSt (σ : Type) where
  phase : Iface.NgPhase := .down
  inner : σ
  /-- The messages handed to the inner machine, with the phase at the time. -/
  log : List (NgMsg × Iface.NgPhase) := []

variable {σ ι ο : Type}

def gateOuts (os : List (NgMsg ⊕ ο)) : List (NgMsg ⊕ GateOut ο) :=
  os.map fun | .inl m => .inl m | .inr o => .inr (.inner o)

def gateStep (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (g : GateSt σ) :
    NgMsg ⊕ GateIn ι → GateSt σ × List (NgMsg ⊕ GateOut ο)
  | .inl x =>
    if g.phase = .up then
      let r := m.step g.inner (.inl x)
      ({ g with inner := r.1, log := g.log ++ [(x, g.phase)] }, gateOuts r.2)
    else (g, [.inr (.refused x.ep x.kind)])
  | .inr (.env i) =>
    let r := m.step g.inner (.inr i)
    ({ g with inner := r.1 }, gateOuts r.2)
  | .inr (.phase p) => ({ g with phase := p }, [])

/-- The gated machine: the inner machine accepts group messages only when the interface phase is
`.up`. The initial phase is `.down` (no NG Setup done). -/
def gate (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) :
    Machine (GateSt σ) (NgMsg ⊕ GateIn ι) (NgMsg ⊕ GateOut ο) where
  init := { inner := m.init }
  step := gateStep m

/-- A message received while the interface is not `up` is refused: the state (inner state, phase,
log) is unchanged and the only effect is the report. -/
theorem gate_refuses (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (g : GateSt σ) (x : NgMsg)
    (h : g.phase ≠ .up) :
    (gate m).step g (.inl x) = (g, [.inr (.refused x.ep x.kind)]) := by
  simp [gate, gateStep, h]

/-- While the interface is `up`, the gate is transparent: the inner machine handles the message. -/
theorem gate_transparent (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (g : GateSt σ) (x : NgMsg)
    (h : g.phase = .up) :
    ((gate m).step g (.inl x)).1.inner = (m.step g.inner (.inl x)).1 ∧
    ((gate m).step g (.inl x)).2 = gateOuts (m.step g.inner (.inl x)).2 := by
  simp [gate, gateStep, h]

/-- Every message of the log was handed to the inner machine while the phase was `.up`. -/
def LogUp (g : GateSt σ) : Prop := ∀ e ∈ g.log, e.2 = .up

theorem gateStep_logUp (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) {g : GateSt σ} (h : LogUp g)
    (i : NgMsg ⊕ GateIn ι) : LogUp (gateStep m g i).1 := by
  rcases i with x | i | p
  · unfold gateStep
    by_cases hp : g.phase = .up
    · simp only [hp, ite_true]
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact h e he
      · simp at he; rw [he]
    · simp only [hp, ite_false]
      exact h
  · exact h
  · exact h

theorem gate_logUp_stable (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) : (gate m).Stable LogUp :=
  fun _g i h => gateStep_logUp m h i

/-- In every state reachable from any sequence of inputs (messages, environment inputs, phase
changes), every message processed by the gated machine was received when the phase was `.up`. In
particular a request is never processed before the NG Setup made the interface `up`. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gate_log_up (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (is : List (NgMsg ⊕ GateIn ι)) :
    ∀ e ∈ ((gate m).run (gate m).init is).1.log, e.2 = .up :=
  Machine.invariant (P := LogUp) (by intro e he; simp [gate] at he) (gate_logUp_stable m) is

theorem gateStep_inner_reachable (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) {g : GateSt σ}
    (h : m.toLTS.Reachable g.inner) (i : NgMsg ⊕ GateIn ι) :
    m.toLTS.Reachable (gateStep m g i).1.inner := by
  obtain ⟨s₀, tr, h0, hex⟩ := h
  have step : ∀ j : NgMsg ⊕ ι, m.toLTS.Reachable (m.step g.inner j).1 := fun j =>
    ⟨s₀, tr ++ [(j, (m.step g.inner j).2)], h0, hex.append (.cons (by simp [Machine.toLTS]) (.nil _))⟩
  rcases i with x | i | p
  · unfold gateStep
    by_cases hp : g.phase = .up
    · simp only [hp, ite_true]; exact step _
    · simp only [hp, ite_false]; exact ⟨s₀, tr, h0, hex⟩
  · exact step _
  · exact ⟨s₀, tr, h0, hex⟩

/-- The state of the inner machine of a gated machine is a reachable state of the inner machine:
the gate only restricts the behaviour. -/
theorem gate_inner_reachable (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) {g : GateSt σ}
    (hg : (gate m).toLTS.Reachable g) : m.toLTS.Reachable g.inner := by
  have key : (gate m).toLTS.Inductive (fun g => m.toLTS.Reachable g.inner) := by
    refine ⟨?_, ?_⟩
    · intro s hs
      have : s = (gate m).init := hs
      subst this
      exact ⟨m.init, [], rfl, .nil _⟩
    · intro s l s' hs hst
      simp only [Machine.toLTS] at hst
      have e : ((gate m).step s l.1).1 = s' := congrArg Prod.fst hst
      rw [← e]
      exact gateStep_inner_reachable m hs l.1
  exact key.reachable hg

/-! ## Two gated machines connected -/

/-- The gated PDU session machines of one UE-associated logical connection, connected. -/
def glink (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :=
  Machine.connect kind (gate (gnb cg ig)) (gate (amf ca ia))

abbrev GNet := Net (GateSt GnbState) (GateSt AmfState) NgMsg NgMsg

/-- Every message processed by either gated machine was received when its phase was `.up`. -/
def NetLogUp (n : GNet) : Prop := LogUp n.a ∧ LogUp n.b

theorem glink_logUp_step (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) {n n' : GNet}
    (h : NetLogUp n) (hs : StepRel kind (gate (gnb cg ig)) (gate (amf ca ia)) n n') : NetLogUp n' := by
  have ga := gate_logUp_stable (gnb cg ig)
  have gb := gate_logUp_stable (amf ca ia)
  cases hs with
  | envA e => exact ⟨ga _ _ h.1, h.2⟩
  | envB e => exact ⟨h.1, gb _ _ h.2⟩
  | deliverAB x rest hx => exact ⟨h.1, gb _ _ h.2⟩
  | deliverBA x rest hx => exact ⟨ga _ _ h.1, h.2⟩
  | same => exact h
  | loseAB hk => exact h
  | loseBA hk => exact h

theorem glink_logUp_stable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    (glink kind cg ca ig ia).Stable NetLogUp :=
  fun n i h => glink_logUp_step kind cg ca ig ia h
    (stepRel_connect kind (gate (gnb cg ig)) (gate (amf ca ia)) n i)

/-- For every link kind, configuration and schedule (including the phase changes of both nodes), no
request (nor any other group message) is processed by a gated PDU session machine before its
interface phase is `.up`. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gated_net_log_up (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr)
    (is : List (NetInput (GateIn GnbEnv) (GateIn AmfEnv))) :
    let n := ((glink kind cg ca ig ia).run (glink kind cg ca ig ia).init is).1
    (∀ e ∈ n.a.log, e.2 = .up) ∧ (∀ e ∈ n.b.log, e.2 = .up) :=
  Machine.invariant (P := NetLogUp) ⟨by intro e he; simp [glink, Machine.connect, gate] at he,
    by intro e he; simp [glink, Machine.connect, gate] at he⟩ (glink_logUp_stable kind cg ca ig ia) is

end FiveGLean.TS38413.Composition.Pdu
