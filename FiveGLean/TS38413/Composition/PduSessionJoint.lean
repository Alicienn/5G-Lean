/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.PduSessionGate
import FiveGLean.TS38413.Composition.Setup
import FiveGLean.TS38413.Composition.Ids

/-!
# The PDU session group gated by the NG interface machines

`PduSessionGate.lean` gates a PDU session machine with an abstract interface phase that any input
sequence may set. Here the phase of each gated machine is the phase of the corresponding node of the
NG interface (`Iface.link`, clause 8.7.1): the joint machine `joint` runs the connected NG-RAN node
and AMF of the interface (`NetIn` inputs) and the gated PDU session machines (`PNetInput` inputs
lifted to the gate); after every interface step the gates take the phase of their node.

`joint_gated_needs_setup`: for every link kind of each part, every configuration, every pair of UE
NGAP IDs and every interleaving of interface and PDU session inputs, if a gated PDU session machine
has processed a message (in particular a request), then the NG Setup was completed:

* NG-RAN node side: an NG SETUP RESPONSE was delivered to the NG-RAN node;
* AMF side: the AMF received an NG SETUP REQUEST and sent an NG SETUP RESPONSE.

This is `gnb_up_needs_setup` / `amf_up_needs_setup` of `Setup.lean` transported through the gate.
-/

namespace FiveGLean.TS38413.Composition.Pdu

open FiveGLean.Core FiveGLean.TS38413.PduSession

variable {σ σ' ι ι' ο ο' : Type}

/-- The inputs of the gated PDU session machines that are not phase changes. -/
def liftIn : PNetInput → NetInput (GateIn GnbEnv) (GateIn AmfEnv)
  | .envA e => .envA (.env e)
  | .envB e => .envB (.env e)
  | .deliverAB => .deliverAB
  | .deliverBA => .deliverBA
  | .loseAB => .loseAB
  | .loseBA => .loseBA

theorem gateStep_phase_keep (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (g : GateSt σ)
    (i : NgMsg ⊕ ι) : (gateStep m g (i.elim Sum.inl (Sum.inr ∘ GateIn.env))).1.phase = g.phase := by
  rcases i with x | i
  · unfold gateStep
    by_cases hp : g.phase = .up <;> simp [hp]
  · rfl

theorem gateStep_log_ne (m : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)) (g : GateSt σ)
    (i : NgMsg ⊕ GateIn ι) : (gateStep m g i).1.log ≠ [] → g.log ≠ [] ∨ g.phase = .up := by
  rcases i with x | i | p
  · unfold gateStep
    by_cases hp : g.phase = .up
    · intro _; exact Or.inr hp
    · simp only [hp, ite_false]; intro h; exact Or.inl h
  · intro h; exact Or.inl h
  · intro h; exact Or.inl h

/-- A step of the connected gated machines on a lifted input keeps the phases and only adds to the
logs when the phase is `.up`. -/
theorem glink_lift (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) (n : GNet)
    (i : PNetInput) :
    let n' := ((glink kind cg ca ig ia).step n (liftIn i)).1
    n'.a.phase = n.a.phase ∧ n'.b.phase = n.b.phase ∧
    (n'.a.log ≠ [] → n.a.log ≠ [] ∨ n.a.phase = .up) ∧
    (n'.b.log ≠ [] → n.b.log ≠ [] ∨ n.b.phase = .up) := by
  have pa : ∀ (x : NgMsg ⊕ GnbEnv), (gateStep (gnb cg ig) n.a (x.elim Sum.inl (Sum.inr ∘ GateIn.env))).1.phase
      = n.a.phase := fun x => gateStep_phase_keep _ _ x
  have pb : ∀ (x : NgMsg ⊕ AmfEnv), (gateStep (amf ca ia) n.b (x.elim Sum.inl (Sum.inr ∘ GateIn.env))).1.phase
      = n.b.phase := fun x => gateStep_phase_keep _ _ x
  cases i with
  | envA e =>
    exact ⟨pa (.inr e), rfl, gateStep_log_ne _ _ (.inr (.env e)), fun h => Or.inl h⟩
  | envB e =>
    exact ⟨rfl, pb (.inr e), fun h => Or.inl h, gateStep_log_ne _ _ (.inr (.env e))⟩
  | deliverAB =>
    simp only [glink, Machine.connect, liftIn]
    cases n.ab with
    | nil => exact ⟨rfl, rfl, fun h => Or.inl h, fun h => Or.inl h⟩
    | cons x rest => exact ⟨rfl, pb (.inl x), fun h => Or.inl h, gateStep_log_ne _ _ (.inl x)⟩
  | deliverBA =>
    simp only [glink, Machine.connect, liftIn]
    cases n.ba with
    | nil => exact ⟨rfl, rfl, fun h => Or.inl h, fun h => Or.inl h⟩
    | cons x rest => exact ⟨pa (.inl x), rfl, gateStep_log_ne _ _ (.inl x), fun h => Or.inl h⟩
  | loseAB =>
    simp only [glink, Machine.connect, liftIn]
    cases kind <;> exact ⟨rfl, rfl, fun h => Or.inl h, fun h => Or.inl h⟩
  | loseBA =>
    simp only [glink, Machine.connect, liftIn]
    cases kind <;> exact ⟨rfl, rfl, fun h => Or.inl h, fun h => Or.inl h⟩

/-- State of the joint machine: the NG interface nodes connected, and the gated PDU session
machines connected. -/
structure JState where
  ifc : NgNet
  pdu : GNet

/-- Inputs of the joint machine. -/
inductive JIn where
  | ifc (i : NgNetInput)
  | pdu (i : PNetInput)

/-- The gates take the phase of their interface node. -/
def syncPhase (n : NgNet) (g : GNet) : GNet :=
  { g with a := { g.a with phase := n.a.phase }, b := { g.b with phase := n.b.phase } }

/-- The NG interface machines and the PDU session machines of one UE-associated logical connection,
the latter gated by the phase of the former. -/
def joint (kindI : LinkKind) (cgI : Iface.GnbCfg) (caI : Iface.AmfCfg)
    (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) : Machine JState JIn Unit where
  init := ⟨(Iface.link kindI cgI caI).init, (glink kind cg ca ig ia).init⟩
  step j
    | .ifc i =>
      let n' := ((Iface.link kindI cgI caI).step j.ifc i).1
      (⟨n', syncPhase n' j.pdu⟩, [])
    | .pdu i => (⟨j.ifc, ((glink kind cg ca ig ia).step j.pdu (liftIn i)).1⟩, [])

/-- The invariant of the joint machine. -/
structure JInv (j : JState) : Prop where
  net : NetInv j.ifc
  syncA : j.pdu.a.phase = j.ifc.a.phase
  syncB : j.pdu.b.phase = j.ifc.b.phase
  logA : j.pdu.a.log ≠ [] → ∃ r ∈ j.ifc.recvBA, IsSetupResp r
  logB : j.pdu.b.log ≠ [] → (∃ q ∈ j.ifc.recvAB, IsSetupReq q) ∧ ∃ o ∈ j.ifc.sentBA, IsSetupResp o

/-- An interface step only adds to the logs of the interface. -/
theorem stepRel_mono {kind : LinkKind} {A : Machine σ (NgMsg ⊕ ι) (NgMsg ⊕ ο)}
    {B : Machine σ' (NgMsg ⊕ ι') (NgMsg ⊕ ο')} {n n' : Net σ σ' NgMsg NgMsg}
    (hs : StepRel kind A B n n') :
    (∀ m ∈ n.recvBA, m ∈ n'.recvBA) ∧ (∀ m ∈ n.recvAB, m ∈ n'.recvAB) ∧
      (∀ m ∈ n.sentBA, m ∈ n'.sentBA) := by
  cases hs with
  | envA e => exact ⟨fun m h => h, fun m h => h, fun m h => h⟩
  | envB e => exact ⟨fun m h => h, fun m h => h, fun m h => List.mem_append_left _ h⟩
  | deliverAB x rest hx =>
    exact ⟨fun m h => h, fun m h => List.mem_append_left _ h, fun m h => List.mem_append_left _ h⟩
  | deliverBA x rest hx =>
    exact ⟨fun m h => List.mem_append_left _ h, fun m h => h, fun m h => h⟩
  | same => exact ⟨fun m h => h, fun m h => h, fun m h => h⟩
  | loseAB hk => exact ⟨fun m h => h, fun m h => h, fun m h => h⟩
  | loseBA hk => exact ⟨fun m h => h, fun m h => h, fun m h => h⟩

theorem JInv.init (kindI : LinkKind) (cgI : Iface.GnbCfg) (caI : Iface.AmfCfg)
    (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    JInv (joint kindI cgI caI kind cg ca ig ia).init :=
  { net := NetInv.init kindI cgI caI,
    syncA := rfl, syncB := rfl,
    logA := by intro h; exact absurd rfl h,
    logB := by intro h; exact absurd rfl h }

theorem jInv_step (kindI : LinkKind) (cgI : Iface.GnbCfg) (caI : Iface.AmfCfg)
    (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) (j : JState) (i : JIn)
    (h : JInv j) : JInv ((joint kindI cgI caI kind cg ca ig ia).step j i).1 := by
  cases i with
  | ifc i =>
    have hn := netInv_stable kindI cgI caI j.ifc i h.net
    have hs := stepRel_mono (stepRel_connect kindI (Iface.gnb cgI) (Iface.amf caI) j.ifc i)
    obtain ⟨m1, m2, m3⟩ := hs
    refine ⟨hn, rfl, rfl, ?_, ?_⟩
    · intro hl
      obtain ⟨r, hr, hrs⟩ := h.logA hl
      exact ⟨r, m1 r hr, hrs⟩
    · intro hl
      obtain ⟨⟨q, hq, hqs⟩, o, ho, hos⟩ := h.logB hl
      exact ⟨⟨q, m2 q hq, hqs⟩, o, m3 o ho, hos⟩
  | pdu i =>
    obtain ⟨pa, pb, la, lb⟩ := glink_lift kind cg ca ig ia j.pdu i
    refine ⟨h.net, pa.trans h.syncA, pb.trans h.syncB, ?_, ?_⟩
    · intro hl
      rcases la hl with hl | hup
      · exact h.logA hl
      · exact h.net.g.s1 (h.syncA.symm.trans hup)
    · intro hl
      rcases lb hl with hl | hup
      · exact h.logB hl
      · exact h.net.a.s2 (h.syncB.symm.trans hup)

theorem jInv_stable (kindI : LinkKind) (cgI : Iface.GnbCfg) (caI : Iface.AmfCfg)
    (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) :
    (joint kindI cgI caI kind cg ca ig ia).Stable JInv :=
  fun j i h => jInv_step kindI cgI caI kind cg ca ig ia j i h

/-- A gated PDU session machine processes a message only after the NG Setup. For every link kind of
the NG interface and of the PDU session machines, every configuration, every pair of UE NGAP IDs
and every interleaving of NG interface inputs (environment inputs and ticks of both nodes,
deliveries, losses, TNL restarts) and PDU session inputs:

* if the gated NG-RAN node machine processed a message (in particular a request), an NG SETUP
  RESPONSE was delivered to the NG-RAN node;
* if the gated AMF machine processed a message, the AMF received an NG SETUP REQUEST and sent an NG
  SETUP RESPONSE;
* each processed message was received while the gate's phase, the phase of its interface node, was
  `.up`. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem joint_gated_needs_setup (kindI : LinkKind) (cgI : Iface.GnbCfg) (caI : Iface.AmfCfg)
    (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (ig ia : Hdr) (is : List JIn) :
    let j := ((joint kindI cgI caI kind cg ca ig ia).run (joint kindI cgI caI kind cg ca ig ia).init is).1
    (j.pdu.a.log ≠ [] → ∃ r ∈ j.ifc.recvBA, IsSetupResp r) ∧
    (j.pdu.b.log ≠ [] → (∃ q ∈ j.ifc.recvAB, IsSetupReq q) ∧ ∃ o ∈ j.ifc.sentBA, IsSetupResp o) :=
  let h := Machine.invariant (JInv.init kindI cgI caI kind cg ca ig ia)
    (jInv_stable kindI cgI caI kind cg ca ig ia) is
  ⟨h.logA, h.logB⟩

/-! ## Executable witness: refused before the NG Setup, processed after -/

namespace JointWitness

open FiveGLean.TS38413.Composition.Witness (gcfg acfg req)

def jm := joint .reliable gcfg acfg .reliable Witness.cfg0 {} ⟨5, 9⟩ ⟨5, 9⟩

def pduReq : List JIn := [.pdu (.envB Witness.req1), .pdu .deliverBA]

/-- Before the NG Setup the request is refused: the gated NG-RAN node machine did not process it,
sends nothing and keeps its state. -/
def before : JState := (jm.run jm.init pduReq).1

#guard before.pdu.a.log.isEmpty && before.pdu.ab.isEmpty && before.pdu.ba.isEmpty
#guard before.pdu.a.inner == (glink .reliable Witness.cfg0 {} ⟨5, 9⟩ ⟨5, 9⟩).init.a.inner

/-- After the NG Setup (retained NG Setup Request, both nodes `up`) the same request is processed
and answered (here the environment reports a failure of the session at once). -/
def after : JState :=
  (jm.run jm.init ([JIn.ifc (.envA (.startSetup (Witness.req true)))] ++
    (Iface.settle 2).map JIn.ifc ++ pduReq)).1

#guard after.ifc.a.phase == .up && after.ifc.b.phase == .up
#guard after.pdu.a.log.map (·.2) == [.up]
#guard after.pdu.a.inner.setups.length == 1

end JointWitness

end FiveGLean.TS38413.Composition.Pdu
