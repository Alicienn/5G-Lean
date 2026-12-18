/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Invariant

/-!
# NG Setup precedes every UE-associated procedure (end to end)

Theorems about the NG-RAN node and the AMF connected by `link kind cg ca`, for every link kind
(reliable or lossy), every configuration of both nodes and every sequence of inputs (every schedule
of environment inputs, ticks, deliveries and losses). They are proved on the real machines
`gnb cg` and `amf ca` (see `Node.lean`, `NodeInv.lean`, `Invariant.lean`), not on an abstraction.

`UeAssoc m` holds for the messages of INITIAL UE MESSAGE, UPLINK/DOWNLINK NAS TRANSPORT, NAS NON
DELIVERY INDICATION and REROUTE NAS REQUEST.
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-! ## Phases -/

/-- The NG-RAN node is `up` only after an NG SETUP RESPONSE was delivered to it; that response was
sent by an AMF that had received (and accepted) an NG SETUP REQUEST sent by the NG-RAN node. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gnb_up_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) (hup : n.a.phase = .up) :
    (∃ r ∈ n.recvBA, IsSetupResp r) ∧ (∃ o ∈ n.sentBA, IsSetupResp o) ∧
      ∃ q ∈ n.sentAB, IsSetupReq q := by
  have h := netInv_reachable kind cg ca hn
  obtain ⟨r, hr, hrs⟩ := h.g.s1 hup
  obtain ⟨q, hq, hqs⟩ := h.a.s3 ⟨r, h.recvBASent r hr, hrs⟩
  exact ⟨⟨r, hr, hrs⟩, ⟨r, h.recvBASent r hr, hrs⟩, ⟨q, h.recvABSent q hq, hqs⟩⟩

/-- The AMF is `up` only after it received an NG SETUP REQUEST and sent an NG SETUP RESPONSE. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem amf_up_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) (hup : n.b.phase = .up) :
    (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o :=
  (netInv_reachable kind cg ca hn).a.s2 hup

/-! ## UE-associated messages -/

/-- A UE-associated message sent by the NG-RAN node (in flight, delivered, or just sent) exists only
after the NG Setup: the AMF received an NG SETUP REQUEST and accepted it (NG SETUP RESPONSE sent),
and the response was delivered to the NG-RAN node. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem gnb_ue_msgs_need_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.sentAB) (hu : UeAssoc m) :
    (∃ r ∈ n.recvBA, IsSetupResp r) ∧ (∃ q ∈ n.recvAB, IsSetupReq q) ∧
      ∃ o ∈ n.sentBA, IsSetupResp o := by
  have h := netInv_reachable kind cg ca hn
  obtain ⟨r, hr, hrs⟩ := h.s4 ⟨m, hm, hu⟩
  obtain ⟨q, hq, hqs⟩ := h.a.s3 ⟨r, h.recvBASent r hr, hrs⟩
  exact ⟨⟨r, hr, hrs⟩, ⟨q, hq, hqs⟩, ⟨r, h.recvBASent r hr, hrs⟩⟩

/-- Same for a UE-associated message of the NG-RAN node that is in flight. -/
theorem gnb_ue_inflight_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.ab) (hu : UeAssoc m) :
    (∃ r ∈ n.recvBA, IsSetupResp r) ∧ (∃ q ∈ n.recvAB, IsSetupReq q) ∧
      ∃ o ∈ n.sentBA, IsSetupResp o :=
  gnb_ue_msgs_need_setup kind cg ca hn ((netInv_reachable kind cg ca hn).abSent m hm) hu

/-- Same for a UE-associated message of the NG-RAN node that was delivered to the AMF. -/
theorem gnb_ue_delivered_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.recvAB) (hu : UeAssoc m) :
    (∃ r ∈ n.recvBA, IsSetupResp r) ∧ (∃ q ∈ n.recvAB, IsSetupReq q) ∧
      ∃ o ∈ n.sentBA, IsSetupResp o :=
  gnb_ue_msgs_need_setup kind cg ca hn ((netInv_reachable kind cg ca hn).recvABSent m hm) hu

/-- A UE-associated message sent by the AMF (in flight, delivered, or just sent) exists only after
the AMF accepted an NG Setup. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem amf_ue_msgs_need_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.sentBA) (hu : UeAssoc m) :
    (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o :=
  (netInv_reachable kind cg ca hn).a.s5 ⟨m, hm, hu⟩

theorem amf_ue_inflight_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.ba) (hu : UeAssoc m) :
    (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o :=
  amf_ue_msgs_need_setup kind cg ca hn ((netInv_reachable kind cg ca hn).baSent m hm) hu

theorem amf_ue_delivered_needs_setup (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {m : NgMsg} (hm : m ∈ n.recvBA) (hu : UeAssoc m) :
    (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o :=
  amf_ue_msgs_need_setup kind cg ca hn ((netInv_reachable kind cg ca hn).recvBASent m hm) hu

/-- The phase of the sender at the time of sending. In every reachable state and for every input, a
UE-associated message that the step adds to the channel was sent by a node whose phase was `up`
before the step (and the NG Setup had completed then). Phases can later change (for example after a
TNL restart), which is why the statement is about the step and not about the later state. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem ue_msg_sent_only_when_up (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) (i : NgNetInput) :
    (∀ m ∈ ((link kind cg ca).step n i).1.sentAB.drop n.sentAB.length, UeAssoc m →
        n.a.phase = .up ∧ ∃ r ∈ n.recvBA, IsSetupResp r) ∧
    (∀ m ∈ ((link kind cg ca).step n i).1.sentBA.drop n.sentBA.length, UeAssoc m →
        n.b.phase = .up ∧ (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o) := by
  have h := netInv_reachable kind cg ca hn
  have hs : StepRel kind (gnb cg) (amf ca) n ((link kind cg ca).step n i).1 :=
    stepRel_connect kind (gnb cg) (amf ca) n i
  have hG : ∀ x : NgMsg ⊕ GnbEnv, ∀ m ∈ peerMsgs ((gnb cg).step n.a x).2, UeAssoc m →
      n.a.phase = .up ∧ ∃ r ∈ n.recvBA, IsSetupResp r := fun x m hm hu =>
    have hp := (g_step cg n.a x).2.1 m hm hu
    ⟨hp, h.g.s1 hp⟩
  have hA : ∀ x : NgMsg ⊕ AmfEnv, ∀ m ∈ peerMsgs ((amf ca).step n.b x).2, UeAssoc m →
      n.b.phase = .up ∧ (∃ q ∈ n.recvAB, IsSetupReq q) ∧ ∃ o ∈ n.sentBA, IsSetupResp o :=
    fun x m hm hu =>
    have hp := (a_step ca n.b h.a.loc h.a.pend x).2.1 m hm hu
    ⟨hp.1, h.a.s2 hp.1⟩
  generalize ((link kind cg ca).step n i).1 = n' at hs ⊢
  cases hs with
  | envA e => exact ⟨fun m hm => by simpa using hG _ m (by simpa using hm), fun m hm => by simp at hm⟩
  | envB e => exact ⟨fun m hm => by simp at hm, fun m hm => by simpa using hA _ m (by simpa using hm)⟩
  | deliverAB x rest hx =>
    exact ⟨fun m hm => by simp at hm, fun m hm => by simpa using hA _ m (by simpa using hm)⟩
  | deliverBA x rest hx =>
    exact ⟨fun m hm => by simpa using hG _ m (by simpa using hm), fun m hm => by simp at hm⟩
  | same => exact ⟨fun m hm => by simp at hm, fun m hm => by simp at hm⟩
  | loseAB hk => exact ⟨fun m hm => by simp at hm, fun m hm => by simp at hm⟩
  | loseBA hk => exact ⟨fun m hm => by simp at hm, fun m hm => by simp at hm⟩

/-! ## Reception before the NG Setup -/

theorem gnb_ue_noop_not_up (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (hu : UeAssoc m)
    (hp : st.phase ≠ .up) :
    ((gnb cfg).step st (.inl m)).1 = st ∧
      ∀ o ∈ peerMsgs ((gnb cfg).step st (.inl m)).2, o.ep = .errorIndication := by
  show (Gnb.onMsg cfg st m).1 = st ∧ ∀ o ∈ peerMsgs (Gnb.onMsg cfg st m).2, o.ep = .errorIndication
  rcases hu with h | h | h | h | h <;> cases hk : m.kind <;>
  simp [Gnb.onMsg, h, hk, hp, Gnb.onDlNas, Gnb.onReroute, Gnb.incompatible, Gnb.eiFor, EiContent.toMsg,
    peerMsgs, Gnb.eff, Gnb.send, mkMsg, NgMsg.lift]

theorem amf_ue_noop_not_up (cfg : AmfCfg) (st : AmfState) (m : NgMsg) (hu : UeAssoc m)
    (hp : st.phase ≠ .up) :
    ((amf cfg).step st (.inl m)).1 = st ∧
      ∀ o ∈ peerMsgs ((amf cfg).step st (.inl m)).2, o.ep = .errorIndication := by
  show (Amf.onMsg cfg st m).1 = st ∧ ∀ o ∈ peerMsgs (Amf.onMsg cfg st m).2, o.ep = .errorIndication
  rcases hu with h | h | h | h | h <;> cases hk : m.kind <;>
  simp [Amf.onMsg, h, hk, hp, Amf.onInitialUe, Amf.onUplinkNas, Amf.onNasNonDelivery, Amf.incompatible,
    Amf.eiFor, EiContent.toMsg, peerMsgs, Amf.eff, Amf.send, mkMsg, NgMsg.lift]

/-- A UE-associated message delivered to a node that is not `up` is not processed: the NG-RAN node
or the AMF keeps its state and sends at most an ERROR INDICATION. Together with the previous
theorems: a UE-associated procedure is neither initiated nor acted upon before the NG Setup. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem delivery_before_setup_is_noop (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (n : NgNet)
    (m : NgMsg) (hu : UeAssoc m) :
    (n.ab.head? = some m → n.b.phase ≠ .up →
      ((link kind cg ca).step n .deliverAB).1.b = n.b) ∧
    (n.ba.head? = some m → n.a.phase ≠ .up →
      ((link kind cg ca).step n .deliverBA).1.a = n.a) := by
  refine ⟨fun hh hp => ?_, fun hh hp => ?_⟩
  · cases hab : n.ab with
    | nil => simp [hab] at hh
    | cons x rest =>
      rw [hab] at hh; simp at hh; subst hh
      have := (amf_ue_noop_not_up ca n.b x hu hp).1
      simpa [link, Machine.connect, hab] using this
  · cases hba : n.ba with
    | nil => simp [hba] at hh
    | cons x rest =>
      rw [hba] at hh; simp at hh; subst hh
      have := (gnb_ue_noop_not_up cg n.a x hu hp).1
      simpa [link, Machine.connect, hba] using this

end FiveGLean.TS38413.Composition
