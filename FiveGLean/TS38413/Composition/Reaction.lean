/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Invariant
import FiveGLean.TS38413.Criticality

/-!
# Every delivered message gets exactly one reaction (end to end)

Two levels.

1. *The state machines.* The reception handlers `Gnb.onMsg` and `Amf.onMsg` dispatch on the
   procedure and the kind of the message. `gnbRx` / `amfRx` name the reaction chosen for each pair
   (including `unsupported`, handled as a local error), `gnbReact` / `amfReact` give the handler of
   a reaction, and `gnb_onMsg_eq` / `amf_onMsg_eq` show that the machines do exactly this, for every
   state and every message. At the network level, a delivery consumes the oldest message of the
   channel and runs exactly one reaction (`deliverAB_reaction`, `deliverBA_reaction`); a loss runs
   none (`loseAB_no_reaction`).
2. *The criticality rules of clause 10.3.* The decoded messages of the `Iface` machines are not
   passed through `Receiver.receive` by the machines themselves (they model the behaviour once the
   message is accepted, with the logical-error rule of clause 10.4 where they apply). The
   theorems below therefore lift the totality results of `Criticality.lean` to every message of the
   delivered logs of the network, for every receiver description and policy: every IE gets exactly
   one reaction (`reaction_total`), and the message gets exactly one verdict, obtained either from
   the procedure code rule or from the IE rules (`delivered_verdict_cases`); a message with a
   `reject` diagnostic is not executed (`delivered_reject_not_executed`).
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-! ## 1. The reaction of each node to a message -/

/-- The reactions of the NG-RAN node to a message received from the AMF. -/
inductive GnbRx where
  | paging | multicastPaging | downlinkNas | reroute | setupResponse | setupFailure
  | ranCfgAck | ranCfgFailure | amfCfgUpdate | reset | resetAck | errorIndication
  | statusIndication | overloadStart | overloadStop | removalResponse | removalFailure
  | downlinkSon
  /-- Not a message the NG-RAN node accepts: local error handling. -/
  | unsupported
  deriving DecidableEq, Repr

/-- The reaction chosen for a message of procedure `ep` and kind `k`. -/
def gnbRx : EP → MsgKind → GnbRx
  | .paging, .initiating => .paging
  | .multicastGroupPaging, .initiating => .multicastPaging
  | .downlinkNASTransport, .initiating => .downlinkNas
  | .rerouteNASRequest, .initiating => .reroute
  | .ngSetup, .successful => .setupResponse
  | .ngSetup, .unsuccessful => .setupFailure
  | .ranConfigurationUpdate, .successful => .ranCfgAck
  | .ranConfigurationUpdate, .unsuccessful => .ranCfgFailure
  | .amfConfigurationUpdate, .initiating => .amfCfgUpdate
  | .ngReset, .initiating => .reset
  | .ngReset, .successful => .resetAck
  | .errorIndication, .initiating => .errorIndication
  | .amfStatusIndication, .initiating => .statusIndication
  | .overloadStart, .initiating => .overloadStart
  | .overloadStop, .initiating => .overloadStop
  | .ngRemoval, .successful => .removalResponse
  | .ngRemoval, .unsuccessful => .removalFailure
  | .downlinkRANConfigurationTransfer, .initiating => .downlinkSon
  | _, _ => .unsupported

/-- The handler of a reaction. -/
def gnbReact (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GnbRx → GnbState × List (NgMsg ⊕ GnbOut)
  | .paging => if st.phase != .up then Gnb.incompatible st m else Gnb.onPaging cfg st m
  | .multicastPaging => if st.phase != .up then Gnb.incompatible st m else Gnb.onMulticastPaging cfg st m
  | .downlinkNas => Gnb.onDlNas cfg st m
  | .reroute => Gnb.onReroute cfg st m
  | .setupResponse => Gnb.onSetupResponse cfg st m
  | .setupFailure => Gnb.onSetupFailure st m
  | .ranCfgAck => Gnb.onRanCfgAck st
  | .ranCfgFailure => Gnb.onRanCfgFailure st m
  | .amfCfgUpdate => Gnb.onAmfCfgUpdate cfg st m
  | .reset => Gnb.onReset cfg st m
  | .resetAck => Gnb.onResetAck st
  | .errorIndication => Gnb.onErrorIndication st m
  | .statusIndication => Gnb.onStatusIndication cfg st m
  | .overloadStart => Gnb.onOverloadStart cfg st m
  | .overloadStop => Gnb.onOverloadStop cfg st m
  | .removalResponse => Gnb.onRemovalResponse cfg st m
  | .removalFailure => Gnb.onRemovalFailure st m
  | .downlinkSon => Gnb.onDownlinkSon cfg st m
  | .unsupported => (st, [.inr (.localError m.ep)])

/-- The NG-RAN node reacts to every message, in every state, with exactly the handler of the
reaction chosen by `gnbRx`. -/
theorem gnb_onMsg_eq (cfg : GnbCfg) (st : GnbState) (m : NgMsg) :
    Gnb.onMsg cfg st m = gnbReact cfg st m (gnbRx m.ep m.kind) := by
  obtain ⟨e, k, a, r, ies⟩ := m
  cases e <;> cases k <;> rfl

/-- The reactions of the AMF to a message received from the NG-RAN node. -/
inductive AmfRx where
  | initialUe | uplinkNas | nasNonDelivery | setupRequest | ranCfgUpdate | cfgUpdateAck
  | cfgUpdateFailure | reset | resetAck | errorIndication | removalRequest | uplinkSon
  /-- Not a message the AMF accepts: local error handling. -/
  | unsupported
  deriving DecidableEq, Repr

def amfRx : EP → MsgKind → AmfRx
  | .initialUEMessage, .initiating => .initialUe
  | .uplinkNASTransport, .initiating => .uplinkNas
  | .nasNonDeliveryIndication, .initiating => .nasNonDelivery
  | .ngSetup, .initiating => .setupRequest
  | .ranConfigurationUpdate, .initiating => .ranCfgUpdate
  | .amfConfigurationUpdate, .successful => .cfgUpdateAck
  | .amfConfigurationUpdate, .unsuccessful => .cfgUpdateFailure
  | .ngReset, .initiating => .reset
  | .ngReset, .successful => .resetAck
  | .errorIndication, .initiating => .errorIndication
  | .ngRemoval, .initiating => .removalRequest
  | .uplinkRANConfigurationTransfer, .initiating => .uplinkSon
  | _, _ => .unsupported

def amfReact (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : AmfRx → AmfState × List (NgMsg ⊕ AmfOut)
  | .initialUe => Amf.onInitialUe cfg st m
  | .uplinkNas => Amf.onUplinkNas st m
  | .nasNonDelivery => Amf.onNasNonDelivery st m
  | .setupRequest => Amf.onSetupRequest cfg st m
  | .ranCfgUpdate => Amf.onRanCfgUpdate cfg st m
  | .cfgUpdateAck => Amf.onCfgUpdateAck st
  | .cfgUpdateFailure => Amf.onCfgUpdateFailure st m
  | .reset => Amf.onReset cfg st m
  | .resetAck => Amf.onResetAck st
  | .errorIndication => Amf.onErrorIndication st m
  | .removalRequest => Amf.onRemovalRequest cfg st m
  | .uplinkSon => Amf.onUplinkSon cfg st m
  | .unsupported => (st, [.inr (.localError m.ep)])

theorem amf_onMsg_eq (cfg : AmfCfg) (st : AmfState) (m : NgMsg) :
    Amf.onMsg cfg st m = amfReact cfg st m (amfRx m.ep m.kind) := by
  obtain ⟨e, k, a, r, ies⟩ := m
  cases e <;> cases k <;> rfl

/-- Delivering the oldest message from the NG-RAN node to the AMF: the message leaves the channel,
is logged as delivered, and the AMF runs exactly the reaction `amfRx` chooses for it; the NG-RAN
node is not affected, and what the AMF sends is appended to the channel back. -/
theorem deliverAB_reaction (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (n : NgNet) (x : NgMsg)
    (rest : List NgMsg) (hx : n.ab = x :: rest) :
    let n' := ((link kind cg ca).step n .deliverAB).1
    n'.ab = rest ∧ n'.recvAB = n.recvAB ++ [x] ∧ n'.a = n.a ∧
      n'.b = (amfReact ca n.b x (amfRx x.ep x.kind)).1 ∧
      n'.ba = n.ba ++ peerMsgs (amfReact ca n.b x (amfRx x.ep x.kind)).2 := by
  simp only [link, Machine.connect, hx, amf, Amf.machine, amf_onMsg_eq]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem deliverBA_reaction (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (n : NgNet) (x : NgMsg)
    (rest : List NgMsg) (hx : n.ba = x :: rest) :
    let n' := ((link kind cg ca).step n .deliverBA).1
    n'.ba = rest ∧ n'.recvBA = n.recvBA ++ [x] ∧ n'.b = n.b ∧
      n'.a = (gnbReact cg n.a x (gnbRx x.ep x.kind)).1 ∧
      n'.ab = n.ab ++ peerMsgs (gnbReact cg n.a x (gnbRx x.ep x.kind)).2 := by
  simp only [link, Machine.connect, hx, gnb, Gnb.machine, gnb_onMsg_eq]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- A loss removes the oldest message without any reaction of either node. -/
theorem loseAB_no_reaction (cg : GnbCfg) (ca : AmfCfg) (n : NgNet) :
    let n' := ((link .lossy cg ca).step n .loseAB).1
    n'.a = n.a ∧ n'.b = n.b ∧ n'.ab = n.ab.drop 1 ∧ n'.recvAB = n.recvAB ∧ n'.ba = n.ba := by
  simp [link, Machine.connect]

theorem loseBA_no_reaction (cg : GnbCfg) (ca : AmfCfg) (n : NgNet) :
    let n' := ((link .lossy cg ca).step n .loseBA).1
    n'.a = n.a ∧ n'.b = n.b ∧ n'.ba = n.ba.drop 1 ∧ n'.recvBA = n.recvBA ∧ n'.ab = n.ab := by
  simp [link, Machine.connect]


/-! ## 2. The criticality rules of clause 10.3 on the delivered messages -/

/-- Every IE of a message gets exactly one of the four reactions of clause 10.3.2, and the number of
reactions is the number of IEs. -/
@[req "REQ-38413-10.3.2-001"]
theorem ie_reaction_total (specs : List IESpec) (m : NgMsg) :
    (m.toRx.ies.map (reactionOf specs)).length = m.ies.length ∧
    ∀ ie ∈ m.toRx.ies,
      (reactionOf specs ie = .accepted ∨ reactionOf specs ie = .rejected ∨
        reactionOf specs ie = .notified ∨ reactionOf specs ie = .ignored) ∧
      (reactionOf specs ie = .accepted ↔ comprehends specs ie.id = true) := by
  refine ⟨by simp [NgMsg.toRx], ?_⟩
  intro ie _
  refine ⟨?_, reaction_accepted_iff specs ie⟩
  show RanAp.Crit.reactionOf specs ie = .accepted ∨ RanAp.Crit.reactionOf specs ie = .rejected ∨
    RanAp.Crit.reactionOf specs ie = .notified ∨ RanAp.Crit.reactionOf specs ie = .ignored
  unfold RanAp.Crit.reactionOf
  split
  · exact Or.inl rfl
  · cases ie.crit <;> simp

/-- The verdict of any receiver on a delivered message is determined: either its procedure code is
not comprehended (clause 10.3.4.1), or the IE rules apply (clauses 10.3.4.2, 10.3.5 and 10.3.6);
the precedence rules of clause 10.5 are applied in both cases. -/
@[req "REQ-38413-10.3.2-001"]
theorem delivered_verdict_cases (r : Receiver) (pol : Policy) (m : NgMsg) :
    (r.epOf m.toRx.procCode = none ∧
      r.receive pol (.msg m.toRx) = applyPrecedence r false (procCodeVerdict m.toRx)) ∨
    ∃ ep, r.epOf m.toRx.procCode = some ep ∧
      r.receive pol (.msg m.toRx) =
        applyPrecedence r (ep == .errorIndication) (iesVerdict r pol ep m.toRx) := by
  cases h : r.epOf m.toRx.procCode with
  | none => exact Or.inl ⟨rfl, by simp only [Receiver.receive, RanAp.Crit.Receiver.receive, h]⟩
  | some ep => exact Or.inr ⟨ep, rfl, by simp only [Receiver.receive, RanAp.Crit.Receiver.receive, h]; rfl⟩

theorem applyPrecedence_not_executed (r : Receiver) (isEI : Bool) (v : Verdict)
    (h : v.execute = false) : (applyPrecedence r isEI v).execute = false := by
  unfold applyPrecedence RanAp.Crit.applyPrecedence
  split
  · exact h
  · split
    · exact h
    · split
      · rfl
      · exact h

/-- A delivered message that initiates a procedure and has a `reject` diagnostic is not executed. -/
@[req "REQ-38413-10.3.2-001"]
theorem delivered_reject_not_executed (r : Receiver) (pol : Policy) (m : NgMsg) (ep : EP)
    (hep : r.epOf m.toRx.procCode = some ep) (hk : m.kind = .initiating)
    (hr : hasReject (diagsOf (r.spec ep m.kind) m.toRx.ies) = true) :
    (r.receive pol (.msg m.toRx)).execute = false := by
  simp only [Receiver.receive, RanAp.Crit.Receiver.receive, hep]
  exact applyPrecedence_not_executed r _ _
    (iesVerdict_reject_not_executed r pol ep m.toRx hk hr)

/-- End to end: in every reachable state of the connected nodes, on any link, every message
delivered to either node has a determined verdict for every receiver description, and every one of
its IEs has exactly one reaction. -/
@[req "REQ-38413-10.3.2-001"]
theorem net_delivered_verdicts (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (_hn : (link kind cg ca).toLTS.Reachable n) (r : Receiver) (pol : Policy) (specs : List IESpec) :
    ∀ m ∈ n.recvAB ++ n.recvBA,
      ((r.epOf m.toRx.procCode = none ∧
        r.receive pol (.msg m.toRx) = applyPrecedence r false (procCodeVerdict m.toRx)) ∨
       ∃ ep, r.epOf m.toRx.procCode = some ep ∧
        r.receive pol (.msg m.toRx) =
          applyPrecedence r (ep == .errorIndication) (iesVerdict r pol ep m.toRx)) ∧
      (m.toRx.ies.map (reactionOf specs)).length = m.ies.length := by
  intro m _
  exact ⟨delivered_verdict_cases r pol m, (ie_reaction_total specs m).1⟩

end FiveGLean.TS38413.Composition
