/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Machine

/-!
# Properties of the NG interface models (TS 38.413 clauses 8.5 to 8.8)

* NG Setup precedes every procedure that uses UE-associated signalling: the messages of
  such procedures are sent only when the NG Setup is done.
* A response is accepted only after the matching request was sent, and only once
  (NG Setup, RAN Configuration Update, NG Reset, NG Removal, AMF Configuration Update).
* Final states are clean: no procedure is left pending after its outcome; a Time to Wait
  prevents a new initiation.
* The UE NGAP ID pairs in the messages are the ones of an established connection.
* NG Reset leaves no connection of the scope; the acknowledgement lists the items in order.
* Overload state, paging, Error Indication.
-/

namespace FiveGLean.TS38413.Iface

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.ASN1

/-! ## Reset items and Error Indication -/

theorem ackItems_sublist (e : Bool) (items : List ConnItem) :
    (ackItems e items).Sublist items := List.filter_sublist

/-- With `echoEmpty` the acknowledgement carries exactly the received items, in order. -/
theorem ackItems_true (items : List ConnItem) : ackItems true items = items := by
  simp [ackItems]

/-- Without it, exactly the non-empty items, in order. -/
theorem ackItems_false (items : List ConnItem) :
    ackItems false items = items.filter (fun it => !it.isEmpty) := by
  simp [ackItems]

theorem resetItemOf_val (it : ConnItem) : resetItemOf (resetItemVal it) = it := by
  obtain ⟨a, r⟩ := it
  cases a <;> cases r <;> simp [resetItemOf, resetItemVal, comp?, mkSeq, nat?]

/-- The scope of an NG RESET is recovered from the message. -/
theorem resetScopeOf_resetMsg (c : Cause) (s : ResetScope) :
    resetScopeOf (resetMsg c s) = some s := by
  cases s with
  | all => simp [resetScopeOf, resetMsg, resetScopeVal, mkMsg, NgMsg.lift, NgMsg.find?, ie,
      idCause, idResetType]
  | part items =>
    simp [resetScopeOf, resetMsg, resetScopeVal, mkMsg, NgMsg.lift, NgMsg.find?, ie,
      idCause, idResetType, List.map_map, Function.comp_def, resetItemOf_val]

/-- An ERROR INDICATION is built exactly when it carries the Cause or the Criticality
Diagnostics IE. -/
theorem EiContent.toMsg_isSome (c : EiContent) :
    c.toMsg.isSome ↔ (c.cause.isSome ∨ c.diag.isSome) := by
  unfold EiContent.toMsg
  cases hc : c.cause <;> cases hd : c.diag <;> simp

/-- With UE-associated signalling both UE NGAP IDs are in the message. -/
theorem EiContent.toMsg_ids (c : EiContent) (a r : Nat) (m : NgMsg) (h : c.ids = some (a, r))
    (hm : c.toMsg = some m) : m.amfUeId = some a ∧ m.ranUeId = some r := by
  unfold EiContent.toMsg at hm
  split at hm
  · simp at hm
  · simp at hm
    subst hm
    simp [h, mkMsg, NgMsg.lift, NgMsg.find?, ie, nat?, idAMFUENGAPID, idRANUENGAPID, idCause,
      idCriticalityDiagnostics, idFiveGSTMSI]

/-- Every ERROR INDICATION among the outputs carries the AMF UE NGAP ID `a` and the RAN UE
NGAP ID `r`. -/
def EiKeepsIds {α : Type} (a r : Nat) (o : List (NgMsg ⊕ α)) : Prop :=
  ∀ e ∈ o.filterMap Sum.getLeft?, e.ep = .errorIndication → e.amfUeId = some a ∧ e.ranUeId = some r

theorem resetAckMsg_ep (echo : Bool) (s : ResetScope) : (resetAckMsg echo s).ep = .ngReset := by
  cases s <;> rfl

set_option maxHeartbeats 1000000 in
/-- In reaction to a message that carries both UE NGAP IDs, every ERROR INDICATION sent by the
NG-RAN node carries them. -/
@[req "REQ-38413-8.7.5.2-002"]
theorem gnb_onMsg_eiKeeps (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (a r : Nat)
    (ha : m.amfUeId = some a) (hr : m.ranUeId = some r) :
    EiKeepsIds a r (Gnb.onMsg cfg st m).2 := by
  intro e he hep
  unfold Gnb.onMsg at he
  split at he
  all_goals (try split at he)
  all_goals
    simp only [Gnb.onPaging, Gnb.onMulticastPaging, Gnb.onReroute, Gnb.onSetupResponse, Gnb.onSetupFailure, Gnb.onRanCfgAck, Gnb.onRanCfgFailure, Gnb.onAmfCfgUpdate, Gnb.onReset, Gnb.onResetAck, Gnb.onErrorIndication, Gnb.onStatusIndication, Gnb.onOverloadStart, Gnb.onOverloadStop, Gnb.onRemovalResponse, Gnb.onRemovalFailure, Gnb.onDownlinkSon, Gnb.onDlNas, Gnb.incompatible] at he
  all_goals (repeat' split at he)
  all_goals
    simp [Gnb.send, Gnb.eff, Gnb.uses, Gnb.releaseConns, Gnb.eiFor, List.filterMap_map,
      List.filterMap_append, Function.comp_def] at he
  all_goals first
    | exact EiContent.toMsg_ids _ a r _ (by simp_all [ueIdsOf]) he
    | (subst he; simp [Gnb.amfUpdateFailureMsg, resetAckMsg_ep, mkMsg, NgMsg.lift] at hep; done)
    | (simp [Option.bind_eq_some_iff] at he; done)

set_option maxHeartbeats 1000000 in
/-- In reaction to a message that carries both UE NGAP IDs, every ERROR INDICATION sent by the
AMF carries them. -/
@[req "REQ-38413-8.7.5.2-002"]
theorem amf_onMsg_eiKeeps (cfg : AmfCfg) (st : AmfState) (m : NgMsg) (a r : Nat)
    (ha : m.amfUeId = some a) (hr : m.ranUeId = some r) :
    EiKeepsIds a r (Amf.onMsg cfg st m).2 := by
  intro e he hep
  unfold Amf.onMsg at he
  split at he
  all_goals (try split at he)
  all_goals
    simp only [Amf.onInitialUe, Amf.onUplinkNas, Amf.onNasNonDelivery, Amf.onSetupRequest, Amf.onRanCfgUpdate, Amf.onCfgUpdateAck, Amf.onCfgUpdateFailure, Amf.onReset, Amf.onResetAck, Amf.onErrorIndication, Amf.onRemovalRequest, Amf.onUplinkSon, Amf.incompatible, Amf.checkIds] at he
  all_goals (repeat' split at he)
  all_goals
    simp [Amf.send, Amf.eff, Amf.uses, Amf.releaseConns, Amf.eiFor, List.filterMap_map,
      List.filterMap_append, Function.comp_def] at he
  all_goals first
    | exact EiContent.toMsg_ids _ a r _ (by simp_all [ueIdsOf]) he
    | (subst he; simp [Amf.setupFailureMsg, Amf.ranUpdateFailureMsg, resetAckMsg_ep, mkMsg, NgMsg.lift] at hep; done)
    | (obtain ⟨_, _, _, _, _, h⟩ := he; split at h <;> cases h)

/-! ## Rerouted INITIAL UE MESSAGE -/

/-- The RAN UE NGAP ID of an INITIAL UE MESSAGE rerouted over another NG interface instance
identifies the logical connection there: a DOWNLINK NAS TRANSPORT of that instance that carries
it, with the AMF UE NGAP ID of the new AMF, is delivered and establishes the connection. -/
@[req "REQ-38413-8.6.2.2-028"]
theorem dl_nas_after_reroute (cfg : GnbCfg) (st : GnbState) (msg m : NgMsg) (a r : Nat)
    (pdu : Val) (hup : st.phase = .up) (hfree : st.conns.any (·.loc == some r) = false)
    (hr : msg.ranUeId = some r) (ha : m.amfUeId = some a) (hm : m.ranUeId = some r)
    (hp : m.find? idNASPDU = some pdu) (hv : nssaiViolation m = false) :
    Gnb.eff (.deliverNas r pdu) ∈ (Gnb.onDlNas cfg (Gnb.onSendRerouted st msg).1 m).2 ∧
      (⟨some r, some a⟩ : Conn) ∈ (Gnb.onDlNas cfg (Gnb.onSendRerouted st msg).1 m).1.conns := by
  have hnone : ∀ c ∈ st.conns, c.loc ≠ some r := by
    intro c hc h
    have : st.conns.any (·.loc == some r) = true := List.any_eq_true.2 ⟨c, hc, by simp [h]⟩
    simp [hfree] at this
  have hfirst : (st.conns ++ [(⟨some r, none⟩ : Conn)]).any
      (fun c => c.loc == some r && c.rem.isNone) = true := by simp
  have hres : apReceive (st.conns ++ [(⟨some r, none⟩ : Conn)]) 0
      (apErrorCause (st.conns ++ [(⟨some r, none⟩ : Conn)]) r) (.firstReturned r a) =
      ⟨(st.conns ++ [(⟨some r, none⟩ : Conn)]).map fun c =>
        if c.loc == some r && c.rem.isNone then ⟨c.loc, some a⟩ else c, none⟩ := by
    simp [apReceive, apReceiveWith, hfirst]
  simp only [Gnb.onSendRerouted, Gnb.onDlNas, hup, hr, ha, hm, hp, hv, hfree]
  simp [hres, hfirst, Gnb.eff]

/-! ## Masked IMEISV -/

/-- A DOWNLINK NAS TRANSPORT that passes the AP ID checks and carries a supported Masked IMEISV
keeps it in the UE context and hands it to the function that determines the characteristics of
the UE for subsequent handling. -/
@[req "REQ-38413-8.6.2.2-025"]
theorem masked_imeisv_used (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (a r : Nat) (pdu v : Val)
    (hup : st.phase = .up) (ha : m.amfUeId = some a) (hm : m.ranUeId = some r)
    (hp : m.find? idNASPDU = some pdu) (hv : nssaiViolation m = false)
    (hap : (apReceive st.conns 0 (apErrorCause st.conns r)
      (if st.conns.any (fun c => c.loc == some r && c.rem.isNone) then .firstReturned r a
       else .other r a false)).errorIndication = none)
    (hmask : m.find? idMaskedIMEISV = some v) (hs : cfg.supports idMaskedIMEISV = true) :
    Gnb.eff (.useIe m.ep idMaskedIMEISV v) ∈ (Gnb.onDlNas cfg st m).2 ∧
      (Gnb.applyDl cfg m ((st.ues.lookup r).getD {})).masked = some v := by
  refine ⟨?_, by simp [Gnb.applyDl, hmask, hs]⟩
  obtain ⟨i, hi, hiv⟩ := Option.map_eq_some_iff.1 hmask
  have hmem := List.mem_of_find?_eq_some hi
  have hid : i.id = idMaskedIMEISV := by simpa using List.find?_some hi
  have hne : (idMaskedIMEISV != idCEmodeBrestricted) = true := by decide
  have huse : ∀ x : NgMsg, x.ep = m.ep → i ∈ x.ies →
      Gnb.eff (.useIe m.ep idMaskedIMEISV v) ∈ Gnb.uses cfg x Gnb.dlAlways Gnb.dlCond := by
    intro x hx hix
    refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨hix, ?_⟩, by rw [hx, hid, hiv]⟩
    have hc : Gnb.dlCond.contains idMaskedIMEISV = true := by decide
    rw [hid, hc, hs]
    simp
  simp only [Gnb.onDlNas, hup, ha, hm, hp, hv, hap, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]
  refine List.mem_append_right _ (huse _ ?_ ?_)
  · split <;> rfl
  · split
    · exact hmem
    · exact List.mem_filter.2 ⟨hmem, by rw [hid]; exact hne⟩

/-! ## NG Setup precedes UE-associated procedures -/

/-- No INITIAL UE MESSAGE before the NG Setup is done. -/
theorem onInitialUe_requires_up (cfg : GnbCfg) (st : GnbState) (p : InitialUeParams) (h : st.phase ≠ .up) :
    Gnb.onInitialUe cfg st p = (st, [.inr (.refused .initialUEMessage)]) := by
  simp [Gnb.onInitialUe, h, Gnb.eff]

theorem onUplinkNas_requires_up (st : GnbState) (ran : Nat) (pdu uli : Val) (h : st.phase ≠ .up) :
    Gnb.onUplinkNas st ran pdu uli = (st, [.inr (.refused .uplinkNASTransport)]) := by
  unfold Gnb.onUplinkNas
  cases hp : st.phase <;> simp_all [Gnb.eff]

theorem onNasNotDelivered_requires_up (st : GnbState) (ran : Nat) (pdu : Val) (c : Cause)
    (h : st.phase ≠ .up) :
    Gnb.onNasNotDelivered st ran pdu c = (st, [.inr (.refused .nasNonDeliveryIndication)]) := by
  unfold Gnb.onNasNotDelivered
  cases hp : st.phase <;> simp_all [Gnb.eff]

/-- The AMF sends no DOWNLINK NAS TRANSPORT before the NG Setup is done. -/
theorem onDownlinkNas_requires_up (st : AmfState) (d : DlNas) (h : st.phase ≠ .up) :
    Amf.onDownlinkNas st d = (st, [.inr (.refused .downlinkNASTransport)]) := by
  simp [Amf.onDownlinkNas, h, Amf.eff]

/-- Machine level: the environment triggers of UE-associated signalling send nothing before
the NG Setup. -/
theorem gnb_ue_needs_ng_setup (cfg : GnbCfg) (st : GnbState) (p : InitialUeParams)
    (h : st.phase ≠ .up) :
    peerMsgs ((gnb cfg).step st (.inr (.initialUe p))).2 = [] := by
  simp [gnb, Gnb.machine, Gnb.onEnv, onInitialUe_requires_up cfg st p h, peerMsgs]

theorem amf_ue_needs_ng_setup (cfg : AmfCfg) (st : AmfState) (d : DlNas) (h : st.phase ≠ .up) :
    peerMsgs ((amf cfg).step st (.inr (.downlinkNas d))).2 = [] := by
  simp [amf, Amf.machine, Amf.onEnv, onDownlinkNas_requires_up st d h, peerMsgs, Amf.eff]

/-- NG Setup is the first procedure: while no setup is done (or pending), the node initiates
nothing else among the UE-associated procedures and re-initiates the setup only when no Time to
Wait runs. -/
theorem onStartSetup_wait (st : GnbState) (r : SetupReq) (h : st.waitSetup ≠ 0) :
    Gnb.onStartSetup st r = (st, [.inr (.refused .ngSetup)]) := by
  simp [Gnb.onStartSetup, h, Gnb.eff]

theorem onStartSetup_sends (st : GnbState) (r : SetupReq) (h : st.phase = .down) (hw : st.waitSetup = 0) :
    Gnb.onStartSetup st r =
      ({ st with phase := .setupPending, proposedRetain := r.retain }, [.inl (Gnb.setupReqMsg r)]) := by
  simp [Gnb.onStartSetup, h, hw, Gnb.send]

/-! ## A response only after a matching request, and once -/

theorem onSetupResponse_needs_request (cfg : GnbCfg) (st : GnbState) (m : NgMsg)
    (h : st.phase ≠ .setupPending) :
    Gnb.onSetupResponse cfg st m = (st, [.inr (.localError .ngSetup)]) := by
  simp [Gnb.onSetupResponse, h, Gnb.eff]

theorem onSetupFailure_needs_request (st : GnbState) (m : NgMsg) (h : st.phase ≠ .setupPending) :
    Gnb.onSetupFailure st m = (st, [.inr (.localError .ngSetup)]) := by
  simp [Gnb.onSetupFailure, h, Gnb.eff]

/-- An outcome of the setup leaves no setup pending: the node is up, or down. -/
theorem onSetupResponse_done (cfg : GnbCfg) (st : GnbState) (m : NgMsg)
    (hp : st.phase = .setupPending) :
    (Gnb.onSetupResponse cfg st m).1.phase = .up ∨ (Gnb.onSetupResponse cfg st m).1 = st := by
  unfold Gnb.onSetupResponse
  simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · left; split <;> rfl
  · right; rfl

theorem onSetupFailure_done (st : GnbState) (m : NgMsg) (hp : st.phase = .setupPending) :
    (Gnb.onSetupFailure st m).1.phase = .down ∨ (Gnb.onSetupFailure st m).1 = st := by
  unfold Gnb.onSetupFailure
  simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · left; rfl
  · right; rfl

/-- The NG Setup clears the AMF overload state at the NG-RAN node. -/
theorem onSetupResponse_clears_overload (cfg : GnbCfg) (st : GnbState) (m : NgMsg)
    (hp : st.phase = .setupPending) :
    (Gnb.onSetupResponse cfg st m).1.phase = .up →
      (Gnb.onSetupResponse cfg st m).1.overloads = [] ∧
      (Gnb.onSetupResponse cfg st m).1.amfOverloaded = false := by
  unfold Gnb.onSetupResponse
  simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · intro _
    split <;> exact ⟨rfl, rfl⟩
  · intro h; simp [hp] at h

theorem onRanCfgAck_needs_request (st : GnbState) (h : st.ranCfgPending = none) :
    Gnb.onRanCfgAck st = (st, [.inr (.localError .ranConfigurationUpdate)]) := by
  simp [Gnb.onRanCfgAck, h, Gnb.eff]

theorem onRanCfgAck_clears (st : GnbState) (m : NgMsg) (h : st.ranCfgPending = some m) :
    (Gnb.onRanCfgAck st).1.ranCfgPending = none := by
  simp [Gnb.onRanCfgAck, h]

theorem onResetAck_needs_request (st : GnbState) (h : st.resetPending = 0) :
    Gnb.onResetAck st = (st, [.inr (.localError .ngReset)]) := by
  simp [Gnb.onResetAck, h, Gnb.eff]

theorem onResetAck_decrements (st : GnbState) (h : st.resetPending ≠ 0) :
    (Gnb.onResetAck st).1.resetPending = st.resetPending - 1 := by
  simp [Gnb.onResetAck, h]

theorem amf_onResetAck_needs_request (st : AmfState) (h : st.resetPending = 0) :
    Amf.onResetAck st = (st, [.inr (.localError .ngReset)]) := by
  simp [Amf.onResetAck, h, Amf.eff]

theorem amf_onCfgUpdateAck_needs_request (st : AmfState) (h : st.cfgPending = none) :
    Amf.onCfgUpdateAck st = (st, [.inr (.localError .amfConfigurationUpdate)]) := by
  simp [Amf.onCfgUpdateAck, h, Amf.eff]

theorem amf_onCfgUpdateAck_clears (st : AmfState) (m : NgMsg) (h : st.cfgPending = some m) :
    (Amf.onCfgUpdateAck st).1.cfgPending = none := by
  simp [Amf.onCfgUpdateAck, h]

theorem onRemovalResponse_needs_request (cfg : GnbCfg) (st : GnbState) (m : NgMsg)
    (h : st.removalPending = false) :
    Gnb.onRemovalResponse cfg st m = (st, [.inr (.localError .ngRemoval)]) := by
  simp [Gnb.onRemovalResponse, h, Gnb.eff]

/-- After the NG Removal the interface is down and the application level data is erased. -/
theorem onRemovalResponse_clean (cfg : GnbCfg) (st : GnbState) (m : NgMsg)
    (h : st.removalPending = true) :
    (Gnb.onRemovalResponse cfg st m).1.phase = .down ∧
    (Gnb.onRemovalResponse cfg st m).1.removalPending = false ∧
    (Gnb.onRemovalResponse cfg st m).1.servedGuamis = [] := by
  simp [Gnb.onRemovalResponse, h]

/-- During a Time to Wait no RAN Configuration Update is initiated. -/
theorem onStartRanCfg_wait (st : GnbState) (u : RanCfgUpdate) (h : st.waitRanCfg ≠ 0) :
    Gnb.onStartRanCfg st u = (st, [.inr (.refused .ranConfigurationUpdate)]) := by
  simp [Gnb.onStartRanCfg, h, Gnb.eff]

theorem amf_onStartCfgUpdate_wait (st : AmfState) (u : AmfCfgUpdate) (h : st.waitCfg ≠ 0) :
    Amf.onStartCfgUpdate st u = (st, [.inr (.refused .amfConfigurationUpdate)]) := by
  simp [Amf.onStartCfgUpdate, h, Amf.eff]

/-- A pending RAN Configuration Update can be re-initiated only with identical content. -/
theorem onStartRanCfg_retry (st : GnbState) (u : RanCfgUpdate) (p : NgMsg) (hp : st.phase = .up)
    (hw : st.waitRanCfg = 0) (h : st.ranCfgPending = some p) :
    Gnb.onStartRanCfg st u =
      if p == Gnb.ranCfgUpdateMsg u then (st, [.inl (Gnb.ranCfgUpdateMsg u)])
      else (st, [.inr (.refused .ranConfigurationUpdate)]) := by
  simp [Gnb.onStartRanCfg, hp, hw, h, Gnb.send, Gnb.eff]

/-! ## Overload -/

theorem onOverloadStart_overloaded (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (h : st.phase = .up) :
    (Gnb.onOverloadStart cfg st m).1.amfOverloaded = true := by
  simp [Gnb.onOverloadStart, h]

/-- OVERLOAD STOP without GUAMI list ends every overload action. -/
theorem onOverloadStop_all (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (h : st.phase = .up)
    (hg : (if cfg.supports idGUAMIList then ((m.find? idGUAMIList).bind guamiListOf).getD [] else [])
      = []) :
    (Gnb.onOverloadStop cfg st m).1.overloads = [] ∧
    (Gnb.onOverloadStop cfg st m).1.amfOverloaded = false := by
  unfold Gnb.onOverloadStop
  simp [h, hg]

/-! ## Paging -/

/-- A page is generated in every cell of a tracking area of the list, once per cell. -/
theorem onPaging_pages (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (tais : List Tai)
    (h : (m.find? idTAIListForPaging).bind taiListOf = some tais) :
    (Gnb.onPaging cfg st m).2.length = (cfg.cells.filter (tais.contains ·.tai)).length := by
  simp [Gnb.onPaging, h]

theorem onPaging_cells (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (tais : List Tai)
    (h : (m.find? idTAIListForPaging).bind taiListOf = some tais) (c : Nat) (t : Nat) (u : List NgIE) :
    Sum.inr (GnbOut.page c t u) ∈ (Gnb.onPaging cfg st m).2 →
      ∃ cell ∈ cfg.cells, cell.id = c ∧ cell.tai ∈ tais := by
  intro hm
  simp [Gnb.onPaging, h, Gnb.eff] at hm
  obtain ⟨cell, ⟨hc, ht⟩, rfl, _⟩ := hm
  exact ⟨cell, hc, rfl, by simpa using ht⟩


/-! ## UE NGAP ID pairs -/

theorem inConns_of_mem (l : List Conn) (c : Conn) (h : c ∈ l) : inConns l c = true := by
  simp only [inConns, List.any_eq_true]
  exact ⟨c, h, by simp⟩

/-- A UE-associated message that is accepted carries a pair of identifiers that is in the
connection table (`apReceive` raises no Error Indication only for an established pair). -/
theorem apReceiveWith_other_mem (b : Bool) (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat)
    (h : (apReceiveWith b tbl f c (.other l r false)).errorIndication = none) :
    (⟨some l, some r⟩ : Conn) ∈ tbl := by
  by_cases hm : (⟨some l, some r⟩ : Conn) ∈ tbl
  · exact hm
  · rw [apReceiveWith_other_error b tbl f l r c false hm] at h
    simp at h

theorem apReceive_other_mem (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat)
    (h : (apReceive tbl f c (.other l r false)).errorIndication = none) :
    (⟨some l, some r⟩ : Conn) ∈ tbl :=
  apReceiveWith_other_mem false tbl f c l r h

/-- A first returned message that is accepted leaves the pair established. -/
theorem apReceiveWith_firstReturned_mem (b : Bool) (tbl : List Conn) (f : Nat) (c : Cause)
    (l r : Nat)
    (h : (apReceiveWith b tbl f c (.firstReturned l r)).errorIndication = none) :
    (⟨some l, some r⟩ : Conn) ∈ (apReceiveWith b tbl f c (.firstReturned l r)).table := by
  simp only [apReceiveWith] at h ⊢
  by_cases h1 : (tbl.any fun c => c.loc == some l && c.rem.isNone) = true
  · simp only [h1, ite_true]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, hl, hr⟩ := h1
    simp only [List.mem_map]
    refine ⟨x, hx, ?_⟩
    obtain ⟨xl, xr⟩ := x
    simp_all
  · by_cases h2 : (tbl.any fun c => c.loc == some l && c.rem == some r) = true
    · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨x, hx, hl, hr⟩ := h2
      obtain ⟨xl, xr⟩ := x
      simp_all
    · simp [h1, h2] at h

theorem apReceive_firstReturned_mem (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat)
    (h : (apReceive tbl f c (.firstReturned l r)).errorIndication = none) :
    (⟨some l, some r⟩ : Conn) ∈ (apReceive tbl f c (.firstReturned l r)).table :=
  apReceiveWith_firstReturned_mem false tbl f c l r h

/-- The NG-RAN node sends an uplink NAS PDU only on an established connection, with the
identifiers of that connection. -/
theorem onUplinkNas_pair (st : GnbState) (ran : Nat) (pdu uli : Val) (m : NgMsg)
    (h : Sum.inl m ∈ (Gnb.onUplinkNas st ran pdu uli).2) :
    st.phase = .up ∧ m.ranUeId = some ran ∧
      ∃ amf, m.amfUeId = some amf ∧ (⟨some ran, some amf⟩ : Conn) ∈ st.conns := by
  unfold Gnb.onUplinkNas at h
  rcases he : Gnb.establishedAmf st ran with _ | amf
  · cases hp : st.phase <;> simp_all [Gnb.eff]
  · cases hp : st.phase <;> simp_all [Gnb.eff]
    · simp only [Gnb.send, Sum.inl.injEq] at h
      subst h
      simp [mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?, idAMFUENGAPID, idRANUENGAPID,
        idNASPDU, idUserLocationInformation]
      unfold Gnb.establishedAmf at he
      cases hf : st.conns.find? (·.loc == some ran) with
      | none => simp [hf] at he
      | some c =>
        simp only [hf, Option.bind_some] at he
        have hm := List.mem_of_find?_eq_some hf
        have hl := List.find?_some hf
        obtain ⟨cl, cr⟩ := c
        simp only [beq_iff_eq] at hl
        simp only at he
        subst he; subst hl
        exact hm

/-- After an NG RESET no connection of the scope remains at the NG-RAN node. -/
theorem onReset_removes_scope (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (s : ResetScope)
    (hup : st.phase = .up) (hs : resetScopeOf m = some s) :
    ∀ c ∈ (Gnb.onReset cfg st m).1.conns, scopeMatches true s c = false := by
  intro c hc
  simp only [Gnb.onReset, hup, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs,
    Gnb.releaseConns, splitScope, List.mem_filter] at hc
  cases hm : scopeMatches true s c
  · rfl
  · have := inConns_of_mem (st.conns.filter (scopeMatches true s ·)) c
      (List.mem_filter.mpr ⟨hc.1, hm⟩)
    simp [this] at hc


/-! ## Exactly one reply per request -/

theorem peerMsgs_append {o : Type} (a b : List (NgMsg ⊕ o)) :
    peerMsgs (a ++ b) = peerMsgs a ++ peerMsgs b := by
  simp [peerMsgs, List.filterMap_append]

theorem peerMsgs_map_inr {o β : Type} (l : List β) (g : β → o) :
    peerMsgs (l.map fun x => (Sum.inr (g x) : NgMsg ⊕ o)) = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [peerMsgs]

theorem amf_releaseConns_peerMsgs (st : AmfState) (rel : List Conn) :
    peerMsgs (Amf.releaseConns st rel).2 = [] := by
  simp only [Amf.releaseConns, Amf.eff]
  exact peerMsgs_map_inr _ (fun a => AmfOut.releaseUe a)

theorem amf_uses_peerMsgs (cfg : AmfCfg) (m : NgMsg) (a c : List Nat) :
    peerMsgs (Amf.uses cfg m a c) = [] := by
  simp only [Amf.uses, Amf.eff]
  exact peerMsgs_map_inr _ (fun (i : NgIE) => AmfOut.useIe m.ep i.id i.val)

/-- The AMF answers an NG SETUP REQUEST (with a SupportedTAList) with exactly one message, an
NG SETUP RESPONSE or an NG SETUP FAILURE; the other outputs are effects. -/
theorem onSetupRequest_one_reply (cfg : AmfCfg) (st : AmfState) (m : NgMsg) (ta : Val)
    (h : m.find? idSupportedTAList = some ta) :
    (peerMsgs (Amf.onSetupRequest cfg st m).2).length = 1 ∧
    ∀ r ∈ peerMsgs (Amf.onSetupRequest cfg st m).2, r.ep = .ngSetup ∧ r.kind ≠ .initiating := by
  unfold Amf.onSetupRequest
  simp only [h]
  split
  · simp [peerMsgs, Amf.send, Amf.eff, Amf.setupFailureMsg, mkMsg, NgMsg.lift]
  split
  · simp [peerMsgs, Amf.send, Amf.eff, Amf.setupFailureMsg, mkMsg, NgMsg.lift]
  split
  · simp [peerMsgs, Amf.send, Amf.eff, Amf.setupFailureMsg, mkMsg, NgMsg.lift]
  · simp only [peerMsgs_append]
    split <;>
      simp only [amf_uses_peerMsgs, amf_releaseConns_peerMsgs, List.append_nil] <;>
      simp [peerMsgs, Amf.send, Amf.eff, mkMsg, NgMsg.lift]

/-! ## Procedure order and Time to Wait -/

/-- NG Setup is the first procedure the NG-RAN node initiates: while the setup is not done, no
trigger of its own sends anything but the NG SETUP REQUEST. The ERROR INDICATION of clause 10
(`reportError`, and the answer to an incompatible message) is a reaction, not counted here. -/
@[req "REQ-38413-8.7.1.1-001"]
theorem ng_setup_first (cfg : GnbCfg) (st : GnbState) (e : GnbEnv) (h : st.phase ≠ .up)
    (hr : ∀ ids c d, e ≠ .reportError ids c d) (m : NgMsg)
    (hm : Sum.inl m ∈ (Gnb.onEnv cfg st e).2) : m.ep = .ngSetup := by
  have hu : (st.phase != .up) = true := by simpa using h
  cases e with
  | tick => simp [Gnb.onEnv, Gnb.onTick] at hm
  | tnlUp => simp [Gnb.onEnv] at hm
  | startSetup r =>
    simp only [Gnb.onEnv, Gnb.onStartSetup] at hm
    split at hm
    · simp [Gnb.send] at hm; subst hm; rfl
    · simp [Gnb.eff] at hm
  | ranConfigUpdate u => simp [Gnb.onEnv, Gnb.onStartRanCfg, hu, Gnb.eff] at hm
  | initialUe p => simp [Gnb.onEnv, Gnb.onInitialUe, hu, Gnb.eff] at hm
  | uplinkNas r p u =>
    simp only [Gnb.onEnv, Gnb.onUplinkNas] at hm
    split at hm
    · exact absurd ‹st.phase = .up› h
    · simp [Gnb.eff] at hm
  | nasNotDelivered r p c =>
    simp only [Gnb.onEnv, Gnb.onNasNotDelivered] at hm
    split at hm
    · exact absurd ‹st.phase = .up› h
    · simp [Gnb.eff] at hm
  | ueCapRetrieved r =>
    simp only [Gnb.onEnv, Gnb.onUeCapRetrieved] at hm
    split at hm
    · split at hm <;> simp [Gnb.eff] at hm
    · simp at hm
  | startReset c s => simp [Gnb.onEnv, Gnb.onStartReset, hu, Gnb.eff] at hm
  | startRemoval i =>
    have : (st.phase == .up) = false := by simpa using h
    simp [Gnb.onEnv, Gnb.onStartRemoval, this, Gnb.eff] at hm
  | uplinkSon ies => simp [Gnb.onEnv, Gnb.onUplinkSon, hu, Gnb.eff] at hm
  | reportError ids c d => exact absurd rfl (hr ids c d)

/-- The NG-RAN node after `k` seconds. -/
def gnbAfter (st : GnbState) : Nat → GnbState
  | 0 => st
  | k + 1 => (Gnb.onTick (gnbAfter st k)).1

theorem gnbAfter_waitSetup (st : GnbState) (k : Nat) :
    (gnbAfter st k).waitSetup = st.waitSetup - k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gnbAfter, Gnb.onTick, ih]; omega

theorem gnbAfter_waitRanCfg (st : GnbState) (k : Nat) :
    (gnbAfter st k).waitRanCfg = st.waitRanCfg - k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [gnbAfter, Gnb.onTick, ih]; omega

/-- After an NG SETUP FAILURE with a Time to Wait, no new NG Setup is initiated before at
least that many seconds have elapsed. -/
@[req "REQ-38413-8.7.1.3-002"]
theorem ng_setup_retry_waits (st : GnbState) (m : NgMsg) (c : Cause) (w k : Nat) (r : SetupReq)
    (hp : st.phase = .setupPending) (hc : (m.find? idCause).bind causeOf = some c)
    (hw : (m.find? idTimeToWait).bind timeToWaitOf = some w) (hk : k < timeToWaitSeconds w) :
    let st' := gnbAfter (Gnb.onSetupFailure st m).1 k
    Gnb.onStartSetup st' r = (st', [Gnb.eff (.refused .ngSetup)]) := by
  intro st'
  have h0 : (Gnb.onSetupFailure st m).1.waitSetup = timeToWaitSeconds w := by
    simp [Gnb.onSetupFailure, hp, hc, hw]
  have h1 : (st'.waitSetup == 0) = false := by
    simp only [st', gnbAfter_waitSetup, h0, beq_eq_false_iff_ne, ne_eq]; omega
  simp [Gnb.onStartSetup, h1]

/-- After a RAN CONFIGURATION UPDATE FAILURE with a Time to Wait, no new RAN Configuration
Update is initiated before at least that many seconds have elapsed. -/
@[req "REQ-38413-8.7.2.3-002"]
theorem ran_cfg_retry_waits (st : GnbState) (m p : NgMsg) (c : Cause) (w k : Nat)
    (u : RanCfgUpdate) (hp : st.ranCfgPending = some p)
    (hc : (m.find? idCause).bind causeOf = some c)
    (hw : (m.find? idTimeToWait).bind timeToWaitOf = some w) (hk : k < timeToWaitSeconds w) :
    let st' := gnbAfter (Gnb.onRanCfgFailure st m).1 k
    Gnb.onStartRanCfg st' u = (st', [Gnb.eff (.refused .ranConfigurationUpdate)]) := by
  intro st'
  have h0 : (Gnb.onRanCfgFailure st m).1.waitRanCfg = timeToWaitSeconds w := by
    simp [Gnb.onRanCfgFailure, hp, hc, hw]
  have h1 : (st'.waitRanCfg != 0) = true := by
    simp only [st', gnbAfter_waitRanCfg, h0, bne_iff_ne, ne_eq]; omega
  simp [Gnb.onStartRanCfg, h1]

/-- The AMF after `k` seconds. -/
def amfAfter (st : AmfState) : Nat → AmfState
  | 0 => st
  | k + 1 => (Amf.onTick (amfAfter st k)).1

theorem amfAfter_waitCfg (st : AmfState) (k : Nat) : (amfAfter st k).waitCfg = st.waitCfg - k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [amfAfter, Amf.onTick, ih]; omega

/-- After an AMF CONFIGURATION UPDATE FAILURE with a Time to Wait, no new AMF Configuration
Update is initiated before at least that many seconds have elapsed. -/
@[req "REQ-38413-8.7.3.3-002"]
theorem amf_cfg_retry_waits (st : AmfState) (m p : NgMsg) (c : Cause) (w k : Nat)
    (u : AmfCfgUpdate) (hp : st.cfgPending = some p)
    (hc : (m.find? idCause).bind causeOf = some c)
    (hw : (m.find? idTimeToWait).bind timeToWaitOf = some w) (hk : k < timeToWaitSeconds w) :
    let st' := amfAfter (Amf.onCfgUpdateFailure st m).1 k
    Amf.onStartCfgUpdate st' u = (st', [Amf.eff (.refused .amfConfigurationUpdate)]) := by
  intro st'
  have h0 : (Amf.onCfgUpdateFailure st m).1.waitCfg = timeToWaitSeconds w := by
    simp [Amf.onCfgUpdateFailure, hp, hc, hw]
  have h1 : (st'.waitCfg != 0) = true := by
    simp only [st', amfAfter_waitCfg, h0, bne_iff_ne, ne_eq]; omega
  simp [Amf.onStartCfgUpdate, h1]

/-! ## RAN node names -/

/-- A RAN Node Name received is stored. -/
@[req "REQ-38413-8.7.2.2-006"]
theorem ran_node_name_stored (dec : OpenDec) (m : NgMsg) (old : RanInfo) (n : List Nat)
    (h : m.find? idRANNodeName = some (.chars n)) : (Amf.ranInfoOf dec m old).name = some n := by
  simp [Amf.ranInfoOf, h]

/-- An Extended RAN Node Name received is stored and is the name by which the node is known,
whatever RAN Node Name comes with it (NG SETUP REQUEST and RAN CONFIGURATION UPDATE). -/
@[req "REQ-38413-8.7.1.2-010" "REQ-38413-8.7.2.2-007"]
theorem extended_ran_node_name_used (dec : OpenDec) (m : NgMsg) (old : RanInfo) (n : List Nat)
    (h : (m.find? idExtendedRANNodeName).bind extendedNameOf = some n) :
    Amf.RanInfo.displayName (Amf.ranInfoOf dec m old) = some n := by
  simp [Amf.ranInfoOf, Amf.RanInfo.displayName, h]

/-! ## WAB-gNB support -/

/-- When the AMF accepts an NG SETUP REQUEST with the Additional ULI, it stores the information,
considers that the node supports the WAB-gNB functionality and, if it supports the IE, passes
the information on for determining the location of the served UEs. -/
@[req "REQ-38413-8.7.1.2-020"]
theorem additional_uli_stored_and_wab_gnb (cfg : AmfCfg) (st : AmfState) (m : NgMsg)
    (ta v : Val) (hta : m.find? idSupportedTAList = some ta)
    (hnet : (broadcastNetworksOf cfg.decodeOpen ta).any (Amf.identifiesNetwork cfg) = true)
    (hrat : (Amf.ratsOf m).any cfg.ratSupported = true) (hacc : cfg.accept = true)
    (hu : m.find? idAdditionalULI = some v) :
    (Amf.onSetupRequest cfg st m).1.ran.additionalUli = some v ∧
      Amf.RanInfo.supportsWabGnb (Amf.onSetupRequest cfg st m).1.ran = true ∧
      (cfg.supports idAdditionalULI = true →
        Amf.eff (.useIe m.ep idAdditionalULI v) ∈ (Amf.onSetupRequest cfg st m).2) := by
  have hran : (Amf.onSetupRequest cfg st m).1.ran = Amf.ranInfoOf cfg.decodeOpen m {} := by
    simp only [Amf.onSetupRequest, hta, hnet, hrat, hacc, Bool.not_true, Bool.false_eq_true,
      ite_false]
    split <;> rfl
  have huli : (Amf.ranInfoOf cfg.decodeOpen m {}).additionalUli = some v := by
    simp [Amf.ranInfoOf, hu]
  refine ⟨hran ▸ huli, by simp [Amf.RanInfo.supportsWabGnb, hran, huli], fun hs => ?_⟩
  obtain ⟨i, hi, hiv⟩ := Option.map_eq_some_iff.1 hu
  have hid : i.id = idAdditionalULI := by simpa using List.find?_some hi
  have huse : Amf.eff (.useIe m.ep idAdditionalULI v) ∈
      Amf.uses cfg m Amf.ranAlways Amf.ranCond := by
    refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_of_find?_eq_some hi, ?_⟩, ?_⟩
    · have hc : Amf.ranCond.contains idAdditionalULI = true := by decide
      rw [hid, hc, hs]
      simp
    · rw [hid, hiv]
  simp only [Amf.onSetupRequest, hta, hnet, hrat, hacc, Bool.not_true, Bool.false_eq_true,
    ite_false]
  exact List.mem_append_right _ huse

end FiveGLean.TS38413.Iface
