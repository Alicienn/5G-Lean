/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Theorems

/-!
# One-step facts about the NG-RAN node and the AMF machines

Facts about a single step of `Gnb.machine` / `Amf.machine`, used by the end-to-end theorems of
`FiveGLean/TS38413/Composition`. They are stated for every configuration and every state. Each
handler of `Gnb.lean` / `Amf.lean` is covered; the "boring" handlers (those that neither change the
phase nor add a connection) are proved with one uniform tactic.
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-! ## Message classes -/

/-- Messages of the procedures that use UE-associated signalling among those the NG-RAN node
and the AMF of the `Iface` group exchange. -/
def UeAssoc (m : NgMsg) : Prop :=
  m.ep = .initialUEMessage ∨ m.ep = .uplinkNASTransport ∨ m.ep = .downlinkNASTransport ∨
    m.ep = .nasNonDeliveryIndication ∨ m.ep = .rerouteNASRequest

/-- NG SETUP REQUEST. -/
def IsSetupReq (m : NgMsg) : Prop := m.ep = .ngSetup ∧ m.kind = .initiating

/-- NG SETUP RESPONSE. -/
def IsSetupResp (m : NgMsg) : Prop := m.ep = .ngSetup ∧ m.kind = .successful

/-- A message that the AMF sends only when it releases UE-associated connections: an NG SETUP
RESPONSE that does not retain the UE contexts, an NG RESET (or its acknowledgement), an ERROR
INDICATION (sent after an AP ID error, which releases the connections concerned), an NG REMOVAL
RESPONSE. -/
def RelMsg (m : NgMsg) : Prop :=
  (m.ep = .ngSetup ∧ m.kind = .successful ∧ m.find? idUERetentionInformation = none) ∨
  m.ep = .ngReset ∨ m.ep = .errorIndication ∨ (m.ep = .ngRemoval ∧ m.kind = .successful)

/-- A DOWNLINK NAS TRANSPORT carrying the UE NGAP IDs `(a, r)`. -/
def DlIds (a r : Nat) (m : NgMsg) : Prop :=
  m.ep = .downlinkNASTransport ∧ m.amfUeId = some a ∧ m.ranUeId = some r

/-- The effect of a first returned message on a connection table (`apReceive`). -/
def fillRem (rn a : Nat) (c : Conn) : Conn :=
  if c.loc == some rn && c.rem.isNone then ⟨c.loc, some a⟩ else c

theorem resetAckMsg_ep (e : Bool) (s : ResetScope) : (resetAckMsg e s).ep = .ngReset := by
  cases s <;> simp [resetAckMsg, mkMsg, NgMsg.lift]

theorem resetAckMsg_kind (e : Bool) (s : ResetScope) : (resetAckMsg e s).kind = .successful := by
  cases s <;> simp [resetAckMsg, mkMsg, NgMsg.lift]

theorem apReceive_other_table (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat)
    (h : (apReceive tbl f c (.other l r false)).errorIndication = none) :
    (apReceive tbl f c (.other l r false)).table = tbl := by
  by_cases hm : (⟨some l, some r⟩ : Conn) ∈ tbl
  · rw [apReceive_other_ok tbl f l r c false hm]
  · rw [apReceive_other_error tbl f l r c false hm] at h
    simp at h

/-- The table after a first returned message: a sublist (release or no change) or the original
table with the remote ID filled in. -/
theorem apReceive_firstReturned_table (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat) :
    (apReceive tbl f c (.firstReturned l r)).table.Sublist tbl ∨
      (apReceive tbl f c (.firstReturned l r)).table = tbl.map (fillRem l r) := by
  by_cases h1 : (tbl.any fun c => c.loc == some l && c.rem.isNone) = true
  · right; simp [apReceive, apReceiveWith, h1, fillRem]
  · by_cases h2 : (tbl.any fun c => c.loc == some l && c.rem == some r) = true
    · left; simp [apReceive, apReceiveWith, h1, h2]
    · left; simp only [apReceive, apReceiveWith, h1, h2]; simpa using release_sublist tbl [l, r]

theorem apReceive_other_table_sub (tbl : List Conn) (f : Nat) (c : Cause) (l r : Nat) (b : Bool) :
    (apReceive tbl f c (.other l r b)).table.Sublist tbl := by
  by_cases h : (tbl.any fun c => c.loc == some l && c.rem == some r) = true
  · simp [apReceive, apReceiveWith, h]
  · simp only [apReceive, apReceiveWith, h]; exact release_sublist _ _

/-! ## NG-RAN node -/

abbrev GR := GnbState × List (NgMsg ⊕ GnbOut)

/-- What the handlers that neither set the phase to `up` nor add a connection satisfy. -/
def GBoring (st : GnbState) (r : GR) : Prop :=
  (r.1.phase = .up → st.phase = .up) ∧
  (∀ m ∈ peerMsgs r.2, UeAssoc m → st.phase = .up) ∧
  r.1.conns.Sublist st.conns ∧ r.1.nextRan = st.nextRan

macro "hand" : tactic => `(tactic| (
  try dsimp only
  repeat' split
  all_goals simp_all [GBoring, peerMsgs, UeAssoc, Gnb.releaseConns, Gnb.eff, Gnb.send, Gnb.eiFor,
    Gnb.incompatible, EiContent.toMsg, mkMsg, NgMsg.lift, Gnb.uses, Gnb.setupReqMsg,
    Gnb.amfUpdateFailureMsg, resetMsg, resetAckMsg_ep, resetAckMsg_kind, Gnb.ranCfgUpdateMsg]))

theorem b_paging (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onPaging cfg st m) := by
  unfold Gnb.onPaging; hand

theorem b_mpaging (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onMulticastPaging cfg st m) := by
  unfold Gnb.onMulticastPaging
  split
  · refine ⟨id, fun x hx => ?_, List.Sublist.refl _, rfl⟩
    -- the pages and their DRX values are outputs to the radio side, never NGAP messages
    obtain ⟨o, ho, h⟩ := List.mem_filterMap.1 hx
    obtain ⟨area, _, ho⟩ := List.mem_flatMap.1 ho
    rcases List.mem_cons.1 ho with rfl | ho
    · cases h
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 ho
      cases h
  · hand

theorem b_uplink (st : GnbState) (ran : Nat) (p u : FiveGLean.ASN1.Val) : GBoring st (Gnb.onUplinkNas st ran p u) := by
  unfold Gnb.onUplinkNas; hand

set_option maxHeartbeats 4000000 in
theorem b_amfcfg (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onAmfCfgUpdate cfg st m) := by
  unfold Gnb.onAmfCfgUpdate; hand

theorem b_reset (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onReset cfg st m) := by
  unfold Gnb.onReset; hand

theorem b_startreset (st : GnbState) (c : Cause) (s : ResetScope) : GBoring st (Gnb.onStartReset st c s) := by
  unfold Gnb.onStartReset; hand

theorem b_ranstart (st : GnbState) (u : RanCfgUpdate) : GBoring st (Gnb.onStartRanCfg st u) := by
  unfold Gnb.onStartRanCfg; hand

theorem b_rancfgack (st : GnbState) : GBoring st (Gnb.onRanCfgAck st) := by
  unfold Gnb.onRanCfgAck; hand

theorem b_rancfgfail (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onRanCfgFailure st m) := by
  unfold Gnb.onRanCfgFailure; hand

theorem b_startsetup (st : GnbState) (r : SetupReq) : GBoring st (Gnb.onStartSetup st r) := by
  unfold Gnb.onStartSetup; hand

theorem b_setupfail (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onSetupFailure st m) := by
  unfold Gnb.onSetupFailure; hand

theorem b_nasnd (st : GnbState) (ran : Nat) (pdu : FiveGLean.ASN1.Val) (c : Cause) : GBoring st (Gnb.onNasNotDelivered st ran pdu c) := by
  unfold Gnb.onNasNotDelivered; hand

theorem b_ucap (st : GnbState) (ran : Nat) : GBoring st (Gnb.onUeCapRetrieved st ran) := by
  unfold Gnb.onUeCapRetrieved; hand

theorem b_reroute (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onReroute cfg st m) := by
  unfold Gnb.onReroute; hand

theorem b_resetack (st : GnbState) : GBoring st (Gnb.onResetAck st) := by
  unfold Gnb.onResetAck; hand

theorem b_ei (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onErrorIndication st m) := by
  unfold Gnb.onErrorIndication; hand

theorem b_status (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onStatusIndication cfg st m) := by
  unfold Gnb.onStatusIndication; hand

theorem b_ovstart (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onOverloadStart cfg st m) := by
  unfold Gnb.onOverloadStart; hand

theorem b_ovstop (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onOverloadStop cfg st m) := by
  unfold Gnb.onOverloadStop; hand

theorem b_startrem (st : GnbState) (id : FiveGLean.ASN1.Val) : GBoring st (Gnb.onStartRemoval st id) := by
  unfold Gnb.onStartRemoval; hand

theorem b_remresp (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onRemovalResponse cfg st m) := by
  unfold Gnb.onRemovalResponse; hand

theorem b_remfail (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onRemovalFailure st m) := by
  unfold Gnb.onRemovalFailure; hand

theorem b_upson (st : GnbState) (ies : List NgIE) : GBoring st (Gnb.onUplinkSon st ies) := by
  unfold Gnb.onUplinkSon; hand

theorem b_dnson (cfg : GnbCfg) (st : GnbState) (m : NgMsg) : GBoring st (Gnb.onDownlinkSon cfg st m) := by
  unfold Gnb.onDownlinkSon; hand

theorem b_report (st : GnbState) (ids : Option (Nat × Nat)) (c : Option Cause) (d : Option CritDiag) : GBoring st (Gnb.onReportError st ids c d) := by
  unfold Gnb.onReportError; hand

theorem b_tick (st : GnbState) : GBoring st (Gnb.onTick st) := by
  unfold Gnb.onTick; hand


/-- What a step of the NG-RAN node satisfies, in general. -/
def GAll (st : GnbState) (x : NgMsg ⊕ GnbEnv) (r : GR) : Prop :=
  (r.1.phase = .up → st.phase = .up ∨ ∃ m, x = .inl m ∧ IsSetupResp m) ∧
  (∀ m ∈ peerMsgs r.2, UeAssoc m → st.phase = .up) ∧
  ((r.1.conns.Sublist st.conns ∧ r.1.nextRan = st.nextRan) ∨
   (r.1.conns = st.conns ++ [⟨some st.nextRan, none⟩] ∧ r.1.nextRan = st.nextRan + 1) ∨
   (∃ m a rn, x = .inl m ∧ m.ep = .downlinkNASTransport ∧ m.amfUeId = some a ∧
      m.ranUeId = some rn ∧ r.1.nextRan = st.nextRan ∧ r.1.conns = st.conns.map (fillRem rn a)))

theorem GAll_of_boring {st : GnbState} {x : NgMsg ⊕ GnbEnv} {r : GR} (h : GBoring st r) :
    GAll st x r :=
  ⟨fun hp => Or.inl (h.1 hp), h.2.1, Or.inl ⟨h.2.2.1, h.2.2.2⟩⟩

theorem g_initialUe (cfg : GnbCfg) (st : GnbState) (p : InitialUeParams) :
    GAll st (.inr (.initialUe p)) (Gnb.onInitialUe cfg st p) := by
  unfold Gnb.onInitialUe
  by_cases h : st.phase != .up
  · simp only [h]
    exact GAll_of_boring (by simp_all [GBoring, peerMsgs, Gnb.eff])
  · simp only [h]
    have hp : st.phase = .up := by simpa using h
    rw [ite_eq_right (by simp)]
    cases hA : Gnb.admission cfg st p.rrcCause (p.guami.bind guamiOf)
        ((p.requestedNssai.bind nssaiListOf).getD []) <;> simp only [↓reduceIte] <;>
      (try split) <;>
      first
      | exact ⟨fun _ => Or.inl hp, fun _ _ _ => hp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | exact GAll_of_boring (by simp_all [GBoring, peerMsgs, Gnb.eff])

theorem g_dlNas (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (hep : m.ep = .downlinkNASTransport) :
    GAll st (.inl m) (Gnb.onDlNas cfg st m) := by
  unfold Gnb.onDlNas
  by_cases h : st.phase != .up
  · simp only [h]
    exact GAll_of_boring (by simp_all [GBoring, peerMsgs, Gnb.incompatible, Gnb.eiFor, EiContent.toMsg,
      mkMsg, NgMsg.lift, Gnb.send, UeAssoc])
  · have hp : st.phase = .up := by simpa using h
    rw [ite_eq_right h]
    refine ⟨fun _ => Or.inl hp, fun _ _ _ => hp, ?_⟩
    split
    · rename_i a rn pdu hA hR hP
      by_cases hn : nssaiViolation m = true
      · rw [ite_eq_left hn]; exact Or.inl ⟨List.Sublist.refl _, rfl⟩
      · rw [ite_eq_right hn]
        have hsub : (apReceive st.conns 0 (apErrorCause st.conns rn)
            (if (st.conns.any fun c => c.loc == some rn && c.rem.isNone) = true
              then ApMsg.firstReturned rn a else ApMsg.other rn a false)).table.Sublist st.conns ∨
            (st.conns.any fun c => c.loc == some rn && c.rem.isNone) = true ∧
            (apReceive st.conns 0 (apErrorCause st.conns rn)
            (if (st.conns.any fun c => c.loc == some rn && c.rem.isNone) = true
              then ApMsg.firstReturned rn a else ApMsg.other rn a false)).table
              = st.conns.map (fillRem rn a) := by
          by_cases hF : (st.conns.any fun c => c.loc == some rn && c.rem.isNone) = true
          · simp only [hF, ite_true]
            rcases apReceive_firstReturned_table st.conns 0 (apErrorCause st.conns rn) rn a with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨trivial, h1⟩
          · simp only [hF, Bool.false_eq_true, ite_false]
            exact Or.inl (apReceive_other_table_sub st.conns 0 (apErrorCause st.conns rn) rn a false)
        dsimp only
        split
        · simp only [Gnb.releaseConns]
          exact Or.inl ⟨List.filter_sublist, by simp⟩
        · rcases hsub with h1 | ⟨_, h1⟩
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr (Or.inr ⟨m, a, rn, rfl, hep, hA, hR, rfl, h1⟩)
    · exact Or.inl ⟨List.Sublist.refl _, rfl⟩

theorem g_setupResponse (cfg : GnbCfg) (st : GnbState) (m : NgMsg) (hm : IsSetupResp m) :
    GAll st (.inl m) (Gnb.onSetupResponse cfg st m) := by
  refine ⟨fun _ => Or.inr ⟨m, rfl, hm⟩, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
  · unfold Gnb.onSetupResponse
    try dsimp only
    repeat' split
    all_goals simp_all [peerMsgs, UeAssoc, Gnb.releaseConns, Gnb.eff, Gnb.uses]

theorem b_incompat (st : GnbState) (m : NgMsg) : GBoring st (Gnb.incompatible st m) := by
  unfold Gnb.incompatible; hand

/-- One step of the NG-RAN node machine, for every configuration, state and input. -/
theorem g_step (cfg : GnbCfg) (st : GnbState) (x : NgMsg ⊕ GnbEnv) :
    GAll st x ((gnb cfg).step st x) := by
  rcases x with m | e
  · show GAll st (.inl m) (Gnb.onMsg cfg st m)
    unfold Gnb.onMsg
    split
    all_goals first
      | exact g_dlNas cfg st m (by assumption)
      | exact g_setupResponse cfg st m ⟨by assumption, by assumption⟩
      | (split <;> first
          | (refine GAll_of_boring ?_; apply b_paging) | (refine GAll_of_boring ?_; apply b_mpaging) | (refine GAll_of_boring ?_; apply b_uplink) | (refine GAll_of_boring ?_; apply b_amfcfg) | (refine GAll_of_boring ?_; apply b_reset) | (refine GAll_of_boring ?_; apply b_startreset) | (refine GAll_of_boring ?_; apply b_ranstart) | (refine GAll_of_boring ?_; apply b_rancfgack) | (refine GAll_of_boring ?_; apply b_rancfgfail) | (refine GAll_of_boring ?_; apply b_startsetup) | (refine GAll_of_boring ?_; apply b_setupfail) | (refine GAll_of_boring ?_; apply b_nasnd) | (refine GAll_of_boring ?_; apply b_ucap) | (refine GAll_of_boring ?_; apply b_reroute) | (refine GAll_of_boring ?_; apply b_resetack) | (refine GAll_of_boring ?_; apply b_ei) | (refine GAll_of_boring ?_; apply b_status) | (refine GAll_of_boring ?_; apply b_ovstart) | (refine GAll_of_boring ?_; apply b_ovstop) | (refine GAll_of_boring ?_; apply b_startrem) | (refine GAll_of_boring ?_; apply b_remresp) | (refine GAll_of_boring ?_; apply b_remfail) | (refine GAll_of_boring ?_; apply b_upson) | (refine GAll_of_boring ?_; apply b_dnson) | (refine GAll_of_boring ?_; apply b_report) | (refine GAll_of_boring ?_; apply b_tick) | (refine GAll_of_boring ?_; apply b_incompat))
      | (refine GAll_of_boring ?_; apply b_paging) | (refine GAll_of_boring ?_; apply b_mpaging) | (refine GAll_of_boring ?_; apply b_uplink) | (refine GAll_of_boring ?_; apply b_amfcfg) | (refine GAll_of_boring ?_; apply b_reset) | (refine GAll_of_boring ?_; apply b_startreset) | (refine GAll_of_boring ?_; apply b_ranstart) | (refine GAll_of_boring ?_; apply b_rancfgack) | (refine GAll_of_boring ?_; apply b_rancfgfail) | (refine GAll_of_boring ?_; apply b_startsetup) | (refine GAll_of_boring ?_; apply b_setupfail) | (refine GAll_of_boring ?_; apply b_nasnd) | (refine GAll_of_boring ?_; apply b_ucap) | (refine GAll_of_boring ?_; apply b_reroute) | (refine GAll_of_boring ?_; apply b_resetack) | (refine GAll_of_boring ?_; apply b_ei) | (refine GAll_of_boring ?_; apply b_status) | (refine GAll_of_boring ?_; apply b_ovstart) | (refine GAll_of_boring ?_; apply b_ovstop) | (refine GAll_of_boring ?_; apply b_startrem) | (refine GAll_of_boring ?_; apply b_remresp) | (refine GAll_of_boring ?_; apply b_remfail) | (refine GAll_of_boring ?_; apply b_upson) | (refine GAll_of_boring ?_; apply b_dnson) | (refine GAll_of_boring ?_; apply b_report) | (refine GAll_of_boring ?_; apply b_tick) | (refine GAll_of_boring ?_; apply b_incompat)
  · show GAll st (.inr e) (Gnb.onEnv cfg st e)
    cases e
    all_goals first
      | exact g_initialUe _ _ _
      | (simp only [Gnb.onEnv]; first
          | (refine GAll_of_boring ?_; apply b_paging) | (refine GAll_of_boring ?_; apply b_mpaging) | (refine GAll_of_boring ?_; apply b_uplink) | (refine GAll_of_boring ?_; apply b_amfcfg) | (refine GAll_of_boring ?_; apply b_reset) | (refine GAll_of_boring ?_; apply b_startreset) | (refine GAll_of_boring ?_; apply b_ranstart) | (refine GAll_of_boring ?_; apply b_rancfgack) | (refine GAll_of_boring ?_; apply b_rancfgfail) | (refine GAll_of_boring ?_; apply b_startsetup) | (refine GAll_of_boring ?_; apply b_setupfail) | (refine GAll_of_boring ?_; apply b_nasnd) | (refine GAll_of_boring ?_; apply b_ucap) | (refine GAll_of_boring ?_; apply b_reroute) | (refine GAll_of_boring ?_; apply b_resetack) | (refine GAll_of_boring ?_; apply b_ei) | (refine GAll_of_boring ?_; apply b_status) | (refine GAll_of_boring ?_; apply b_ovstart) | (refine GAll_of_boring ?_; apply b_ovstop) | (refine GAll_of_boring ?_; apply b_startrem) | (refine GAll_of_boring ?_; apply b_remresp) | (refine GAll_of_boring ?_; apply b_remfail) | (refine GAll_of_boring ?_; apply b_upson) | (refine GAll_of_boring ?_; apply b_dnson) | (refine GAll_of_boring ?_; apply b_report) | (refine GAll_of_boring ?_; apply b_tick) | (refine GAll_of_boring ?_; apply b_incompat))
      | (refine GAll_of_boring ?_; simp [Gnb.onEnv, GBoring, peerMsgs])


/-! ## AMF -/

abbrev AR := AmfState × List (NgMsg ⊕ AmfOut)

/-- What the handlers that neither set the phase to `up` nor add a connection nor send an NG SETUP
RESPONSE satisfy. -/
def ABoring (st : AmfState) (r : AR) : Prop :=
  (r.1.phase = .up → st.phase = .up) ∧
  (∀ m ∈ peerMsgs r.2, UeAssoc m → st.phase = .up ∧ (m.ep = .downlinkNASTransport →
     ∃ a rn, m.amfUeId = some a ∧ m.ranUeId = some rn ∧ (⟨some a, some rn⟩ : Conn) ∈ r.1.conns)) ∧
  r.1.conns.Sublist st.conns ∧ r.1.nextAmf = st.nextAmf ∧
  (∀ c ∈ st.conns, c ∈ r.1.conns ∨ ∃ m ∈ peerMsgs r.2, RelMsg m) ∧
  (∀ m ∈ peerMsgs r.2, ¬ IsSetupResp m) ∧
  (∀ p, r.1.cfgPending = some p → st.cfgPending = some p ∨ p.ep = .amfConfigurationUpdate)

theorem pend_self (c : Option NgMsg) (q : NgMsg → Prop) : ∀ p, c = some p → c = some p ∨ q p :=
  fun _ h => Or.inl h

/-- The AMF holds only AMF CONFIGURATION UPDATE messages as pending. -/
def PendOk (st : AmfState) : Prop := ∀ p, st.cfgPending = some p → p.ep = .amfConfigurationUpdate

theorem peerMsgs_filterMap {α o : Type} (l : List α) (g : α → Option (NgMsg ⊕ o))
    (h : ∀ a x, g a = some x → x.isRight = true) : peerMsgs (l.filterMap g) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    cases hg : g a with
    | none => exact ih
    | some x =>
      have := h a x hg
      rcases x with y | y
      · simp at this
      · simpa [peerMsgs] using ih

macro "ahand" : tactic => `(tactic| (
  try dsimp only
  repeat' split
  all_goals simp_all [ABoring, peerMsgs, peerMsgs_append, UeAssoc, IsSetupResp, RelMsg,
    Amf.releaseConns, Amf.eff, Amf.send, Amf.eiFor, Amf.incompatible, EiContent.toMsg, mkMsg,
    NgMsg.lift, Amf.uses, Amf.setupFailureMsg, Amf.ranUpdateFailureMsg, resetMsg,
    resetAckMsg_ep, resetAckMsg_kind, apReceive_other_table, Amf.amfCfgUpdateMsg, Amf.pagingMsg,
    Amf.rerouteMsg, NgMsg.find?]))

theorem ab_uplink (st : AmfState) (m : NgMsg) : ABoring st (Amf.onUplinkNas st m) := by
  unfold Amf.onUplinkNas Amf.checkIds; ahand

theorem ab_nasnd (st : AmfState) (m : NgMsg) : ABoring st (Amf.onNasNonDelivery st m) := by
  unfold Amf.onNasNonDelivery Amf.checkIds; ahand

theorem ab_ranupd (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : ABoring st (Amf.onRanCfgUpdate cfg st m) := by
  unfold Amf.onRanCfgUpdate; ahand

theorem ab_startcfg (st : AmfState) (u : AmfCfgUpdate) : ABoring st (Amf.onStartCfgUpdate st u) := by
  unfold Amf.onStartCfgUpdate; ahand

theorem ab_retry (st : AmfState) (hp : PendOk st) : ABoring st (Amf.onRetryCfgUpdate st) := by
  unfold Amf.onRetryCfgUpdate
  have hp' := hp
  unfold PendOk at hp'
  ahand

theorem ab_cfgack (st : AmfState) : ABoring st (Amf.onCfgUpdateAck st) := by
  unfold Amf.onCfgUpdateAck; ahand

theorem ab_cfgfail (st : AmfState) (m : NgMsg) : ABoring st (Amf.onCfgUpdateFailure st m) := by
  unfold Amf.onCfgUpdateFailure; ahand

theorem ab_startreset (st : AmfState) (c : Cause) (sc : ResetScope) : ABoring st (Amf.onStartReset st c sc) := by
  unfold Amf.onStartReset; ahand

theorem ab_reset (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : ABoring st (Amf.onReset cfg st m) := by
  unfold Amf.onReset; ahand

theorem ab_resetack (st : AmfState) : ABoring st (Amf.onResetAck st) := by
  unfold Amf.onResetAck; ahand

theorem ab_ei (st : AmfState) (m : NgMsg) : ABoring st (Amf.onErrorIndication st m) := by
  unfold Amf.onErrorIndication; ahand

theorem ab_status (st : AmfState) (items : List Unavail) : ABoring st (Amf.onStatusIndication st items) := by
  unfold Amf.onStatusIndication; ahand

theorem ab_ovstart (st : AmfState) (ies : List NgIE) : ABoring st (Amf.onOverloadStart st ies) := by
  unfold Amf.onOverloadStart; ahand

theorem ab_ovstop (st : AmfState) (gs : Option (List Guami)) : ABoring st (Amf.onOverloadStop st gs) := by
  unfold Amf.onOverloadStop; ahand

theorem ab_removal (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : ABoring st (Amf.onRemovalRequest cfg st m) := by
  unfold Amf.onRemovalRequest; ahand

theorem ab_upson (cfg : AmfCfg) (st : AmfState) (m : NgMsg) : ABoring st (Amf.onUplinkSon cfg st m) := by
  have hp : peerMsgs (Amf.sonPairs.filterMap fun (u, d) => (m.find? u).map fun v =>
      if u == idSONConfigurationTransferUL then
        Amf.eff (.forwardSon (Amf.sonTarget cfg u v)
          (mkMsg .downlinkRANConfigurationTransfer .initiating [ie d .ignore v]))
      else Amf.eff (.forwardSonToMme u v)) = [] :=
    peerMsgs_filterMap _ _ (by
      intro a x h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨v, _, rfl⟩ := h
      split <;> rfl)
  unfold Amf.onUplinkSon
  by_cases hu : (st.phase != .up) = true
  · rw [ite_eq_left hu]; ahand
  · rw [ite_eq_right hu]
    refine ⟨by simp, ?_, List.Sublist.refl _, rfl, ?_, ?_, ?_⟩
    · intro m' hm'; rw [show (st, _).2 = _ from rfl, hp] at hm'; simp at hm'
    · intro c hc; exact Or.inl hc
    · intro m' hm'; rw [show (st, _).2 = _ from rfl, hp] at hm'; simp at hm'
    · intro p hp'; exact Or.inl hp'

theorem ab_dnson (st : AmfState) (ies : List NgIE) : ABoring st (Amf.onDownlinkSon st ies) := by
  unfold Amf.onDownlinkSon; ahand

theorem ab_report (st : AmfState) (ids : Option (Nat × Nat)) (c : Option Cause) (d : Option CritDiag) : ABoring st (Amf.onReportError st ids c d) := by
  unfold Amf.onReportError; ahand

theorem ab_tick (st : AmfState) : ABoring st (Amf.onTick st) := by
  unfold Amf.onTick; ahand

theorem ab_incompat (st : AmfState) (m : NgMsg) : ABoring st (Amf.incompatible st m) := by
  unfold Amf.incompatible; ahand


/-- What a step of the AMF satisfies, in general. -/
def AAll (st : AmfState) (x : NgMsg ⊕ AmfEnv) (r : AR) : Prop :=
  (r.1.phase = .up → st.phase = .up ∨
    ∃ m, x = .inl m ∧ IsSetupReq m ∧ ∃ o ∈ peerMsgs r.2, IsSetupResp o) ∧
  (∀ m ∈ peerMsgs r.2, UeAssoc m → st.phase = .up ∧ (m.ep = .downlinkNASTransport →
     ∃ a rn, m.amfUeId = some a ∧ m.ranUeId = some rn ∧ (⟨some a, some rn⟩ : Conn) ∈ r.1.conns)) ∧
  (∀ m ∈ peerMsgs r.2, IsSetupResp m → ∃ m0, x = .inl m0 ∧ IsSetupReq m0) ∧
  (∀ c ∈ st.conns, c ∈ r.1.conns ∨ ∃ m ∈ peerMsgs r.2, RelMsg m) ∧
  ((r.1.conns.Sublist st.conns ∧ r.1.nextAmf = st.nextAmf) ∨
   (∃ rn, r.1.conns = st.conns ++ [⟨some st.nextAmf, some rn⟩] ∧ r.1.nextAmf = st.nextAmf + 1)) ∧
  (∀ p, r.1.cfgPending = some p → st.cfgPending = some p ∨ p.ep = .amfConfigurationUpdate)

theorem AAll_of_boring {st : AmfState} {x : NgMsg ⊕ AmfEnv} {r : AR} (h : ABoring st r) :
    AAll st x r :=
  ⟨fun hp => Or.inl (h.1 hp), h.2.1, fun m hm hs => absurd hs (h.2.2.2.2.2.1 m hm), h.2.2.2.2.1,
    Or.inl ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.2.2⟩

theorem a_initialUe (cfg : AmfCfg) (st : AmfState) (m : NgMsg) :
    AAll st (.inl m) (Amf.onInitialUe cfg st m) := by
  unfold Amf.onInitialUe
  by_cases h : (st.phase != .up) = true
  · rw [ite_eq_left h]; exact AAll_of_boring (ab_incompat st m)
  · rw [ite_eq_right h]
    have hp : st.phase = .up := by simpa using h
    dsimp only
    repeat' split
    all_goals simp_all [AAll, peerMsgs, UeAssoc, IsSetupResp, RelMsg, Amf.eff, apReceive, apReceiveWith]
    all_goals first | (right; exact ⟨_, by simp [apReceive, apReceiveWith], by simp⟩) | skip


theorem a_downlinkNas (st : AmfState) (d : DlNas) (hl : ∀ c ∈ st.conns, c.loc.isSome = true) :
    AAll st (.inr (.downlinkNas d)) (Amf.onDownlinkNas st d) := by
  unfold Amf.onDownlinkNas
  by_cases h : (st.phase != .up) = true
  · rw [ite_eq_left h]; exact AAll_of_boring (by simp [ABoring, peerMsgs, Amf.eff]; intro p hp; exact Or.inl hp)
  · rw [ite_eq_right h]
    have hp : st.phase = .up := by simpa using h
    dsimp only
    rcases hf : st.conns.find? (·.rem == some d.ran) with _ | c
    · simp only [hf]
      refine ⟨fun _ => Or.inl hp, ?_, ?_, ?_, ?_, ?_⟩
      · intro m' hm' _
        simp only [peerMsgs, Amf.send, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm'
        subst hm'
        refine ⟨hp, fun _ => ⟨st.nextAmf, d.ran, by simp [mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?, idAMFUENGAPID, idRANUENGAPID], by simp [mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?, idAMFUENGAPID, idRANUENGAPID], ?_⟩⟩
        simp [apReceive, apReceiveWith]
      · intro m' hm' hs
        simp only [peerMsgs, Amf.send, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm'
        subst hm'
        simp [IsSetupResp, mkMsg, NgMsg.lift] at hs
      · intro c hc; exact Or.inl (by simp [apReceive, apReceiveWith, hc])
      · exact Or.inr ⟨d.ran, by simp [apReceive, apReceiveWith], by simp⟩
      · intro p hp'; exact Or.inl hp'
    · simp only [hf]
      have hc := List.mem_of_find?_eq_some hf
      have hr : c.rem = some d.ran := by simpa using List.find?_some hf
      obtain ⟨l, hl1⟩ := Option.isSome_iff_exists.mp (hl c hc)
      have hcc : c = ⟨some l, some d.ran⟩ := by cases c; simp_all
      refine ⟨fun _ => Or.inl hp, ?_, ?_, ?_, ?_, ?_⟩
      · intro m' hm' _
        simp only [peerMsgs, Amf.send, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm'
        subst hm'
        refine ⟨hp, fun _ => ⟨l, d.ran, ?_, ?_, ?_⟩⟩
        · simp [hl1, mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?, idAMFUENGAPID, idRANUENGAPID]
        · simp [mkMsg, NgMsg.lift, NgMsg.find?, amfIdIE, ranIdIE, ie, nat?, idAMFUENGAPID, idRANUENGAPID]
        · simpa [hcc] using hc
      · intro m' hm' hs
        simp only [peerMsgs, Amf.send, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hm'
        subst hm'
        simp [IsSetupResp, mkMsg, NgMsg.lift] at hs
      · intro c hc; exact Or.inl hc
      · exact Or.inl ⟨List.Sublist.refl _, rfl⟩
      · intro p hp'; exact Or.inl hp'

theorem a_setupRequest (cfg : AmfCfg) (st : AmfState) (m : NgMsg) (hm : IsSetupReq m) :
    AAll st (.inl m) (Amf.onSetupRequest cfg st m) := by
  unfold Amf.onSetupRequest
  dsimp only
  repeat' split
  all_goals simp_all [AAll, peerMsgs, UeAssoc, IsSetupResp, IsSetupReq, RelMsg, Amf.releaseConns, Amf.eff, Amf.send, Amf.uses, Amf.setupFailureMsg, mkMsg, NgMsg.lift, NgMsg.find?, ie, idAMFName, idServedGUAMIList, idRelativeAMFCapacity, idPLMNSupportList, idIABSupported, idMobileIABSupported, idUERetentionInformation]

/-- One step of the AMF machine, for every configuration, state and input, in a state where the
connection table holds local identifiers only and the pending message is an AMF CONFIGURATION
UPDATE. -/
theorem a_step (cfg : AmfCfg) (st : AmfState) (hl : ∀ c ∈ st.conns, c.loc.isSome = true)
    (hp : PendOk st) (x : NgMsg ⊕ AmfEnv) : AAll st x ((amf cfg).step st x) := by
  rcases x with m | e
  · show AAll st (.inl m) (Amf.onMsg cfg st m)
    unfold Amf.onMsg
    split
    all_goals first
      | exact a_initialUe cfg st m
      | exact a_setupRequest cfg st m ⟨by assumption, by assumption⟩
      | exact AAll_of_boring (ab_resetack st)
      | (refine AAll_of_boring ?_; apply ab_uplink) | (refine AAll_of_boring ?_; apply ab_nasnd) | (refine AAll_of_boring ?_; apply ab_startreset) | (refine AAll_of_boring ?_; apply ab_reset) | (refine AAll_of_boring ?_; apply ab_resetack) | (refine AAll_of_boring ?_; apply ab_ei) | (refine AAll_of_boring ?_; apply ab_removal) | (refine AAll_of_boring ?_; apply ab_upson) | (refine AAll_of_boring ?_; apply ab_incompat) | (refine AAll_of_boring ?_; apply ab_ranupd) | (refine AAll_of_boring ?_; apply ab_startcfg) | (refine AAll_of_boring ?_; apply ab_cfgack) | (refine AAll_of_boring ?_; apply ab_cfgfail) | (refine AAll_of_boring ?_; apply ab_status) | (refine AAll_of_boring ?_; apply ab_ovstart) | (refine AAll_of_boring ?_; apply ab_ovstop) | (refine AAll_of_boring ?_; apply ab_dnson) | (refine AAll_of_boring ?_; apply ab_report) | (refine AAll_of_boring ?_; apply ab_tick)
  · show AAll st (.inr e) (Amf.onEnv cfg st e)
    cases e
    all_goals first
      | exact a_downlinkNas st _ hl
      | (refine AAll_of_boring ?_; exact ab_retry st hp)
      | (simp only [Amf.onEnv]; first
          | (refine AAll_of_boring ?_; apply ab_uplink) | (refine AAll_of_boring ?_; apply ab_nasnd) | (refine AAll_of_boring ?_; apply ab_startreset) | (refine AAll_of_boring ?_; apply ab_reset) | (refine AAll_of_boring ?_; apply ab_resetack) | (refine AAll_of_boring ?_; apply ab_ei) | (refine AAll_of_boring ?_; apply ab_removal) | (refine AAll_of_boring ?_; apply ab_upson) | (refine AAll_of_boring ?_; apply ab_incompat) | (refine AAll_of_boring ?_; apply ab_ranupd) | (refine AAll_of_boring ?_; apply ab_startcfg) | (refine AAll_of_boring ?_; apply ab_cfgack) | (refine AAll_of_boring ?_; apply ab_cfgfail) | (refine AAll_of_boring ?_; apply ab_status) | (refine AAll_of_boring ?_; apply ab_ovstart) | (refine AAll_of_boring ?_; apply ab_ovstop) | (refine AAll_of_boring ?_; apply ab_dnson) | (refine AAll_of_boring ?_; apply ab_report) | (refine AAll_of_boring ?_; apply ab_tick))
      | (refine AAll_of_boring ?_
         simp only [Amf.onEnv]
         unfold ABoring
         try dsimp only
         repeat' split
         all_goals simp_all [peerMsgs, Amf.eff, Amf.send, UeAssoc, IsSetupResp, RelMsg, Amf.pagingMsg, Amf.rerouteMsg, mkMsg, NgMsg.lift, NgMsg.find?])

end FiveGLean.TS38413.Composition
