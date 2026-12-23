/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Machine

/-!
# Properties of the miscellaneous procedures (N3)

* `receive_sound`: every response or failure message a node sends in reaction to
  a received message is the response built (`buildResp`) from that very request:
  same procedure, same UE NGAP IDs, same copied IEs. Every other message sent
  is an initiating message.
* `decideEnv_sound`, `decideEnv_consumes`: a response is sent for a request only
  after that request was received and recorded (`serving`), and the decision
  consumes exactly one record, so a request is answered at most once.
* `responseRx_consumes`, `responseRx_unmatched`: a response is accepted only if it
  matches a pending request, which it consumes; an unmatched response changes
  nothing.
* `initiateEnv_pair`, `buildResp_ids`: the UE NGAP ID pairs in the messages
  of the procedures are the established ones.
* properties of the individual procedures (warning broadcast table, trace
  sessions, UE TNLA binding, location reporting, MBS and A-IoT sessions).
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Core

/-! ## Responses are built from the received request -/

/-- Every message sent in reaction to `m` is an initiating message or a response
built from `m`. -/
def RespOK (m : NgMsg) (o : List Out) : Prop :=
  ∀ x, Sum.inl x ∈ o → x.kind = .initiating ∨ ∃ d, buildResp m d = .ok x

theorem awaitDecision_ok (st m es) : RespOK m (awaitDecision st m es).2 := by
  intro x hx
  simp [awaitDecision, effs] at hx

theorem answerNow_ok (st m es d) : RespOK m (answerNow st m es d).2 := by
  intro x hx
  unfold answerNow at hx
  split at hx
  · rename_i r h
    simp [effs] at hx
    subst hx; right; exact ⟨d, h⟩
  · simp [effs] at hx

theorem effs_ok (m es) : RespOK m (effs es) := by
  intro x hx; simp [effs] at hx

theorem nil_ok (m) : RespOK m [] := by intro x hx; simp at hx

theorem init_ok (m x) (h : x.kind = .initiating) : RespOK m [Sum.inl x] := by
  intro y hy; simp at hy; subst hy; exact Or.inl h

theorem RespOK.app {m a b} (ha : RespOK m a) (hb : RespOK m b) : RespOK m (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem RespOK.cons_inr {m} (e : Eff) {b} (hb : RespOK m b) : RespOK m (Sum.inr e :: b) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · cases h
  · exact hb x h

macro "ok_tac" : tactic => `(tactic| (
  repeat' first
    | apply answerNow_ok | apply awaitDecision_ok | apply effs_ok | apply nil_ok
    | (apply init_ok; simp [mkMsg, mkTraceFailure, mkLocFailure, mkLocReport, mkCapInfo])
    | (apply RespOK.app)
    | split))

theorem writeRx_ok (cfg st m) : RespOK m (writeRx cfg st m).2 := by
  unfold writeRx; dsimp only; ok_tac
theorem cancelRx_ok (cfg st m) : RespOK m (cancelRx cfg st m).2 := by
  unfold cancelRx; dsimp only; ok_tac
theorem traceStartRx_ok (cfg st m) : RespOK m (traceStartRx cfg st m).2 := by
  unfold traceStartRx; ok_tac
theorem deactivateRx_ok (cfg st m) : RespOK m (deactivateRx cfg st m).2 := by
  unfold deactivateRx; ok_tac
theorem locControlRx_ok (cfg st m) : RespOK m (locControlRx cfg st m).2 := by
  unfold locControlRx; dsimp only; ok_tac
set_option hygiene false in
macro "kind_tac" : tactic => `(tactic| (
  all_goals first
    | (simp [effs] at hx; done)
    | (simp at hx; subst hx; simp [mkLocReport, mkLocFailure, mkCapInfo, mkMsg])))

theorem locationEnv_kinds (st r uli p ps) :
    ∀ x, Sum.inl x ∈ (locationEnv st r uli p ps).2 → x.kind = .initiating := by
  intro x hx
  unfold locationEnv at hx
  repeat' split at hx
  kind_tac
theorem locationFailedEnv_kinds (st r c a) :
    ∀ x, Sum.inl x ∈ (locationFailedEnv st r c a).2 → x.kind = .initiating := by
  intro x hx
  unfold locationFailedEnv at hx
  repeat' split at hx
  kind_tac
theorem ueCapabilityEnv_kinds (st r c) :
    ∀ x, Sum.inl x ∈ (ueCapabilityEnv st r c).2 → x.kind = .initiating := by
  intro x hx
  unfold ueCapabilityEnv at hx
  repeat' split at hx
  kind_tac

theorem warnRx_ok (cfg side st m) : RespOK m (warnRx cfg side st m).2 := by
  unfold warnRx
  split
  · exact writeRx_ok _ _ _
  · exact cancelRx_ok _ _ _
  · unfold pwsIndicationRx; exact effs_ok _ _
  · unfold pwsIndicationRx; exact effs_ok _ _
  · exact effs_ok _ _

theorem nrppaRx_ok (side st m) : RespOK m (nrppaRx side st m).2 := by
  unfold nrppaRx; ok_tac

theorem traceRx_ok (cfg side st m) : RespOK m (traceRx cfg side st m).2 := by
  unfold traceRx
  split
  · exact traceStartRx_ok _ _ _
  · exact deactivateRx_ok _ _ _
  · unfold traceAmfRx; split <;> (try split) <;> exact effs_ok _ _
  · unfold traceAmfRx; split <;> (try split) <;> exact effs_ok _ _
  · exact effs_ok _ _

theorem locRx_ok (cfg side st m) : RespOK m (locRx cfg side st m).2 := by
  unfold locRx
  split
  · exact locControlRx_ok _ _ _
  · unfold locAmfRx; exact effs_ok _ _
  · unfold locAmfRx; exact effs_ok _ _
  · exact effs_ok _ _

theorem ueRx_ok (cfg side st m) : RespOK m (ueRx cfg side st m).2 := by
  unfold ueRx
  repeat' split
  all_goals first
    | (unfold tnlaRx; split <;> exact effs_ok _ _)
    | (unfold capInfoRx; split <;> exact effs_ok _ _)
    | (unfold capCheckRx; split
       · exact awaitDecision_ok _ _ _
       · exact effs_ok _ _)
    | (unfold capIdMapRx; exact awaitDecision_ok _ _ _)
    | (unfold secRatRx; exact effs_ok _ _)
    | (unfold uplinkRimRx; ok_tac)
    | (unfold downlinkRimRx; split <;> exact effs_ok _ _)
    | exact effs_ok _ _

theorem bcReleaseRequiredRx_ok (st m) : RespOK m (bcReleaseRequiredRx st m).2 := by
  unfold bcReleaseRequiredRx
  split
  · intro x hx
    simp at hx
    subst hx; left; simp [mkMsg]
  · exact effs_ok _ _

theorem mbsRx_ok (cfg side st m) : RespOK m (mbsRx cfg side st m).2 := by
  unfold mbsRx
  repeat' split
  all_goals first
    | exact bcReleaseRequiredRx_ok _ _
    | (unfold bcSetupRx; ok_tac)
    | (unfold bcModifyRx; ok_tac)
    | (unfold bcReleaseRx; ok_tac)
    | (unfold bcTransportRx; ok_tac)
    | (unfold distSetupRx; ok_tac)
    | (unfold distReleaseRx; ok_tac)
    | (unfold mcActivateRx; ok_tac)
    | (unfold mcDeactivateRx; ok_tac)
    | (unfold mcUpdateRx; ok_tac)
    | exact effs_ok _ _

theorem startRelease_ok (m cfg st id) : RespOK m (startRelease cfg st id).2 := by
  unfold startRelease
  dsimp only
  split
  · exact nil_ok _
  · exact init_ok _ _ (by simp [mkAiotRelease, mkMsg])

macro "ok_tac2" : tactic => `(tactic| (
  repeat' first
    | apply answerNow_ok | apply awaitDecision_ok | apply effs_ok | apply nil_ok
    | apply startRelease_ok
    | (apply init_ok; simp [mkMsg, mkTraceFailure, mkLocFailure, mkLocReport, mkCapInfo])
    | (apply RespOK.app)
    | split))

theorem aiotRx_ok (cfg side st m) : RespOK m (aiotRx cfg side st m).2 := by
  unfold aiotRx
  repeat' split
  all_goals first
    | (unfold tssRx; ok_tac2)
    | (unfold tssReportRx; ok_tac2)
    | (unfold inventoryRx; ok_tac2)
    | (unfold commandRx; ok_tac2)
    | (unfold aiotReleaseRx; ok_tac2)
    | (unfold inventoryReportRx; dsimp only; ok_tac2)
    | (unfold aiotReleaseRequestRx; dsimp only; ok_tac2)
    | exact effs_ok _ _

theorem requestRx_ok (cfg side st m) : RespOK m (requestRx cfg side st m).2 := by
  unfold requestRx
  split
  all_goals first
    | exact warnRx_ok _ _ _ _
    | exact nrppaRx_ok _ _ _
    | exact traceRx_ok _ _ _ _
    | exact locRx_ok _ _ _ _
    | exact ueRx_ok _ _ _ _
    | exact mbsRx_ok _ _ _ _
    | exact aiotRx_ok _ _ _ _
    | exact effs_ok _ _

theorem mbsResp_noMsg (cfg side st req resp) :
    ∀ x, Sum.inl x ∉ (mbsResp cfg side st req resp).2 := by
  intro x hx
  unfold mbsResp at hx
  repeat' split at hx
  all_goals simp [effs] at hx

theorem aiotResp_noMsg (st req resp) : ∀ x, Sum.inl x ∉ (aiotResp st req resp).2 := by
  intro x hx
  unfold aiotResp at hx
  repeat' split at hx
  all_goals simp at hx

theorem responseRx_noMsg (cfg side st m) :
    ∀ x, Sum.inl x ∉ (responseRx cfg side st m).2 := by
  intro x hx
  unfold responseRx at hx
  split at hx
  · simp [effs] at hx
  · simp [effs] at hx
    rcases hx with hx | hx
    · exact mbsResp_noMsg _ _ _ _ _ x hx
    · exact aiotResp_noMsg _ _ _ x hx

/-- Every message that a node sends when it receives a message is an initiating
message, or the response built from the received request. -/
theorem receive_sound (cfg side st m) :
    ∀ x, Sum.inl x ∈ (receive cfg side st m).2 →
      x.kind = .initiating ∨ ∃ d, buildResp m d = .ok x := by
  intro x hx
  unfold receive at hx
  dsimp only at hx
  repeat' split at hx
  all_goals first
    | (simp [effs] at hx; done)
    | exact requestRx_ok _ _ _ _ x hx
    | exact absurd hx (responseRx_noMsg _ _ _ _ x)

/-! ## Decisions and responses consume the pending requests -/

theorem commit_noMsg (cfg st req acc) : ∀ x, Sum.inl x ∉ (commit cfg st req acc).2 := by
  intro x hx
  unfold commit mbsCommit tssCommit aiotCommit at hx
  repeat' split at hx
  all_goals simp [effs] at hx

theorem commit_serving (cfg st req acc) : (commit cfg st req acc).1.serving = st.serving := by
  unfold commit mbsCommit tssCommit aiotCommit
  repeat' split
  all_goals simp [mbsSet, aiotSet]

theorem dropPend_length (p : Pend) (l : List (Pend × NgMsg)) (h : ∃ e ∈ l, e.1 == p) :
    (dropPend p l).length + 1 = l.length := by
  induction l with
  | nil => obtain ⟨e, he, _⟩ := h; simp at he
  | cons x xs ih =>
    unfold dropPend
    by_cases hx : (x.1 == p) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ite_false, List.length_cons]
      have : ∃ e ∈ xs, e.1 == p := by
        obtain ⟨e, he, hb⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hb hx
        · exact ⟨e, he, hb⟩
      have := ih this
      omega

/-- A response is sent for a request only after the request was received and
recorded: the response is the one built from a recorded request and the decision. -/
theorem decideEnv_sound (cfg st p d) :
    ∀ x, Sum.inl x ∈ (decideEnv cfg st p d).2 →
      ∃ e ∈ st.serving, (e.1 == p) = true ∧ buildResp e.2 d = .ok x := by
  intro x hx
  unfold decideEnv at hx
  split at hx
  · simp [effs] at hx
  · rename_i e he
    split at hx
    · simp [effs] at hx
    · split at hx
      · simp [effs] at hx
      · rename_i resp hr
        simp [decided] at hx
        rcases hx with hx | hx
        · subst hx
          exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, hr⟩
        · exact absurd hx (commit_noMsg _ _ _ _ x)

theorem decided_serving (cfg st p req resp d) :
    (decided cfg st p req resp d).1.serving = dropPend p st.serving := by
  unfold decided
  simp [commit_serving]

/-- The decision that sends a response consumes exactly one recorded request: the
request is answered at most once. -/
theorem decideEnv_consumes (cfg st p d) (x : NgMsg)
    (hx : Sum.inl x ∈ (decideEnv cfg st p d).2) :
    (decideEnv cfg st p d).1.serving.length + 1 = st.serving.length := by
  obtain ⟨e, he, hb, _⟩ := decideEnv_sound cfg st p d x hx
  unfold decideEnv at hx ⊢
  split at hx
  · simp [effs] at hx
  · split at hx
    · simp [effs] at hx
    · split at hx
      · simp [effs] at hx
      · simp only [decided_serving]
        exact dropPend_length p st.serving ⟨e, he, hb⟩

/-- A response that matches no pending request is unexpected and changes nothing:
a request is not answered twice by the same response. -/
theorem responseRx_unmatched (cfg side st m) (h : st.awaiting.find? (·.1 == pendOf m) = none) :
    responseRx cfg side st m = (st, effs [.unexpected m]) := by
  unfold responseRx; rw [h]

theorem mbsResp_awaiting (cfg side st req resp) : (mbsResp cfg side st req resp).1.awaiting = st.awaiting := by
  unfold mbsResp
  repeat' split
  all_goals simp [mbsSet, mbsDrop]

theorem aiotResp_awaiting (st req resp) : (aiotResp st req resp).1.awaiting = st.awaiting := by
  unfold aiotResp
  repeat' split
  all_goals simp [aiotDrop]

/-- A response that matches a pending request consumes it. -/
theorem responseRx_consumes (cfg side st m) (e) (h : st.awaiting.find? (·.1 == pendOf m) = some e) :
    (responseRx cfg side st m).1.awaiting.length + 1 = st.awaiting.length := by
  unfold responseRx
  rw [h]
  dsimp only
  have key := dropPend_length (pendOf m) st.awaiting
    ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  rw [aiotResp_awaiting, mbsResp_awaiting]
  exact key

/-! ## UE NGAP ID pairs -/

/-- A response carries the UE NGAP IDs of its request (UE-associated
procedures) and none otherwise. -/
theorem buildResp_ids (req : NgMsg) (d : Decision) (r : NgMsg) (h : buildResp req d = .ok r) :
    r.ep = req.ep ∧ r.kind ≠ .initiating ∧
    (ueAssoc req.ep = true → r.amfUeId = req.amfUeId ∧ r.ranUeId = req.ranUeId) := by
  unfold buildResp at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp at h; subst h; refine ⟨by simp [mkMsg], by simp [mkMsg], fun hu => ?_⟩
       first | exact absurd hu (by assumption) | simp)

/-- A UE-associated message sent by the node is sent on an established
connection: some connection of the table has exactly these UE NGAP IDs. -/
theorem sendGate_pair (side st m st') (h : sendGate side st m = .ok st') (hu : ueAssoc m.ep = true) :
    ∃ a r, m.amfUeId = some a ∧ m.ranUeId = some r ∧
      ∃ c ∈ st'.conns, c.loc = some (apPair side a r).1 ∧ c.rem = some (apPair side a r).2 := by
  unfold sendGate at h
  simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i a r hm1 hm2
    refine ⟨a, r, hm1, hm2, ?_⟩
    split at h
    · rename_i hany
      simp at h; subst h
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      obtain ⟨c, hc, h1, h2⟩ := hany
      exact ⟨c, hc, h1, h2⟩
    · split at h
      · simp at h; subst h
        exact ⟨⟨some (apPair side a r).1, some (apPair side a r).2⟩, by simp, rfl, rfl⟩
      · simp at h
  · simp at h

/-! ## Procedures -/

/-- UE TNLA Binding Release: the binding is released and the UE context and NG-U
are kept (8.13.1.2). -/
theorem tnlaRx_keeps (st m r) (h : m.ranUeId = some r) :
    r ∉ (tnlaRx st m).1.bound ∧ (tnlaRx st m).1.kept = st.kept := by
  unfold tnlaRx; rw [h]; simp

theorem tnlaRx_bound_sub (st m) : ∀ x ∈ (tnlaRx st m).1.bound, x ∈ st.bound := by
  intro x hx
  unfold tnlaRx at hx
  split at hx
  · simp at hx; exact hx.1
  · exact hx

/-- PWS Cancel never starts a broadcast. -/
theorem cancelRx_bcasts_sub (cfg st m) : ∀ b ∈ (cancelRx cfg st m).1.bcasts, b ∈ st.bcasts := by
  intro b hb
  unfold cancelRx at hb
  dsimp only at hb
  split at hb
  · exact hb
  · unfold answerNow at hb
    split at hb <;> simp_all [List.mem_filter]

/-- The secondary notification is not broadcast with a number of broadcasts of 0
without the Concurrent Warning Message Indicator (8.9.1.4). -/
theorem secondaryAllowed_zero (r : WriteReq) (h1 : r.concurrent = false) (h2 : r.broadcasts = 0) :
    secondaryAllowed r = false := by
  simp [secondaryAllowed, h1, h2]

/-- A broadcast started by a Write-Replace Warning is in the table for every cell
where it was not already ongoing, and without the Concurrent Warning Message
Indicator it is then the only one of those cells. -/
theorem writeTable_new (st : NodeState) (r : WriteReq) (fresh : List Nat) (c : Nat)
    (hc : c ∈ fresh) : (⟨r.msgId, r.serial, c⟩ : Bcast) ∈ writeTable st r fresh := by
  unfold writeTable
  exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem writeTable_replace (st : NodeState) (r : WriteReq) (fresh : List Nat)
    (hc : r.concurrent = false) :
    ∀ b ∈ writeTable st r fresh, b.cell ∈ fresh → b.msgId = r.msgId ∧ b.serial = r.serial := by
  intro b hb hcell
  unfold writeTable at hb
  simp [hc] at hb
  rcases hb with ⟨_, h2⟩ | ⟨c, _, rfl⟩
  · exact absurd hcell (by simpa using h2)
  · simp

/-- Deactivate Trace stops the trace session of the trace reference. -/
theorem deactivateRx_stops (cfg st m a r tid) (h1 : m.find? idNGRANTraceID = some tid)
    (h2 : m.amfUeId = some a) (h3 : m.ranUeId = some r) (hh : r ∉ st.handover) :
    ∀ t ∈ (deactivateRx cfg st m).1.traces, ¬ (t.ranUe = r ∧ (t.traceId == tid) = true) := by
  intro t ht
  unfold deactivateRx at ht
  simp only [h1, h2, h3] at ht
  have hc : (st.handover.contains r) = false := by simpa using hh
  simp only [hc] at ht
  simp [List.mem_filter] at ht
  rintro ⟨e1, e2⟩
  simp_all

/-- A decision to reject changes no state of the node (no MBS session, timing
reporting or A-IoT session is created or modified). -/
theorem commit_reject (cfg st req) : commit cfg st req false = (st, []) := by
  unfold commit mbsCommit tssCommit aiotCommit
  repeat' split
  all_goals simp_all

/-- Release of a broadcast session removes it. -/
theorem bcReleaseRx_removes (st m s) (h : m.find? idMBSSessionID = some s) :
    ∀ r ∈ (bcReleaseRx st m).1.mbs, (r.session != s) = true := by
  intro r hr
  unfold bcReleaseRx at hr
  simp only [h] at hr
  unfold answerNow at hr
  split at hr
  all_goals
    have h2 : r ∈ (mbsDrop st s).mbs := hr
    simp [mbsDrop, List.mem_filter] at h2
    exact h2.2

/-- A-IoT Session Release Command removes the session of the NG-RAN node. -/
theorem aiotReleaseRx_removes (cfg st m id) (h : aiotId? m = some id) :
    ∀ r ∈ (aiotReleaseRx cfg st m).1.aiot, (r.id != id) = true := by
  intro r hr
  unfold aiotReleaseRx at hr
  simp only [h] at hr
  unfold answerNow at hr
  split at hr
  all_goals
    have h2 : r ∈ (aiotDrop st id).aiot := hr
    simp [aiotDrop, List.mem_filter] at h2
    exact h2.2

/-! ## The machines -/

theorem machine_step_msg (cfg side st m) :
    (machine cfg side).step st (.inl m) = receive cfg side st m := rfl

theorem machine_step_env (cfg side st e) :
    (machine cfg side).step st (.inr e) = envStep cfg side st e := rfl

/-! ## The connection table stays consistent -/

theorem startRelease_conns (cfg st id) : (startRelease cfg st id).1.conns = st.conns := by
  unfold startRelease; dsimp only; split <;> simp

/-- The handlers of the procedures never modify the connection table. -/
macro "conns_tac" : tactic => `(tactic| (
  simp only [requestRx, warnRx, nrppaRx, traceRx, locRx, ueRx, mbsRx, aiotRx,
    writeRx, cancelRx, pwsIndicationRx, traceStartRx, deactivateRx, traceAmfRx,
    locControlRx, locAmfRx, tnlaRx, capInfoRx, capCheckRx, capIdMapRx, secRatRx,
    uplinkRimRx, downlinkRimRx, bcSetupRx, bcModifyRx, bcReleaseRx, bcReleaseRequiredRx,
    bcTransportRx, distSetupRx, distReleaseRx, mcActivateRx, mcDeactivateRx, mcUpdateRx,
    tssRx, tssReportRx, inventoryRx, commandRx, aiotReleaseRx, inventoryReportRx,
    aiotReleaseRequestRx, awaitDecision, answerNow, setLoc, dropLoc,
    mbsSet, mbsDrop, aiotSet, aiotDrop, effs]
  repeat' split
  all_goals (simp [startRelease_conns]; done)))

theorem requestRx_conns (cfg side st m) : (requestRx cfg side st m).1.conns = st.conns := by
  conns_tac

theorem mbsResp_conns (cfg side st req resp) : (mbsResp cfg side st req resp).1.conns = st.conns := by
  unfold mbsResp
  repeat' split
  all_goals simp [mbsSet, mbsDrop]

theorem aiotResp_conns (st req resp) : (aiotResp st req resp).1.conns = st.conns := by
  unfold aiotResp
  repeat' split
  all_goals simp [aiotDrop]

theorem responseRx_conns (cfg side st m) : (responseRx cfg side st m).1.conns = st.conns := by
  unfold responseRx
  split
  · rfl
  · dsimp only
    rw [aiotResp_conns, mbsResp_conns]

theorem consistent_append {tbl : List Conn} (h : Consistent tbl) (loc rem : Nat)
    (hf : ∀ c ∈ tbl, c.loc ≠ some loc) : Consistent (tbl ++ [⟨some loc, some rem⟩]) := by
  intro c hc c' hc' hs he
  simp only [List.mem_append, List.mem_singleton] at hc hc'
  rcases hc with hc | rfl <;> rcases hc' with hc' | rfl
  · exact h c hc c' hc' hs he
  · exact absurd he (by simpa using hf c hc)
  · exact absurd he.symm (by simpa using hf c' hc')
  · rfl

theorem apReceiveWith_other_consistent (b : Bool) {tbl : List Conn} (h : Consistent tbl)
    (fresh : Nat) (cause : Cause)
    (loc rem : Nat) (last : Bool) :
    Consistent (apReceiveWith b tbl fresh cause (.other loc rem last)).table := by
  simp only [apReceiveWith]
  split
  · exact h
  · dsimp only
    exact release_consistent h _

theorem apReceive_other_consistent {tbl : List Conn} (h : Consistent tbl) (fresh : Nat) (cause : Cause)
    (loc rem : Nat) (last : Bool) : Consistent (apReceive tbl fresh cause (.other loc rem last)).table :=
  apReceiveWith_other_consistent false h fresh cause loc rem last

theorem noLoc_of_not_any {tbl : List Conn} {loc : Nat} (h : (tbl.any fun c => c.loc == some loc) = false) :
    ∀ c ∈ tbl, c.loc ≠ some loc := by
  intro c hc he
  have := List.any_eq_false.mp h c hc
  simp [he] at this

theorem gate_ok_consistent (cfg side st m st') (h : Consistent st.conns)
    (hg : gate cfg side st m = .ok st') : Consistent st'.conns := by
  unfold gate at hg
  split at hg
  · simp at hg; subst hg; exact h
  · split at hg
    · dsimp only at hg
      split at hg
      · simp at hg; subst hg
        rename_i hc
        refine consistent_append h _ _ (noLoc_of_not_any ?_)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp_all
      · split at hg
        · simp at hg; subst hg
          exact apReceive_other_consistent h 0 cfg.apCause _ _ false
        · simp at hg
    · simp at hg

theorem gate_drop_consistent (cfg side st m st' es) (h : Consistent st.conns)
    (hg : gate cfg side st m = .drop st' es) : Consistent st'.conns := by
  unfold gate at hg
  split at hg
  · simp at hg
  · split at hg
    · dsimp only at hg
      split at hg
      · simp at hg
      · split at hg
        · simp at hg
        · simp at hg; obtain ⟨rfl, _⟩ := hg
          exact apReceive_other_consistent h 0 cfg.apCause _ _ false
    · simp at hg; obtain ⟨rfl, _⟩ := hg; exact h

theorem sendGate_consistent (side st m st') (h : Consistent st.conns)
    (hs : sendGate side st m = .ok st') : Consistent st'.conns := by
  unfold sendGate at hs
  split at hs
  · simp at hs; subst hs; exact h
  · split at hs
    · dsimp only at hs
      split at hs
      · simp at hs; subst hs; exact h
      · split at hs
        · simp at hs; subst hs
          rename_i hc
          refine consistent_append h _ _ (noLoc_of_not_any ?_)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          simp_all
        · simp at hs
    · simp at hs

theorem receive_consistent (cfg side st m) (h : Consistent st.conns) :
    Consistent (receive cfg side st m).1.conns := by
  unfold receive
  dsimp only
  split
  · exact h
  · split
    · exact h
    · split
      · rename_i st' es hg; exact gate_drop_consistent _ _ _ _ _ _ h hg
      · rename_i st' hg
        have hc := gate_ok_consistent _ _ _ _ _ h hg
        split
        · exact hc
        · split
          · rw [requestRx_conns]; exact hc
          · rw [responseRx_conns]; exact hc

theorem aiotSent_conns (cfg side st m) : (aiotSent cfg side st m).conns = st.conns := by
  unfold aiotSent
  repeat' split
  all_goals simp [aiotSet]

theorem initiated_conns (cfg side st m) : (initiated cfg side st m).1.conns = st.conns := by
  unfold initiated
  dsimp only
  split <;> simp [aiotSent_conns]

theorem initiateEnv_consistent (cfg side st m) (h : Consistent st.conns) :
    Consistent (initiateEnv cfg side st m).1.conns := by
  unfold initiateEnv
  dsimp only
  repeat' split
  all_goals first
    | exact h
    | (rw [initiated_conns]; exact sendGate_consistent _ _ _ _ h ‹sendGate side st _ = .ok _›)

theorem commit_conns (cfg st req acc) : (commit cfg st req acc).1.conns = st.conns := by
  unfold commit mbsCommit tssCommit aiotCommit
  repeat' split
  all_goals simp [mbsSet, aiotSet]

theorem decided_conns (cfg st p req resp d) : (decided cfg st p req resp d).1.conns = st.conns := by
  unfold decided
  simp [commit_conns]

theorem decideEnv_conns (cfg st p d) : (decideEnv cfg st p d).1.conns = st.conns := by
  unfold decideEnv
  repeat' split
  all_goals simp [decided_conns]

theorem followOnDoneEnv_conns (cfg st id) : (followOnDoneEnv cfg st id).1.conns = st.conns := by
  unfold followOnDoneEnv
  repeat' split
  all_goals simp [aiotSet, startRelease_conns]

theorem envStep_consistent (cfg side st e) (h : Consistent st.conns) :
    Consistent (envStep cfg side st e).1.conns := by
  cases e <;> simp only [envStep]
  · exact initiateEnv_consistent _ _ _ _ h
  · rw [decideEnv_conns]; exact h
  · rename_i loc rem
    split
    · exact h
    · rename_i hn
      refine consistent_append h _ _ (noLoc_of_not_any ?_)
      simpa using hn
  all_goals first
    | (simp only [ueContextEnv]; split <;> simpa using h)
    | (simp only [ueContextEnv]; simpa using h)
    | (simp only [setMember]; split <;> simpa using h)
    | (rw [followOnDoneEnv_conns]; exact h)
    | (simp only [ueCapabilityEnv, locationEnv, locationFailedEnv, mbsSessionEnv, dropLoc]
       repeat' split
       all_goals simpa using h)
    | (simpa using h)

/-- The UE-associated connection table stays consistent along every run of
either machine: a local UE NGAP ID identifies at most one connection, so the
pair of UE NGAP IDs of a message cannot be changed by the procedures. -/
theorem machine_consistent (cfg side) :
    (machine cfg side).Stable (fun st => Consistent st.conns) := by
  intro st i h
  cases i with
  | inl m => exact receive_consistent _ _ _ _ h
  | inr e => exact envStep_consistent _ _ _ _ h

/-! ## Establishment of the UE-associated connection -/

/-- A message that establishes the UE-associated logical NG-connection: the AMF sends it with a
UE NGAP ID it has not used for another connection, and by receiving it the NG-RAN node
establishes the connection. -/
@[req "REQ-38413-8.11.1.1-001" "REQ-38413-8.14.2.2-001"]
theorem connection_established_both_sides (cfg : Cfg) (sa sg : NodeState) (m : NgMsg) (a r : Nat)
    (ha : m.amfUeId = some a) (hr : m.ranUeId = some r) (hu : ueAssoc m.ep = true)
    (he : establishes m.ep = true) (hk : m.kind = .initiating)
    (hfa : ∀ c ∈ sa.conns, c.loc ≠ some a)
    (hfg : ∀ c ∈ sg.conns, c.loc ≠ some r ∧ c.rem ≠ some a) :
    (∃ s, sendGate .amf sa m = .ok s ∧ (⟨some a, some r⟩ : Conn) ∈ s.conns) ∧
    (∃ s, gate cfg .gnb sg m = .ok s ∧ (⟨some r, some a⟩ : Conn) ∈ s.conns) := by
  constructor
  · have h1 : sa.conns.any (fun c => c.loc == some a && c.rem == some r) = false := by
      rw [List.any_eq_false]; intro c hc; simp [hfa c hc]
    have h2 : sa.conns.any (fun c => c.loc == some a) = false := by
      rw [List.any_eq_false]; intro c hc; simp [hfa c hc]
    refine ⟨{ sa with conns := sa.conns ++ [⟨some a, some r⟩] }, ?_, by simp⟩
    have hcond : (establishes m.ep && Side.amf == Side.amf && m.kind == MsgKind.initiating &&
        !(sa.conns.any fun c => c.loc == some a)) = true := by rw [he, hk, h2]; rfl
    unfold sendGate
    simp only [hu, ha, hr, apPair, h1, hcond]
    rfl
  · have h1 : sg.conns.any (fun c => c.loc == some r || c.rem == some a) = false := by
      rw [List.any_eq_false]; intro c hc; simp [hfg c hc]
    refine ⟨{ sg with conns := sg.conns ++ [⟨some r, some a⟩] }, ?_, by simp⟩
    have hcond : (m.kind == MsgKind.initiating && establishes m.ep && Side.gnb == Side.gnb &&
        !(sg.conns.any fun c => c.loc == some r || c.rem == some a)) = true := by
      rw [he, hk, h1]; rfl
    unfold gate
    simp only [hu, ha, hr, apPair, hcond]
    rfl

/-! ## Outcomes of a decision -/

/-- A rejection decision on a pending request sends the unsuccessful outcome of the
procedure. -/
theorem reject_sends_failure (cfg : Cfg) (st : NodeState) (p : Pend) (e : Pend × NgMsg)
    (c : Cause) (x : List (Nat × Val)) (resp : NgMsg)
    (h : st.serving.find? (·.1 == p) = some e)
    (hb : buildResp e.2 (.reject c x) = .ok resp) :
    Sum.inl resp ∈ (decideEnv cfg st p (.reject c x)).2 ∧ resp.kind = .unsuccessful := by
  have hm : mbsDecideCheck cfg e.2 (.reject c x) = none := by simp [mbsDecideCheck]
  refine ⟨by simp [decideEnv, h, hm, hb, decided], ?_⟩
  unfold buildResp at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (simp at hb; done)
    | (simp at hb; subst hb; simp [mkMsg])

/-- The NG-RAN node unable to perform an MBS session request answers with the FAILURE
message. -/
@[req "REQ-38413-8.17.1.3-001" "REQ-38413-8.17.2.3-001" "REQ-38413-8.18.3.3-001"
  "REQ-38413-8.18.5.3-001"]
theorem mbs_inability_sends_failure (cfg : Cfg) (st : NodeState) (p : Pend) (e : Pend × NgMsg)
    (c : Cause) (x : List (Nat × Val)) (resp : NgMsg)
    (h : st.serving.find? (·.1 == p) = some e)
    (_hep : e.2.ep = .broadcastSessionSetup ∨ e.2.ep = .broadcastSessionModification ∨
      e.2.ep = .multicastSessionActivation ∨ e.2.ep = .multicastSessionUpdate)
    (hb : buildResp e.2 (.reject c x) = .ok resp) :
    Sum.inl resp ∈ (decideEnv cfg st p (.reject c x)).2 ∧ resp.kind = .unsuccessful :=
  reject_sends_failure cfg st p e c x resp h hb

/-- When the shared NG-U transport cannot be set up, the AMF answers with the FAILURE
message. -/
@[req "REQ-38413-8.17.5.3-001" "REQ-38413-8.18.1.3-001"]
theorem shared_ngu_inability_sends_failure (cfg : Cfg) (st : NodeState) (p : Pend)
    (e : Pend × NgMsg) (c : Cause) (x : List (Nat × Val)) (resp : NgMsg)
    (h : st.serving.find? (·.1 == p) = some e)
    (_hep : e.2.ep = .broadcastSessionTransport ∨ e.2.ep = .distributionSetup)
    (hb : buildResp e.2 (.reject c x) = .ok resp) :
    Sum.inl resp ∈ (decideEnv cfg st p (.reject c x)).2 ∧ resp.kind = .unsuccessful :=
  reject_sends_failure cfg st p e c x resp h hb

/-- The NG-RAN node unable to report timing synchronisation status, or to perform an A-IoT
inventory or command, answers with the FAILURE message. -/
@[req "REQ-38413-8.19.1.3-001" "REQ-38413-8.20.1.3-001" "REQ-38413-8.20.3.3-001"]
theorem ran_inability_sends_failure (cfg : Cfg) (st : NodeState) (p : Pend) (e : Pend × NgMsg)
    (c : Cause) (x : List (Nat × Val)) (resp : NgMsg)
    (h : st.serving.find? (·.1 == p) = some e)
    (_hep : e.2.ep = .timingSynchronisationStatus ∨ e.2.ep = .inventoryRequest ∨
      e.2.ep = .commandRequest)
    (hb : buildResp e.2 (.reject c x) = .ok resp) :
    Sum.inl resp ∈ (decideEnv cfg st p (.reject c x)).2 ∧ resp.kind = .unsuccessful :=
  reject_sends_failure cfg st p e c x resp h hb

/-- The response of a successful outcome carries the values copied from the request. -/
theorem response_copies_echo (m resp : NgMsg) (x : List (Nat × Val))
    (hb : buildResp m (.accept x) = .ok resp) (i : Nat) (hi : i ∈ echoIds m.ep) (v : Val)
    (hv : m.find? i = some v) : (i, v) ∈ pairsOf resp := by
  have hmem : (i, v) ∈ (pendOf m).key := by
    simp only [pendOf, List.mem_filterMap]
    exact ⟨i, hi, by simp [hv]⟩
  have key : (i, v) ∈ pairsOf (mkMsg m.ep .successful ((pendOf m).key ++ x)) := by
    simp only [pairsOf, mkMsg, List.map_map]
    rw [List.mem_map]
    exact ⟨(i, v), (List.mergeSort_perm _ _).mem_iff.2 (List.mem_append_left _ hmem), rfl⟩
  unfold buildResp at hb
  dsimp only at hb
  repeat' split at hb
  all_goals first
    | (simp at hb; done)
    | (simp at hb; subst hb; simpa [pairsOf] using key)

/-- The A-IoT responses carry the AIOTF Identifier and A-IoT Correlation Identifier of the
request, and the COMMAND RESPONSE also the RAN A-IoT Device NGAP ID. -/
@[req "REQ-38413-8.20.1.2-001" "REQ-38413-8.20.3.2-001"]
theorem aiot_response_copies_ids (m resp : NgMsg) (x : List (Nat × Val))
    (hep : m.ep = .inventoryRequest ∨ m.ep = .commandRequest)
    (hb : buildResp m (.accept x) = .ok resp) :
    (∀ v, m.find? idAIOTFIdentifier = some v → (idAIOTFIdentifier, v) ∈ pairsOf resp) ∧
    (∀ v, m.find? idAIoTCorrelationIdentifier = some v →
      (idAIoTCorrelationIdentifier, v) ∈ pairsOf resp) ∧
    (m.ep = .commandRequest → ∀ v, m.find? idRANAIOTDeviceNGAPID = some v →
      (idRANAIOTDeviceNGAPID, v) ∈ pairsOf resp) := by
  refine ⟨fun v hv => response_copies_echo m resp x hb _ ?_ v hv,
    fun v hv => response_copies_echo m resp x hb _ ?_ v hv,
    fun hc v hv => response_copies_echo m resp x hb _ ?_ v hv⟩
  · rcases hep with h | h <;> simp [h, echoIds]
  · rcases hep with h | h <;> simp [h, echoIds]
  · simp [hc, echoIds]

/-- Location dependent multicast session: the request is not sent without the MBS Area Session
ID, and the response carries the same value. -/
@[req "REQ-38413-8.18.1.2-001" "REQ-38413-8.18.2.2-002" "REQ-38413-8.18.5.2-002"]
theorem area_session_id_both_ways (cfg : Cfg) (st : NodeState) (m resp : NgMsg) (s : Val)
    (rec_ : MbsRec) (x : List (Nat × Val))
    (hs : m.find? idMBSSessionID = some s) (hr : mbsRec? st s = some rec_)
    (hl : rec_.locDep = true)
    (hep : m.ep = .distributionSetup ∨ m.ep = .distributionRelease ∨
      m.ep = .multicastSessionUpdate)
    (hc : mbsSendCheck cfg st m = none) (hb : buildResp m (.accept x) = .ok resp) :
    ∃ v, m.find? idMBSAreaSessionID = some v ∧ (idMBSAreaSessionID, v) ∈ pairsOf resp := by
  have hhas : m.has idMBSAreaSessionID = true := by
    cases hb' : m.has idMBSAreaSessionID with
    | true => rfl
    | false =>
      rcases hep with h | h | h <;> simp [mbsSendCheck, hs, hr, h, hl, hb'] at hc
  obtain ⟨v, hv⟩ : ∃ v, m.find? idMBSAreaSessionID = some v := by
    cases hf : m.find? idMBSAreaSessionID with
    | some v => exact ⟨v, rfl⟩
    | none => simp [NgMsg.has, hf] at hhas
  refine ⟨v, hv, response_copies_echo m resp x hb _ ?_ v hv⟩
  rcases hep with h | h | h <;> simp [h, echoIds]

/-- Unicast shared NG-U transport: the DISTRIBUTION RELEASE REQUEST is not sent without the
Shared NG-U TNL Information, and the receiver releases that transport at the MB-SMF. -/
@[req "REQ-38413-8.18.2.2-003"]
theorem unicast_ngu_released (cfg : Cfg) (st st' : NodeState) (m : NgMsg) (s : Val)
    (rec_ : MbsRec) (hs : m.find? idMBSSessionID = some s) (hr : mbsRec? st s = some rec_)
    (hu : rec_.unicast = true) (hep : m.ep = .distributionRelease)
    (hc : mbsSendCheck cfg st m = none) :
    ∃ u, Sum.inr (Eff.mbSmf s "releaseSharedNgu" u) ∈ (distReleaseRx cfg st' m).2 := by
  cases hf : (transferVal cfg m idMBSDistributionReleaseRequestTransfer
      "MBS-DistributionReleaseRequestTransfer") >>= (fun t => V.field? t 2) with
  | none =>
    exfalso
    simp only [mbsSendCheck, hs, hr, hep, hf, hu, Option.isNone_none, Bool.and_self] at hc
    split at hc <;> simp at hc
  | some u =>
    refine ⟨u, ?_⟩
    simp [distReleaseRx, hs, hf, awaitDecision, effs]

/-! ## UE radio capability check -/

/-- A UE RADIO CAPABILITY CHECK REQUEST with neither capability IE, for a UE whose capability
the node does not have: the node asks the UE for it, and sends it to the AMF in a UE RADIO
CAPABILITY INFO INDICATION once obtained. -/
@[req "REQ-38413-8.14.2.2-004"]
theorem missing_capability_requested_and_reported (cfg : Cfg) (st : NodeState) (m : NgMsg)
    (c : CapCheck) (r a : Nat) (cap : Val) (hc : capCheck? m = some c) (hr : m.ranUeId = some r)
    (h1 : c.capability = none) (h2 : c.capabilityId = none) (hk : st.capKnown.contains r = false)
    (hs : cfg.supported idUERadioCapability = true) (ha : amfOfRan st r = some a) :
    Sum.inr (Eff.requestUeCapability r) ∈ (capCheckRx cfg st m).2 ∧
    (ueCapabilityEnv (capCheckRx cfg st m).1 r cap).2 =
      [Sum.inl (mkCapInfo a r cap none none none)] := by
  have hnk : r ∉ st.capKnown := by simpa using hk
  refine ⟨by simp [capCheckRx, hc, hr, h1, h2, hnk, hs, awaitDecision, effs], ?_⟩
  have hconns : (capCheckRx cfg st m).1.conns = st.conns := by
    simp [capCheckRx, hc, hr, awaitDecision]
  have : amfOfRan (capCheckRx cfg st m).1 r = some a := by
    simpa only [amfOfRan, hconns] using ha
  simp [ueCapabilityEnv, this]

end FiveGLean.TS38413.Misc
