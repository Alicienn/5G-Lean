/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.SvcHooks

/-!
# Properties of the service request accepted, rejected and abnormal cases (clauses 5.6.1.4, 5.6.1.5, 5.6.1.8)

* `acceptHook_ue`, `hooks_wf`: the hooks keep the UE context and the counter, and command no timer;
* `ueReleases_pending`, `ueReleases_inactive`, `ueReleases_indicated`: the UE never releases a PDU
  session that is in 5GSM state PDU SESSION INACTIVE or ACTIVE PENDING, nor one the AMF indicates
  as active ("shall not");
* `t3448Actions_ignored`: a zero or deactivated T3448 value is ignored;
* `onChangedToS1Success_ends`: the change to S1 mode ends the procedure with T3517 stopped;
* `onReject_handled_counter`: a SERVICE REJECT whose cause is handled resets the service request
  attempt counter, whatever the cause; `handle_unlisted`: a cause that clause 5.6.1.5 does not list
  is an abnormal case that changes nothing; `handle_discarded`: #76 and #78 without integrity
  protection are discarded; `cause22_*`, `cause28_*`: the outcomes of #22 and #28;
* `amf*`: the AMF never releases the emergency PDU session, never checks CAG restrictions, does
  not re-establish the user-plane resources beyond the NB-N1 limit, deletes the paging
  restriction when the IE is absent; `decide_*`: causes of the AMF; `onCagReject_ne76`,
  `onRequest_*`: abnormal cases of clause 5.6.1.8.
-/

namespace FiveGLean.TS24501.MM.Svc

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (TimerValue Wireline)
open FiveGLean.TS24501.IE.Mm2 (PsiBitmap ServiceType)
open FiveGLean.TS24501.IE.Mm3 (PagingRestriction)

set_option linter.unusedSimpArgs false

/-! ## Accept -/

theorem Accept.acceptHook_ue (cfg : Accept.Cfg) (u : UeMm) (s : SvcUe) (ies : Bytes) :
    (Accept.acceptHook cfg u s ies).ue = u := rfl

theorem Accept.acceptHook_quiet (cfg : Accept.Cfg) (u : UeMm) (s : SvcUe) (ies : Bytes) :
    (Accept.acceptHook cfg u s ies).cmds = [] ∧ (Accept.acceptHook cfg u s ies).outs = [] := ⟨rfl, rfl⟩

/-- A PDU session in 5GSM state PDU SESSION ACTIVE PENDING is never released locally. -/
theorem Accept.ueReleases_pending (a : Access) (p : Accept.Sess) (st : PsiBitmap)
    (h : p.state = .pending) : Accept.ueReleases a [p] st = [] := by
  simp [Accept.ueReleases, Accept.ueReleasesWith, h]

/-- ... nor one in state PDU SESSION INACTIVE. -/
theorem Accept.ueReleases_inactive (a : Access) (p : Accept.Sess) (st : PsiBitmap)
    (h : p.state = .inactive) : Accept.ueReleases a [p] st = [] := by
  simp [Accept.ueReleases, Accept.ueReleasesWith, h]

/-- ... nor one that the AMF indicates as active. -/
theorem Accept.ueReleases_indicated (a : Access) (p : Accept.Sess) (st : PsiBitmap)
    (h : st.get p.id = true) : Accept.ueReleases a [p] st = [] := by
  simp [Accept.ueReleases, Accept.ueReleasesWith, h]

/-- A single access PDU session of the access, active on the UE side and indicated by the AMF as
inactive, is released locally. -/
theorem Accept.ueReleases_single (a : Access) (p : Accept.Sess) (st : PsiBitmap)
    (h1 : p.state = .active) (h2 : p.ma = false) (h3 : p.sameAccess = true) (h4 : p.mbs = false)
    (h5 : st.get p.id = false) : Accept.ueReleases a [p] st = [.releasePduSession p.id] := by
  simp [Accept.ueReleases, Accept.ueReleasesWith, h1, h2, h3, h4, h5]

/-- An MA PDU session with user-plane resources on both accesses loses those of the access of the
message only. -/
theorem Accept.ueReleases_ma_both (a : Access) (p : Accept.Sess) (st : PsiBitmap)
    (h1 : p.state = .active) (h2 : p.ma = true) (h3 : p.upThis = true) (h4 : p.upOther = true)
    (h5 : p.mbs = false) (h6 : st.get p.id = false) :
    Accept.ueReleases a [p] st = [.releaseUpResources p.id] := by
  simp [Accept.ueReleases, Accept.ueReleasesWith, h1, h2, h3, h4, h5, h6]

/-- A zero or deactivated T3448 value is ignored by a UE that does not use control plane CIoT 5GS
optimization (no action). -/
theorem Accept.t3448Actions_ignored (i r : Bool) (v : TimerValue) (h : v.usable = false) :
    Accept.t3448Actions false i r (some v) = [] := by
  cases v with
  | zero => rfl
  | deactivated => rfl
  | ticks n => simp [TimerValue.usable] at h; simp [Accept.t3448Actions, h]

/-- ... and by a CIoT UE it is treated as if the IE was absent. -/
theorem Accept.t3448Actions_ignored_ciot (i r : Bool) (v : TimerValue) (h : v.usable = false) :
    Accept.t3448Actions true i r (some v) = Accept.t3448Actions true i r none := by
  cases v with
  | zero => rfl
  | deactivated => rfl
  | ticks n => simp [TimerValue.usable] at h; simp [Accept.t3448Actions, h]

/-- A usable T3448 value stops T3448, considers the transport successful and starts it. -/
theorem Accept.t3448Actions_usable (c i r : Bool) (n : Nat) (h : n ≠ 0) :
    Accept.t3448Actions c i r (some (.ticks n)) =
      [.stopT3448, .transportOfUserData true, .startT3448 n] := by
  simp [Accept.t3448Actions, h]

/-- Without the T3448 value IE, a UE in 5GMM-IDLE mode that sent a CONTROL PLANE SERVICE REQUEST
stops a running T3448. -/
theorem Accept.t3448Actions_absent (c : Bool) :
    Accept.t3448Actions c true true none = [.stopT3448] := by
  simp [Accept.t3448Actions]

/-- A CIoT UE in 5GMM-IDLE mode that sent a CONTROL PLANE SERVICE REQUEST stops a running T3448 when
the T3448 value IE is zero or deactivated. -/
theorem Accept.t3448Actions_zero_stops (v : TimerValue) (h : v.usable = false) :
    Accept.t3448Actions true true true (some v) = [.stopT3448] := by
  rw [Accept.t3448Actions_ignored_ciot _ _ _ h]
  simp [Accept.t3448Actions]

/-- The change to S1 mode completes the procedure (core `onChangedToS1Success`, case h): no request
is ongoing, T3517 is stopped, the counter is reset. -/
theorem Accept.onChangedToS1Success_ends (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req)
    (h : s.ongoing = some q) (hh : q.kind = .h) :
    let x := onChangedToS1Success cfg u s
    x.1.2.ongoing = none ∧ TimerCmd.stop UeTimer.t3517 ∈ x.2.1 ∧ x.1.1.serviceRequestAttempts = 0 := by
  simp_all [onChangedToS1Success, completeLocally, CounterReset.apply]

theorem Accept.onRrcReleasedCaseD_ends (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req)
    (h : s.ongoing = some q) (hd : q.kind = .d) :
    (onRrcReleasedCaseD cfg u s).1.2.ongoing = none := by
  simp [onRrcReleasedCaseD, completeLocally, h, hd]

theorem Accept.onRrcReleasedCaseD_other (cfg : Config) (u : UeMm) (s : SvcUe) (q : Req)
    (h : s.ongoing = some q) (hd : q.kind ≠ .d) :
    onRrcReleasedCaseD cfg u s = ((u, s), [], []) := by
  simp [onRrcReleasedCaseD, h, hd]

/-- A CONTROL PLANE SERVICE REQUEST only releases single access PDU sessions: an MA PDU session is
never released by its SERVICE ACCEPT handling. -/
theorem Accept.ueReleasesCp_ma (d : Option Nat) (p : Accept.Sess) (st : PsiBitmap) (h : p.ma = true) :
    Accept.ueReleasesCp d [p] st = [] := by
  simp [Accept.ueReleasesCp, h]

/-- A PDU session indicated in the Allowed PDU session status IE whose user-plane resources were
not re-established is considered associated with the non-3GPP access. -/
theorem Accept.accessActions_failed (l : List Nat) (m : Accept.AcceptMsg) (r : PsiBitmap) (psi : Nat)
    (hr : m.reactivationResult = some r) (hl : psi ∈ l) (hf : psi ∉ Accept.psis r) :
    Accept.Action.considerNon3gpp psi ∈ Accept.accessActions (some l) m := by
  simp only [Accept.accessActions, hr, List.mem_map]
  exact ⟨psi, hl, by simp [List.contains_iff_mem, hf]⟩

/-! ## The core with a SERVICE REJECT -/

/-- A SERVICE REJECT whose cause the hook handles resets the service request attempt counter, stops
T3517 and ends the procedure (clause 5.6.1.5). -/
theorem onReject_handled_counter (cfg : Config) (u : UeMm) (s : SvcUe) (cause : Nat) (ies : Bytes)
    (q : Req) (hs : s.ongoing = some q) (hk : (cfg.hooks.reject u s cause ies).kind = .handled) :
    (onReject cfg u s cause ies).1.1.serviceRequestAttempts = 0 ∧
      (onReject cfg u s cause ies).1.2.ongoing = none ∧
      TimerCmd.stop UeTimer.t3517 ∈ (onReject cfg u s cause ies).2.1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [onReject, hs, hk]
    split
    · rw [setState_att]; rfl
    · rfl
  · simp only [onReject, hs, hk]
  · simp only [onReject, hs, hk]
    exact List.mem_cons_self ..

/-- A discarded SERVICE REJECT changes nothing. -/
theorem onReject_discarded (cfg : Config) (u : UeMm) (s : SvcUe) (cause : Nat) (ies : Bytes)
    (hk : (cfg.hooks.reject u s cause ies).kind = .discarded) :
    onReject cfg u s cause ies = ((u, s), [], []) := by
  unfold onReject
  cases hs : s.ongoing with
  | none => rfl
  | some q => simp [hk]

/-! ## The cause handling -/

theorem Reject.handle_discarded (cfg : Reject.Cfg) (u : UeMm) (s : SvcUe) (c : Nat) (ies : Bytes)
    (hc : c = 76 ∨ c = 78)
    (hi : (Reject.withRequest cfg s (Reject.decode cfg cfg.ctx ies)).upd.base.integrityChecked = false) :
    Reject.handle cfg u s c ies = (u, .discarded, []) := by
  have hd : Reject.discards (Reject.withRequest cfg s (Reject.decode cfg cfg.ctx ies)) c = true := by
    rcases hc with h | h <;> simp [Reject.discards, h, hi]
  simp [Reject.handle, hd]

theorem Reject.dispatch_unlisted (cfg : Reject.Cfg) (f : Reject.RFacts) (s : SvcUe) (u : UeMm) (c : Nat)
    (h : c ∉ Reject.listedCauses) : Reject.dispatch cfg f s u c = Reject.abn u := by
  simp [Reject.listedCauses] at h
  unfold Reject.dispatch
  split <;> first | rfl | (exfalso; omega)

/-- A cause that clause 5.6.1.5 does not list (#62, #79 to #82, #95, #96, ...) is an abnormal case
(clause 5.6.1.7 case i) that changes nothing. -/
theorem Reject.handle_unlisted (cfg : Reject.Cfg) (u : UeMm) (s : SvcUe) (c : Nat) (ies : Bytes)
    (h : c ∉ Reject.listedCauses) :
    (Reject.handle cfg u s c ies).1 = u ∧ (Reject.handle cfg u s c ies).2.1 = .abnormal := by
  have h' := h
  simp [Reject.listedCauses] at h'
  have hd : Reject.discards (Reject.withRequest cfg s (Reject.decode cfg cfg.ctx ies)) c = false := by
    simp [Reject.discards]
    intro _; omega
  unfold Reject.handle
  simp only [hd]
  simp [Reject.dispatch_unlisted _ _ _ _ _ h, Reject.abn, Reject.keep]

theorem Reject.handle_cause62 (cfg : Reject.Cfg) (u : UeMm) (s : SvcUe) (ies : Bytes) :
    (Reject.handle cfg u s 62 ies).2.1 = .abnormal :=
  (Reject.handle_unlisted cfg u s 62 ies (by decide)).2

/-- The handling of a cause never changes the attempt counters. -/
theorem Reject.keep_counters (u r : UeMm) :
    (Reject.keep u r).serviceRequestAttempts = u.serviceRequestAttempts ∧
      (Reject.keep u r).registrationAttempts = u.registrationAttempts := ⟨rfl, rfl⟩

/-- #22 with a usable T3346 value and no control plane CIoT optimization: handled, T3346 is stopped
and started with the value of the IE when the message is integrity protected, the UE stays in the
cell. -/
theorem Reject.cause22_t3346 (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm) (n : Nat)
    (hn : n ≠ 0) (ht : f.upd.base.t3346 = some (.ticks n)) (hc : cfg.cpCiot = false)
    (hi : f.upd.base.integrityChecked = true) :
    (Reject.cause22 cfg f u).2.1 = .handled ∧
      Reject.Action.upd (.base (.startT3346 (some n))) ∈ (Reject.cause22 cfg f u).2.2 ∧
      Reject.Action.upd (.base .stopT3346) ∈ (Reject.cause22 cfg f u).2.2 := by
  simp [Reject.cause22, ht, hc, hi, hn, Reject.usable, TimerValue.usable, Reject.lift, Reject.ofUpd, Reject.ticksOf]

/-- Without integrity protection T3346 starts with a random value. -/
theorem Reject.cause22_t3346_random (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm) (n : Nat)
    (hn : n ≠ 0) (ht : f.upd.base.t3346 = some (.ticks n)) (hc : cfg.cpCiot = false)
    (hi : f.upd.base.integrityChecked = false) :
    Reject.Action.upd (.base (.startT3346 none)) ∈ (Reject.cause22 cfg f u).2.2 := by
  simp [Reject.cause22, ht, hc, hi, hn, Reject.usable, TimerValue.usable, Reject.lift, Reject.ofUpd, Reject.ticksOf]

/-- #22 without a T3346 value IE and without control plane CIoT optimization: abnormal. -/
theorem Reject.cause22_abnormal (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm)
    (ht : f.upd.base.t3346 = none) (hc : cfg.cpCiot = false) :
    Reject.cause22 cfg f u = Reject.abn u := by
  simp [Reject.cause22, ht, hc, Reject.usable, Reject.abn]

/-- #22 for a UE with control plane CIoT optimization and no T3448 value IE: abnormal. -/
theorem Reject.cause22_ciot_no_t3448 (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm)
    (hc : cfg.cpCiot = true) (h : f.t3448 = none) : Reject.cause22 cfg f u = Reject.abn u := by
  simp [Reject.cause22, hc, h, Reject.abn]

/-- #22 with a T3448 value IE with a usable value stops and restarts T3448 and the transport of user
data via the control plane is unsuccessful. -/
theorem Reject.cause22_t3448 (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm) (n : Nat)
    (hn : n ≠ 0) (hc : cfg.cpCiot = true) (h : f.t3448 = some (.ticks n))
    (hi : f.upd.base.integrityChecked = true) (ho : cfg.t3448OnlyIsNormal = true) :
    (Reject.cause22 cfg f u).2.1 = .handled ∧
      Reject.Action.stopT3448 ∈ (Reject.cause22 cfg f u).2.2 ∧
      Reject.Action.transportOfUserData false ∈ (Reject.cause22 cfg f u).2.2 ∧
      Reject.Action.startT3448 (some n) ∈ (Reject.cause22 cfg f u).2.2 := by
  simp [Reject.cause22, hc, h, hi, hn, ho]

/-- #28 over 3GPP access: 5GMM-REGISTERED.NON-ALLOWED-SERVICE. -/
theorem Reject.cause28_state (cfg : Reject.Cfg) (f : Reject.RFacts) (st : Option ServiceType) (u : UeMm)
    (h : cfg.upd.base.access = .threeGpp) :
    ((Reject.cause28 cfg f st u).1.acc .threeGpp).state = .registered .nonAllowedService ∧
      (Reject.cause28 cfg f st u).2.1 = .handled := by
  simp [Reject.cause28, h, Upd.Reject.onAcc, UeMm.modAcc, UeMm.acc_setAcc, Reg.Reject.adapt,
    UeState.applicableTo]

/-- #28 over wireline access: 5GMM-REGISTERED.NON-ALLOWED-SERVICE as well, and no registration
is started on the release of the connection. -/
theorem Reject.cause28_wireline (cfg : Reject.Cfg) (f : Reject.RFacts) (st : Option ServiceType)
    (u : UeMm) (h : cfg.upd.base.access = .nonThreeGpp)
    (hw : f.upd.base.wireline ≠ Wireline.notWireline) (hs : st ≠ some .highPriorityAccess) :
    ((Reject.cause28 cfg f st u).1.acc .nonThreeGpp).state = .registered .nonAllowedService ∧
      Reject.Action.registerAfterRelease ∉ (Reject.cause28 cfg f st u).2.2 := by
  simp [Reject.cause28, h, hw, hs, Upd.Reject.onAcc, UeMm.modAcc, UeMm.acc_setAcc]

/-- #28 over non-3GPP access other than wireline: abnormal. -/
theorem Reject.cause28_non3gpp (cfg : Reject.Cfg) (f : Reject.RFacts) (st : Option ServiceType) (u : UeMm)
    (h : cfg.upd.base.access = .nonThreeGpp) (hw : f.upd.base.wireline = Wireline.notWireline) :
    Reject.cause28 cfg f st u = Reject.abn u := by
  simp [Reject.cause28, h, hw]

/-- #28, "elevated signalling": no registration after the release of the N1 NAS signalling
connection, no service request until the UE is in an allowed area. -/
theorem Reject.cause28_elevated (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm)
    (h : cfg.upd.base.access = .threeGpp) :
    Reject.Action.registerAfterRelease ∉ (Reject.cause28 cfg f (some .elevatedSignalling) u).2.2 ∧
      Reject.Action.noServiceRequestUntilAllowedArea ∈ (Reject.cause28 cfg f (some .elevatedSignalling) u).2.2 := by
  simp [Reject.cause28, h]

/-- #28, "signalling" or "data" over 3GPP access: the UE registers after the release. -/
theorem Reject.cause28_signalling (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm)
    (h : cfg.upd.base.access = .threeGpp) :
    Reject.Action.registerAfterRelease ∈ (Reject.cause28 cfg f (some .signalling) u).2.2 := by
  simp [Reject.cause28, h]

/-- #28, "high priority access" when the network indicates "not exempt": neither registration nor
service request until the UE is in an allowed area. -/
theorem Reject.cause28_hpa (cfg : Reject.Cfg) (f : Reject.RFacts) (u : UeMm)
    (h : cfg.upd.base.access = .threeGpp) (hn : f.hpaNotExempt = true) :
    Reject.Action.noRegistrationNorServiceUntilAllowedArea ∈
      (Reject.cause28 cfg f (some .highPriorityAccess) u).2.2 := by
  simp [Reject.cause28, h, hn]

/-! ## AMF side: accept -/

theorem Accept.amfUp_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfUp i p).cagChecked = p.cagChecked := rfl
theorem Accept.amfSync_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfSync i p).cagChecked = p.cagChecked := rfl
theorem Accept.amfConfig_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfConfig i p).cagChecked = p.cagChecked := rfl
theorem Accept.amfT3448_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfT3448 i p).cagChecked = p.cagChecked := by
  unfold Accept.amfT3448; split <;> (try split) <;> rfl
theorem Accept.amfEmergency_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfEmergency i p).cagChecked = p.cagChecked := by
  unfold Accept.amfEmergency; dsimp only; split <;> rfl
theorem Accept.amfPaging_cag (i : Accept.AmfIn) (p : Accept.Plan) : (Accept.amfPaging i p).cagChecked = p.cagChecked := by
  unfold Accept.amfPaging
  dsimp only
  split <;> (try split) <;> (try split) <;> rfl

/-- The AMF does not check CAG restrictions when it accepts the request of case h. -/
theorem Accept.amfAccept_noCag (i : Accept.AmfIn) (hk : i.kind = .h) :
    (Accept.amfAccept i).cagChecked = false := by
  unfold Accept.amfAccept
  dsimp only
  rw [Accept.amfT3448_cag, Accept.amfConfig_cag, Accept.amfPaging_cag, Accept.amfEmergency_cag,
    Accept.amfUp_cag, Accept.amfSync_cag]
  simp [hk]

/-- The AMF never indicates the release of the emergency PDU session. -/
theorem Accept.amfEmergency_keeps_emergency (i : Accept.AmfIn) (p : Accept.Plan) (id : Nat)
    (h : id ∈ (Accept.amfEmergency i p).smfReleaseNonEmergency)
    (hp : p.smfReleaseNonEmergency = []) :
    ∃ s ∈ i.sessions, s.id = id ∧ s.emergency = false := by
  unfold Accept.amfEmergency at h
  dsimp only at h
  split at h
  · simp at h
    obtain ⟨s, hs, hid⟩ := h
    exact ⟨s, hs.1, hid, by simp_all⟩
  · simp_all

/-- Request in NB-N1 mode with more user-plane resources than the UE's maximum, in a CONTROL PLANE
SERVICE REQUEST: the AMF does not ask the SMF to re-establish them (only the sessions allowed for
non-3GPP access, which the Uplink data status IE does not request, remain). -/
theorem Accept.amfUp_nbN1 (i : Accept.AmfIn) (p : Accept.Plan) (hc : i.req.cp = true)
    (hx : Accept.exceedsNbN1 i = true) :
    (Accept.amfUp i p).reestablish = Accept.allowedPending i := by
  simp [Accept.amfUp, hc, hx]

/-- The error causes prescribed by the text. -/
theorem Accept.cause_ladn : Accept.UpFailure.cause .ladnNotAvailable = some 43 := rfl
theorem Accept.cause_restricted : Accept.UpFailure.cause .onlyPrioritizedServices = some 28 := rfl
theorem Accept.cause_upf : Accept.UpFailure.cause .upfResourceNotAvailable = some 92 := rfl
theorem Accept.cause_nsac : Accept.UpFailure.cause .nsac = some 69 := rfl
theorem Accept.cause_nbN1 : Accept.UpFailure.cause .nbN1Limit = some 92 := rfl

/-- A MUSIM UE without the Paging restriction IE: the AMF deletes any stored restriction. -/
theorem Accept.amfPaging_delete (i : Accept.AmfIn) (p : Accept.Plan) (h : i.req.pagingRestriction = none) :
    (Accept.amfPaging i p).deletePagingRestriction = true := by
  simp [Accept.amfPaging, h]

/-- Case o with an accepted paging restriction: the AMF stores it and says "accepted". -/
theorem Accept.amfPaging_accept (i : Accept.AmfIn) (p : Accept.Plan) (pr : PagingRestriction)
    (h : i.req.pagingRestriction = some pr) (hk : i.kind = .o) (hd : i.pagingDecision = .accept) :
    (Accept.amfPaging i p).storePagingRestriction = true ∧
      (Accept.amfPaging i p).additionalResult = some .accepted := by
  simp [Accept.amfPaging, h, hk, hd]

/-- ... and with a rejected one: it is discarded, nothing is stored. -/
theorem Accept.amfPaging_reject (i : Accept.AmfIn) (p : Accept.Plan) (pr : PagingRestriction)
    (h : i.req.pagingRestriction = some pr) (hk : i.kind = .o) (hd : i.pagingDecision = .reject)
    (hp : p.storePagingRestriction = false) :
    (Accept.amfPaging i p).storePagingRestriction = false ∧
      (Accept.amfPaging i p).deletePagingRestriction = true ∧
      (Accept.amfPaging i p).additionalResult = some .rejected := by
  simp [Accept.amfPaging, h, hk, hd, hp]

theorem Accept.amfT3448_deactivated (i : Accept.AmfIn) (p : Accept.Plan) (h : i.deactivateT3448 = true) :
    (Accept.amfT3448 i p).t3448 = none ∧ (Accept.amfT3448 i p).deleteBackoffTime = true := by
  simp [Accept.amfT3448, h]

/-! ## AMF side: reject -/

/-- The cause for a UE that does not support CAG is never #76. -/
theorem Reject.nonCagCause_ne76 (c : Nat) : Reject.nonCagCause c ≠ 76 := by
  unfold Reject.nonCagCause
  split <;> simp_all

theorem Reject.decide_cag_unsupported (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = true) (hh : i.caseH = false)
    (h3 : i.ueSupportsCag = false) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (·.cause) = some (Reject.nonCagCause i.nonCagCause) := by
  simp [Reject.decide, h0, h1, h2, hh, h3, Reject.withCommon, Reject.NetDecision.plan?]

theorem Reject.decide_cag_supported (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = true) (hh : i.caseH = false)
    (h3 : i.ueSupportsCag = true) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (·.cause) = some 76 := by
  simp [Reject.decide, h0, h1, h2, hh, h3, Reject.withCommon, Reject.NetDecision.plan?]

/-- For case h the AMF does not reject because of CAG restrictions: the CAG restrictions make no
difference to its decision. -/
theorem Reject.decide_caseH_no_cag (i : Reject.NetIn) (hh : i.caseH = true) :
    Reject.decide i = Reject.decide { i with cagRestricted := false } := by
  simp [Reject.decide, Reject.withCommon, hh]

/-- The Access technology utilization control IE goes with #15 and an integrity protected message. -/
theorem Reject.decide_atc (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false) (h1 : i.atcApplies = true) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (fun p => (p.cause, p.atc, p.integrityProtected)) =
      some (15, true, true) := by
  simp [Reject.decide, h0, h1, Reject.withCommon, Reject.NetDecision.plan?]

/-- Mobile originated congestion on an SNPN selected for localized services, with another cause
than #22: no T3346 value. -/
theorem Reject.decide_localized (i : Reject.NetIn) (c : Nat) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = false) (h3 : i.locationNotAllowed = false)
    (h4 : i.ciotRedirection = false) (h5 : i.restrictedArea = false) (h6 : i.serviceGap = false)
    (h7 : i.cpDataCongestion = none) (h8 : i.nasCongestion = true) (h9 : i.mobileOriginated = true)
    (h10 : i.localizedSnpn = true) (h11 : i.localizedCause = some c) (h12 : c ≠ 22) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (fun p => (p.cause, p.t3346)) = some (c, none) := by
  simp [Reject.decide, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Reject.withCommon, Reject.NetDecision.plan?]

/-- Mobile originated congestion elsewhere: #22 with a back-off timer T3346. -/
theorem Reject.decide_congestion (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = false) (h3 : i.locationNotAllowed = false)
    (h4 : i.ciotRedirection = false) (h5 : i.restrictedArea = false) (h6 : i.serviceGap = false)
    (h7 : i.cpDataCongestion = none) (h8 : i.nasCongestion = true) (h9 : i.mobileOriginated = true)
    (h10 : i.localizedSnpn = false) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (fun p => (p.cause, p.t3346)) = some (22, some i.t3346) := by
  simp [Reject.decide, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Reject.withCommon, Reject.NetDecision.plan?]

/-- A non-allowed area and the service type "signalling": #28; "mobile terminated services": the AMF
continues with clause 5.6.1.4. -/
theorem Reject.decide_area_signalling (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = false) (h3 : i.locationNotAllowed = false)
    (h4 : i.ciotRedirection = false) (h5 : i.restrictedArea = true) (h6 : i.serviceType = .signalling) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (·.cause) = some 28 := by
  simp [Reject.decide, h0, h1, h2, h3, h4, h5, h6, Reject.withCommon, Reject.NetDecision.plan?]

theorem Reject.decide_area_mt (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = false) (h3 : i.locationNotAllowed = false)
    (h4 : i.ciotRedirection = false) (h5 : i.restrictedArea = true)
    (h6 : i.serviceType = .mobileTerminatedServices) (h7 : i.serviceGap = false)
    (h8 : i.cpDataCongestion = none) (h9 : i.nasCongestion = false) (h10 : i.nbN1 = false) :
    Reject.decide i = some .continueAccept := by
  simp [Reject.decide, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- A service type that the non-allowed area restriction does not apply to still gets the other
rejections: service gap control rejects with #22. -/
theorem Reject.decide_area_mt_serviceGap (i : Reject.NetIn) (h0 : i.mintDisasterEnded = false)
    (h1 : i.atcApplies = false) (h2 : i.cagRestricted = false) (h3 : i.locationNotAllowed = false)
    (h4 : i.ciotRedirection = false) (h5 : i.restrictedArea = true)
    (h6 : i.serviceType = .mobileTerminatedServices) (h7 : i.serviceGap = true)
    (h8 : i.mobileOriginated = true) :
    ((Reject.decide i).bind Reject.NetDecision.plan?).map (·.cause) = some 22 := by
  simp [Reject.decide, h0, h1, h2, h3, h4, h5, h6, h7, h8, Reject.withCommon, Reject.NetDecision.plan?]

/-! ## AMF side: abnormal cases -/

theorem Amf.onProtocolError_cause (s : Amf.State) (c : Amf.ProtocolCause) :
    (Amf.onProtocolError s c) = (s, [.sendReject c.value]) := rfl

/-- The cause values of a protocol error are #96, #99, #100 and #111. -/
theorem Amf.protocolCause_values (c : Amf.ProtocolCause) :
    c.value = 96 ∨ c.value = 99 ∨ c.value = 100 ∨ c.value = 111 := by
  cases c <;> simp [Amf.ProtocolCause.value]

/-- An identical second request is not treated any further and changes nothing. -/
theorem Amf.onRequest_same (s : Amf.State) (c : Content) (h : s.ongoing = some c)
    (hp : (s.pagingOngoing && c.cp && c.cpServiceType == some .mobileOriginating) = false) :
    Amf.onRequest s c = (s, [.ignore]) := by
  unfold Amf.onRequest
  rw [hp]
  simp [h]

/-- A different second request aborts the previous procedure. -/
theorem Amf.onRequest_differs (s : Amf.State) (p c : Content) (h : s.ongoing = some p) (hd : p ≠ c)
    (hp : (s.pagingOngoing && c.cp && c.cpServiceType == some .mobileOriginating) = false) :
    (Amf.onRequest s c).1.ongoing = some c ∧ (Amf.onRequest s c).2 = [.abortPrevious, .progress] := by
  unfold Amf.onRequest
  rw [hp]
  simp [h, hd]

theorem Amf.onCagReject_ne76 (s : Amf.State) (alt : Nat) :
    (Amf.onCagReject s false alt).2 ≠ [.sendReject 76] := by
  simp [Amf.onCagReject, Reject.nonCagCause]
  split <;> simp_all

/-- A lower layer failure during a procedure puts the AMF in 5GMM-IDLE mode. -/
theorem Amf.onLowerLayerFailure_idle (s : Amf.State) (c : Content) (h : s.ongoing = some c) :
    (Amf.onLowerLayerFailure s).1.mode = .idle := by
  simp [Amf.onLowerLayerFailure, h]

/-- After a successful common procedure the pending initial registration deletes the 5GMM context. -/
theorem Amf.onCommonProcedureSucceeded_initial (s : Amf.State) (c : Content) (h : s.ongoing = some c)
    (hr : s.pendingReg = some .initial) (ha : s.abortOnRegistration = true) :
    Amf.Out.delete5gmmContext ∈ (Amf.onCommonProcedureSucceeded s).2 ∧
      (Amf.onCommonProcedureSucceeded s).1.ongoing = none := by
  simp [Amf.onCommonProcedureSucceeded, h, hr, ha]

/-- ... but a mobility registration update keeps it. -/
theorem Amf.onCommonProcedureSucceeded_mobility (s : Amf.State) (c : Content) (h : s.ongoing = some c)
    (hr : s.pendingReg = some .mobilityUpdating) :
    Amf.Out.delete5gmmContext ∉ (Amf.onCommonProcedureSucceeded s).2 := by
  by_cases ha : s.abortOnRegistration = true
  · simp [Amf.onCommonProcedureSucceeded, h, hr, ha]
  · simp [Amf.onCommonProcedureSucceeded, h, hr, ha]

/-- CIoT user data for an inactive PDU session is discarded and reported inactive. -/
theorem Amf.onInactiveCiotData_spec (s : Amf.State) (psi : Nat) (active : List Nat) :
    (Amf.onInactiveCiotData s psi active).2 =
      [.discardCiotData, .sendAcceptWithPduStatus (active.filter (· != psi))] := rfl

theorem Amf.inactive_not_listed (s : Amf.State) (psi : Nat) (active : List Nat) :
    ∀ l, Amf.Out.sendAcceptWithPduStatus l ∈ (Amf.onInactiveCiotData s psi active).2 → psi ∉ l := by
  intro l hl
  simp [Amf.onInactiveCiotData] at hl
  subst hl
  simp

/-- The service gap exception (g3) needs all of its conditions. -/
theorem Amf.payload_serviceGap (s : Amf.State) (a b c d ch : Bool) (h : (a && b && !c && !d) = false) :
    (Amf.onPayloadIssue s (.serviceGap a b c d) ch).2 = [] := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Amf.onPayloadIssue]

end FiveGLean.TS24501.MM.Svc
