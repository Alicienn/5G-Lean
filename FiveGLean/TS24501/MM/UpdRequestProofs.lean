/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdRequest
import FiveGLean.TS24501.MM.UpdAmf
import FiveGLean.TS24501.MM.RegRequestProofs

/-!
# Properties of the REGISTRATION REQUEST for mobility and periodic registration update

UE side (`MM/UpdRequest.lean`):

* `regType_periodic_iff`: "periodic registration updating" exactly when case b is the
  only reason.
* `toReq_periodic`, `toReq_forcesAttempting`: the flags of `Upd.Req` follow the triggers
  (`forcesAttempting` for the cases c, g, n and v).
* `capabilityUpd_caseB`, `uplink_caseB`, `nssai_caseB`: with case b as the only reason the
  "except case b" bits, the Uplink data status IE and the Requested NSSAI IE are not
  included.
* `uplink_musim`: no Uplink data status IE if the MUSIM UE requests the release of the
  NAS signalling connection.
* `followOn_release`: "No follow-on request pending" for the release request.

AMF side (`MM/UpdAmf.lean`):

* `indicatedSupport_emergency`: a MUSIM UE registered for emergency services gets none of
  the four features.
* `assign_value`, `assign_noValue`, `retire_valid`: validity of the old and new values.
* `onT3550_fifth`: the procedure is aborted on the fifth expiry of T3550.
* `onDecideReject_noCag`: a UE that does not support CAG never gets cause #76.
* `onDeregistration_switchOff`: abort and progress the de-registration.
* `onStartCommon_noAuth`: no authentication while it is forbidden.
-/

namespace FiveGLean.TS24501.MM.Upd.Request

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

theorem regType_periodic_iff (ts : List Trigger) : regType ts = .periodic ↔ ts = [.b] := by
  unfold regType
  by_cases h : ts = [.b]
  · simp [h]
  · simp [h]
    split <;> simp

theorem toReq_periodic (cfg : Config) (f : Bool) (q : Req) (h : cfg.toReq f = some q) :
    q.periodic = (cfg.sit.triggers == [.b]) := by
  unfold Config.toReq at h
  dsimp only at h
  split at h
  · simp at h
  · simp at h
    subst h
    simp [onlyB]

theorem toReq_forcesAttempting (cfg : Config) (f : Bool) (q : Req) (h : cfg.toReq f = some q) :
    q.forcesAttempting = true ↔
      (Trigger.c ∈ cfg.sit.triggers ∨ Trigger.g ∈ cfg.sit.triggers ∨ Trigger.n ∈ cfg.sit.triggers
        ∨ Trigger.v ∈ cfg.sit.triggers) := by
  unfold Config.toReq at h
  dsimp only at h
  split at h
  · simp at h
  · simp at h
    subst h
    simp [or_assoc]

theorem capabilityUpd_caseB (cfg : Config) (ts : List Trigger) (h : ts = [.b]) :
    (capabilityUpd cfg ts).s1mode = false ∧ (capabilityUpd cfg ts).racs = false
      ∧ (capabilityUpd cfg ts).nsag = false ∧ (capabilityUpd cfg ts).lpp = false := by
  subst h
  simp [capabilityUpd, onlyB]

theorem uplink_caseB (cfg : Config) (h : cfg.sit.triggers = [.b]) : uplinkDataStatus cfg = none := by
  simp [uplinkDataStatus, uplinkExcluded, onlyB, h]

theorem nssai_caseB (cfg : Config) (ts : List Trigger) (h : ts = [.b]) :
    requestedNssaiUpd cfg ts = (none, none) := by
  subst h
  simp [requestedNssaiUpd, regType]

theorem uplink_musim (cfg : Config) (h : cfg.sit.musimRelease = true) : uplinkDataStatus cfg = none := by
  simp [uplinkDataStatus, uplinkExcluded, h]

theorem followOn_release (cfg : Config) (h : musimReleaseRequested cfg = true) : followOnIndicator cfg = false := by
  simp [followOnIndicator, h]

end FiveGLean.TS24501.MM.Upd.Request

namespace FiveGLean.TS24501.MM.Upd.Amf

open FiveGLean.Core
open FiveGLean.TS24501.MM.Reg (AcceptView)
open FiveGLean.TS24501.MM.Reg.Amf (maxRetx)

theorem indicatedSupport_emergency (n : NetworkSupport) :
    indicatedSupport true n = ⟨false, false, false, false⟩ := by
  simp [indicatedSupport]

theorem assign_value {α : Type} [DecidableEq α] (p : Pair α) (v : α) :
    v ∈ (p.assign (.value v)).valid := by
  unfold Pair.assign Pair.valid
  cases p.cur <;> simp

theorem assign_noValue {α : Type} [DecidableEq α] (p : Pair α) : (p.assign .noValue).valid = [] := by
  simp [Pair.assign, Pair.valid]

theorem assign_absent {α : Type} [DecidableEq α] (p : Pair α) : (p.assign .absent).valid = [] := by
  simp [Pair.assign, Pair.valid]

theorem retire_valid {α : Type} (p : Pair α) : p.retire.valid = p.cur.toList := by
  simp [Pair.retire, Pair.valid]

/-- A same value is not duplicated. -/
theorem assign_same {α : Type} [DecidableEq α] (v : α) :
    (({ old := none, cur := some v } : Pair α).assign (.value v)).valid = [v] := by
  simp [Pair.assign, Pair.valid]

/-- The REGISTRATION ACCEPT without the LP-WUS status IE deletes the stored "LP-WUS
disabled". -/
theorem apply_absent_lpWus (a : Assist) (n : AcceptAssist) (h : n.lpWus = .absent) :
    (a.apply n).lpWusDisabled = false := by
  simp [Assist.apply, h]

theorem apply_disabled (a : Assist) (n : AcceptAssist) (h : n.lpWus = .value true) :
    (a.apply n).lpWusDisabled = true := by
  simp [Assist.apply, h]

/-- On the fifth expiry of T3550 the ACCEPT is not retransmitted. -/
theorem onT3550_fifth (cfg : Config) (s : AmfUpd) (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes)
    (retain newTai : Bool) (next : Assist)
    (h : s.phase = .awaitingComplete reqIes acc accIes maxRetx retain newTai next) :
    (onT3550 cfg s).1.phase = .idle ∧ Out.dl (.accept acc accIes) ∉ (onT3550 cfg s).2.2 := by
  simp [onT3550, h, onLowerLayerFailure, maxRetx]

/-- Below the limit the ACCEPT is retransmitted and T3550 restarted. -/
theorem onT3550_retx (cfg : Config) (s : AmfUpd) (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes)
    (retx : Nat) (retain newTai : Bool) (next : Assist) (hr : retx < 4)
    (h : s.phase = .awaitingComplete reqIes acc accIes retx retain newTai next) :
    TimerCmd.start .t3550 (cfg.timers .t3550) ∈ (onT3550 cfg s).2.1 ∧
      Out.dl (.accept acc accIes) ∈ (onT3550 cfg s).2.2 := by
  simp [onT3550, h, maxRetx, hr]

/-- A UE that does not support CAG never gets cause #76. -/
theorem onDecideReject_noCag (cfg : Config) (s : AmfUpd) (ies : Bytes) (cause : Nat)
    (h : s.phase = .processing ies false) (m : Dl)
    (hm : Out.dl m ∈ (onDecideReject cfg s cause).2.2) : m ≠ .reject 76 [] := by
  simp [onDecideReject, h, reject] at hm
  have := cfg.nonCagCause_ne
  intro hc
  subst hc
  split at hm <;> simp_all

/-- A DEREGISTRATION REQUEST with "switch off" before the COMPLETE: abort and
progress the de-registration procedure. -/
theorem onDeregistration_switchOff (s : AmfUpd) (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes)
    (retx : Nat) (retain newTai : Bool) (next : Assist)
    (h : s.phase = .awaitingComplete reqIes acc accIes retx retain newTai next) :
    (onDeregistration s true).2.2 = [.abortRegistration, .progressDeregistration] := by
  simp [onDeregistration, h]

/-- Another de-registration type: the update proceeds and the de-registration waits. -/
theorem onDeregistration_other (s : AmfUpd) (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes)
    (retx : Nat) (retain newTai : Bool) (next : Assist)
    (h : s.phase = .awaitingComplete reqIes acc accIes retx retain newTai next) :
    (onDeregistration s false).1.pendingDeregistration = true ∧ (onDeregistration s false).2.2 = [] := by
  simp [onDeregistration, h]

/-- No authentication procedure while it is forbidden. -/
theorem onStartCommon_noAuth (s : AmfUpd) (ies : Bytes) (cag : Bool) (h : s.phase = .processing ies cag)
    (hn : s.noAuthentication = true) : (onStartCommon s .authentication).2.2 = [] := by
  simp [onStartCommon, h, hn]

theorem authenticationForbidden_shared (c : SharedCellCtx) (h : authenticationForbidden c = true) :
    c.afterHandoverOrIscConnected = true ∧ c.sharedNetworkCell = true := by
  simp [authenticationForbidden] at h
  exact ⟨h.1.1, h.1.2⟩

/-- A lower layer failure with retained values keeps both 5G-GUTIs valid. -/
theorem onLowerLayerFailure_retain (s : AmfUpd) (reqIes : Bytes) (acc : AcceptView) (accIes : Bytes)
    (retx : Nat) (newTai : Bool) (next : Assist)
    (h : s.phase = .awaitingComplete reqIes acc accIes retx true newTai next) :
    (onLowerLayerFailure s).1.bothGutis = true ∧ Out.abortRegistration ∈ (onLowerLayerFailure s).2.2 := by
  simp [onLowerLayerFailure, h]

/-- A request with the same IEs as the one being processed is not treated again. -/
theorem onRequest_same (cfg : Config) (s : AmfUpd) (ies : Bytes) (cag : Bool) (hc : Bool) (sh : SharedCellCtx)
    (h : s.phase = .processing ies cag) (cag' : Bool) :
    (onRequest cfg s .mobility ies none (.ok cag') hc sh).2.2 = [.ignoredRequest] := by
  simp [onRequest, h]

end FiveGLean.TS24501.MM.Upd.Amf
