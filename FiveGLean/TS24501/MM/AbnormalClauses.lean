/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdRequest

/-!
# TS 24.501 clauses 5.5.1.2.7 and 5.5.1.3.7: the conditions of the abnormal cases

The initial registration (`Reg`) and the mobility and periodic registration
update (`Upd`) machines receive some abnormal cases as events that already
carry a decision. This module computes these decisions from the separate
conditions of the specification and states what the machines then do:

* case d1: the five conditions of the custom lower layer failure retry;
* case l of the update: the reason of the UE-initiated de-registration;
* case p of the update: the loss of access for localized services;
* cases h and i of the initial registration: the change of the tracking area
  around the REGISTRATION COMPLETE;
* the permission to stop T3511 after a failed update;
* two exceptions of cases a and n that combine several facts.
-/

namespace FiveGLean.TS24501.MM.AbnormalClauses

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Case d1: lower layer failure with `CustomLLFailureRetry5G` -/

/-- The facts of case d1 that the procedure itself does not determine. The
condition on the kind of registration is tested by the machines. -/
structure CustomLlFacts where
  inHomeCountryPlmn : Bool
  inEhplmn : Bool
  inSubscribedSnpn : Bool
  hasEmergencyPduSession : Bool
  supportsCustomLlFailureRetry : Bool
  leafPresent : Bool
  deriving DecidableEq, Repr

/-- The `d1` flag of the lower layer failure event. -/
def customLlApplies (f : CustomLlFacts) : Bool :=
  (f.inHomeCountryPlmn || f.inEhplmn || f.inSubscribedSnpn) && !f.hasEmergencyPduSession
    && f.supportsCustomLlFailureRetry && f.leafPresent

private theorem reg_fail_llf (cfg : Reg.Config) (u : UeMm) (r : Reg.RegUe) (k : Reg.Kind)
    (b : Bool) (t1 t2 : Option Nat) : (Reg.fail cfg u r k b t1 t2).1.2.llf = r.llf := by
  simp only [Reg.fail]
  repeat' split
  all_goals rfl

private theorem upd_fail_llf (cfg : Upd.Config) (u : UeMm) (r : Upd.UpdUe) (q : Upd.Req)
    (b : Bool) (t1 t2 : Option Nat) : (Upd.fail cfg u r q b t1 t2).1.2.llf = r.llf := by
  simp only [Upd.fail]
  repeat' split
  all_goals rfl

section Initial

variable (cfg : Reg.Config) (tc : TCtx UeTimer) (s : UeMm × Reg.RegUe) (k : Reg.Kind)
  (f : CustomLlFacts)

/-- Initial registration, case d1: the lower layer failure counter is
incremented. -/
@[req "REQ-24501-5.5.1.2.7-016"]
theorem initial_llf_incremented (hk : s.2.ongoing = some k) (he : k.emergencyLike = false)
    (hf : customLlApplies f = true) :
    (Reg.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))).1.2.llf
      = s.2.llf + 1 := by
  simp only [Reg.ueHandle, hk, he, hf, Bool.not_false, Bool.and_self, ite_true]
  split <;> exact reg_fail_llf ..

/-- Initial registration, case d1 below `MaxMinRetry`: T3511 is started with
`MinRetryTimer`. -/
@[req "REQ-24501-5.5.1.2.7-017"]
theorem initial_llf_minRetry (hk : s.2.ongoing = some k) (he : k.emergencyLike = false)
    (hf : customLlApplies f = true) (hlt : s.2.llf + 1 < cfg.maxMinRetry)
    (ha : s.2.attempts < 5) :
    TimerCmd.start UeTimer.t3511 cfg.minRetryTimer ∈
      (Reg.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))).2.1 := by
  have hne : k ≠ .emergency := by rintro rfl; simp [Reg.Kind.emergencyLike] at he
  simp [Reg.ueHandle, hk, he, hf, hlt, Reg.fail, Reg.counted, ha, hne]

/-- Initial registration, case d1 at `MaxMinRetry`: T3502 is started with
`MaxRetryTimer` and the registration attempt counter is set to 5. -/
@[req "REQ-24501-5.5.1.2.7-018"]
theorem initial_llf_maxRetry (hk : s.2.ongoing = some k) (he : k.emergencyLike = false)
    (hf : customLlApplies f = true) (heq : s.2.llf + 1 = cfg.maxMinRetry)
    (hz : cfg.maxRetryTimer ≠ 0) :
    let x := Reg.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))
    TimerCmd.start UeTimer.t3502 cfg.maxRetryTimer ∈ x.2.1 ∧ x.1.2.attempts = 5 := by
  have hlt : ¬ s.2.llf + 1 < cfg.maxMinRetry := by omega
  simp [Reg.ueHandle, hk, he, hf, hlt, Reg.fail, hz]

end Initial

section Update

variable (cfg : Upd.Config) (tc : TCtx UeTimer) (s : UeMm × Upd.UpdUe) (q : Upd.Req)
  (f : CustomLlFacts)

/-- Mobility and periodic registration update, case d1: the lower layer
failure counter is incremented. -/
@[req "REQ-24501-5.5.1.3.7-023"]
theorem update_llf_incremented (hq : s.2.ongoing = some q) (he : q.counted = true)
    (hf : customLlApplies f = true) :
    (Upd.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))).1.2.llf
      = s.2.llf + 1 := by
  simp only [Upd.ueHandle, hq, he, hf, Bool.and_self, ite_true]
  split <;> exact upd_fail_llf ..

/-- Update, case d1 below `MaxMinRetry`: T3511 is started with
`MinRetryTimer`. -/
@[req "REQ-24501-5.5.1.3.7-024"]
theorem update_llf_minRetry (hq : s.2.ongoing = some q) (he : q.counted = true)
    (hf : customLlApplies f = true) (hlt : s.2.llf + 1 < cfg.maxMinRetry)
    (ha : s.2.attempts < 5) :
    TimerCmd.start UeTimer.t3511 cfg.minRetryTimer ∈
      (Upd.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))).2.1 := by
  simp [Upd.ueHandle, hq, he, hf, hlt, Upd.fail, ha]
  repeat' split
  all_goals simp

/-- Update, case d1 at `MaxMinRetry`: T3502 is started with `MaxRetryTimer`
and the registration attempt counter is set to 5. -/
@[req "REQ-24501-5.5.1.3.7-025"]
theorem update_llf_maxRetry (hq : s.2.ongoing = some q) (he : q.counted = true)
    (hf : customLlApplies f = true) (heq : s.2.llf + 1 = cfg.maxMinRetry)
    (hz : cfg.maxRetryTimer ≠ 0) :
    let x := Upd.ueHandle cfg tc s (.input (.inr (.lowerLayerFailure (customLlApplies f))))
    TimerCmd.start UeTimer.t3502 cfg.maxRetryTimer ∈ x.2.1 ∧ x.1.2.attempts = 5 := by
  have hlt : ¬ s.2.llf + 1 < cfg.maxMinRetry := by omega
  simp [Upd.ueHandle, hq, he, hf, hlt, Upd.fail, hz]

/-! ## Case l: UE-initiated de-registration required during the update -/

/-- Why the UE-initiated de-registration is required. -/
inductive DeregReason where
  | usimRemoved
  | entryUpdated
  | switchOff
  | other
  deriving DecidableEq, Repr

/-- The reasons for which the de-registration does not wait for the end of the
update. -/
def DeregReason.immediate : DeregReason → Bool
  | .usimRemoved | .entryUpdated | .switchOff => true
  | .other => false

/-- The event of case l for a de-registration for the access `a`. -/
def deregistrationEvent (r : DeregReason) (a : Access) : Upd.UeIn :=
  .deregistrationRequired r.immediate (decide (a = cfg.access))

/-- Removal of the USIM, entry update or switch off, for the access of the
update: the update is aborted and the de-registration performed. -/
@[req "REQ-24501-5.5.1.3.7-038"]
theorem update_dereg_immediate (hq : s.2.ongoing = some q) (r : DeregReason) (hr : r ≠ .other) :
    let x := Upd.ueHandle cfg tc s (.input (.inr (deregistrationEvent cfg r cfg.access)))
    x.1.2.ongoing = none ∧ x.2.1 = [.stop .t3510]
      ∧ x.2.2 = [.inr (.deregister s.2.identity)] := by
  have hi : r.immediate = true := by cases r <;> first | rfl | exact absurd rfl hr
  simp [deregistrationEvent, Upd.ueHandle, hq, hi]

/-- The DEREGISTRATION REQUEST carries the identity of the REGISTRATION REQUEST
of the aborted update; for the other access both procedures progress. -/
@[req "REQ-24501-5.5.1.3.7-039"]
theorem update_dereg_identity (u : UeMm) (ue : Upd.UpdUe) (r : DeregReason) (hr : r ≠ .other)
    (a : Access) :
    let sent := (Upd.send cfg u ue q).1
    let x := Upd.ueHandle cfg tc sent (.input (.inr (deregistrationEvent cfg r a)))
    (a = cfg.access →
        x.2.2 = [.inr (.deregister (cfg.hooks.identity (cfg.hooks.request u q).1))])
      ∧ (a ≠ cfg.access → x.1 = sent ∧ x.2.2 = [.inr .deregisterOtherAccess]) := by
  have hi : r.immediate = true := by cases r <;> first | rfl | exact absurd rfl hr
  constructor
  · intro h
    simp [deregistrationEvent, Upd.ueHandle, Upd.send, hi, h]
  · intro h
    simp [deregistrationEvent, Upd.ueHandle, Upd.send, hi, h]

/-- Otherwise the de-registration is initiated after the successful completion
of the update, and not before. -/
@[req "REQ-24501-5.5.1.3.7-040"]
theorem update_dereg_after_completion (hq : s.2.ongoing = some q) (a : Access)
    (v : Reg.AcceptView) (ies : Bytes) :
    let x := Upd.ueHandle cfg tc s (.input (.inr (deregistrationEvent cfg .other a)))
    x.2.2 = [] ∧
      .inr .deregisterAfterUpdate ∈ (Upd.ueHandle cfg tc x.1 (.input (.inl (.accept v ies)))).2.2 := by
  simp [deregistrationEvent, DeregReason.immediate, Upd.ueHandle, hq]

/-! ## Case p: access for localized services no longer allowed -/

/-- The facts about the current SNPN. -/
structure LocalizedAccess where
  snpnSelectedForLocalized : Bool
  accessDisabled : Bool
  validityMet : Bool
  deriving DecidableEq, Repr

/-- The event of case p, raised when its conditions hold. `plmnSearch` is the
choice of the UE between the two states. -/
def localizedAccessEvent (l : LocalizedAccess) (plmnSearch : Bool) : Option Upd.UeIn :=
  if l.snpnSelectedForLocalized && (l.accessDisabled || !l.validityMet) then
    some (.localizedAccessLost plmnSearch)
  else none

/-- Case p of the update: reset the registration attempt counter, stop T3510,
abort the procedure, release the connection locally and enter
5GMM-REGISTERED.LIMITED-SERVICE or PLMN-SEARCH. -/
@[req "REQ-24501-5.5.1.3.7-055"]
theorem update_localized_lost (hq : s.2.ongoing = some q) (he : q.emergencyPdu = false)
    (l : LocalizedAccess) (hs : l.snpnSelectedForLocalized = true)
    (hl : l.accessDisabled = true ∨ l.validityMet = false) (plmnSearch : Bool) :
    ∃ e, localizedAccessEvent l plmnSearch = some e ∧
      let x := Upd.ueHandle cfg tc s (.input (.inr e))
      x.1.2.attempts = 0 ∧ x.1.2.ongoing = none ∧ x.2.1 = [.stop .t3510]
        ∧ x.2.2 = [.inr .releaseLocally]
        ∧ Upd.state cfg x.1.1
          = .registered (if plmnSearch then .plmnSearch else .limitedService) := by
  refine ⟨.localizedAccessLost plmnSearch, ?_, ?_⟩
  · rcases hl with h | h <;> simp [localizedAccessEvent, hs, h]
  · simp [Upd.ueHandle, hq, he, Upd.state, Upd.setState, UeMm.modAcc, UeMm.acc_setAcc]

end Update

/-! ## Stopping T3511 after a failed update -/

/-- The occasions on which T3511 may be stopped. -/
inductive T3511Occasion where
  | entersConnectedMode
  | interSystemChangeToS1
  deriving DecidableEq, Repr

/-- The timer commands of such an occasion. `ueStops` is the choice of the UE. -/
def t3511OnOccasion (q : Upd.Req) (_ : T3511Occasion) (ueStops : Bool) :
    List (TimerCmd UeTimer) :=
  if q.t3511Stoppable && ueStops then [.stop .t3511] else []

/-- An update without the MICO indication IE and the Extended DRX IE, started
only for the periodic update or for one of the listed recoveries, that fails
while the UE stays 5U1: T3511 may be stopped on either occasion. -/
@[req "REQ-24501-5.5.1.3.7-063"]
theorem update_t3511_may_stop (cfgR : Upd.Request.Config) (followOn : Bool) (q : Upd.Req)
    (hq : cfgR.toReq followOn = some q)
    (hmico : (cfgR.base.micoSupported && cfgR.base.requestMico) = false)
    (hdrx : cfgR.base.extendedDrx = none)
    (hts : cfgR.sit.triggers = [.b] ∨ cfgR.sit.triggers = [.f] ∨ cfgR.sit.triggers = [.o]
      ∨ cfgR.sit.triggers = [.s])
    (hs1 : cfgR.sit.s1ToN1 = false)
    (cfg : Upd.Config) (u : UeMm) (r : Upd.UpdUe) (htai : r.taiInList = true)
    (hst : (u.acc cfg.access).updateStatus = .updated) (ha : r.attempts + 1 < 5) :
    .inr .t3511MayBeStopped ∈ (Upd.fail cfg u r q true none none).2.2
      ∧ ∀ o, t3511OnOccasion q o true = [.stop .t3511] := by
  have hflags : q.t3511Stoppable = true ∧ q.forcesAttempting = false ∧ q.afterS1ToN1 = false := by
    unfold Upd.Request.Config.toReq at hq
    rcases hts with h | h | h | h <;> simp [h, hmico, hdrx, hs1] at hq <;> subst hq <;>
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hflags
  have hn : (if q.counted = true ∧ r.attempts < 5 then r.attempts + 1 else r.attempts) < 5 := by
    split <;> omega
  constructor
  · simp [Upd.fail, htai, hst, h1, h2, h3, hn]
  · intro o
    simp [t3511OnOccasion, h1]

/-! ## Exceptions of cases a and n that combine several facts -/

/-- A NOTIFICATION over non-3GPP access counts when it is received while the UE
is connected over non-3GPP access and idle over 3GPP access. -/
def notificationSituation (received connectedNon3gpp idle3gpp : Bool) : Bool :=
  received && connectedNon3gpp && idle3gpp

/-- While T3346 runs, the update may start on such a NOTIFICATION. -/
@[req "REQ-24501-5.5.1.3.7-004"]
theorem update_t3346_notification (c : Upd.StartCtx) (received connectedNon3gpp idle3gpp : Bool)
    (h1 : received = true) (h2 : connectedNon3gpp = true) (h3 : idle3gpp = true) :
    Upd.mayStartWhileT3346
      { c with notificationNon3gpp := notificationSituation received connectedNon3gpp idle3gpp }
      = true := by
  simp [Upd.mayStartWhileT3346, notificationSituation, h1, h2, h3]

/-- A paging request of a UE that only uses control plane CIoT services. -/
def cpCiotPaging (onlyControlPlaneCiot pagingReceived : Bool) : Bool :=
  onlyControlPlaneCiot && pagingReceived

/-- While T3448 runs, the update may start when a UE that only uses control
plane CIoT 5GS optimization received a paging request. -/
@[req "REQ-24501-5.5.1.3.7-050"]
theorem update_t3448_cpCiotPaging (c : Upd.StartCtx) (onlyControlPlaneCiot pagingReceived : Bool)
    (h1 : onlyControlPlaneCiot = true) (h2 : pagingReceived = true) :
    Upd.mayStartWhileT3448
      { c with cpCiotOnlyPaged := cpCiotPaging onlyControlPlaneCiot pagingReceived } = true := by
  simp [Upd.mayStartWhileT3448, cpCiotPaging, h1, h2]

/-! ## Cases h and i of the initial registration: the tracking area changes -/

/-- The REGISTRATION COMPLETE is due and the tracking area changed before it
was sent (case h) or delivered (case i): if the current TAI is in the TAI list
the message is (re)sent, otherwise the initial registration is aborted (no
REGISTRATION COMPLETE) and the mobility registration update is initiated. -/
@[req "REQ-24501-5.5.1.2.7-026" "REQ-24501-5.5.1.2.7-028"]
def completeOrUpdate (cfg : Upd.Config) (tc : TCtx UeTimer) (s : UeMm × Upd.UpdUe)
    (taiInList : Bool) (q : Upd.Req) (c : Upd.StartCtx) :
    (UeMm × Upd.UpdUe) × List (TimerCmd UeTimer) × List ((Reg.Ul ⊕ Upd.Ul) ⊕ Upd.UeOut) :=
  if taiInList then (s, [], [.inl (.inl .complete)])
  else
    let x := Upd.ueHandle cfg tc s (.input (.inr (.update { q with periodic := false } c)))
    (x.1, x.2.1, x.2.2.map fun
      | .inl m => .inl (.inr m)
      | .inr o => .inr o)

end FiveGLean.TS24501.MM.AbnormalClauses
