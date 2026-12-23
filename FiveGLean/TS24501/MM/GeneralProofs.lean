/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.General

/-!
# Properties of the general 5GMM aspects (clauses 5.3.2 to 5.3.9)

* A SUPI of network specific identifier, GCI or GLI has an NAI form, and so has
  its SUCI.
* The UE does not request MICO mode over non-3GPP access or in the emergency
  registrations; the AMF answer is consistent with the request.
* The 5G-GUTI of an access is not deleted while the UE is registered to the same
  PLMN over the other access; the TAI list holds only applicable TAIs of one NB-N1
  kind and is never empty when allocated.
* The mobile reachable timer is longer than T3512 (equal for emergency).
* T3512 is neither stopped nor reset by mode changes with strictly periodic
  registration; the AMF stops its timers when a connection is established.
-/

namespace FiveGLean.TS24501.MM.General

open FiveGLean.Core FiveGLean.TS24501.MM

/-! ## Identification -/

theorem suciForm_nai (k : SupiKind) : suciForm k = .nai ↔ k ≠ .imsi := by
  cases k <;> simp [suciForm, supiForm]

theorem usesNullScheme_noKey (c : SuciCtx) (h : c.keyProvisioned = false) :
    usesNullScheme c = true := by
  unfold usesNullScheme
  cases c.snpnMode <;> cases c.onboarding <;> simp [h]

/-- A W-AGF always generates the SUCI with the null scheme. -/
theorem wagf_null (c : SuciCtx) :
    Device.suciScheme .wagfForFnRg c = some .nullScheme ∧
      Device.suciScheme .wagfForN5gc c = some .nullScheme := by
  simp [Device.suciScheme]

/-- The anonymous SUCI is only used with the null scheme. -/
theorem suciScheme_anonymous (c : SuciCtx) (h : suciScheme c = .anonymous) :
    usesNullScheme c = true := by
  unfold suciScheme at h
  cases hn : usesNullScheme c <;> simp [hn] at h
  rfl

/-- Outside onboarding, an identity request for SUCI during an emergency
registration forces the null scheme (never the protected scheme). -/
theorem suciScheme_emergencyRequest (c : SuciCtx) (h : c.emergencyIdentityRequest = true)
    (ho : c.onboarding = false) : suciScheme c ≠ .protectedScheme := by
  have : usesNullScheme c = true := by simp [usesNullScheme, ho, h]
  simp [suciScheme, this]
  cases c.snpnMode <;> cases c.anonymousConfigured <;> simp [h]

/-! ## 5G-GUTI and TAI list -/

/-- The 5G-GUTI is kept while registered to the same PLMN over the other access. -/
theorem deleteGuti_kept (u : UeMm) (a : Access) : deleteGuti u a true = u := rfl

theorem deleteGuti_deleted (u : UeMm) (a : Access) :
    ((deleteGuti u a false).acc a).guti = none := by
  cases a <;> simp [deleteGuti, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

theorem periodic_not_must (p : Bool) :
    GutiTrigger.periodicRegistrationUpdate.mustAssign p = false := rfl

/-- The release or the suspension requires a new 5G-GUTI only after a service
request that responded to paging. -/
theorem release_must : GutiTrigger.connectionRelease.mustAssign true = true := rfl

theorem release_not_must : GutiTrigger.connectionRelease.mustAssign false = false := rfl

theorem suspend_must : GutiTrigger.connectionSuspend.mustAssign true = true := rfl

/-- A new 5G-GUTI is always assigned when the AMF must assign one. -/
theorem assignNewGuti_must (o p : Bool) (t : GutiTrigger) (h : t.mustAssign p = true) :
    assignNewGuti o p t = true := by
  simp [assignNewGuti, h]

/-- Every TAI of the list is applicable on the access and of the requested NB-N1
kind: a list never mixes tracking areas in NB-N1 mode and not in NB-N1 mode. -/
theorem genTaiList_sound (ap nbf : Bytes → Bool) (nb : Bool) (cands : List Bytes) :
    ∀ t ∈ genTaiList ap nbf nb cands, ap t = true ∧ nbf t = nb := by
  intro t ht
  simp [genTaiList, List.mem_filter] at ht
  exact ht.2

theorem genTaiList_sub (ap nbf : Bytes → Bool) (nb : Bool) (cands : List Bytes) :
    ∀ t ∈ genTaiList ap nbf nb cands, t ∈ cands := by
  intro t ht
  exact (List.mem_filter.mp ht).1

/-- An allocated TAI list is not empty. -/
theorem allocateTaiList_nonempty (l l' : List Bytes) (h : allocateTaiList l = some l') :
    l' ≠ [] := by
  unfold allocateTaiList at h
  cases hl : l with
  | nil => simp [hl] at h
  | cons x xs => simp [hl] at h; subst h; simp

theorem deleteTaiList_empty (u : UeMm) (a : Access) : ((deleteTaiList u a).acc a).taiList = [] := by
  cases a <;> simp [deleteTaiList, UeMm.modAcc, UeMm.setAcc, UeMm.acc]

/-! ## MICO mode -/

theorem mayRequestMico_non3gpp (c : MicoReqCtx) (h : c.access = .nonThreeGpp) :
    mayRequestMico c = false := by
  simp [mayRequestMico, h]

theorem mayRequestMico_emergency (c : MicoReqCtx)
    (h : c.emergencyInitialReg = true ∨ c.emergencyPduInitialReg = true ∨
      c.emergencyPduAttemptingUpdate = true ∨ c.updateWithEmergencyPdu = true) :
    mayRequestMico c = false := by
  rcases h with h | h | h | h <;> simp [mayRequestMico, h]

/-- A requested T3512 value comes only with an active time. -/
theorem mkMicoRequest_t3512 (c : MicoReqCtx) (a t : Option Nat) (s : Bool)
    (h : (mkMicoRequest c a t s).requestedT3512 ≠ none) : (mkMicoRequest c a t s).activeTime ≠ none := by
  unfold mkMicoRequest at h ⊢
  cases hm : mayRequestMico c <;> simp [hm] at h ⊢
  cases a <;> simp_all

/-- The "all PLMN registration area allocated" indication is not given together
with an active time value. -/
theorem amfMicoAnswer_allPlmn (r : MicoRequest) (acc : Bool) (v : Option Nat) (p s : Bool)
    (h : (amfMicoAnswer r acc v p s).t3324 ≠ none) :
    (amfMicoAnswer r acc v p s).allPlmnRegArea = false := by
  unfold amfMicoAnswer at h ⊢
  by_cases hm : (r.mico && acc) = true
  · simp only [hm, ite_true] at h ⊢
    cases hs : r.activeTime.isSome <;> simp [hs] at h ⊢
    cases v <;> simp_all
  · simp [hm] at h

/-- The AMF "should not" combine the two: only when it deviates may the indication
accompany an active time value. -/
theorem amfMicoAnswer_deviate : (amfMicoAnswer { mico := true, activeTime := some 5 } true (some 5)
    true false true).allPlmnRegArea = true := by
  decide

/-- The strictly periodic registration timer is indicated only if the UE supports it. -/
theorem amfMicoAnswer_strict (r : MicoRequest) (acc : Bool) (v : Option Nat) (p s : Bool)
    (h : (amfMicoAnswer r acc v p s).strictlyPeriodic = true) : r.strictSupport = true := by
  unfold amfMicoAnswer at h
  by_cases hm : (r.mico && acc) = true
  · simp only [hm, ite_true] at h
    simp at h
    exact h.2
  · simp [hm] at h

/-- Without MICO in the request the answer is empty. -/
theorem amfMicoAnswer_noMico (r : MicoRequest) (acc : Bool) (v : Option Nat) (p s : Bool)
    (h : r.mico = false) : amfMicoAnswer r acc v p s = {} := by
  simp [amfMicoAnswer, h]

/-- An active time value is included if the UE requested one and the network accepts. -/
theorem amfMicoAnswer_active (r : MicoRequest) (n : Nat) (p s : Bool) (hm : r.mico = true)
    (ha : r.activeTime.isSome = true) :
    (amfMicoAnswer r true (some n) p s).t3324 = some n := by
  simp [amfMicoAnswer, hm, ha]

/-! ## Timers of clause 5.3.7 -/

theorem mobileReachable_gt (t d : Nat) : t < mobileReachableValue false t d := by
  simp [mobileReachableValue]
  omega

theorem mobileReachable_emergency (t d : Nat) : mobileReachableValue true t d = t := rfl

theorem T3512Val_zero : (T3512Val.value 0).active = none := rfl

theorem T3512Val_deactivated : T3512Val.deactivated.active = none := rfl

/-- A new value replaces the old one. -/
theorem applyT3512_new (c : Option Nat) (n : Nat) (h : n ≠ 0) :
    applyT3512 c (some (.value n)) = some n := by
  cases n with
  | zero => exact absurd rfl h
  | succ k => rfl

theorem applyT3512_none (c : Option Nat) : applyT3512 c none = c := rfl

/-- A REGISTRATION REJECT value that was not integrity protected is not applied: the
default value is used (no stored value). -/
theorem T3502_reject_unprotected (st : T3502St) (n : Nat) (h : st.fromReject = false) :
    (st.onRejectOrNewNetwork (.reject (some n) false)).value = none := by
  simp [T3502St.onRejectOrNewNetwork, h]

/-- A value from an integrity protected REGISTRATION REJECT survives a later
unprotected one. -/
theorem T3502_protected_kept (st : T3502St) (n : Nat) (h : st.fromReject = true) :
    st.onRejectOrNewNetwork (.reject (some n) false) = st := by
  simp [T3502St.onRejectOrNewNetwork, h]

/-- A value received in a REGISTRATION REJECT is dropped when a new PLMN is
selected. -/
theorem T3502_newPlmn (n : Nat) (st : T3502St) :
    ((st.onRejectOrNewNetwork (.reject (some n) true)).onRejectOrNewNetwork .newNetwork).value
      = none := by
  simp [T3502St.onRejectOrNewNetwork]

/-! ## Congestion control -/

/-- The AMF does not reject the requests it should not reject (unless it
deviates). -/
theorem amfMayReject_exempt (r : CongReq) (h : r.shouldNotReject = true) :
    amfMayReject true false r = false := by
  simp [amfMayReject, h]

/-- For an SNPN with localized services the reject has no T3346 and not cause 22. -/
theorem congestionReject_snpn (alt n : Nat) :
    (congestionReject true alt n).t3346 = none ∧ (congestionReject true alt n).cause ≠ 22 := by
  simp only [congestionReject, Bool.true_and, ite_true]
  by_cases h : alt = 22 <;> simp [h]

theorem congestionReject_plmn (alt n : Nat) :
    congestionReject false alt n = { cause := 22, t3346 := some n } := rfl

/-- The values of T3346 for different UEs differ. -/
theorem t3346Spread_inj (base step i j : Nat)
    (h : t3346Spread base step i = t3346Spread base step j) : i = j := by
  unfold t3346Spread at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)

theorem t3346Accesses_both (a : Access) : t3346Accesses a true = [.threeGpp, .nonThreeGpp] := rfl

/-- T3346 after switch on. -/
theorem t3346Restart_elapsed (t1 e : Nat) (h : t1 ≤ e) : t3346Restart t1 (some e) = none := by
  simp [t3346Restart]
  omega

theorem t3346Restart_remaining (t1 e : Nat) (h : e < t1) :
    t3346Restart t1 (some e) = some (t1 - e) := by
  simp [t3346Restart, h]

theorem t3346Restart_unknown (t1 : Nat) : t3346Restart t1 none = some t1 := rfl

/-! ## The machines -/

/-- With the strictly periodic registration timer, a mode change over 3GPP access
neither stops nor restarts T3512. -/
theorem ue_strict_mode_keeps_t3512 (cfg : UeCfg) (ctx : TCtx GenTimer) (s : UeSt)
    (new : Conn.Mode) (h : s.mico.strict = true) :
    ∀ c ∈ (ueHandle cfg ctx s (.input (.modeChange .threeGpp new))).2.1, c.timer ≠ .t3512 := by
  intro c hc
  simp only [ueHandle, h, List.mem_append] at hc
  simp at hc
  rcases hc with (⟨_, rfl⟩ | hc) | hc
  · simp [TimerCmd.timer]
  · revert hc; cases s.t3512 <;> simp
  · revert hc
    cases s.mico.t3324 with
    | none => simp
    | some v =>
      by_cases hq : (¬s.m3 = Conn.Mode.idle ∧ new = Conn.Mode.idle) ∧ s.mico.accepted = true
      · simp only [hq]; simp; intro hc; subst hc; simp [TimerCmd.timer]
      · simp [hq]

/-- A successful emergency PDU session establishment disables MICO mode in the UE
and in the AMF, and stops T3512 (UE) and the strictly periodic monitoring timer
(AMF). -/
theorem ue_emergencyPdu_disables_mico (cfg : UeCfg) (ctx : TCtx GenTimer) (s : UeSt)
    (h : s.mico.accepted = true) :
    (ueHandle cfg ctx s (.input .emergencyPduEstablished)).1.mico = {} ∧
      TimerCmd.stop GenTimer.t3512 ∈ (ueHandle cfg ctx s (.input .emergencyPduEstablished)).2.1 := by
  simp [ueHandle, h]

theorem amf_emergencyPdu_disables_mico (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt) :
    (amfHandle cfg ctx s (.input .emergencyPduEstablished)).1.mico = false ∧
      TimerCmd.stop AmfT.strictlyPeriodic ∈
        (amfHandle cfg ctx s (.input .emergencyPduEstablished)).2.1 := by
  simp [amfHandle]

/-- The UE registered for emergency services does not initiate a periodic
registration update when T3512 expires: it de-registers locally. -/
theorem ue_t3512_emergency (cfg : UeCfg) (ctx : TCtx GenTimer) (s : UeSt)
    (h : s.emergencyReg = true) :
    UeOut.periodicRegistration ∉ (ueHandle cfg ctx s (.expiry .t3512)).2.2 ∧
      UeOut.localDeregister ∈ (ueHandle cfg ctx s (.expiry .t3512)).2.2 := by
  simp [ueHandle, h]

/-- The UE in 5GMM-IDLE mode that is not registered for emergency services starts
the periodic registration when T3512 expires in a state that allows it. -/
theorem ue_t3512_idle (cfg : UeCfg) (ctx : TCtx GenTimer) (s : UeSt)
    (h : s.emergencyReg = false) (hm : s.m3 = .idle)
    (hs : servesPeriodic ((s.u.acc .threeGpp).state) = true) :
    UeOut.periodicRegistration ∈ (ueHandle cfg ctx s (.expiry .t3512)).2.2 := by
  simp [ueHandle, h, hm, hs]

/-- The AMF stops the timers that supervise the UE when a NAS signalling connection
is established. -/
theorem amf_connEstablished_stops (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt) :
    TimerCmd.stop AmfT.mobileReachable ∈ (amfHandle cfg ctx s (.input (.connEstablished .threeGpp))).2.1 ∧
    TimerCmd.stop AmfT.implicitDereg ∈ (amfHandle cfg ctx s (.input (.connEstablished .threeGpp))).2.1 ∧
    TimerCmd.stop AmfT.active ∈ (amfHandle cfg ctx s (.input (.connEstablished .threeGpp))).2.1 := by
  simp [amfHandle]

/-- The strictly periodic monitoring timer is neither stopped nor reset by the
establishment or release of the connection. -/
theorem amf_strict_untouched (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt) (a : Access)
    (b : Bool) :
    ∀ c ∈ (amfHandle cfg ctx s (.input (if b then .connEstablished a else .connReleased a))).2.1,
      c.timer ≠ .strictlyPeriodic := by
  intro c hc
  cases b <;> cases a
  · by_cases hm : s.mico = true
    · revert c
      cases hv : s.activeValue <;> simp [amfHandle, hm, hv, TimerCmd.timer, or_imp, forall_and, and_imp, forall_eq]
    · simp [amfHandle, hm] at hc
      subst hc
      simp [TimerCmd.timer]
  · simp [amfHandle] at hc
    obtain ⟨_, rfl⟩ := hc
    simp [TimerCmd.timer]
  · simp [amfHandle] at hc
    rcases hc with rfl | rfl | rfl <;> simp [TimerCmd.timer]
  · simp [amfHandle] at hc
    subst hc
    simp [TimerCmd.timer]

/-- When the AMF releases a connection of a UE without MICO, the mobile reachable
timer is started. -/
theorem amf_release_starts_mobileReachable (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt)
    (h : s.mico = false) :
    TimerCmd.start AmfT.mobileReachable
      (mobileReachableValue s.emergencyReg s.t3512 cfg.mobileReachableDelta) ∈
      (amfHandle cfg ctx s (.input (.connReleased .threeGpp))).2.1 := by
  simp [amfHandle, h]

/-- Expiry of the mobile reachable timer of a UE registered for emergency services
de-registers it locally. -/
theorem amf_reachable_emergency (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt)
    (h : s.emergencyReg = true) :
    AmfOut.localDeregister ∈ (amfHandle cfg ctx s (.expiry .mobileReachable)).2.2 := by
  simp [amfHandle, h]

/-- The expiry of the implicit de-registration timer de-registers the UE. -/
theorem amf_implicit_dereg (cfg : AmfCfg) (ctx : TCtx AmfT) (s : AmfSt) :
    (amfHandle cfg ctx s (.expiry .implicitDereg)).1.reg3 = false := by
  simp [amfHandle]

end FiveGLean.TS24501.MM.General
