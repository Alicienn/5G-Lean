/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.DeregUe
import FiveGLean.TS24501.MM.Gen2Ciot
import FiveGLean.TS24501.MM.RegRequest

/-!
# TS 24.501 clause 5.5.2: statements that need both ends or a computed effect

The handlers of `DeregNet` and `DeregUe` describe one side and name some effects by an
action. The definitions and theorems here state the sentences that need more than that:
what an EPS or a wireline action changes, the NSSAI situation computed from the lists,
and the sentences with an action of the UE and one of the network.
-/

namespace FiveGLean.TS24501.MM.Dereg.Clauses

open FiveGLean.Core FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Reject (RejectFacts UeAction EmmAction NssaiFacts NssaiCause
  RejectedSnssai TimerValue NssaiIe snpnMode nssaiDecision resetAttempts delAllIds delGutiKsi delTai
  set5U2 set5U3 adapt credHolderOrEquiv)
open FiveGLean.TS24501.MM.Dereg.Net

/-! ## The EPS parameters in single-registration mode -/

/-- EPS update status (EU1, EU2, EU3). -/
inductive EpsStatus where
  | updated
  | notUpdated
  | roamingNotAllowed
  deriving DecidableEq, Repr

/-- The EPS mobility management parameters that a de-registration can change. -/
structure Eps where
  status : EpsStatus := .updated
  has4gGuti : Bool := true
  hasLastTai : Bool := true
  hasTaiList : Bool := true
  hasEksi : Bool := true
  attachAttempts : Nat := 0
  emmDeregistered : Bool := false
  deriving DecidableEq, Repr

/-- Delete the 4G-GUTI, last visited registered TAI, TAI list and eKSI. -/
def Eps.deleteIds (p : Eps) : Eps :=
  { p with has4gGuti := false, hasLastTai := false, hasTaiList := false, hasEksi := false }

/-- What one action of a de-registration does to the EPS parameters. -/
def epsStep (p : Eps) : DeregAction → Eps
  | .ue (.emm .eu2Deregistered) =>
    { p with status := .notUpdated, attachAttempts := 0, emmDeregistered := true }
  | .ue (.emm .eu3Deregistered) =>
    { p.deleteIds with status := .roamingNotAllowed, attachAttempts := 0, emmDeregistered := true }
  | .ue (.emm .eu3StatusDeregistered) =>
    { p with status := .roamingNotAllowed, attachAttempts := 0, emmDeregistered := true }
  | .emmAbnormal => { p.deleteIds with status := .notUpdated, emmDeregistered := true }
  | _ => p

/-- The EPS parameters after the actions of a handler. -/
def epsAfter (acts : List DeregAction) (p : Eps) : Eps := acts.foldl epsStep p

/-- Actions for other layers that are not EMM actions leave the EPS parameters. -/
theorem epsAfter_lift (l : List UeAction) (p : Eps) (h : ∀ a ∈ l, ∀ e, a ≠ .emm e) :
    epsAfter (lift l) p = p := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, ∀ e, b ≠ .emm e := fun b hb => h b (by simp [hb])
    have : epsStep p (.ue a) = p := by
      cases a <;> first | rfl | exact absurd rfl (ha _)
    simp only [lift, List.map_cons, epsAfter, List.foldl_cons, this]
    exact ih p hl

theorem epsAfter_append (a b : List DeregAction) (p : Eps) :
    epsAfter (a ++ b) p = epsAfter b (epsAfter a p) := by
  simp [epsAfter, List.foldl_append]

/-- #22 for 3GPP access or both, single-registration mode: EU2, attach attempt counter
reset, EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.3.2-114"]
theorem cause22_eps (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (hs : single cfg f = true) (h : cause22 cfg f u = some (u', as)) (p : Eps) :
    epsAfter as p = { p with status := .notUpdated, attachAttempts := 0, emmDeregistered := true } := by
  unfold cause22 at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · have h' := (Prod.mk.inj (Option.some.inj h)).2
      subst h'
      rw [epsAfter_append, epsAfter_lift _ _ (by simp)]
      simp [emmE, hs, epsAfter, epsStep]
  · exact absurd h (by simp)

/-- #27 for 3GPP access or both, single-registration mode: EU3, the 4G-GUTI, last
visited registered TAI, TAI list and eKSI deleted, the attach attempt counter reset,
EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.3.2-118" "REQ-24501-5.5.2.3.2-119"]
theorem cause27_eps (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (hs : single cfg f = true) (h : cause27 cfg f u = some (u', as)) (p : Eps) :
    epsAfter as p =
      { p.deleteIds with status := .roamingNotAllowed, attachAttempts := 0, emmDeregistered := true } := by
  unfold cause27 at h
  have h' := (Prod.mk.inj (Option.some.inj h)).2
  subst h'
  rw [epsAfter_append, epsAfter_lift _ _ (by simp)]
  simp [emmE, hs, epsAfter, epsStep]

/-- #76 received via 3GPP access in single-registration mode: EU3, attach attempt
counter reset, EMM-DEREGISTERED; the 4G identities are not deleted. -/
@[req "REQ-24501-5.5.2.3.2-182"]
theorem cause76_eps (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (ha : cfg.access = .threeGpp) (hs : cfg.singleRegistration = true)
    (h : cause76 cfg f u = some (u', as)) (p : Eps) :
    epsAfter as p =
      { p with status := .roamingNotAllowed, attachAttempts := 0, emmDeregistered := true } := by
  have hn : (f.cellSnpn && snpnMode u) = false := by
    cases hc : (f.cellSnpn && snpnMode u)
    · rfl
    · simp [cause76, hc] at h
  simp [cause76, ha, hn, hs] at h
  obtain ⟨-, rfl⟩ := h
  rw [epsAfter_append, epsAfter_lift]
  · simp [epsAfter, epsStep]
  · intro a hm e he
    subst he
    revert hm
    unfold Reg.Reject.cagUpdate
    simp only []
    repeat' split
    all_goals simp

/-- #79 for 3GPP access or both, single-registration mode: EU2, attach attempt counter
reset, EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.3.2-196"]
theorem cause79_eps (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (hs : single cfg f = true) (h : cause79 cfg f u = some (u', as)) (p : Eps) :
    epsAfter as p = { p with status := .notUpdated, attachAttempts := 0, emmDeregistered := true } := by
  unfold cause79 at h
  split at h
  · exact absurd h (by simp)
  · have h' := (Prod.mk.inj (Option.some.inj h)).2
    subst h'
    rw [epsAfter_append, epsAfter_lift _ _ (by simp)]
    simp [emmE, hs, epsAfter, epsStep]

/-- Abnormal case b for a message received via 3GPP access in single-registration
mode: EU2, EMM-DEREGISTERED, the 4G-GUTI, last visited registered TAI, TAI list and
eKSI deleted. -/
@[req "REQ-24501-5.5.2.3.4-009"]
theorem abnormalB_eps (cfg : DConfig) (f : DFacts) (u : UeMm)
    (hs : cfg.singleRegistration = true) (ha : cfg.access = .threeGpp) (p : Eps) :
    epsAfter (abnormalB cfg f u).2 p =
      { p.deleteIds with status := .notUpdated, emmDeregistered := true } := by
  unfold abnormalB
  simp only [hs, ha, Bool.true_and, beq_self_eq_true, ite_true]
  repeat' split
  all_goals simp [epsAfter, epsStep]

/-! ## The selection after #11 and #13 -/

/-- #11 (not in SNPN access operation mode): a PLMN selection for 3GPP access, network
selection for non-3GPP access. -/
@[req "REQ-24501-5.5.2.3.2-080"]
theorem cause11_selects (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (hn : snpnMode u = false) (h : cause11 cfg f u = some (u', as)) :
    (Access.threeGpp ∈ f.target.accs → DeregAction.ue .plmnSelection ∈ as) ∧
      (Access.nonThreeGpp ∈ f.target.accs → DeregAction.ue .networkSelectionNon3gpp ∈ as) := by
  unfold cause11 at h
  split at h
  · exact absurd h (by simp)
  · have h' := (Prod.mk.inj (Option.some.inj h)).2
    subst h'
    constructor <;> intro hm <;>
      cases ht : f.target <;> simp_all [Target.accs, lift, selection]

/-- #13: a PLMN selection, or an SNPN selection in SNPN access operation mode, for 3GPP
access and network selection for non-3GPP access. -/
@[req "REQ-24501-5.5.2.3.2-098"]
theorem cause13_selects (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (h : cause13 cfg f u = some (u', as)) :
    (Access.threeGpp ∈ f.target.accs →
        DeregAction.ue (if snpnMode u then .snpnSelection else .plmnSelection) ∈ as) ∧
      (Access.nonThreeGpp ∈ f.target.accs → DeregAction.ue .networkSelectionNon3gpp ∈ as) := by
  unfold cause13 at h
  have h' := (Prod.mk.inj (Option.some.inj h)).2
  subst h'
  constructor <;> intro hm <;>
    cases ht : f.target <;> simp_all [Target.accs, lift, selection]

/-! ## #77 and #79 -/

/-- Whether the device is barred over the wireline access after the actions: clause
5.3.23 applies to the action `clause5_3_23`. -/
def wirelineBar (acts : List DeregAction) (b : Gen2.Ciot.Bar) : Gen2.Ciot.Bar :=
  if acts.contains (.ue .clause5_3_23) then Gen2.Ciot.onReject77 b else b

/-- #77 over wireline access for the 5G-RG or the W-AGF acting on behalf of an FN-CRG:
5U3, the 5G-GUTI, last visited registered TAI, TAI list and ngKSI deleted, the
registration attempt counter reset, 5GMM-DEREGISTERED, and the device is barred as
clause 5.3.23 says. -/
@[req "REQ-24501-5.5.2.3.2-183"]
theorem cause77_effect (cfg : DConfig) (f : DFacts) (u : UeMm)
    (hw : f.wireline = .rgCrg ∨ f.wireline = .wagfCrg) (b : Gen2.Ciot.Bar) :
    ∃ u' as, cause77 cfg f u = some (u', as) ∧ u'.registrationAttempts = 0 ∧
      (∀ a ∈ f.target.accs,
        (u'.acc a).updateStatus = .roamingNotAllowed ∧ (u'.acc a).guti = none ∧
          (u'.acc a).lastVisitedTai = none ∧ (u'.acc a).taiList = [] ∧
          (u'.acc a).store = (u.acc a).store.deleteKsi ∧
          (u'.acc a).state = .deregistered .normalService) ∧
      (wirelineBar as b).barred = true := by
  have hc : (f.wireline == .rgCrg || f.wireline == .wagfCrg) = true := by
    rcases hw with hw | hw <;> simp [hw]
  unfold cause77
  rw [ite_eq_left hc]
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩
  · intro a hm
    cases ht : f.target <;> cases a <;>
      simp_all [Target.accs, onT, resetAttempts, UeMm.modAcc, UeMm.setAcc, UeMm.acc, delAllIds,
        delGutiKsi, delTai, set5U3, adapt, UeState.applicableTo]
  · simp [wirelineBar, lift, Gen2.Ciot.onReject77]

/-- The PLMN for which a CAA-level UAV ID must not be sent again (#79). -/
def uavSuppressedPlmn (acts : List DeregAction) (current : Bytes) : Option Bytes :=
  if acts.contains (.ue .suppressUavId) then some current else none

/-- The registration configuration used for a registration to `plmn`: without the UAS
service-level information if the CAA-level UAV ID is suppressed there. -/
def registrationConfig (suppressed : Option Bytes) (plmn : Bytes)
    (cfg : Reg.Request.Config) : Reg.Request.Config :=
  if suppressed == some plmn then { cfg with uasRegistration := false } else cfg

/-- After #79, a registration to the current PLMN carries no Service-level-AA container,
so no service-level device ID set to the CAA-level UAV ID. -/
@[req "REQ-24501-5.5.2.3.2-195"]
theorem cause79_no_caa_id (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (h : cause79 cfg f u = some (u', as)) (rcfg : Reg.Request.Config) (v : UeMm)
    (k : Reg.Kind) :
    (Reg.Request.build (registrationConfig (uavSuppressedPlmn as u.servingNet) u.servingNet rcfg)
      v k).1.serviceLevelAaContainer = none := by
  unfold cause79 at h
  split at h
  · exact absurd h (by simp)
  · have h' := (Prod.mk.inj (Option.some.inj h)).2
    subst h'
    simp [uavSuppressedPlmn, registrationConfig, lift, Reg.Request.build, Reg.Request.requestOf]

/-! ## #62: the NSSAI situation computed from the NSSAIs -/

/-- Handling the accesses does not change the access operation mode. -/
theorem snpnMode_onT (f : DFacts) (u : UeMm) (upd : AccessData → AccessData) (s : UeState)
    (b : Bool) : snpnMode (resetAttempts (onT f u upd s b)) = snpnMode u := by
  cases b <;> cases ht : f.target <;>
    simp [onT, ht, Target.accs, resetAttempts, UeMm.modAcc, UeMm.setAcc, snpnMode]

/-- The NSSAIs of the UE for the current PLMN or SNPN, as S-NSSAI contents. -/
structure Nssais where
  allowed : List Bytes := []
  configured : List Bytes := []
  defaultConfigured : List Bytes := []

/-- The S-NSSAI is in the rejected NSSAI. -/
def rejectedIn (r : List RejectedSnssai) (s : Bytes) : Bool := r.any fun x => x.snssai == s

/-- The S-NSSAI was rejected as not available in the PLMN or SNPN, or due to failed or
revoked slice-specific authentication. -/
def barredInPlmn (r : List RejectedSnssai) (s : Bytes) : Bool :=
  r.any fun x =>
    x.snssai == s && (x.cause == .notAvailableInPlmnOrSnpn || x.cause == .nssaaFailedOrRevoked)

/-- The allowed and configured S-NSSAIs. -/
def Nssais.serving (n : Nssais) : List Bytes := n.allowed ++ n.configured

/-- The allowed and configured NSSAI, or the default configured NSSAI without them. -/
def Nssais.relevant (n : Nssais) : List Bytes :=
  if n.serving.isEmpty then n.defaultConfigured else n.serving

/-- The S-NSSAIs a new initial registration may request. -/
def Nssais.candidates (n : Nssais) (r : List RejectedSnssai) : List Bytes :=
  n.relevant.filter fun s => !rejectedIn r s

/-- The NSSAI facts of the #62 handling. -/
def factsOf (n : Nssais) (r : List RejectedSnssai) (wantsStay : Bool) : NssaiFacts :=
  { hasAllowedOrConfigured := !n.serving.isEmpty
    someNotRejected := n.serving.any fun s => !rejectedIn r s
    allRejectedSomeRegArea :=
      n.relevant.all (rejectedIn r) && r.any fun x => x.cause == .notAvailableInRegistrationArea
    someDefaultNotRejected := n.defaultConfigured.any fun s => !rejectedIn r s
    maxUesWantsStay :=
      wantsStay && n.relevant.all (rejectedIn r) && r.any fun x => x.cause == .maxUesReached
    n1DisableCondition :=
      if n.serving.isEmpty then n.defaultConfigured.all (barredInPlmn r)
      else n.allowed.isEmpty && n.configured.all (barredInPlmn r) }

/-- The message facts with the NSSAI situation computed. -/
def withNssai (f : DFacts) (n : Nssais) (wantsStay : Bool) : DFacts :=
  { f with nssai := factsOf n f.rejectedNssai wantsStay }

/-- The candidates are relevant S-NSSAIs that are not rejected. -/
theorem mem_candidates (n : Nssais) (r : List RejectedSnssai) (s : Bytes) :
    s ∈ n.candidates r ↔ s ∈ n.relevant ∧ rejectedIn r s = false := by
  simp [Nssais.candidates]

/-- The UE after the state change of #62, before the NSSAI decision. -/
def before62 (cfg : DConfig) (f : DFacts) (u : UeMm) : UeMm :=
  resetAttempts (onT f u set5U2
    (if cfg.preferPlmnSearch then .deregistered .plmnSearch else .deregistered .normalService) false)

/-- The facts the NSSAI decision of #62 gets. -/
def facts62 (f : DFacts) : RejectFacts :=
  { rf f with nssai :=
      { (rf f).nssai with allRejectedSomeRegArea :=
          (rf f).nssai.allRejectedSomeRegArea && !(rf f).nssai.hasAllowedOrConfigured } }

/-- `cause62` is the NSSAI decision on these, followed by the EMM handling. -/
theorem cause62_eq (cfg : DConfig) (f : DFacts) (u : UeMm) :
    cause62 cfg f u =
      (let d := nssaiDecision cfg.toConfig (facts62 f) (before62 cfg f u) true true
       some (d.1, lift (d.2.flatMap (forbidArea (u.acc cfg.access).taiList))
          ++ emmE cfg f .eu2Deregistered)) := rfl

theorem snpnMode_before62 (cfg : DConfig) (f : DFacts) (u : UeMm) :
    snpnMode (before62 cfg f u) = snpnMode u := snpnMode_onT _ _ _ _ _

theorem credHolderOrEquiv_before62 (cfg : DConfig) (f : DFacts) (u : UeMm) :
    credHolderOrEquiv (before62 cfg f u) = credHolderOrEquiv u := by
  cases ht : f.target <;>
    simp [before62, onT, ht, Target.accs, resetAttempts, UeMm.modAcc, UeMm.setAcc,
      credHolderOrEquiv]

/-- The area expansion leaves every action but the storing of a forbidden roaming TAI. -/
theorem flatMap_forbidArea (area : List Bytes) (l : List UeAction)
    (h : ∀ a ∈ l, ∀ t s, a ≠ .storeForbidden .tai5gsRoaming t s) :
    l.flatMap (forbidArea area) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : forbidArea area a = [a] := by
      unfold forbidArea
      split
      · rename_i t s
        exact absurd rfl (h _ List.mem_cons_self t s)
      · rfl
    rw [List.flatMap_cons, ha, ih (fun b hb => h b (by simp [hb]))]
    rfl

/-- The NSSAI decision when nothing of the relevant NSSAI is left and no TAI is to be
stored: the selection, the disabling of N1 mode and the stay, each if chosen. -/
theorem decision_otherwise (cfg : Reg.Reject.Config) (g : RejectFacts) (u : UeMm)
    (h₁ : (if g.nssai.hasAllowedOrConfigured then g.nssai.someNotRejected
      else g.nssai.someDefaultNotRejected) = false)
    (h₂ : g.nssai.allRejectedSomeRegArea = false) :
    (nssaiDecision cfg g u true true).2 =
      (if cfg.nssaiPlmnSelection then
        [if snpnMode u then UeAction.snpnSelection else UeAction.plmnSelection] else [])
      ++ (if cfg.nssaiDisableN1 && g.nssai.n1DisableCondition then [.disableN1 cfg.access] else [])
      ++ (if g.nssai.maxUesWantsStay then [.mayStayAndUseMaxUesRejected] else []) := by
  cases ha : g.nssai.hasAllowedOrConfigured <;> rw [ha] at h₁ <;>
    simp at h₁ <;> simp [nssaiDecision, ha, h₁, h₂]

theorem decision_otherwise_area (cfg : Reg.Reject.Config) (g : RejectFacts) (u : UeMm)
    (area : List Bytes)
    (h₁ : (if g.nssai.hasAllowedOrConfigured then g.nssai.someNotRejected
      else g.nssai.someDefaultNotRejected) = false)
    (h₂ : g.nssai.allRejectedSomeRegArea = false) :
    (nssaiDecision cfg g u true true).2.flatMap (forbidArea area) =
      (nssaiDecision cfg g u true true).2 := by
  apply flatMap_forbidArea
  intro a ha t s he
  subst he
  rw [decision_otherwise cfg g u h₁ h₂] at ha
  revert ha
  cases snpnMode u <;> simp

/-- With an allowed or configured S-NSSAI that is not rejected, the UE may stay and
register again with such S-NSSAIs. -/
@[req "REQ-24501-5.5.2.3.2-139"]
theorem cause62_remaining (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais) (w : Bool)
    (hn : (n.serving.any fun s => !rejectedIn f.rejectedNssai s) = true)
    (hc : cfg.nssaiStayInCell = true) :
    ∃ u' as, cause62 cfg (withNssai f n w) u = some (u', as) ∧
      DeregAction.ue .mayStartInitialRegistrationWithRemainingNssai ∈ as ∧
      n.candidates f.rejectedNssai ≠ [] ∧
      ∀ s ∈ n.candidates f.rejectedNssai, s ∈ n.serving ∧ rejectedIn f.rejectedNssai s = false := by
  have he : n.serving.isEmpty = false := by
    cases h : n.serving <;> simp_all
  have hr : n.relevant = n.serving := by simp [Nssais.relevant, he]
  refine ⟨_, _, cause62_eq _ _ _, ?_, ?_, ?_⟩
  · simp [nssaiDecision, facts62, withNssai, rf, factsOf, he, hn, hc, lift, forbidArea]
  · obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp hn
    exact List.ne_nil_of_mem (a := s) ((mem_candidates _ _ _).mpr ⟨hr ▸ hs, by simpa using hs'⟩)
  · intro s hs
    exact hr ▸ (mem_candidates _ _ _).mp hs

/-- Without allowed and configured NSSAI, with a default configured S-NSSAI that is not
rejected, the UE may stay and register with the default configured NSSAI. -/
@[req "REQ-24501-5.5.2.3.2-141"]
theorem cause62_default (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais) (w : Bool)
    (he : n.serving = [])
    (hn : (n.defaultConfigured.any fun s => !rejectedIn f.rejectedNssai s) = true)
    (hc : cfg.nssaiStayInCell = true) :
    ∃ u' as, cause62 cfg (withNssai f n w) u = some (u', as) ∧
      DeregAction.ue .mayStartInitialRegistrationWithRemainingNssai ∈ as ∧
      n.candidates f.rejectedNssai ≠ [] ∧
      ∀ s ∈ n.candidates f.rejectedNssai,
        s ∈ n.defaultConfigured ∧ rejectedIn f.rejectedNssai s = false := by
  have hr : n.relevant = n.defaultConfigured := by simp [Nssais.relevant, he]
  refine ⟨_, _, cause62_eq _ _ _, ?_, ?_, ?_⟩
  · simp [nssaiDecision, facts62, withNssai, rf, factsOf, he, hn, hc, lift, forbidArea]
  · obtain ⟨s, hs, hs'⟩ := List.any_eq_true.mp hn
    exact List.ne_nil_of_mem (a := s) ((mem_candidates _ _ _).mpr ⟨hr ▸ hs, by simpa using hs'⟩)
  · intro s hs
    exact hr ▸ (mem_candidates _ _ _).mp hs

/-- With allowed or configured NSSAI and all of it rejected: the UE may select a PLMN
or SNPN, and disables N1 mode only without allowed NSSAI and with every configured
S-NSSAI rejected for the PLMN or for failed authentication. -/
@[req "REQ-24501-5.5.2.3.2-140"]
theorem cause62_otherwise (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais) (w : Bool)
    (he : n.serving.isEmpty = false)
    (hn : (n.serving.any fun s => !rejectedIn f.rejectedNssai s) = false) :
    ∃ u' as, cause62 cfg (withNssai f n w) u = some (u', as) ∧
      (cfg.nssaiPlmnSelection = true →
        DeregAction.ue (if snpnMode u then .snpnSelection else .plmnSelection) ∈ as) ∧
      (DeregAction.ue (.disableN1 cfg.access) ∈ as ↔
        cfg.nssaiDisableN1 = true ∧ n.allowed = [] ∧
          (n.configured.all (barredInPlmn f.rejectedNssai)) = true) := by
  have h₁ : (if (facts62 (withNssai f n w)).nssai.hasAllowedOrConfigured then
      (facts62 (withNssai f n w)).nssai.someNotRejected
      else (facts62 (withNssai f n w)).nssai.someDefaultNotRejected) = false := by
    simp [facts62, withNssai, rf, factsOf, he, hn]
  have h₂ : (facts62 (withNssai f n w)).nssai.allRejectedSomeRegArea = false := by
    simp [facts62, withNssai, rf, factsOf, he]
  have hN : (facts62 (withNssai f n w)).nssai.n1DisableCondition =
      (n.allowed.isEmpty && n.configured.all (barredInPlmn f.rejectedNssai)) := by
    simp [facts62, withNssai, rf, factsOf, he]
  refine ⟨_, _, cause62_eq _ _ _, ?_, ?_⟩
  · intro hp
    rw [decision_otherwise_area _ _ _ _ h₁ h₂, decision_otherwise _ _ _ h₁ h₂, snpnMode_before62]
    cases hs : snpnMode u <;> simp [hp, lift]
  · rw [decision_otherwise_area _ _ _ _ h₁ h₂, decision_otherwise _ _ _ h₁ h₂, snpnMode_before62, hN]
    cases hs : snpnMode u <;> cases hp : cfg.nssaiPlmnSelection <;>
      cases hm : (facts62 (withNssai f n w)).nssai.maxUesWantsStay <;>
      simp [lift, emmE]

/-- Without allowed and configured NSSAI, all of the default configured NSSAI rejected
and no rejection for the registration area: the UE may select a PLMN or SNPN, and
disables N1 mode only with every default configured S-NSSAI rejected for the PLMN or for
failed authentication. -/
@[req "REQ-24501-5.5.2.3.2-146"]
theorem cause62_otherwise_default (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais)
    (w : Bool) (he : n.serving = [])
    (hn : (n.defaultConfigured.any fun s => !rejectedIn f.rejectedNssai s) = false)
    (hr : (f.rejectedNssai.any fun x => x.cause == .notAvailableInRegistrationArea) = false) :
    ∃ u' as, cause62 cfg (withNssai f n w) u = some (u', as) ∧
      (cfg.nssaiPlmnSelection = true →
        DeregAction.ue (if snpnMode u then .snpnSelection else .plmnSelection) ∈ as) ∧
      (DeregAction.ue (.disableN1 cfg.access) ∈ as ↔
        cfg.nssaiDisableN1 = true ∧
          (n.defaultConfigured.all (barredInPlmn f.rejectedNssai)) = true) := by
  have h₁ : (if (facts62 (withNssai f n w)).nssai.hasAllowedOrConfigured then
      (facts62 (withNssai f n w)).nssai.someNotRejected
      else (facts62 (withNssai f n w)).nssai.someDefaultNotRejected) = false := by
    simp [facts62, withNssai, rf, factsOf, he, hn]
  have h₂ : (facts62 (withNssai f n w)).nssai.allRejectedSomeRegArea = false := by
    simp [facts62, withNssai, rf, factsOf, he, hr]
  have hN : (facts62 (withNssai f n w)).nssai.n1DisableCondition =
      n.defaultConfigured.all (barredInPlmn f.rejectedNssai) := by
    simp [facts62, withNssai, rf, factsOf, he]
  refine ⟨_, _, cause62_eq _ _ _, ?_, ?_⟩
  · intro hp
    rw [decision_otherwise_area _ _ _ _ h₁ h₂, decision_otherwise _ _ _ h₁ h₂, snpnMode_before62]
    cases hs : snpnMode u <;> simp [hp, lift]
  · rw [decision_otherwise_area _ _ _ _ h₁ h₂, decision_otherwise _ _ _ h₁ h₂, snpnMode_before62, hN]
    cases hs : snpnMode u <;> cases hp : cfg.nssaiPlmnSelection <;>
      cases hm : (facts62 (withNssai f n w)).nssai.maxUesWantsStay <;>
      simp [lift, emmE]

/-- Without allowed and configured NSSAI, the default configured NSSAI rejected and a
rejection for the registration area: the TAIs of the current registration area are stored
as forbidden for roaming and memorized for that cause (in SNPN access operation mode also
for the subscriber entry), the UE enters LIMITED-SERVICE and searches another cell. Not
in SNPN access operation mode this needs the Forbidden TAI IE to be absent. -/
@[req "REQ-24501-5.5.2.3.2-142" "REQ-24501-5.5.2.3.2-143" "REQ-24501-5.5.2.3.2-144"
  "REQ-24501-5.5.2.3.2-145"]
theorem cause62_forbids_area (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais) (w : Bool)
    (he : n.serving = [])
    (hn : (n.defaultConfigured.any fun s => !rejectedIn f.rejectedNssai s) = false)
    (hr : (f.rejectedNssai.any fun x => x.cause == .notAvailableInRegistrationArea) = true)
    (hm : snpnMode u = true ∨ f.forbiddenRoaming = none) :
    ∃ u' as, cause62 cfg (withNssai f n w) u = some (u', as) ∧
      (u'.acc cfg.access).state = .deregistered .limitedService ∧
      (∀ t ∈ (u.acc cfg.access).taiList,
        DeregAction.ue (.storeForbidden .tai5gsRoaming t
          { accesses := [cfg.access],
            subscriberEntry := snpnMode u && credHolderOrEquiv u,
            memorizeNssaiRegArea := true }) ∈ as) ∧
      DeregAction.ue .searchSuitableCell ∈ as := by
  have hd : n.defaultConfigured.all (rejectedIn f.rejectedNssai) = true := by
    simpa using hn
  have hc : (snpnMode u || f.forbiddenRoaming.isNone) = true := by
    rcases hm with hm | hm <;> simp [hm]
  have hD : nssaiDecision cfg.toConfig (facts62 (withNssai f n w))
      (before62 cfg (withNssai f n w) u) true true =
      ((before62 cfg (withNssai f n w) u).modAcc cfg.access
          (fun d => { d with state := .deregistered .limitedService }),
        [UeAction.storeForbidden .tai5gsRoaming f.currentTai
            { accesses := [cfg.access], subscriberEntry := snpnMode u && credHolderOrEquiv u,
              memorizeNssaiRegArea := true }, .searchSuitableCell]
          ++ (if (facts62 (withNssai f n w)).nssai.maxUesWantsStay then
              [.mayStayAndUseMaxUesRejected] else [])) := by
    have hr' : n.relevant = n.defaultConfigured := by simp [Nssais.relevant, he]
    have ha : adapt cfg.access (.deregistered .limitedService) = .deregistered .limitedService := by
      cases cfg.access <;> rfl
    simp only [nssaiDecision, snpnMode_before62, credHolderOrEquiv_before62]
    simp [facts62, withNssai, rf, factsOf, he, hn, hr, hr', hd, hc, ha]
  refine ⟨_, _, cause62_eq _ _ _, ?_, ?_, ?_⟩
  · rw [hD]
    cases ha : cfg.access <;> simp [UeMm.modAcc, UeMm.setAcc, UeMm.acc]
  · intro t ht
    have hne : (u.acc cfg.access).taiList.isEmpty = false := by
      cases h : (u.acc cfg.access).taiList <;> simp_all
    apply List.mem_append_left
    simp only [hD]
    simp [lift, forbidArea, hne, ht]
  · apply List.mem_append_left
    simp only [hD]
    simp [lift, forbidArea]

/-- With all relevant S-NSSAIs rejected, some for the maximum number of UEs reached, and
the wish to stay, the UE may stay in the cell and use those S-NSSAIs again after their
removal. -/
@[req "REQ-24501-5.5.2.3.2-147"]
theorem cause62_max_ues (cfg : DConfig) (f : DFacts) (u : UeMm) (n : Nssais)
    (ha : (n.relevant.all (rejectedIn f.rejectedNssai)) = true)
    (hm : (f.rejectedNssai.any fun x => x.cause == .maxUesReached) = true) :
    ∃ u' as, cause62 cfg (withNssai f n true) u = some (u', as) ∧
      DeregAction.ue .mayStayAndUseMaxUesRejected ∈ as := by
  have hs : (facts62 (withNssai f n true)).nssai.maxUesWantsStay = true := by
    simp [facts62, withNssai, rf, factsOf, ha, hm]
  have hstay : ∀ (cfg' : Reg.Reject.Config) (g : RejectFacts) (v : UeMm),
      g.nssai.maxUesWantsStay = true →
        UeAction.mayStayAndUseMaxUesRejected ∈ (nssaiDecision cfg' g v true true).2 := by
    intro cfg' g v hg
    unfold nssaiDecision
    simp only [hg, ite_true]
    repeat' split
    all_goals simp
  refine ⟨_, _, cause62_eq _ _ _, List.mem_append_left _ ?_⟩
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, hstay _ _ _ hs, by simp [forbidArea]⟩)

/-- #62 for 3GPP access or both, single-registration mode: EU2, attach attempt counter
reset, EMM-DEREGISTERED. -/
@[req "REQ-24501-5.5.2.3.2-148"]
theorem cause62_eps (cfg : DConfig) (f : DFacts) (u u' : UeMm) (as : List DeregAction)
    (hs : single cfg f = true) (h : cause62 cfg f u = some (u', as)) (p : Eps) :
    epsAfter as p = { p with status := .notUpdated, attachAttempts := 0, emmDeregistered := true } := by
  unfold cause62 at h
  have h' := (Prod.mk.inj (Option.some.inj h)).2
  subst h'
  rw [epsAfter_append, epsAfter_lift]
  · simp [emmE, hs, epsAfter, epsStep]
  · intro a hm e he
    subst he
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    have hx' : x = .emm e := by
      revert hm
      unfold forbidArea
      split
      · split <;> simp
      · simp
        intro h
        exact h.symm
    subst hx'
    revert hx
    unfold nssaiDecision
    simp only []
    repeat' split
    all_goals simp

/-! ## The content of the network's request -/

/-- The back-off timer value of a rejected S-NSSAI in the request: only in the Extended
rejected NSSAI IE, only for the maximum number of UEs reached, and only if the network
includes one. -/
@[req "REQ-24501-5.5.2.3.1-009"]
def withBackoff (p : Plan) (r : RejectedSnssai) (value : Option TimerValue) : RejectedSnssai :=
  { r with backoff :=
      if p.nssaiIe == some .extendedRejectedNssai && p.backoffAllowed && r.cause == .maxUesReached
      then value else none }

/-- The network determines that the UE is where it is not allowed to operate (the trigger
stands for the determination for a PLMN via satellite NG-RAN access, or via an NG-RAN access
where the PLMN supports selected satellite features and the UE has indicated NonSATLSP
supported): the request the AMF builds carries 5GMM cause #78. -/
@[req "REQ-24501-5.5.2.3.1-012"]
theorem plan_location_cause (i : NetFacts) (hi : i.trigger = .notAllowedAtLocation)
    (p : Plan) (hp : plan i = some p) : p.req.cause = some 78 := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    rfl

/-- The update of the access technology utilization control information (the trigger stands
for a UE supporting the control whose information the AMF needs to update under the operator
policy): the request goes over 3GPP access, with 5GMM cause #15 and the Access technology
utilization control IE. -/
@[req "REQ-24501-5.5.2.3.1-013"]
theorem plan_access_tech_control (i : NetFacts) (hi : i.trigger = .accessTechControl)
    (p : Plan) (hp : plan i = some p) :
    p.req.target = .threeGpp ∧ p.threeGppOnly = true ∧ p.req.cause = some 15 ∧
      p.atucMarksCurrent = true := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- A disaster condition no longer applies to a UE supporting MINT and the PLMN of the AMF is
a forbidden PLMN of the UE: 5GMM cause #11, and a disaster return wait range may be included
(the AMF's choice `wait`). -/
@[req "REQ-24501-5.5.2.3.1-016"]
theorem plan_disaster_forbidden (i : NetFacts) (wait : Bool) (hi : i.trigger = .disaster true wait)
    (p : Plan) (hp : plan i = some p) :
    p.req.cause = some 11 ∧ p.disasterReturnWaitMay = wait := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨rfl, rfl⟩

/-- A disaster condition no longer applies to a UE supporting MINT and the PLMN of the AMF is
an allowable PLMN of the UE: 5GMM cause #13, and a disaster return wait range may be included
(the AMF's choice `wait`). -/
@[req "REQ-24501-5.5.2.3.1-017"]
theorem plan_disaster_allowable (i : NetFacts) (wait : Bool) (hi : i.trigger = .disaster false wait)
    (p : Plan) (hp : plan i = some p) :
    p.req.cause = some 13 ∧ p.disasterReturnWaitMay = wait := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨rfl, rfl⟩

/-- A UE not supporting CAG that is de-registered for CAG restrictions gets a 5GMM cause,
and not #76. -/
@[req "REQ-24501-5.5.2.3.5-013"]
theorem plan_non_cag_cause (i : NetFacts) (l : Bool) (c : Nat) (hi : i.trigger = .cag false l c)
    (p : Plan) (hp : plan i = some p) : ∃ v, p.req.cause = some v ∧ v ≠ 76 := by
  unfold plan at hp
  rw [hi] at hp
  split at hp
  · simp at hp
  · simp at hp
    subst hp
    exact ⟨nonCagCause c, rfl, by unfold nonCagCause; split <;> simp_all⟩

/-- In the abnormal CAG cells a UE not supporting CAG is treated as in bullet g) of clause
5.5.2.3.5: the request of the network has a 5GMM cause other than #76. -/
@[req "REQ-24501-5.5.2.2.7-007" "REQ-24501-5.5.2.2.7-010"]
theorem abnormal_without_cag_support (c : Ue.Amf.Cell)
    (hc : c = .cagNotAllowed ∨ c = .nonCagOnlyCag) (i : NetFacts) (l : Bool) (cs : Nat)
    (hi : i.trigger = .cag false l cs) (p : Plan) (hp : plan i = some p) :
    Ue.Amf.abnormal c false = some .asNetworkInitiatedBulletG ∧
      ∃ v, p.req.cause = some v ∧ v ≠ 76 := by
  refine ⟨?_, plan_non_cag_cause i l cs hi p hp⟩
  rcases hc with h | h <;> subst h <;> rfl

/-! ## Triggers on both sides -/

/-- Registered for disaster roaming over 3GPP access and registered over non-3GPP access
on another PLMN: the UE de-registers, over 3GPP access. -/
@[req "REQ-24501-5.5.2.1-010"]
theorem disaster_elsewhere_over_3gpp (p : Ue.TriggerPolicy) (c : Ue.TriggerCtx)
    (scope : Ue.Scope) (h₁ : c.disasterOver3gpp = true) (h₂ : c.nonThreeGppOtherPlmn = true) :
    Ue.Trigger.invoked p c .disasterRoamingElsewhere = true ∧
      (Ue.Trigger.req scope .disasterRoamingElsewhere).scope = .threeGpp := by
  refine ⟨?_, rfl⟩
  simp [Ue.Trigger.invoked, h₁, h₂]

/-- The expiry of the implementation specific timer for a UE registered for onboarding
services, or one allowed to stay only for subscription configuration: an idle UE is
de-registered locally, a connected one by the network-initiated procedure. -/
@[req "REQ-24501-5.5.2.1-019" "REQ-24501-5.5.2.1-020"]
def onboardingExpiry (registeredOnboarding onlyForSubscriptionConfig timerExpired
    connected : Bool) : Option Ue.Amf.NetChoice :=
  if timerExpired && (registeredOnboarding || onlyForSubscriptionConfig) then
    some (if connected then .networkInitiated else .local)
  else none

/-! ## Release on both ends -/

/-- The multicast MBS sessions of a PDU session are left by the UE and the SMF considers
the UE removed, over every access of the de-registration. -/
@[req "REQ-24501-5.5.2.2.3-003"]
theorem release_mbs (sc : Ue.Scope) (s : Ue.Amf.St) (a : Access) (ha : a ∈ sc.accesses)
    (h : s.sessions.mbsPdu = true) :
    Ue.Out.leaveMulticast a false ∈ Ue.releasesScope s.sessions sc ∧
      Ue.Amf.Out.smfRemoveFromMbs a ∈ (Ue.Amf.enterDeregistered s a).2 := by
  refine ⟨List.mem_flatMap.mpr ⟨a, ha, ?_⟩, ?_⟩
  · simp [h]
  · simp [Ue.Amf.enterDeregistered, h]

/-- MA PDU sessions with user plane resources on both accesses: the AMF triggers the SMF
to release those of the access, and the UE considers them released. -/
@[req "REQ-24501-5.5.2.2.3-004" "REQ-24501-5.5.2.2.4-003"]
theorem release_ma_both (sc : Ue.Scope) (s : Ue.Amf.St) (a : Access) (ha : a ∈ sc.accesses)
    (h : s.sessions.maBoth = true) :
    Ue.Out.releaseMaUserPlane a ∈ Ue.releasesScope s.sessions sc ∧
      Ue.Amf.Out.triggerSmfReleaseUserPlane a ∈ (Ue.Amf.enterDeregistered s a).2 := by
  have hu : s.sessions.upOnly a = true := by cases a <;> simp [Ue.Sessions.upOnly, h]
  refine ⟨List.mem_flatMap.mpr ⟨a, ha, ?_⟩, ?_⟩
  · simp [hu]
  · simp [Ue.Amf.enterDeregistered, hu]

/-- MA PDU sessions with a PDN connection as a user-plane resource and user plane
resources on non-3GPP access: released on both ends over non-3GPP access. -/
@[req "REQ-24501-5.5.2.2.4-004"]
theorem release_ma_pdn (sc : Ue.Scope) (s : Ue.Amf.St) (ha : Access.nonThreeGpp ∈ sc.accesses)
    (h : s.sessions.maPdnConn = true) :
    Ue.Out.releaseMaUserPlane .nonThreeGpp ∈ Ue.releasesScope s.sessions sc ∧
      Ue.Amf.Out.triggerSmfReleaseUserPlane .nonThreeGpp ∈
        (Ue.Amf.enterDeregistered s .nonThreeGpp).2 := by
  have hu : s.sessions.upOnly .nonThreeGpp = true := by simp [Ue.Sessions.upOnly, h]
  refine ⟨List.mem_flatMap.mpr ⟨_, ha, ?_⟩, ?_⟩
  · simp [hu]
  · simp [Ue.Amf.enterDeregistered, hu]

/-- MA PDU sessions with user plane resources on this access only: both the SMF and the
UE release them locally. -/
@[req "REQ-24501-5.5.2.2.3-005" "REQ-24501-5.5.2.2.4-005"]
theorem release_ma_only (sc : Ue.Scope) (s : Ue.Amf.St) (a : Access) (ha : a ∈ sc.accesses)
    (h : s.sessions.maOnly a = true) :
    Ue.Out.releaseMaSession a ∈ Ue.releasesScope s.sessions sc ∧
      Ue.Amf.Out.triggerSmfLocalReleaseMa a ∈ (Ue.Amf.enterDeregistered s a).2 := by
  refine ⟨List.mem_flatMap.mpr ⟨a, ha, ?_⟩, ?_⟩
  · simp [h]
  · simp [Ue.Amf.enterDeregistered, h]

/-! ## Barring for all access categories (case ba) -/

/-- Request not yet sent: the UE proceeds as for barring of the access category (case
b). -/
@[req "REQ-24501-5.5.2.2.6-008"]
theorem barred_all_unsent (cfg : Ue.Config) (u : UeMm) (s : Ue.St) (b : Reg.Barring)
    (cat : Nat) (hb : b ≠ .category) (h : b.applies cat = true) :
    Ue.onBarred cfg u s b cat false = Ue.onBarred cfg u s .category cat false := by
  have hr : Reg.barringReaction b cat false = .asCaseB := by
    unfold Reg.barringReaction
    cases b <;> simp_all
  have hr' : Reg.barringReaction .category cat false = .asCaseB := rfl
  simp only [Ue.onBarred, hr, hr']

/-- Request already sent: the UE proceeds as for a lower layer failure (case a). -/
@[req "REQ-24501-5.5.2.2.6-009"]
theorem barred_all_sent (cfg : Ue.Config) (u : UeMm) (s : Ue.St) (b : Reg.Barring)
    (cat : Nat) (hb : b ≠ .category) (h : b.applies cat = true) :
    Ue.onBarred cfg u s b cat true = Ue.onLowerLayerFailure cfg u s := by
  have hr : Reg.barringReaction b cat true = .asCaseEAndRestart := by
    unfold Reg.barringReaction
    cases b <;> simp_all
  unfold Ue.onBarred Ue.onLowerLayerFailure
  cases ho : s.ongoing <;> simp [hr]

/-! ## T3521 in the abnormal cases -/

/-- Lower layer failure (case a), change in the current TAI leaving the TAI list (case f),
transmission failure with a change in the current TAI (case g) and suspension of the RRC
connection (case i): an ongoing de-registration stops T3521. -/
@[req "REQ-24501-5.5.2.2.6-032"]
theorem t3521_stopped_cases_a_f_g_i (cfg : Ue.Config) (u : UeMm) (s : Ue.St) (r : Ue.Req)
    (t3519 inList : Bool) (h : s.ongoing = some r) :
    .stop .t3521 ∈ (Ue.onLowerLayerFailure cfg u s).2.1 ∧
      .stop .t3521 ∈ (Ue.onTaiChanged cfg u s false).2.1 ∧
      .stop .t3521 ∈ (Ue.onTransmissionFailure cfg u s t3519 true inList).2.1 ∧
      .stop .t3521 ∈ (Ue.onSuspended cfg u s).2.1 := by
  have hout : .stop .t3521 ∈ (Ue.abortTaiOut cfg u s r).2.1 := by
    unfold Ue.abortTaiOut
    split <;> simp [Ue.finishAs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Ue.onLowerLayerFailure, h, Ue.finishAs]
  · simpa [Ue.onTaiChanged, h] using hout
  · unfold Ue.onTransmissionFailure
    rw [h]
    cases inList
    · simpa using hout
    · simp
  · unfold Ue.onSuspended
    rw [h]
    simp only []
    split
    · split <;> simp [Ue.finish, Ue.finishAs]
    · simp

end FiveGLean.TS24501.MM.Dereg.Clauses
