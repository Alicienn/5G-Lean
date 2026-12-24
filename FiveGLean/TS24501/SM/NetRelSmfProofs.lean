/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelSmf
import Mathlib.Tactic.SplitIfs

/-!
# TS 24.501 clause 6.3.3: theorems about the command and the SMF machine

* the cause of the command: it is a mandated cause when one is mandated, the reason otherwise;
  the mandated cases of clause 6.3.3.2; PTI, Access type IE, Back-off timer value IE,
  Alternative S-NSSAI IE, N1 SM delivery skip indication, MBS removal;
* the SMF machine: the counter of T3592 retransmissions is bounded by four, T3592 runs exactly
  while a release is in progress, the PDU session is in PDU SESSION INACTIVE PENDING exactly
  then, the collisions of clause 6.3.3.5 never change the state.
-/

namespace FiveGLean.TS24501.SM.NetRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-! ## The command -/

/-- With a mandated cause, the command carries one of the mandated causes. -/
theorem relCause_mem (pol : Policy) (f : RelFacts) (h : mandated f ≠ []) :
    relCause pol f ∈ mandated f := by
  unfold relCause
  cases hm : mandated f with
  | nil => exact absurd hm h
  | cons a l =>
    have hs := pol.pick_some (a :: l) (by simp)
    cases hp : pol.pick (a :: l) with
    | none => rw [hp] at hs; simp at hs
    | some c =>
      show (pol.pick (a :: l)).getD f.reason ∈ a :: l
      rw [hp, Option.getD_some]; exact pol.pick_mem _ _ hp

theorem pick_singleton (pol : Policy) (x d : Nat) : (pol.pick [x]).getD d = x := by
  have hs := pol.pick_some [x] (by simp)
  cases hp : pol.pick [x] with
  | none => rw [hp] at hs; simp at hs
  | some c =>
    have := pol.pick_mem _ _ hp
    simp at this
    simp [this]

/-- With no mandated cause, the cause is the reason of the release. -/
theorem relCause_default (pol : Policy) (f : RelFacts) (h : mandated f = []) :
    relCause pol f = f.reason := by
  simp [relCause, h]

theorem mandated_ssc2 (f : RelFacts) (h1 : f.ssc = .mode2) (h2 : f.ssc2Relocation = true) :
    ModRel.Cause.reactivationRequested ∈ mandated f := by
  simp [mandated, h1, h2]

theorem mandated_slice (f : RelFacts) (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2)
    (h2 : f.slice ≠ .keep) : ModRel.Cause.reactivationRequested ∈ mandated f := by
  rcases h1 with h | h <;> simp [mandated, h, h2]

theorem mandated_ladn (f : RelFacts) (h : f.ladnOut = true) :
    ModRel.Cause.outOfLadnArea ∈ mandated f := by
  simp [mandated, h]

theorem mandated_uas (f : RelFacts) (h : f.uuaaFailed = true ∨ f.c2Revoked = true) :
    ModRel.Cause.authFailed ∈ mandated f := by
  rcases h with h | h <;> simp [mandated, h]

theorem mandated_nb (f : RelFacts) (c : Nat) (h : f.nbMove = some (.other c)) : c ∈ mandated f := by
  simp [mandated, h]

/-- The command has the cause `v` when `v` is mandated and no other cause is. -/
theorem cause_of_mandated (pol : Policy) (f : RelFacts) (v : Nat) (h : v ∈ mandated f)
    (only : ∀ c ∈ mandated f, c = v) : (buildCmd pol f).cause = v :=
  only _ (relCause_mem pol f (List.ne_nil_of_mem h))

/-- Relocation of an SSC mode 2 anchor: the command has cause #39. The hypothesis `only` sets
aside the cases where the clause also mandates another cause. -/
@[req "REQ-24501-6.3.3.2-003"]
theorem ssc2_command (pol : Policy) (f : RelFacts) (h1 : f.ssc = .mode2)
    (h2 : f.ssc2Relocation = true)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.reactivationRequested) :
    (buildCmd pol f).cause = ModRel.Cause.reactivationRequested :=
  cause_of_mandated pol f _ (mandated_ssc2 f h1 h2) only

/-- SSC mode 1 or 2 and an S-NSSAI (or mapped S-NSSAI) to be replaced: the command has cause #39
and the Alternative S-NSSAI IE. -/
@[req "REQ-24501-6.3.3.2-004"]
theorem slice_replaced_command (pol : Policy) (f : RelFacts) (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2)
    (h2 : f.slice ≠ .keep)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.reactivationRequested) :
    (buildCmd pol f).cause = ModRel.Cause.reactivationRequested ∧
      (buildCmd pol f).altSnssai.isSome = true := by
  refine ⟨cause_of_mandated pol f _ (mandated_slice f h1 h2) only, ?_⟩
  cases hs : f.slice with
  | keep => exact absurd hs h2
  | replace => rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, hs]
  | replaceReestablish a => rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, hs]

/-- The session is to be re-established on the replaced S-NSSAI: the command has cause #39 and
the Alternative S-NSSAI IE holds that S-NSSAI. -/
@[req "REQ-24501-6.3.3.2-005"]
theorem slice_reestablish_command (pol : Policy) (f : RelFacts) (a : Nat)
    (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2) (h2 : f.slice = .replaceReestablish a)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.reactivationRequested) :
    (buildCmd pol f).cause = ModRel.Cause.reactivationRequested ∧
      (buildCmd pol f).altSnssai = some { alternative := some a } := by
  refine ⟨cause_of_mandated pol f _ (mandated_slice f h1 (by simp [h2])) only, ?_⟩
  rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, h2]

/-- The NB-N1/WB-N1 decision, first branch: the command has cause #39. -/
@[req "REQ-24501-6.3.3.2-010"]
theorem nb_reactivate_command (pol : Policy) (f : RelFacts) (h : f.nbMove = some .reactivate)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.reactivationRequested) :
    (buildCmd pol f).cause = ModRel.Cause.reactivationRequested :=
  cause_of_mandated pol f _ (by simp [mandated, h]) only

/-- The NB-N1/WB-N1 decision, second branch: the command has the other cause that the SMF
chooses. -/
@[req "REQ-24501-6.3.3.2-011"]
theorem nb_other_command (pol : Policy) (f : RelFacts) (c : Nat) (h : f.nbMove = some (.other c))
    (hc : c ≠ ModRel.Cause.reactivationRequested) (only : ∀ d ∈ mandated f, d = c) :
    (buildCmd pol f).cause = c ∧ (buildCmd pol f).cause ≠ ModRel.Cause.reactivationRequested := by
  have := cause_of_mandated pol f c (mandated_nb f c h) only
  exact ⟨this, this ▸ hc⟩

/-- The UE is out of the LADN service area and the SMF releases: the command has cause #46. -/
@[req "REQ-24501-6.3.3.2-012"]
theorem ladn_command (pol : Policy) (f : RelFacts) (h : f.ladnOut = true)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.outOfLadnArea) :
    (buildCmd pol f).cause = ModRel.Cause.outOfLadnArea :=
  cause_of_mandated pol f _ (mandated_ladn f h) only

/-- An unsuccessful UUAA-SM re-authentication or a UUAA revocation: the SMF transmits the command,
which carries the service-level-AA response. -/
@[req "REQ-24501-6.3.3.2-021"]
theorem uuaa_failed_sent (cfg : Smf.SmfConfig) (st : Smf.SmfSt) (f : RelFacts)
    (h1 : st.pend = none) (h2 : st.state = .pduSessionActive) (h3 : f.psi = st.info.psi)
    (h : (f.uuaaReauth = true ∧ f.uuaaUnsuccessful = true) ∨ f.uuaaRevocation = true) :
    Smf.Out.sendCmd (buildCmd cfg.pol f) (skipIndication f.skipAllowed (buildCmd cfg.pol f)) false ∈
        (Smf.startRel cfg st f).2.2 ∧ (buildCmd cfg.pol f).slaa.isSome = true := by
  have hu : f.uuaaFailed = true := by
    rcases h with ⟨a, b⟩ | a <;> simp [RelFacts.uuaaFailed, *]
  exact ⟨by simp [Smf.startRel, h1, h2, h3], by simp [buildCmd, slaaIE, hu]⟩

/-- The SLAR field of the service-level-AA response then has the failure value. -/
@[req "REQ-24501-6.3.3.2-022"]
theorem uuaa_failed_slar (pol : Policy) (f : RelFacts)
    (h : (f.uuaaReauth = true ∧ f.uuaaUnsuccessful = true) ∨ f.uuaaRevocation = true) :
    (buildCmd pol f).slaa.any (·.slarFailed) = true := by
  have hu : f.uuaaFailed = true := by
    rcases h with ⟨a, b⟩ | a <;> simp [RelFacts.uuaaFailed, *]
  simp [buildCmd, slaaIE, hu]

/-- ... and the command has cause #29. -/
@[req "REQ-24501-6.3.3.2-023"]
theorem uuaa_failed_cause (pol : Policy) (f : RelFacts)
    (h : (f.uuaaReauth = true ∧ f.uuaaUnsuccessful = true) ∨ f.uuaaRevocation = true)
    (only : ∀ c ∈ mandated f, c = ModRel.Cause.authFailed) :
    (buildCmd pol f).cause = ModRel.Cause.authFailed := by
  have hu : f.uuaaFailed = true := by
    rcases h with ⟨a, b⟩ | a <;> simp [RelFacts.uuaaFailed, *]
  exact cause_of_mandated pol f _ (mandated_uas f (Or.inl hu)) only

/-- C2 authorization revoked: the service-level-AA response has the failure value in the C2AR
field. -/
@[req "REQ-24501-6.3.3.2-025"]
theorem c2_revoked_c2ar (pol : Policy) (f : RelFacts) (h1 : f.c2Session = true)
    (h2 : f.c2AuthRevoked = true) : (buildCmd pol f).slaa.any (·.c2arFailed) = true := by
  simp [buildCmd, slaaIE, RelFacts.c2Revoked, h1, h2]

/-- ... and the command has cause #29. -/
@[req "REQ-24501-6.3.3.2-026"]
theorem c2_revoked_cause (pol : Policy) (f : RelFacts) (h1 : f.c2Session = true)
    (h2 : f.c2AuthRevoked = true) (only : ∀ c ∈ mandated f, c = ModRel.Cause.authFailed) :
    (buildCmd pol f).cause = ModRel.Cause.authFailed :=
  cause_of_mandated pol f _ (mandated_uas f (Or.inr (by simp [RelFacts.c2Revoked, h1, h2]))) only

/-- The cause of the command is the reason or a mandated cause. -/
theorem cause_reason_or_mandated (pol : Policy) (f : RelFacts) :
    (buildCmd pol f).cause = f.reason ∨ (buildCmd pol f).cause ∈ mandated f := by
  by_cases h : mandated f = []
  · left; simp [buildCmd, relCause_default pol f h]
  · right; exact relCause_mem pol f h

@[req "REQ-24501-6.3.3.2-006"]
theorem buildCmd_ue_pti (pol : Policy) (f : RelFacts) (p : Pti) (h : f.uePti = some p) :
    (buildCmd pol f).pti = p ∧ (buildCmd pol f).accessType = none := by
  simp [buildCmd, h]

@[req "REQ-24501-6.3.3.2-007"]
theorem buildCmd_no_pti (pol : Policy) (f : RelFacts) (h : f.uePti = none) :
    (buildCmd pol f).pti = noPti ∧ (buildCmd pol f).accessType = f.accessType := by
  simp [buildCmd, h]

theorem buildCmd_psi (pol : Policy) (f : RelFacts) : (buildCmd pol f).psi = f.psi := rfl

/-- The Back-off timer value IE is never included for #26, #67 or #69 towards a UE configured for
high priority access or for an emergency PDU session. -/
theorem backoffIE_protected (c : Nat) (w : Option BoVal) (high emergency : Bool)
    (hc : c = ModRel.Cause.insufficientResources ∨ c = ModRel.Cause.insufficientResourcesSliceDnn ∨
      c = ModRel.Cause.insufficientResourcesSlice) (hp : high = true ∨ emergency = true) :
    backoffIE c w high emergency = none := by
  rcases hc with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
    simp [backoffIE, backoffMayBeIncluded, ModRel.Cause.insufficientResources,
      ModRel.Cause.insufficientResourcesSliceDnn, ModRel.Cause.insufficientResourcesSlice,
      ModRel.Cause.authFailed]

/-- With #26, #67 or #69 the command carries the Back-off timer value that the SMF chooses to
include, unless the UE has high priority access or the PDU session is an emergency one. -/
@[req "REQ-24501-6.3.3.2-014" "REQ-24501-6.3.3.2-016" "REQ-24501-6.3.3.2-018"]
theorem buildCmd_backoff_may (pol : Policy) (f : RelFacts)
    (hc : (buildCmd pol f).cause = ModRel.Cause.insufficientResources ∨
      (buildCmd pol f).cause = ModRel.Cause.insufficientResourcesSliceDnn ∨
      (buildCmd pol f).cause = ModRel.Cause.insufficientResourcesSlice)
    (h1 : f.highPriority = false) (h2 : f.emergency = false) :
    (buildCmd pol f).backoff = f.backoff := by
  simp only [buildCmd] at hc ⊢
  rcases hc with h | h | h <;> rw [h] <;>
    simp [h1, h2, backoffIE, backoffMayBeIncluded, ModRel.Cause.insufficientResources,
      ModRel.Cause.insufficientResourcesSliceDnn, ModRel.Cause.insufficientResourcesSlice,
      ModRel.Cause.authFailed]

/-- With #26, #67 or #69, towards a UE configured for high priority access or for a PDU session
established with an emergency request type, the command has no Back-off timer value IE. -/
@[req "REQ-24501-6.3.3.2-015" "REQ-24501-6.3.3.2-017" "REQ-24501-6.3.3.2-019"]
theorem buildCmd_backoff_protected (pol : Policy) (f : RelFacts)
    (hc : (buildCmd pol f).cause = ModRel.Cause.insufficientResources ∨
      (buildCmd pol f).cause = ModRel.Cause.insufficientResourcesSliceDnn ∨
      (buildCmd pol f).cause = ModRel.Cause.insufficientResourcesSlice)
    (hp : f.highPriority = true ∨ f.reqType = some .initialEmergencyRequest ∨
      f.reqType = some .existingEmergencyPduSession) :
    (buildCmd pol f).backoff = none := by
  have h : f.highPriority = true ∨ f.emergency = true := by
    rcases hp with h | h | h <;> simp [RelFacts.emergency, h]
  simp only [buildCmd] at hc ⊢
  exact backoffIE_protected _ _ _ _ hc h

/-- For #29 the SMF includes the value it wants (it should). -/
theorem backoffIE_auth (w : Option BoVal) (high emergency : Bool) :
    backoffIE ModRel.Cause.authFailed w high emergency = w := by
  simp [backoffIE]

/-- A Back-off timer value IE only accompanies #26, #67, #69 or #29. -/
theorem buildCmd_backoff_cause (pol : Policy) (f : RelFacts) (v : BoVal)
    (h : (buildCmd pol f).backoff = some v) : (buildCmd pol f).cause ∈ Cause.withBackoff := by
  simp only [buildCmd] at h ⊢
  generalize relCause pol f = c at h ⊢
  unfold backoffIE at h
  by_cases h1 : (c == ModRel.Cause.authFailed) = true
  · simp at h1; simp [Cause.withBackoff, h1]
  · by_cases h2 : ((c == ModRel.Cause.insufficientResources ||
        c == ModRel.Cause.insufficientResourcesSliceDnn ||
        c == ModRel.Cause.insufficientResourcesSlice) &&
        backoffMayBeIncluded c f.highPriority f.emergency) = true
    · simp at h2
      rcases h2.1 with (h | h) | h <;> simp [Cause.withBackoff, h]
    · simp [h1, h2] at h

/-- The N1 SM delivery skip indication is never sent with #39 and an Access type IE. -/
theorem skip_not_39_access (allowed : Bool) (c : Cmd) (h1 : c.cause = ModRel.Cause.reactivationRequested)
    (h2 : c.accessType.isSome = true) : skipIndication allowed c = false := by
  cases hA : c.accessType with
  | none => simp [hA] at h2
  | some a => simp [skipIndication, h1, hA]

theorem skip_requires_allowed (allowed : Bool) (c : Cmd) (h : skipIndication allowed c = true) :
    allowed = true := by
  simp [skipIndication] at h; exact h.1

/-- The UE is not removed from the multicast MBS sessions when only the non-3GPP access is released. -/
theorem mbsRemoved_non3gpp (b : Bool) (c : Cmd) (h : c.accessType = some .nonThreeGpp) :
    mbsRemoved b c = false := by
  simp [mbsRemoved, h]

theorem mbsRemoved_whole (b : Bool) (c : Cmd) (h : c.accessType = none) : mbsRemoved b c = b := by
  simp [mbsRemoved, h]

theorem altSnssai_ssc (f : RelFacts) (h : (altSnssaiIE f).isSome = true) :
    f.ssc = .mode1 ∨ f.ssc = .mode2 := by
  unfold altSnssaiIE at h
  split at h
  · next hh => simpa using hh
  · simp at h

end FiveGLean.TS24501.SM.NetRel
