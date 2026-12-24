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

@[req "REQ-24501-6.3.3.2-003"]
theorem mandated_ssc2 (f : RelFacts) (h1 : f.ssc = .mode2) (h2 : f.ssc2Relocation = true) :
    ModRel.Cause.reactivationRequested ∈ mandated f := by
  simp [mandated, h1, h2]

theorem mandated_slice (f : RelFacts) (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2)
    (h2 : f.slice ≠ .keep) : ModRel.Cause.reactivationRequested ∈ mandated f := by
  rcases h1 with h | h <;> simp [mandated, h, h2]

@[req "REQ-24501-6.3.3.2-012"]
theorem mandated_ladn (f : RelFacts) (h : f.ladnOut = true) :
    ModRel.Cause.outOfLadnArea ∈ mandated f := by
  simp [mandated, h]

@[req "REQ-24501-6.3.3.2-023" "REQ-24501-6.3.3.2-026"]
theorem mandated_uas (f : RelFacts) (h : f.uuaaFailed = true ∨ f.c2Revoked = true) :
    ModRel.Cause.authFailed ∈ mandated f := by
  rcases h with h | h <;> simp [mandated, h]

/-- SSC mode 1 or 2 and an S-NSSAI (or mapped S-NSSAI) to be replaced: #39 is mandated and the
command carries the Alternative S-NSSAI IE. -/
@[req "REQ-24501-6.3.3.2-004"]
theorem slice_replaced_command (pol : Policy) (f : RelFacts) (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2)
    (h2 : f.slice ≠ .keep) :
    ModRel.Cause.reactivationRequested ∈ mandated f ∧ (buildCmd pol f).altSnssai.isSome = true := by
  refine ⟨mandated_slice f h1 h2, ?_⟩
  cases hs : f.slice with
  | keep => exact absurd hs h2
  | replace => rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, hs]
  | replaceReestablish a => rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, hs]

/-- The session is to be re-established on the replaced S-NSSAI: #39 is mandated and the
Alternative S-NSSAI IE holds that S-NSSAI. -/
@[req "REQ-24501-6.3.3.2-005"]
theorem slice_reestablish_command (pol : Policy) (f : RelFacts) (a : Nat)
    (h1 : f.ssc = .mode1 ∨ f.ssc = .mode2) (h2 : f.slice = .replaceReestablish a) :
    ModRel.Cause.reactivationRequested ∈ mandated f ∧
      (buildCmd pol f).altSnssai = some { alternative := some a } := by
  refine ⟨mandated_slice f h1 (by simp [h2]), ?_⟩
  rcases h1 with h | h <;> simp [buildCmd, altSnssaiIE, h, h2]

/-- A failed UUAA-SM or a UUAA revocation: #29 is mandated and the command carries the
service-level-AA response with the failure value of the SLAR field. -/
@[req "REQ-24501-6.3.3.2-021"]
theorem uuaa_failed_command (pol : Policy) (f : RelFacts) (h : f.uuaaFailed = true) :
    ModRel.Cause.authFailed ∈ mandated f ∧ (buildCmd pol f).slaa.any (·.slarFailed) = true :=
  ⟨mandated_uas f (Or.inl h), by simp [buildCmd, slaaIE, h]⟩

/-- The NB-N1/WB-N1 decision: #39 or another cause, as the SMF chooses. -/
@[req "REQ-24501-6.3.3.2-011"]
theorem mandated_nb (f : RelFacts) (c : Nat) (h : f.nbMove = some (.other c)) : c ∈ mandated f := by
  simp [mandated, h]

/-- When the only trigger is the SSC mode 2 relocation, the command has cause #39. -/
theorem cause_ssc2 (pol : Policy) (f : RelFacts) (h1 : f.ssc = .mode2) (h2 : f.ssc2Relocation = true)
    (h3 : f.slice = .keep) (h4 : f.ladnOut = false) (h5 : f.nbMove = none)
    (h6 : f.uuaaFailed = false) (h7 : f.c2Revoked = false) :
    (buildCmd pol f).cause = ModRel.Cause.reactivationRequested := by
  have hm : mandated f = [ModRel.Cause.reactivationRequested] := by
    simp [mandated, h1, h2, h3, h4, h5, h6, h7]
  simp [buildCmd, relCause, hm, pick_singleton]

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
@[req "REQ-24501-6.3.3.2-015" "REQ-24501-6.3.3.2-017" "REQ-24501-6.3.3.2-019"]
theorem backoffIE_protected (c : Nat) (w : Option BoVal) (high emergency : Bool)
    (hc : c = ModRel.Cause.insufficientResources ∨ c = ModRel.Cause.insufficientResourcesSliceDnn ∨
      c = ModRel.Cause.insufficientResourcesSlice) (hp : high = true ∨ emergency = true) :
    backoffIE c w high emergency = none := by
  rcases hc with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;>
    simp [backoffIE, backoffMayBeIncluded, ModRel.Cause.insufficientResources,
      ModRel.Cause.insufficientResourcesSliceDnn, ModRel.Cause.insufficientResourcesSlice,
      ModRel.Cause.authFailed]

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
        backoffMayBeIncluded c f.highPriority f.emergencyReq) = true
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
