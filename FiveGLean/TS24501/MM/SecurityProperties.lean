/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Accept
import FiveGLean.TS24501.MM.Ident
import FiveGLean.TS24501.MM.Aka
import FiveGLean.TS24501.MM.Gen2UnprotProofs
import FiveGLean.TS24501.MM.RegAccept

/-!
# End-to-end security properties of the 5GMM model (defensive analysis of TS 24.501)

This module states properties that a security reviewer would expect of the
5GMM model and proves them, or proves the precise statement that the clause
text supports. Properties that are proved from the clause text but are weak
from a security point of view are written up in `docs/findings/`
(findings F4 and F5).

* `ue_unprotected_identity_only_suci`: before secure exchange of NAS messages
  is established, the UE processes an IDENTITY REQUEST only if the requested
  identification parameter is the SUCI (clause 4.4.4.2 a)).
* `ident_response_type`: the UE answers an IDENTITY REQUEST with the requested
  identity type or with "no identity"; the identity types of clause 9.11.3.3
  have no SUPI value, so the SUPI is never sent in clear by this procedure.
* `ueMayProcessUnprotected_no_dereg_switchoff`: a DEREGISTRATION ACCEPT for
  switch off is never processed unprotected.
* `unprotected_cause367_saturated`: once the "considered invalid" counter has
  reached its maximum, a reject without integrity protection with cause #3, #6 or
  #7 is handled exactly as an integrity protected one (finding F4).
* `forged_rejects_saturate`: `counterMax` forged rejects are enough to saturate it.
* `expiry_keeps_invalid`: expiry of T3247 does not make the USIM valid again once
  the counter is saturated, and `restart_keeps_counters`: a restart keeps the
  counters (finding F4).
* `auth_reject_saturated`: the same for an AUTHENTICATION REJECT without integrity
  protection (finding F4).
* `ueMayProcessUnprotected_other`: a message the security rules do not name (for
  instance REGISTRATION ACCEPT, which carries the 5G-GUTI) is never processed before
  secure exchange, so a temporary identity cannot be injected without protection.
* `build_guti_obligation`: the REGISTRATION ACCEPT of an initial registration carries
  the new 5G-GUTI unless the generic UE configuration update already allocated it
  (clause 5.5.1.2.4); the model leaves the allocation to the AMF configuration.
-/

namespace FiveGLean.TS24501.MM.SecProps

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## No processing before security, SUPI privacy -/

/-- An IDENTITY REQUEST that the UE processes without secure exchange asks for the
SUCI only, so the UE discloses nothing else before security is activated. -/
@[req "REQ-24501-4.4.4.2-002"]
theorem ue_unprotected_identity_only_suci (v : MsgView) (h : ueMayProcessUnprotected v = true)
    (hk : v.kind = .identityRequest) : v.identitySuci = true := by
  simpa [ueMayProcessUnprotected, hk] using h

/-- A DEREGISTRATION ACCEPT answering a switch-off de-registration is never processed
without integrity protection. -/
@[req "REQ-24501-4.4.4.2-007"]
theorem ueMayProcessUnprotected_no_dereg_switchoff (v : MsgView) (hk : v.kind = .deregistrationAccept)
    (hs : v.forSwitchOff = true) : ueMayProcessUnprotected v = false := by
  simp [ueMayProcessUnprotected, hk, hs]

/-- The UE answers an IDENTITY REQUEST with the requested identity type, or with
"no identity". -/
@[req "REQ-24501-5.4.3.3-001" "REQ-24501-5.4.3.5-001"]
theorem ident_response_type (cfg : Ident.UeConfig) (tc : TCtx UeTimer) (s : Ident.UeIdent)
    (t : Ident.IdType) (s' : Ident.UeIdent) (cmds : List (TimerCmd UeTimer))
    (outs : List (Ident.Ul ⊕ Ident.UeOut)) (t' : Ident.IdType) (id : Option Bytes)
    (h : Ident.ueHandle cfg tc s (.input (.inl (.request t))) = (s', cmds, outs))
    (ho : Sum.inl (Ident.Ul.response t' id) ∈ outs) : t' = t ∨ t' = .noIdentity := by
  cases t
  all_goals simp only [Ident.ueHandle] at h
  all_goals
    try simp only [Ident.ueHandle.fresh] at h
    split at h <;> (try split at h) <;> (try split at h) <;>
      (try split at h) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨-, -, rfl⟩ := h <;> simp at ho <;> simp [ho]

/-! ## Forged rejects (finding F4) -/

open FiveGLean.TS24501.MM.Gen2.Unprot

/-- Once the "SIM/USIM considered invalid for GPRS services" counter has reached its
maximum, a reject without integrity protection with cause #3, #6 or #7 received
over 3GPP access is handled exactly like an integrity protected one: the UE
proceeds as in clauses 5.5.1 and 5.6.1 and nothing is left to authenticate it. -/
@[req "REQ-24501-5.3.20.2-023" "REQ-24501-5.3.20.2-029"]
theorem unprotected_cause367_saturated (cfg : Config) (f : Facts) (c : Ctx)
    (hu : applies plmnCauses f = true) (hc : f.cause = 3 ∨ f.cause = 6 ∨ f.cause = 7)
    (ha : f.access = .threeGpp) (hr : f.registeredOther = false)
    (hs : ¬ c.ue.counters.gprs < c.ue.counterMax) :
    handlePlmn cfg f c = ⟨{ c with t3247Running := true }, preActs c plmnT3247 ++ [.proceed]⟩ := by
  have hc' : (f.cause == 3 || f.cause == 6 || f.cause == 7) = true := by
    rcases hc with h | h | h <;> simp [h]
  simp [handlePlmn, hu, plmnCase, hc', ha, hr, hs, cause367Tg]

/-- One forged reject (cause #3, #6, #7, over 3GPP access, not registered over the
other access) raises the counter by one while it is below its maximum, and
leaves the maximum unchanged. -/
theorem cause367Tg_counterMax (cfg : Config) (f : Facts) (c : Ctx) :
    (cause367Tg cfg f c).ctx.ue.counterMax = c.ue.counterMax := by
  by_cases h1 : f.registeredOther = true <;> by_cases h2 : c.ue.counters.gprs < c.ue.counterMax <;>
    by_cases h3 : f.cause = 7 <;> by_cases h4 : c.ue.counters.nonGprs < c.ue.counterMax <;>
    by_cases h5 : f.isRegReject = true <;>
    simp [cause367Tg, h5, h1, h2, h3, h4, setUe, storeTai, UeMm.modAcc, UeMm.setAcc, resetAttempts]

/-- The counter after `n` forged rejects. -/
def forge (cfg : Config) (f : Facts) (c : Ctx) : Nat → Ctx
  | 0 => c
  | n + 1 => (cause367Tg cfg f (forge cfg f c n)).ctx

/-- `counterMax` (at most 10) forged rejects are enough to saturate the counter:
from any value up to the maximum, after `n` rejects it is `min (g + n) max`. -/
theorem forged_rejects_saturate (cfg : Config) (f : Facts) (c : Ctx)
    (hr : f.registeredOther = false) (hle : c.ue.counters.gprs ≤ c.ue.counterMax) (n : Nat) :
    (forge cfg f c n).ue.counters.gprs = min (c.ue.counters.gprs + n) c.ue.counterMax ∧
    (forge cfg f c n).ue.counterMax = c.ue.counterMax := by
  induction n with
  | zero => simp [forge, hle]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [forge]
      by_cases hl : (forge cfg f c n).ue.counters.gprs < (forge cfg f c n).ue.counterMax
      · rw [cause367Tg_gprs cfg f _ hr hl, h1]
        rw [h2] at hl; rw [h1] at hl; omega
      · rw [cause367Tg_max cfg f _ hr hl]
        rw [h2] at hl; rw [h1]; rw [h1] at hl; omega
    · simp only [forge]; rw [cause367Tg_counterMax, h2]

/-- Expiry of T3247 makes the USIM valid for 3GPP access again only while the counter
is below its maximum: once saturated, an invalid USIM stays invalid. -/
@[req "REQ-24501-5.3.20.2-066"]
theorem expiry_keeps_invalid (c : Ctx) (hs : ¬ c.ue.counters.gprs < c.ue.counterMax)
    (hi : c.ue.usimValid3gpp = false) : (plmnExpiry c).ctx.ue.usimValid3gpp = false := by
  simp [plmnExpiry, hs, hi]

/-- A restart (switch off and on, MICO, power saving) keeps the counters. -/
theorem restart_keeps_counters (c : Ctx) : (restart c).ue.counters = c.ue.counters := rfl

/-! ## AUTHENTICATION REJECT without integrity protection (finding F4) -/

open FiveGLean.TS24501.MM.Aka

/-- Below the maximum, an AUTHENTICATION REJECT without integrity protection (T3516 or
T3520 running, no T3245) does not invalidate the USIM for 3GPP access; at the
maximum it does, exactly as an integrity protected one. -/
@[req "REQ-24501-5.4.1.3.5-018" "REQ-24501-5.4.1.3.5-019"]
theorem auth_reject_unprotected_valid (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm)
    (hn : u.net = .plmn) (ha : cfg.access = .threeGpp) (hl : u.counters.gprs < u.counterMax) :
    (rejectUnprotected cfg tc u).1.usimValid3gpp = u.usimValid3gpp := by
  simp [rejectUnprotected, hn, ha, hl, rejectTail, UeMm.modAcc, UeMm.setAcc]

@[req "REQ-24501-5.4.1.3.5-018" "REQ-24501-5.4.1.3.5-019"]
theorem auth_reject_saturated (cfg : UeConfig) (tc : TCtx UeTimer) (u : UeMm)
    (hn : u.net = .plmn) (ha : cfg.access = .threeGpp) (hs : ¬ u.counters.gprs < u.counterMax) :
    (rejectUnprotected cfg tc u).1.usimValid3gpp = false ∧
    (rejectAccepted cfg u).1.usimValid3gpp = false := by
  constructor <;>
    simp [rejectUnprotected, rejectAccepted, hn, ha, hs, rejectTail, UeMm.modAcc, UeMm.setAcc]

/-! ## 5G-GUTI -/

/-- A message of a kind that clause 4.4.4.2 does not name (REGISTRATION ACCEPT,
CONFIGURATION UPDATE COMMAND, ...) is not processed by the UE before secure exchange
of NAS messages: the 5G-GUTI cannot be assigned by an unprotected message. -/
@[req "REQ-24501-4.4.4.2-002"]
theorem ueMayProcessUnprotected_other (v : MsgView) (hk : v.kind = .other) :
    ueMayProcessUnprotected v = false := by
  simp [ueMayProcessUnprotected, hk]

open FiveGLean.TS24501.MM.Reg.Accept in
/-- The obligation of clause 5.5.1.2.4: if the AMF has a 5G-GUTI to assign, or has
allocated one by the generic UE configuration update, then a new 5G-GUTI reaches the UE
(in the REGISTRATION ACCEPT or in the earlier configuration update). The model does not
force the AMF to have one: `newGuti` is a configuration value (see finding note in
`docs/findings/README.md`). -/
@[req "REQ-24501-5.5.1.2.4-050" "REQ-24501-5.5.1.2.4-051"]
theorem build_guti_obligation (c : AmfConfig) (f : ReqFacts) (cellRat : Nat)
    (h : c.newGuti.isSome ∨ c.gutiAllocatedByConfigUpdate = true) :
    (build c f cellRat).guti.isSome ∨ c.gutiAllocatedByConfigUpdate = true := by
  rcases h with h | h
  · by_cases hc : c.gutiAllocatedByConfigUpdate = true
    · exact Or.inr hc
    · left; simp [build, gutiIe, hc, h]
  · exact Or.inr h
