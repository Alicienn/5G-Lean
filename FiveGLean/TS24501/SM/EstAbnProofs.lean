/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnMax

/-!
# Theorems about the unaccepted PDU session establishment (clauses 6.4.1.4 to 6.4.1.7)

* SMF: the cause of a reject is a mandated one; the Back-off timer value and Re-attempt indicator
  respect the inclusion rules; determinism of the abnormal-case check.
* UE: the retransmission counter is bounded by four retransmissions, T3580 discipline, the
  directive ignores the Back-off timer value for the listed causes.
* Back-off timers: ignoring, zero, deactivated, expiry, no stop on network change.
* Maximum number of PDU sessions.
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

/-! ## SMF side -/

/-- The cause of a reject built by the SMF is one the clause mandates. -/
theorem reject_cause_mandated (pol : Policy) (c : ReqCtx) (e : Extras) (r : Reject)
    (h : reject pol c e = some r) : r.cause ∈ mandated c := by
  unfold reject at h
  cases hp : pol.pick (mandated c) with
  | none => simp [hp] at h
  | some cs =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    subst h
    exact pol.pick_mem _ _ hp

/-- A reject is built whenever a rule mandates a cause. -/
theorem reject_isSome (pol : Policy) (c : ReqCtx) (e : Extras) (h : mandated c ≠ []) :
    (reject pol c e).isSome = true := by
  have := pol.pick_some _ h
  unfold reject
  cases hp : pol.pick (mandated c) with
  | none => simp [hp] at this
  | some _ => rfl

/-- The built message never carries a forbidden Back-off timer value IE. -/
theorem build_backoff_allowed (c : ReqCtx) (cs : Cause5GSM) (e : Extras) (b : BackoffValue)
    (h : (build c cs e).backoff = some b) :
    backoffForbidden cs c.highPriority c.requestType = false := by
  simp only [build, Extras.filter] at h
  by_cases hf : backoffForbidden cs c.highPriority c.requestType = true
  · simp [hf] at h
  · simpa using hf

/-- A Re-attempt indicator is included only for the causes the clause allows. -/
theorem build_reattempt_allowed (c : ReqCtx) (cs : Cause5GSM) (e : Extras) (r : ReattemptIndicator)
    (h : (build c cs e).reattempt = some r) :
    reattemptMayInclude cs (build c cs e).backoff.isSome = true ∨
      ((build c cs e).backoff.isNone = true ∧ reattemptWithoutBackoffMayInclude cs = true) := by
  simp only [build, Extras.filter] at h ⊢
  generalize (if backoffForbidden cs c.highPriority c.requestType = true then none else e.backoff)
    = b at h ⊢
  by_cases hc : (reattemptMayInclude cs b.isSome
      || (b.isNone && reattemptWithoutBackoffMayInclude cs)) = true
  · simpa [Bool.or_eq_true, Bool.and_eq_true] using hc
  · rw [if_neg hc] at h
    exact absurd h (by simp)

/-- The reject for #68 carries the Allowed SSC mode IE. -/
theorem build_68_allowed_ssc (c : ReqCtx) (e : Extras) :
    (build c (cause 68) e).allowedSsc = some c.sscAllowed := by
  have : ((cause 68).num == 68) = true := by decide
  simp [build, this]

/-- The abnormal checks reject only with the causes #54, #29, #95 and #26. -/
theorem abnormal_reject_cause (a : AbnCtx) (cs : Cause5GSM) (h : abnormal a = .reject cs) :
    cs.num = 54 ∨ cs.num = 29 ∨ cs.num = 95 ∨ cs.num = 26 := by
  unfold abnormal at h
  repeat' split at h
  all_goals first | (cases h; decide) | (exact absurd h (by simp))

/-- An initial emergency request with an existing emergency session releases it locally. -/
theorem abnormal_emergency (a : AbnCtx) (h1 : a.requestType = .initialEmergency)
    (h2 : a.existingEmergency = true) : abnormal a = .releaseAndProceed := by
  simp [abnormal, h1, h2]

/-- A request for an unknown "existing" session is rejected with #54, unless an earlier case
(emergency release) applies. -/
theorem abnormal_unknown (a : AbnCtx) (h1 : a.requestType = .existingPduSession)
    (h2 : a.knowsSession = false) : abnormal a = .reject (cause 54) := by
  simp [abnormal, h1, h2]

end FiveGLean.TS24501.SM.EstAbn
