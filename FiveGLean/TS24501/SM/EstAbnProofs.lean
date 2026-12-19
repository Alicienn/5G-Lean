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


/-! ## UE side -/

/-- The retransmission counter of a pending procedure stays below the fifth expiry. -/
def CounterOk (s : St) : Prop := ∀ p, s.pending = some p → p.expiries < maxExpiries

theorem counterOk_init : CounterOk ({} : St) := by
  intro p h; simp at h

/-- The handler preserves the counter bound: at most four retransmissions. -/
theorem handle_counterOk (c : Cfg) (ctx : TCtx UeTimer) (s : St) (ev : TEvent In UeTimer)
    (h : CounterOk s) : CounterOk (handle c ctx s ev).1 := by
  intro q hq
  have key : ∀ p, s.pending = some p → p.expiries < maxExpiries := h
  rcases ev with i | t
  · cases i <;> simp only [handle] at hq <;> repeat' split at hq
    all_goals (try simp [finish] at hq)
    all_goals first
      | exact key q hq
      | (subst hq; simp [maxExpiries]; done)
      | (subst hq; simp [maxExpiries]; omega)
      | (subst hq; simp_all)
  · cases t <;> simp only [handle] at hq <;> repeat' split at hq
    all_goals (try simp [finish] at hq)
    all_goals first
      | exact key q hq
      | (subst hq; simp [maxExpiries]; done)
      | (subst hq; simp [maxExpiries]; omega)
      | (subst hq; simp_all)

/-- On the fifth expiry of T3580 for a non-emergency request the UE aborts the procedure and
releases the PTI. -/
theorem fifth_expiry_aborts (c : Cfg) (ctx : TCtx UeTimer) (s : St) (p : Pending)
    (hp : s.pending = some p) (hn : p.expiries = 4) (he : p.reqType.isEmergency = false) :
    (handle c ctx s (.expiry .t3580)).1.pending = none ∧
      Out.abortProcedure ∈ (handle c ctx s (.expiry .t3580)).2.2 ∧
      Out.releasePti p.pti ∈ (handle c ctx s (.expiry .t3580)).2.2 := by
  simp [handle, hp, hn, he, finish, maxExpiries]

/-- Before the fifth expiry (non-emergency), the UE retransmits and restarts T3580. -/
theorem early_expiry_retransmits (c : Cfg) (ctx : TCtx UeTimer) (s : St) (p : Pending)
    (hp : s.pending = some p) (hn : p.expiries < 4) (he : p.reqType.isEmergency = false) :
    (handle c ctx s (.expiry .t3580)).2.1 = [.start .t3580 c.t3580] ∧
      (handle c ctx s (.expiry .t3580)).2.2 = [.sendRequest p.pti true] := by
  have : ¬ (p.expiries + 1 ≥ maxExpiries) := by simp [maxExpiries]; omega
  simp [handle, hp, he, this]

/-- A reject stops T3580, releases the PTI and ends the procedure. -/
theorem reject_stops (c : Cfg) (ctx : TCtx UeTimer) (s : St) (p : Pending) (cs : Cause5GSM)
    (x : CauseCtx) (hp : s.pending = some p) :
    (handle c ctx s (.input (.reject p.psi cs x))).1.pending = none ∧
      (handle c ctx s (.input (.reject p.psi cs x))).2.1 = [.stop .t3580] ∧
      Out.releasePti p.pti ∈ (handle c ctx s (.input (.reject p.psi cs x))).2.2 := by
  simp [handle, hp]

/-- A start with a pending procedure changes nothing. -/
theorem start_when_pending (c : Cfg) (ctx : TCtx UeTimer) (s : St) (p q : Pending)
    (hp : s.pending = some q) : handle c ctx s (.input (.start p)) = (s, [], []) := by
  simp [handle, hp]

/-- When an event other than a timer expiry ends the procedure, T3580 is stopped. -/
theorem input_end_stops (c : Cfg) (ctx : TCtx UeTimer) (s : St) (i : In) (p : Pending)
    (hp : s.pending = some p) (hend : (handle c ctx s (.input i)).1.pending = none) :
    TimerCmd.stop UeTimer.t3580 ∈ (handle c ctx s (.input i)).2.1 := by
  cases i <;> simp only [handle] at hend ⊢ <;> repeat' split at hend
  all_goals (try simp [finish, hp] at hend)
  all_goals (try simp_all [finish])
  all_goals (repeat' split)
  all_goals simp_all

/-- The causes #39, #46, #54, #68, #86 (and #28 with a type) make the UE ignore the Back-off timer
value and the Re-attempt indicator. -/
theorem directive_ignores (cs : Cause5GSM) (x : CauseCtx)
    (h : cs.num = 39 ∨ cs.num = 46 ∨ cs.num = 54 ∨ cs.num = 68 ∨ cs.num = 86) :
    (directive cs x).ignoreBackoff = true ∧ (directive cs x).ignoreReattempt = true := by
  rcases h with h | h | h | h | h <;> simp [directive, h]

/-- The causes "PDU session type X only allowed" make the UE ignore the Back-off timer value IE. -/
theorem directive_type_only (cs : Cause5GSM) (x : CauseCtx) (h : cs.num ∈ typeOnlyCauses) :
    (directive cs x).ignoreBackoff = true := by
  simp [typeOnlyCauses] at h
  rcases h with h | h | h | h | h <;> simp [directive, h]

/-- Without a Back-off timer value IE the Re-attempt indicator is ignored, except for the
"type only" causes where the clause allows it without the timer. -/
theorem directive_no_backoff (cs : Cause5GSM) (x : CauseCtx) (hb : x.hasBackoffIe = false)
    (h : cs.num ∉ typeOnlyCauses) : (directive cs x).ignoreReattempt = true := by
  simp [typeOnlyCauses] at h
  unfold directive
  simp only [hb]
  split <;> (try split) <;> simp_all

end FiveGLean.TS24501.SM.EstAbn
