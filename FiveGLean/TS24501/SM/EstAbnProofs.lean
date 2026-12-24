/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstAbnBar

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
  · rw [ite_eq_right hc] at h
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


/-! ## Back-off timers -/

/-- A PLMN or SNPN change, or an inter-system change, does not stop any back-off timer. -/
theorem networkChange_id (st : Store) : st.networkChange = st := rfl

/-- Ignoring the Back-off timer value IE leaves the store unchanged. -/
theorem onReject_ignore (st : Store) (ts : Nat) (cs : Cause5GSM) (r : RejInfo) (d : Directive)
    (bo : Option Value) (h : d.ignoreBackoff = true) : st.onReject ts cs r d bo = st := by
  simp [Store.onReject, h]

/-- After the USIM is removed, no timer blocks any request. -/
theorem usimRemoved_mayRequest (st : Store) (r : Req) : (st.usimRemoved).mayRequest r = true := by
  simp [Store.usimRemoved, Store.mayRequest, Store.blocked]

/-- A started timer is in the store. -/
theorem mem_start (st : Store) (e : Entry) : e ∈ st.start e := by
  simp [Store.start]

/-- A timer that blocks a request still blocks it after being started (it is the entry that stays
in the store). -/
theorem start_blocks (st : Store) (e : Entry) (r : Req) (h : e.blocks r = true) :
    (st.start e).blocked r = true := by
  simp only [Store.blocked, List.any_eq_true]
  exact ⟨e, mem_start st e, h⟩

/-- What is left of a superseded timer covers no network of the new one. -/
theorem minus_disjoint (x e y : Entry) (h : x.minus e = some y) :
    ∃ ly l, y.nets = some ly ∧ e.nets = some l ∧ ∀ n ∈ ly, n ∉ l := by
  unfold Entry.minus at h
  split at h
  next lx l _ he =>
    simp only [List.isEmpty_iff] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨_, l, rfl, he, fun n hn => by simpa using (List.mem_filter.1 hn).2⟩
  next => simp at h

/-- A superseded timer keeps its key. -/
theorem minus_sameKey (x e y : Entry) (h : x.minus e = some y) : y.sameKey e = x.sameKey e := by
  unfold Entry.minus at h
  split at h
  next =>
    simp only at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
  next => simp at h

/-- After stopping the key of `e`, the timers left with that key cover no network of `e`. -/
theorem stopKey_disjoint (st : Store) (e : Entry) :
    ∀ y ∈ st.stopKey e, y.sameKey e = true →
      ∃ ly l, y.nets = some ly ∧ e.nets = some l ∧ ∀ n ∈ ly, n ∉ l := by
  intro y hy hk
  simp only [Store.stopKey, List.mem_filterMap] at hy
  obtain ⟨x, _, hx⟩ := hy
  split at hx
  · exact minus_disjoint x e y hx
  next hs =>
    simp only [Option.some.injEq] at hx
    subst hx
    exact absurd hk hs

/-- A timer value of zero stops every timer of the key in the networks of `e`: the UE may send
again there. -/
theorem apply_zero_no_key (st : Store) (e : Entry) :
    ∀ x ∈ st.apply e .zero, x.sameKey e = true →
      ∃ lx l, x.nets = some lx ∧ e.nets = some l ∧ ∀ n ∈ lx, n ∉ l :=
  stopKey_disjoint st e

/-- Starting a timer leaves it as the only timer of the key in its networks. -/
theorem start_single_key (st : Store) (e : Entry) :
    ∀ x ∈ st.start e, x.sameKey e = true →
      x = e ∨ ∃ lx l, x.nets = some lx ∧ e.nets = some l ∧ ∀ n ∈ lx, n ∉ l := by
  intro x hx hk
  simp only [Store.start, List.mem_append, List.mem_singleton] at hx
  rcases hx with h | h
  · exact Or.inr (stopKey_disjoint st e x h hk)
  · exact Or.inl h

/-- The tick never adds timers. -/
theorem tick_length (st : Store) : st.tick.length ≤ st.length := by
  unfold Store.tick
  exact List.length_filterMap_le _ _

/-- A deactivated timer is unchanged by the tick. -/
theorem tick_deactivated (e : Entry) (h : e.status = .deactivated) :
    Store.tick [e] = [e] := by
  simp [Store.tick, h]

/-- A running timer with one tick left expires at the next tick. -/
theorem tick_expires (e : Entry) (h : e.status = .running 1) : Store.tick [e] = [] := by
  simp [Store.tick, h]

/-- Switching on without the elapsed time restarts each saved timer with its saved value. -/
theorem switchOn_unknown_elapsed (saved : List Entry) :
    Store.switchOn saved none true (fun _ => false) = saved := by
  simp [Store.switchOn]

/-- A timer restarted at switch on never exceeds its saved remaining time. -/
theorem switchOn_le (saved : List Entry) (t : Nat) (u : Entry → Bool) :
    ∀ x ∈ Store.switchOn saved (some t) true u, ∃ e ∈ saved, x.remaining ≤ e.remaining := by
  intro x hx
  simp only [Store.switchOn, Bool.not_true, Bool.false_eq_true, ite_false, List.mem_filterMap] at hx
  obtain ⟨e, he, hx⟩ := hx
  refine ⟨e, he, ?_⟩
  by_cases hu : u e = true
  · simp [hu] at hx
  · simp only [Bool.not_eq_true] at hu
    simp only [hu] at hx
    by_cases hr : e.remaining > t
    · simp [hr] at hx
      subst hx
      simp [Entry.remaining]
    · simp [hr] at hx

/-! ## Maximum number of PDU sessions -/

theorem effective_le_protocol (u : UeMax) (n : Net) : u.effective n ≤ protocolMax := by
  unfold UeMax.effective; exact Nat.min_le_left _ _

theorem effective_le_impl (u : UeMax) (n : Net) : u.effective n ≤ u.implMax := by
  simp [UeMax.effective]; omega

/-- After a determination the maximum of the network is at most the number of active sessions. -/
theorem determine_effective (u : UeMax) (n : Net) : (u.determine n).effective n ≤ u.active := by
  simp [UeMax.determine, UeMax.effective, UeMax.active]
  omega

/-- A switch off clears the determinations: the maximum is the protocol or implementation one. -/
theorem switchOff_effective (u : UeMax) (n : Net) :
    (u.switchOff).effective n = min protocolMax u.implMax := by
  simp [UeMax.switchOff, UeMax.effective]

/-- At the maximum, the UE does not send a request. -/
theorem maySend_false (u : UeMax) (n : Net) (h : u.effective n ≤ u.active) :
    u.maySend n = false := by
  simp [UeMax.maySend]; omega

/-- Releasing a session frees room only if the session exists: removal never increases the
number of sessions. -/
theorem remove_active_le (u : UeMax) (id : Nat) : (u.remove id).active ≤ u.active := by
  simp [UeMax.remove, UeMax.active]
  exact List.length_filter_le _ _

/-- The emergency PDU session is never a release candidate, nor the exception data one. -/
theorem candidates_safe (u : UeMax) : ∀ s ∈ u.candidates, s.emergency = false ∧ s.exceptionData = false := by
  intro s hs
  simp [UeMax.candidates] at hs
  simp [hs.2]

/-- A local release of an MA PDU session with a PDN connection is followed by both updates. -/
theorem releaseFor_local_ma (s : Session) (hm : s.ma = true) (hp : s.pdnUp = true) :
    releaseFor s .local = [.registrationUpdate true, .trackingAreaUpdate] := by
  simp [releaseFor, hm, hp]

/-- An explicit release signals the session. -/
theorem releaseFor_explicit (s : Session) : releaseFor s .explicit = [.explicitRelease s.id] := rfl


/-! ## Bars -/

/-- Switch off and USIM removal lift every bar. -/
theorem bar_switchOff (bars : List Bar) : Bar.step bars .switchOff = [] := by
  simp [Bar.step, Bar.lifted]

theorem bar_usimRemoved (bars : List Bar) : Bar.step bars .usimRemoved = [] := by
  simp [Bar.step, Bar.lifted]

/-- Registering to the same network never lifts a bar. -/
theorem bar_same_net (b : Bar) : b.lifted (.register b.net) = false := by
  simp [Bar.lifted]

/-- A bar whose reject came without allowance for equivalent networks is not lifted by a network
of the equivalent list (for the type bar). -/
theorem bar_equivalent_kept (b : Bar) (n : Net) (hn : n ∈ b.eqAtReject) (h : b.eplmnAllowed = false) :
    b.lifted (.register n) = false := by
  simp [Bar.lifted, hn, h]

/-- The causes without a bar create none. -/
theorem ofReject_none (cs : Cause5GSM) (net : Net) (eq : List Net) (e : Option Bool)
    (dnn snssai : Option Nat) (h1 : cs.num ∉ typeOnlyCauses) (h2 : cs.num ≠ 68) :
    Bar.ofReject cs net eq e dnn snssai = none := by
  simp [Bar.ofReject, h1, h2]

end FiveGLean.TS24501.SM.EstAbn
