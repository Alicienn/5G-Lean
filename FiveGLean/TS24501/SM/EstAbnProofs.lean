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
    (h2 : a.existingEmergency = true) (h3 : a.acceptNotForwarded = false) :
    abnormal a = .releaseAndProceed := by
  simp [abnormal, h1, h2, h3]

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

theorem sameNetwork_self (n : Net) : n.sameNetwork n = true := by
  cases n <;> simp [Net.sameNetwork]

/-- Registering to the same network never lifts a bar. -/
theorem bar_same_net (b : Bar) : b.lifted (.register b.net) = false := by
  simp [Bar.lifted, sameNetwork_self]

/-- A bar whose reject came without allowance for equivalent networks is not lifted by a network
of the equivalent list (for the type bar). -/
theorem bar_equivalent_kept (b : Bar) (n : Net) (hn : n ∈ b.eqAtReject) (h : b.eplmnAllowed = false) :
    b.lifted (.register n) = false := by
  have : b.eqAtReject.any n.sameNetwork = true :=
    List.any_eq_true.2 ⟨n, hn, sameNetwork_self n⟩
  simp [Bar.lifted, this, h]

/-- The causes without a bar create none. -/
theorem ofReject_none (cs : Cause5GSM) (net : Net) (eq : List Net) (e : Option Bool)
    (dnn snssai : Option Nat) (h1 : cs.num ∉ typeOnlyCauses) (h2 : cs.num ≠ 68) :
    Bar.ofReject cs net eq e dnn snssai = none := by
  simp [Bar.ofReject, h1, h2]

/-! ## Effect of a reject on the timers -/

/-- #69 with a running value: T3585 is started for the S-NSSAI of the request with the value of
the Back-off timer value IE (or given by the 5GMM sublayer), except for an emergency request without
an S-NSSAI. -/
@[req "REQ-24501-6.4.1.4.2-066"]
theorem onReject_69_starts (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (n : Nat)
    (hd : d.ignoreBackoff = false) (he : (r.emergency && r.snssai.isNone) = false) :
    ∃ x ∈ st.onReject ts ⟨69⟩ r d (some (.ticks n)),
      x.kind = .t3585 ∧ x.snssai = r.snssai ∧ x.status = .running n := by
  refine ⟨{ entryFor ⟨69⟩ r with status := .running n }, ?_, rfl, rfl, rfl⟩
  have hk : (entryFor ⟨69⟩ r).kind = .t3585 := rfl
  have hs : (entryFor ⟨69⟩ r).snssai = r.snssai := rfl
  simp [Store.onReject, hd, hk, hs, he, Store.applyOver, Store.apply, Store.start]

/-- #69 with the value zero: no T3585 timer for the S-NSSAI of the request is left for the
registered network, except (with the CATBO bit) a timer for the other access type only. -/
@[req "REQ-24501-6.4.1.4.2-074"]
theorem onReject_69_zero_stops (st : Store) (ts : Nat) (r : RejInfo) (d : Directive)
    (hd : d.ignoreBackoff = false) (he : (r.emergency && r.snssai.isNone) = false)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) (x : Entry)
    (hx : x ∈ st.onReject ts ⟨69⟩ r d (some .zero)) (hk : x.kind = .t3585)
    (hdnn : x.dnn = none) (hs : x.snssai = r.snssai) (ha : x.appliesTo r.net = true) :
    r.catbo = true ∧ x.access = if r.access3gpp then .onlyNon3gpp else .only3gpp := by
  have hek : (entryFor ⟨69⟩ r).kind = .t3585 := rfl
  have hes : (entryFor ⟨69⟩ r).snssai = r.snssai := rfl
  have hed : (entryFor ⟨69⟩ r).dnn = none := rfl
  have hnet : ∀ l, (entryFor ⟨69⟩ r).nets = some l → r.net ∈ l := by
    intro l hl
    have hnets : (entryFor ⟨69⟩ r).nets = if !r.abo then some [r.net] else if r.snpnMode then
        some (if r.equivalents.isEmpty then [r.net] else r.equivalents) else none := rfl
    rw [hnets] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      simp [← hl]
    · split at hl
      · simp only [Option.some.injEq] at hl
        subst hl
        rcases hn with h | h
        · simp [h]
        · have : r.equivalents.isEmpty = false := by
            cases hq : r.equivalents <;> simp_all
          simpa [this] using h
      · simp at hl
  simp [Store.onReject, hd, hek, hes, he, Store.applyOver, Store.apply] at hx
  rcases hx with ⟨_, ⟨hc, -⟩, hacc⟩ | hx
  · exact ⟨hc, hacc⟩
  · exfalso
    simp only [Store.stopKey, List.mem_filterMap] at hx
    obtain ⟨y, -, hy⟩ := hx
    split at hy
    next hsame =>
      obtain ⟨ly, l, hyn, hen, hdis⟩ := minus_disjoint _ _ _ hy
      have hin : r.net ∈ ly := by simpa [Entry.appliesTo, hyn] using ha
      exact hdis _ hin (hnet l hen)
    next hsame =>
      simp only [Option.some.injEq] at hy
      subst hy
      simp [Entry.sameKey, hk, hdnn, hs, hek, hes, hed] at hsame

/-- A re-attempt not allowed in the equivalent networks: for a cause with the general timer, the
timer of the combination (the DNN alone for cause #27) is started, or deactivated, for every
network of the equivalent list. -/
@[req "REQ-24501-6.4.1.4.3-067"]
theorem onReject_equivalents (st : Store) (ts : Nat) (cs : Cause5GSM) (r : RejInfo) (d : Directive)
    (hd : d.ignoreBackoff = false) (hc : kindOf cs = .general) (hp : r.eplmnc = true)
    (hq : r.equivalents ≠ []) :
    (∀ n, ∃ x ∈ st.onReject ts cs r d (some (.ticks n)), x.nets = some r.equivalents ∧
      x.dnn = r.dnn ∧ x.snssai = (if cs.num == 27 then none else r.snssai) ∧
      x.status = .running n) ∧
    ∃ x ∈ st.onReject ts cs r d (some .deactivated), x.nets = some r.equivalents ∧
      x.dnn = r.dnn ∧ x.snssai = (if cs.num == 27 then none else r.snssai) ∧
      x.status = .deactivated := by
  have hq' : r.equivalents.isEmpty = false := by cases h : r.equivalents <;> simp_all
  have hk : (entryFor cs r).kind = .general := by simp [entryFor, hc]
  have hnets : (entryFor cs r).nets = some r.equivalents := by simp [entryFor, hc, hp, hq']
  have hdnn : (entryFor cs r).dnn = r.dnn := by simp [entryFor, hc]
  have hs : (entryFor cs r).snssai = if cs.num == 27 then none else r.snssai := by
    simp [entryFor, hc]
  refine ⟨fun n => ⟨{ entryFor cs r with status := .running n }, ?_, hnets, hdnn, hs, rfl⟩,
    ⟨{ entryFor cs r with status := .deactivated }, ?_, hnets, hdnn, hs, rfl⟩⟩
  · simp [Store.onReject, hd, hk, Store.applyOver, Store.apply, Store.start]
  · simp [Store.onReject, hd, hk, Store.applyOver, Store.apply, Store.deactivate]

/-! ## What a REJECT for #26 or #67 does to the timers of the same key

The timers of a key that apply to the registered network are, after the REJECT, the one it starts
or deactivates, and none when the value is zero: a timer of the key that was running is stopped. -/

/-- The timers of the key of `e` that apply to a network of `e`, after the value `v`. -/
theorem applyOver_key (st : Store) (a c : Bool) (e : Entry) (v : Value) (hk : e.kind ≠ .t3585)
    (n : Net) (hn : ∀ l, e.nets = some l → n ∈ l) (x : Entry) (hx : x ∈ st.applyOver a c e v)
    (hs : x.sameKey e = true) (ha : x.appliesTo n = true) :
    match v with
    | .zero => False
    | .deactivated => x = { e with status := .deactivated }
    | .ticks t => x = { e with status := .running t } := by
  have clears : ∀ l : Store, x ∈ l.stopKey e → False := by
    intro l h
    simp only [Store.stopKey, List.mem_filterMap] at h
    obtain ⟨y, -, hy⟩ := h
    split at hy
    next _ =>
      obtain ⟨ly, l', hyn, hen, hdis⟩ := minus_disjoint _ _ _ hy
      have hin : n ∈ ly := by simpa [Entry.appliesTo, hyn] using ha
      exact hdis _ hin (hn l' hen)
    next h =>
      simp only [Option.some.injEq] at hy
      subst hy
      exact h hs
  have hkind : x.kind = e.kind := by
    simp only [Entry.sameKey, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs.1.1.1
  simp only [Store.applyOver, List.mem_append, List.mem_filter] at hx
  rcases hx with ⟨_, h⟩ | hx
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact absurd (hkind.symm.trans h.1.2) hk
  · cases v with
    | zero => exact clears _ hx
    | deactivated =>
      rcases List.mem_append.mp hx with h | h
      · exact (clears _ h).elim
      · simpa using h
    | ticks t =>
      rcases List.mem_append.mp hx with h | h
      · exact (clears _ h).elim
      · simpa using h

/-- A running or deactivated value adds its entry to the store. -/
theorem applyOver_mem (st : Store) (a c : Bool) (e : Entry) (t : Nat) :
    { e with status := .running t } ∈ st.applyOver a c e (.ticks t) ∧
    { e with status := .deactivated } ∈ st.applyOver a c e .deactivated := by
  simp [Store.applyOver, Store.apply, Store.start, Store.deactivate]

/-- The registered network is among those of the timer of #26 or #67, when it is in the list of
equivalent networks or the list is empty. -/
theorem entryFor_net (cs : Cause5GSM) (r : RejInfo) (hc : kindOf cs = .t3396 ∨ kindOf cs = .t3584)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    ∀ l, (entryFor cs r).nets = some l → r.net ∈ l := by
  intro l hl
  have hq : r.net ∈ (if r.equivalents.isEmpty then [r.net] else r.equivalents) := by
    rcases hn with h | h
    · simp [h]
    · have : r.equivalents.isEmpty = false := by cases hq : r.equivalents <;> simp_all
      simpa [this] using h
  rcases hc with hc | hc
  · have : (entryFor cs r).nets = if r.snpnMode || r.ladnDnn then
        some (if r.equivalents.isEmpty then [r.net] else r.equivalents) else none := by
      simp [entryFor, hc]
    rw [this] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      exact hl ▸ hq
    · simp at hl
  · have : (entryFor cs r).nets = if !r.abo then some [r.net] else if r.snpnMode then
        some (if r.equivalents.isEmpty then [r.net] else r.equivalents) else none := by
      simp [entryFor, hc]
    rw [this] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      simp [← hl]
    · split at hl
      · simp only [Option.some.injEq] at hl
        exact hl ▸ hq
      · simp at hl

theorem onReject_26_eq (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (v : Value)
    (dnn : Nat) (hd : d.ignoreBackoff = false) (hdnn : r.dnn = some dnn) :
    st.onReject ts ⟨26⟩ r d (some v) =
      st.applyOver r.access3gpp r.catbo (entryFor ⟨26⟩ r) v := by
  have hk : (entryFor ⟨26⟩ r).kind = .t3396 := rfl
  have he : (entryFor ⟨26⟩ r).dnn = r.dnn := rfl
  simp [Store.onReject, hd, hk, he, hdnn]

theorem onReject_67_eq (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (v : Value)
    (hd : d.ignoreBackoff = false) (hm : (r.emergency && r.dnn.isNone) = false) :
    st.onReject ts ⟨67⟩ r d (some v) =
      st.applyOver r.access3gpp r.catbo (entryFor ⟨67⟩ r) v := by
  have hk : (entryFor ⟨67⟩ r).kind = .t3584 := rfl
  have he : (entryFor ⟨67⟩ r).dnn = r.dnn := rfl
  simp [Store.onReject, hd, hk, he, hm]

/-- #26, a value neither zero nor deactivated, a DNN provided: a running T3396 of that DNN is
stopped, and T3396 is started with the value of the Back-off timer value IE (or of the 5GMM
sublayer). -/
@[req "REQ-24501-6.4.1.4.2-002" "REQ-24501-6.4.1.4.2-006"]
theorem onReject_26_restarts (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (t dnn : Nat)
    (hd : d.ignoreBackoff = false) (hdnn : r.dnn = some dnn)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    (∃ x ∈ st.onReject ts ⟨26⟩ r d (some (.ticks t)),
      x.kind = .t3396 ∧ x.dnn = some dnn ∧ x.status = .running t) ∧
    ∀ x ∈ st.onReject ts ⟨26⟩ r d (some (.ticks t)), x.kind = .t3396 → x.dnn = some dnn →
      x.snssai = none → x.appliesTo r.net = true → x.status = .running t := by
  rw [onReject_26_eq st ts r d _ dnn hd hdnn]
  refine ⟨⟨_, (applyOver_mem st _ _ (entryFor ⟨26⟩ r) t).1, rfl, hdnn, rfl⟩,
    fun x hx h1 h2 h3 h4 => ?_⟩
  have hs : x.sameKey (entryFor ⟨26⟩ r) = true := by
    have a : (entryFor ⟨26⟩ r).kind = .t3396 := rfl
    have b : (entryFor ⟨26⟩ r).dnn = r.dnn := rfl
    have c : (entryFor ⟨26⟩ r).snssai = none := rfl
    simp [Entry.sameKey, a, b, c, h1, h2, h3, hdnn]
  have := applyOver_key st _ _ (entryFor ⟨26⟩ r) (.ticks t) (by rw [show (entryFor ⟨26⟩ r).kind = .t3396 from rfl]; decide) r.net
    (entryFor_net _ r (Or.inl rfl) hn) x hx hs h4
  rw [this]

/-- #26, deactivated, a DNN provided: a running T3396 of that DNN is stopped; only the
deactivated timer is left. -/
@[req "REQ-24501-6.4.1.4.2-010"]
theorem onReject_26_deactivates (st : Store) (ts : Nat) (r : RejInfo) (d : Directive)
    (dnn : Nat) (hd : d.ignoreBackoff = false) (hdnn : r.dnn = some dnn)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    ∀ x ∈ st.onReject ts ⟨26⟩ r d (some .deactivated), x.kind = .t3396 → x.dnn = some dnn →
      x.snssai = none → x.appliesTo r.net = true → x.status = .deactivated := by
  rw [onReject_26_eq st ts r d _ dnn hd hdnn]
  intro x hx h1 h2 h3 h4
  have hs : x.sameKey (entryFor ⟨26⟩ r) = true := by
    have a : (entryFor ⟨26⟩ r).kind = .t3396 := rfl
    have b : (entryFor ⟨26⟩ r).dnn = r.dnn := rfl
    have c : (entryFor ⟨26⟩ r).snssai = none := rfl
    simp [Entry.sameKey, a, b, c, h1, h2, h3, hdnn]
  have := applyOver_key st _ _ (entryFor ⟨26⟩ r) .deactivated (by rw [show (entryFor ⟨26⟩ r).kind = .t3396 from rfl]; decide) r.net
    (entryFor_net _ r (Or.inl rfl) hn) x hx hs h4
  rw [this]

/-- #26, the value zero, a DNN provided: no T3396 of that DNN is left. -/
@[req "REQ-24501-6.4.1.4.2-014"]
theorem onReject_26_zero (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (dnn : Nat)
    (hd : d.ignoreBackoff = false) (hdnn : r.dnn = some dnn)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    ∀ x ∈ st.onReject ts ⟨26⟩ r d (some .zero), x.kind = .t3396 → x.dnn = some dnn →
      x.snssai = none → x.appliesTo r.net = false := by
  rw [onReject_26_eq st ts r d _ dnn hd hdnn]
  intro x hx h1 h2 h3
  have hs : x.sameKey (entryFor ⟨26⟩ r) = true := by
    have a : (entryFor ⟨26⟩ r).kind = .t3396 := rfl
    have b : (entryFor ⟨26⟩ r).dnn = r.dnn := rfl
    have c : (entryFor ⟨26⟩ r).snssai = none := rfl
    simp [Entry.sameKey, a, b, c, h1, h2, h3, hdnn]
  cases h4 : x.appliesTo r.net
  · rfl
  · exact (applyOver_key st _ _ (entryFor ⟨26⟩ r) .zero (by rw [show (entryFor ⟨26⟩ r).kind = .t3396 from rfl]; decide) r.net
      (entryFor_net _ r (Or.inl rfl) hn) x hx hs h4).elim

theorem sameKey_67 (r : RejInfo) (x : Entry) (h1 : x.kind = .t3584) (h2 : x.dnn = r.dnn)
    (h3 : x.snssai = r.snssai) : x.sameKey (entryFor ⟨67⟩ r) = true := by
  have a : (entryFor ⟨67⟩ r).kind = .t3584 := rfl
  have b : (entryFor ⟨67⟩ r).dnn = r.dnn := rfl
  have c : (entryFor ⟨67⟩ r).snssai = r.snssai := rfl
  simp [Entry.sameKey, a, b, c, h1, h2, h3]

/-- #67, a value neither zero nor deactivated: a running T3584 of the same [S-NSSAI, DNN]
combination as the UE provided (either may be absent) is stopped, and T3584 is started with the
value of the Back-off timer value IE (or of the 5GMM sublayer). -/
@[req "REQ-24501-6.4.1.4.2-026" "REQ-24501-6.4.1.4.2-028" "REQ-24501-6.4.1.4.2-034"]
theorem onReject_67_restarts (st : Store) (ts : Nat) (r : RejInfo) (d : Directive) (t : Nat)
    (hd : d.ignoreBackoff = false) (hm : (r.emergency && r.dnn.isNone) = false)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    (∃ x ∈ st.onReject ts ⟨67⟩ r d (some (.ticks t)),
      x.kind = .t3584 ∧ x.dnn = r.dnn ∧ x.snssai = r.snssai ∧ x.status = .running t) ∧
    ∀ x ∈ st.onReject ts ⟨67⟩ r d (some (.ticks t)), x.kind = .t3584 → x.dnn = r.dnn →
      x.snssai = r.snssai → x.appliesTo r.net = true → x.status = .running t := by
  rw [onReject_67_eq st ts r d _ hd hm]
  refine ⟨⟨_, (applyOver_mem st _ _ (entryFor ⟨67⟩ r) t).1, rfl, rfl, rfl, rfl⟩,
    fun x hx h1 h2 h3 h4 => ?_⟩
  have := applyOver_key st _ _ (entryFor ⟨67⟩ r) (.ticks t) (by rw [show (entryFor ⟨67⟩ r).kind = .t3584 from rfl]; decide) r.net
    (entryFor_net _ r (Or.inr rfl) hn) x hx (sameKey_67 r x h1 h2 h3) h4
  rw [this]

/-- #67, deactivated: a running T3584 of the same [S-NSSAI, DNN], [S-NSSAI, no DNN],
[no S-NSSAI, DNN] or [no S-NSSAI, no DNN] combination is stopped; only the deactivated timer is
left. -/
@[req "REQ-24501-6.4.1.4.2-040" "REQ-24501-6.4.1.4.2-042" "REQ-24501-6.4.1.4.2-044"
  "REQ-24501-6.4.1.4.2-046"]
theorem onReject_67_deactivates (st : Store) (ts : Nat) (r : RejInfo) (d : Directive)
    (hd : d.ignoreBackoff = false) (hm : (r.emergency && r.dnn.isNone) = false)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    ∀ x ∈ st.onReject ts ⟨67⟩ r d (some .deactivated), x.kind = .t3584 → x.dnn = r.dnn →
      x.snssai = r.snssai → x.appliesTo r.net = true → x.status = .deactivated := by
  rw [onReject_67_eq st ts r d _ hd hm]
  intro x hx h1 h2 h3 h4
  have := applyOver_key st _ _ (entryFor ⟨67⟩ r) .deactivated (by rw [show (entryFor ⟨67⟩ r).kind = .t3584 from rfl]; decide) r.net
    (entryFor_net _ r (Or.inr rfl) hn) x hx (sameKey_67 r x h1 h2 h3) h4
  rw [this]

/-- #67, the value zero: no T3584 of the same combination, whichever of the four, is left. -/
@[req "REQ-24501-6.4.1.4.2-048" "REQ-24501-6.4.1.4.2-050" "REQ-24501-6.4.1.4.2-052"
  "REQ-24501-6.4.1.4.2-054"]
theorem onReject_67_zero (st : Store) (ts : Nat) (r : RejInfo) (d : Directive)
    (hd : d.ignoreBackoff = false) (hm : (r.emergency && r.dnn.isNone) = false)
    (hn : r.equivalents = [] ∨ r.net ∈ r.equivalents) :
    ∀ x ∈ st.onReject ts ⟨67⟩ r d (some .zero), x.kind = .t3584 → x.dnn = r.dnn →
      x.snssai = r.snssai → x.appliesTo r.net = false := by
  rw [onReject_67_eq st ts r d _ hd hm]
  intro x hx h1 h2 h3
  cases h4 : x.appliesTo r.net
  · rfl
  · exact (applyOver_key st _ _ (entryFor ⟨67⟩ r) .zero (by rw [show (entryFor ⟨67⟩ r).kind = .t3584 from rfl]; decide) r.net
      (entryFor_net _ r (Or.inr rfl) hn) x hx (sameKey_67 r x h1 h2 h3) h4).elim

end FiveGLean.TS24501.SM.EstAbn
