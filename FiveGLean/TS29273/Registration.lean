import FiveGLean.TS29273.SwxHss

/-!
# TS 29.273: the registration of a user, end to end

One user, the HSS record of clause 8.1.2 and the sessions held by every 3GPP AAA Server. The
events are whole exchanges: an access (Multimedia-Auth, EAP, then Server-Assignment), the
termination of one session by the access network, a failed re-authentication and a removal by
the HSS. The messages of an exchange are not interleaved with another exchange and are not lost.

The invariant says that the HSS knows the server that holds the sessions of the user, and that
a server the HSS knows holds a session. It depends on when the server de-registers after a
termination. Clause 8.1.2.2.2.1 says "after all sessions for the user (i.e. the STa, SWm, S6b
sessions) have been terminated". Clause 5.1.2.4.2 (STa) reads as a de-registration on every
termination, and clause 7.1.2.3.2 (SWm) does not mention de-registration at all
(AMB-2927302). Only the first reading keeps the invariant.
-/

namespace FiveGLean.TS29273.Swx

open FiveGLean.Spec FiveGLean.TS29273

/-- When the server de-registers after the access network terminates a session. -/
inductive DeregRule where
  /-- Only when no session of the user remains (clause 8.1.2.2.2.1). -/
  | whenLast
  /-- On every termination (literal reading of clause 5.1.2.4.2). -/
  | onEveryTermination
  /-- Never (literal reading of clause 7.1.2.3.2). -/
  | never
  deriving DecidableEq, Repr

/-- The HSS record of one user and what every 3GPP AAA Server holds for it. -/
structure World where
  hss : HssUser
  sessions : String → List Nat
  /-- The servers whose failure has been reported to the HSS. They do nothing any more. -/
  failed : List String

def World.setSessions (w : World) (s : String) (l : List Nat) : World :=
  { w with sessions := fun t => if t = s then l else w.sessions t }

/-- A new session `sid` asked from server `q.origin`; `eapOk` is the outcome of EAP. -/
def access (w : World) (sid : Nat) (q : AuthRequest) (eapOk : Bool) : World :=
  if q.origin ∈ w.failed then w else
  match mar (some w.hss) q with
  | (none, _) => w
  | (some h, a) =>
    if a.result = .success then
      let w₁ : World := { w with hss := h, failed := a.notifyOld.toList ++ w.failed }
      if eapOk then
        match sar (some h) ⟨q.origin, .registration, none⟩ with
        | (none, _) => w₁
        | (some h', b) =>
          if b.result = .success then
            ({ w₁ with hss := h' }).setSessions q.origin (sid :: w.sessions q.origin)
          else { w₁ with hss := h' }
      else if w.sessions q.origin = [] then
        match sar (some h) ⟨q.origin, .authFailure, none⟩ with
        | (none, _) => w₁
        | (some h', _) => { w₁ with hss := h' }
      else w₁
    else w

/-- Does the server de-register when `rest` are the sessions that remain? -/
def DeregRule.applies : DeregRule → List Nat → Bool
  | .whenLast, rest => rest.isEmpty
  | .onEveryTermination, _ => true
  | .never, _ => false

/-- The access network terminates session `sid` at server `s`. The session is released only if
the de-registration, when one is made, succeeds. -/
def terminate (rule : DeregRule) (w : World) (s : String) (sid : Nat) : World :=
  if s ∈ w.failed ∨ sid ∉ w.sessions s then w else
  let rest := (w.sessions s).filter (· ≠ sid)
  if rule.applies rest then
    match sar (some w.hss) ⟨s, .userDeregistration, none⟩ with
    | (none, _) => w
    | (some h, b) =>
      if b.result = .success then ({ w with hss := h }).setSessions s rest else w
  else w.setSessions s rest

/-- A re-authentication fails: the server de-registers and releases everything. -/
def reauthFailure (w : World) (s : String) (timeout : Bool) : World :=
  if s ∈ w.failed ∨ w.sessions s = [] then w else
  match sar (some w.hss) ⟨s, if timeout then .authTimeout else .authFailure, none⟩ with
  | (none, _) => w
  | (some h, _) => ({ w with hss := h }).setSessions s []

/-- The HSS removes the user; the registered server drops what it holds. -/
def hssRemoval (w : World) (d : Deregistration) : World :=
  match (hssDeregister w.hss d).2 with
  | none => { w with hss := (hssDeregister w.hss d).1 }
  | some (s, _) => ({ w with hss := (hssDeregister w.hss d).1 }).setSessions s []

inductive Event where
  | access (sid : Nat) (q : AuthRequest) (eapOk : Bool)
  | terminate (server : String) (sid : Nat)
  | reauthFailure (server : String) (timeout : Bool)
  | hssRemoval (d : Deregistration)

def step (rule : DeregRule) (w : World) : Event → World
  | .access sid q ok => access w sid q ok
  | .terminate s sid => terminate rule w s sid
  | .reauthFailure s t => reauthFailure w s t
  | .hssRemoval d => hssRemoval w d

def run (rule : DeregRule) (w : World) (l : List Event) : World := l.foldl (step rule) w

/-- The HSS and the live servers agree. -/
structure Inv (w : World) : Prop where
  /-- A server that holds a session is the one the HSS knows. -/
  held : ∀ s, s ∉ w.failed → w.sessions s ≠ [] →
    w.hss.aaaServer = some s ∧ (w.hss.sub.non3gpp && w.hss.sub.allowedInEpc) = true ∧
      w.hss.sub.apns ≠ []
  /-- A server the HSS knows holds a session, and the user is registered. -/
  served : ∀ s, w.hss.aaaServer = some s → s ∉ w.failed →
    w.sessions s ≠ [] ∧ w.hss.status = .registered
  /-- Without a server the user is not registered. -/
  free : w.hss.aaaServer = none → w.hss.status = .notRegistered

/-- No server, no session: the invariant holds. -/
theorem inv_init (sub : Subscription) :
    Inv ⟨{ sub := sub }, fun _ => [], []⟩ :=
  ⟨fun _ _ h => absurd rfl h, fun _ h _ => (nomatch h), fun _ => rfl⟩

/-- A state whose HSS record has no server, and whose live servers hold nothing, is
consistent. -/
theorem inv_of_free (w : World) (h1 : w.hss.aaaServer = none)
    (h2 : w.hss.status = .notRegistered) (h3 : ∀ s, s ∉ w.failed → w.sessions s = []) :
    Inv w :=
  ⟨fun s hs h => absurd (h3 s hs) h, fun s h _ => by simp [h1] at h, fun _ => h2⟩

/-- When the live server `s` de-registers and releases its sessions, the result is
consistent. -/
theorem inv_release (w : World) (s : String) (hi : Inv w) (hs : s ∉ w.failed)
    (h : w.sessions s ≠ []) : Inv (({ w with hss := deregister w.hss }).setSessions s []) := by
  refine inv_of_free _ rfl rfl fun t ht => ?_
  simp only [World.setSessions]
  split
  · rfl
  · rename_i hne
    apply Classical.byContradiction
    intro hn
    have a := (hi.held t ht hn).1
    have b := (hi.held s hs h).1
    rw [b] at a
    exact hne (Option.some.inj a).symm

/-- A de-registration request from the registered server of a user with a subscription. -/
theorem sar_dereg (r : HssUser) (s : String) (t : Sat)
    (ht : t = .userDeregistration ∨ t = .authFailure ∨ t = .authTimeout)
    (hs : (r.sub.non3gpp && r.sub.allowedInEpc) = true) (ha : r.aaaServer = some s)
    (hn : r.sub.apns ≠ []) :
    sar (some r) ⟨s, t, none⟩ = (some (deregister r), ⟨.success, false⟩) := by
  rcases ht with h | h | h <;> subst h <;> simp [sar, hs, ha, hn]

theorem inv_terminate (w : World) (s : String) (sid : Nat) (hi : Inv w) :
    Inv (terminate .whenLast w s sid) := by
  unfold terminate
  split
  · exact hi
  rename_i hc
  have hs : s ∉ w.failed := fun h => hc (Or.inl h)
  have hm : sid ∈ w.sessions s := Classical.byContradiction fun h => hc (Or.inr h)
  have hne : w.sessions s ≠ [] := List.ne_nil_of_mem hm
  obtain ⟨ha, hsub, hapn⟩ := hi.held s hs hne
  simp only [DeregRule.applies]
  by_cases he : ((w.sessions s).filter (· ≠ sid)).isEmpty = true
  · have he' : (w.sessions s).filter (· ≠ sid) = [] := List.isEmpty_iff.mp he
    rw [sar_dereg w.hss s .userDeregistration (Or.inl rfl) hsub ha hapn]
    simp only [he', List.isEmpty_nil, ite_true]
    exact inv_release w s hi hs hne
  · have he' : (w.sessions s).filter (· ≠ sid) ≠ [] := fun h => he (List.isEmpty_iff.mpr h)
    simp only [he, Bool.false_eq_true, ite_false]
    refine ⟨fun t ht h => ?_, fun t h ht => ?_, hi.free⟩
    · simp only [World.setSessions] at ht h ⊢
      split at h
      · rename_i e
        subst e
        exact ⟨ha, hsub, hapn⟩
      · exact hi.held t ht h
    · simp only [World.setSessions] at ht h ⊢
      split
      · exact ⟨he', (hi.served s ha hs).2⟩
      · exact hi.served t h ht

theorem inv_reauthFailure (w : World) (s : String) (t : Bool) (hi : Inv w) :
    Inv (reauthFailure w s t) := by
  unfold reauthFailure
  split
  · exact hi
  rename_i hc
  have hs : s ∉ w.failed := fun h => hc (Or.inl h)
  have hne : w.sessions s ≠ [] := fun h => hc (Or.inr h)
  obtain ⟨ha, hsub, hapn⟩ := hi.held s hs hne
  rw [sar_dereg w.hss s _ (by cases t <;> simp) hsub ha hapn]
  exact inv_release w s hi hs hne

theorem inv_hssRemoval (w : World) (d : Deregistration) (hi : Inv w) :
    Inv (hssRemoval w d) := by
  unfold hssRemoval hssDeregister
  cases ha : w.hss.aaaServer with
  | none =>
    simp only [Option.map_none]
    refine inv_of_free _ rfl rfl fun t ht => ?_
    apply Classical.byContradiction
    intro hn
    have := (hi.held t ht hn).1
    simp [ha] at this
  | some s =>
    simp only [Option.map_some]
    refine inv_of_free _ rfl rfl fun t ht => ?_
    simp only [World.setSessions]
    split
    · rfl
    · rename_i hne
      apply Classical.byContradiction
      intro hn
      have := (hi.held t ht hn).1
      rw [ha] at this
      exact hne (Option.some.inj this).symm

/-- What a successful authentication does to the HSS record: the asking server is now the
registered one, and a replaced server is the one to be told. -/
theorem mar_success (r : HssUser) (q : AuthRequest) (h : HssUser) (a : AuthAnswer)
    (hm : mar (some r) q = (some h, a)) (hs : a.result = .success) :
    authError r.sub q = none ∧ h = { r with aaaServer := some q.origin } ∧
      (∀ old, r.aaaServer = some old → old ≠ q.origin → a.notifyOld = some old) ∧
      (r.aaaServer = none ∨ r.aaaServer = some q.origin → a.notifyOld = none) := by
  unfold mar at hm
  simp only at hm
  cases he : authError r.sub q with
  | some e =>
    rw [he] at hm
    simp only [Prod.mk.injEq] at hm
    rw [← hm.2] at hs
    exact absurd hs (authError_ne_success _ _ _ he)
  | none =>
    rw [he] at hm
    simp only at hm
    cases ha : r.aaaServer with
    | none =>
      rw [ha] at hm
      simp only [Prod.mk.injEq, Option.some.injEq] at hm
      refine ⟨rfl, hm.1.symm, fun old h' => by simp at h', fun _ => by rw [← hm.2]⟩
    | some old =>
      rw [ha] at hm
      simp only at hm
      split at hm
      · rename_i e
        have e' : old = q.origin := by simpa using e
        simp only [Prod.mk.injEq, Option.some.injEq] at hm
        refine ⟨rfl, ?_, fun o h' hne => ?_, fun _ => by rw [← hm.2]⟩
        · rw [← hm.1, ← e', ← ha]
        · exact absurd ((Option.some.inj h').symm.trans e') hne
      · rename_i e
        have e' : old ≠ q.origin := fun h => e (by simpa using h)
        split at hm
        · simp only [Prod.mk.injEq, Option.some.injEq] at hm
          refine ⟨rfl, hm.1.symm, fun o h' _ => ?_, fun h' => ?_⟩
          · rw [← hm.2]
            exact h'
          · rcases h' with h' | h'
            · simp at h'
            · exact absurd (Option.some.inj h') e'
        · simp only [Prod.mk.injEq] at hm
          rw [← hm.2] at hs
          simp at hs

theorem inv_access (w : World) (sid : Nat) (q : AuthRequest) (ok : Bool) (hi : Inv w) :
    Inv (access w sid q ok) := by
  unfold access
  split
  · exact hi
  rename_i hq
  split
  · exact hi
  rename_i h a hm
  split
  case isFalse => exact hi
  rename_i hsucc
  obtain ⟨hae, rfl, hrep, hkeep⟩ := mar_success _ _ _ _ hm hsucc
  have hsub : (w.hss.sub.non3gpp && w.hss.sub.allowedInEpc) = true := by
    have := (authError_none_iff _ _).mp hae
    simp [this.1, this.2.1]
  -- Apart from the asking server, no live server holds anything afterwards.
  have others : ∀ t, t ∉ a.notifyOld.toList ++ w.failed → t ≠ q.origin →
      w.sessions t = [] := by
    intro t ht hne
    apply Classical.byContradiction
    intro hn
    have htf : t ∉ w.failed := fun h => ht (List.mem_append_right _ h)
    have hh := (hi.held t htf hn).1
    have := hrep t hh hne
    exact ht (by simp [this])
  have hq' : q.origin ∉ a.notifyOld.toList ++ w.failed := by
    intro h
    rcases List.mem_append.mp h with h | h
    · cases ha : w.hss.aaaServer with
      | none => simp [hkeep (Or.inl ha)] at h
      | some old =>
        by_cases e : old = q.origin
        · simp [hkeep (Or.inr (e ▸ ha))] at h
        · rw [hrep old ha e] at h
          exact e (Eq.symm (by simpa using h))
    · exact hq h
  -- The sessions of the asking server: none, or it was already the registered one.
  have own : w.sessions q.origin ≠ [] → w.hss.status = .registered ∧ w.hss.sub.apns ≠ [] := by
    intro hn
    have hh := hi.held _ hq hn
    exact ⟨(hi.served _ hh.1 hq).2, hh.2.2⟩
  split
  · by_cases hapn : w.hss.sub.apns = []
    · have e : sar (some { w.hss with aaaServer := some q.origin })
          ⟨q.origin, .registration, none⟩ =
          (some (deregister { w.hss with aaaServer := some q.origin }),
            .error .noNon3gppSubscription) := by
        simp [sar, hsub, hapn]
      rw [e]
      simp only [AssignAnswer.error, reduceCtorEq, ite_false]
      refine inv_of_free _ rfl rfl fun t ht => ?_
      by_cases hne : t = q.origin
      · subst hne
        apply Classical.byContradiction
        intro hn
        exact (own hn).2 hapn
      · exact others t ht hne
    · have e : sar (some { w.hss with aaaServer := some q.origin })
          ⟨q.origin, .registration, none⟩ =
          (some { w.hss with aaaServer := some q.origin, status := .registered },
            ⟨.success, true⟩) := by
        simp [sar, hsub, hapn]
      rw [e]
      simp only [ite_true]
      refine ⟨fun t ht hn => ?_, fun t hs ht => ?_, fun hnone => by simp [World.setSessions] at hnone⟩
      · simp only [World.setSessions] at ht hn ⊢
        split at hn
        · rename_i et
          exact ⟨by rw [et], hsub, hapn⟩
        · rename_i et
          exact absurd (others t ht et) hn
      · simp only [World.setSessions, Option.some.injEq] at ht hs ⊢
        subst hs
        simp
  · split
    · rename_i hnil
      have e : ∃ b, sar (some { w.hss with aaaServer := some q.origin })
          ⟨q.origin, .authFailure, none⟩ =
          (some (deregister { w.hss with aaaServer := some q.origin }), b) := by
        by_cases hapn : w.hss.sub.apns = []
        · exact ⟨.error .noNon3gppSubscription, by simp [sar, hsub, hapn]⟩
        · exact ⟨⟨.success, false⟩, by simp [sar, hsub, hapn]⟩
      obtain ⟨b, e⟩ := e
      rw [e]
      refine inv_of_free _ rfl rfl fun t ht => ?_
      by_cases hne : t = q.origin
      · rw [hne]
        exact hnil
      · exact others t ht hne
    · rename_i hnil
      have hh := hi.held _ hq hnil
      refine ⟨fun t ht hn => ?_, fun t hs ht => ?_, fun hnone => by simp at hnone⟩
      · by_cases et : t = q.origin
        · exact ⟨by rw [et], hsub, hh.2.2⟩
        · exact absurd (others t ht et) hn
      · simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨hnil, (own hnil).1⟩

/-- With the de-registration after the last session, every exchange keeps the HSS and the
servers consistent. -/
@[req "REQ-29273-5.1.2.4.2-002" "REQ-29273-5.1.2.4.2-003" "REQ-29273-5.1.2.3.2-020"
  "REQ-29273-8.1.2.2.3.2-005"]
theorem inv_step (w : World) (e : Event) (hi : Inv w) : Inv (step .whenLast w e) := by
  cases e with
  | access sid q ok => exact inv_access w sid q ok hi
  | terminate s sid => exact inv_terminate w s sid hi
  | reauthFailure s t => exact inv_reauthFailure w s t hi
  | hssRemoval d => exact inv_hssRemoval w d hi

theorem inv_run (w : World) (l : List Event) (hi : Inv w) : Inv (run .whenLast w l) := by
  induction l generalizing w with
  | nil => exact hi
  | cons e l ih => exact ih _ (inv_step w e hi)

/-- Two live servers never both hold sessions of the user. -/
theorem one_serving_server (w : World) (hi : Inv w) (s t : String) (hs : s ∉ w.failed)
    (ht : t ∉ w.failed) (h1 : w.sessions s ≠ []) (h2 : w.sessions t ≠ []) : s = t := by
  have a := (hi.held s hs h1).1
  rw [(hi.held t ht h2).1] at a
  exact (Option.some.inj a).symm

/-- For a live server, the HSS names it exactly when it holds a session. -/
theorem registered_iff_served (w : World) (hi : Inv w) (s : String) (hs : s ∉ w.failed) :
    w.hss.aaaServer = some s ↔ w.sessions s ≠ [] :=
  ⟨fun h => (hi.served s h hs).1, fun h => (hi.held s hs h).1⟩

/-! ## The other readings break the invariant -/

/-- A subscription with one APN, and an access asked from the server "a". -/
def exampleSub : Subscription :=
  ⟨true, true, [], [], false, false, [1], false, false⟩

def exampleStart : World := ⟨{ sub := exampleSub }, fun _ => [], []⟩

def exampleRequest : AuthRequest := ⟨"a", none, 0, none, false, none, .eapAka, 1⟩

/-- Two sessions, then the first one is terminated: a de-registration on every termination
leaves a session at a server the HSS no longer knows. -/
theorem onEveryTermination_breaks :
    ¬ Inv (run .onEveryTermination exampleStart
      [.access 1 exampleRequest true, .access 2 exampleRequest true, .terminate "a" 1]) := by
  intro h
  have h1 : "a" ∉ (run .onEveryTermination exampleStart
      [.access 1 exampleRequest true, .access 2 exampleRequest true,
        .terminate "a" 1]).failed := by decide
  have h2 : (run .onEveryTermination exampleStart
      [.access 1 exampleRequest true, .access 2 exampleRequest true,
        .terminate "a" 1]).sessions "a" ≠ [] := by decide
  have h3 : (run .onEveryTermination exampleStart
      [.access 1 exampleRequest true, .access 2 exampleRequest true,
        .terminate "a" 1]).hss.aaaServer = none := by decide
  have := (h.held "a" h1 h2).1
  rw [h3] at this
  cases this

/-- One session, terminated without de-registration: the HSS keeps a server that holds
nothing. -/
theorem never_breaks :
    ¬ Inv (run .never exampleStart [.access 1 exampleRequest true, .terminate "a" 1]) := by
  intro h
  have h1 : "a" ∉ (run .never exampleStart
      [.access 1 exampleRequest true, .terminate "a" 1]).failed := by decide
  have h2 : (run .never exampleStart
      [.access 1 exampleRequest true, .terminate "a" 1]).sessions "a" = [] := by decide
  have h3 : (run .never exampleStart
      [.access 1 exampleRequest true, .terminate "a" 1]).hss.aaaServer = some "a" := by decide
  exact (h.served "a" h3 h1).1 h2

end FiveGLean.TS29273.Swx
