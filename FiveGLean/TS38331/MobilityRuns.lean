/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.Conditional
import FiveGLean.TS38331.Ltm
import FiveGLean.TS38331.MeasReporting

/-!
# Properties of the reporting, conditional reconfiguration and LTM models over runs

The single steps live in `MeasReporting`, `Conditional` and `Ltm`. Here they are
chained over any sequence of inputs, and properties of the reached state are
proved: what a measurement reporting entry can list (5.5.4.1), when an event of
a conditional reconfiguration counts as fulfilled (5.3.5.13.4), and the
uniqueness of candidate identities (5.3.5.13.2, 5.3.5.13.3, 5.3.5.18).
-/

namespace FiveGLean.TS38331.MobilityRuns

/-! ## Measurement reporting entries -/

open MeasTrig

/-- What the evaluation of one `measId` hands to the entry. -/
inductive Event where
  | enter (cells : List Nat)
  | leave (cells : List Nat) (reportedBefore : Bool)

def reportStep (cfg : EventCfg) (t : T312Ctx) : Option Entry → Event → Option Entry
  | e, .enter cells => if cells.isEmpty then e else some (onEnter cfg t e cells).1
  | none, .leave _ _ => none
  | some e, .leave cells b => (onLeave cfg e cells b).1

/-- The entry after a sequence of events, starting without one. -/
def reportRun (cfg : EventCfg) (t : T312Ctx) (events : List Event) : Option Entry :=
  events.foldl (reportStep cfg t) none

/-- Entering cells add to the list and take nothing else. -/
theorem onEnter_only_adds (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (cells : List Nat) :
    ∀ c ∈ (onEnter cfg t e cells).1.triggered, c ∈ (e.getD {}).triggered ∨ c ∈ cells := by
  intro c hc
  unfold onEnter countingTrigger firstTrigger furtherTrigger at hc
  split at hc
  · dsimp only at hc
    split at hc
    · exact (mem_addItems _ _ _).mp hc
    · split at hc <;> exact (mem_addItems _ _ _).mp hc
  · exact .inr hc
  · split at hc
    · exact .inl hc
    · exact (mem_addItems _ _ _).mp hc

private theorem onLeave_nonempty (cfg : EventCfg) (e e' : Entry) (l : List Nat) (b : Bool)
    (h : (onLeave cfg e l b).1 = some e') : e'.triggered ≠ [] := by
  unfold onLeave dropIfEmpty at h
  dsimp only at h
  split at h
  · simp at h
  · next k =>
    simp only [Option.some.injEq] at h
    subst h
    intro n
    exact k (List.isEmpty_iff.mpr n)

private theorem step_nonempty (cfg : EventCfg) (t : T312Ctx) (e : Option Entry) (ev : Event)
    (h : ∀ x, e = some x → x.triggered ≠ []) :
    ∀ x, reportStep cfg t e ev = some x → x.triggered ≠ [] := by
  intro x hx
  cases ev with
  | enter cells =>
    simp only [reportStep] at hx
    split at hx
    · exact h x hx
    · next k =>
      simp only [Option.some.injEq] at hx
      subst hx
      cases cells with
      | nil => simp at k
      | cons c cs =>
        exact List.ne_nil_of_mem (onEnter_lists cfg t e (c :: cs) c List.mem_cons_self)
  | leave cells b =>
    cases e with
    | none => simp [reportStep] at hx
    | some old => exact onLeave_nonempty cfg old x cells b hx

/-- A measurement reporting entry never stays without any cell. -/
theorem run_entry_nonempty (cfg : EventCfg) (t : T312Ctx) (events : List Event) (e : Entry)
    (h : reportRun cfg t events = some e) : e.triggered ≠ [] := by
  suffices ∀ s : Option Entry, (∀ x, s = some x → x.triggered ≠ []) →
      ∀ x, events.foldl (reportStep cfg t) s = some x → x.triggered ≠ [] from
    this none (by simp) e h
  clear h
  induction events with
  | nil => exact fun _ hs => hs
  | cons ev evs ih => exact fun s hs => ih _ (step_nonempty cfg t s ev hs)

/-- Every listed cell met the entry condition in some earlier evaluation. -/
theorem run_lists_only_entered (cfg : EventCfg) (t : T312Ctx) (events : List Event) (e : Entry)
    (h : reportRun cfg t events = some e) :
    ∀ c ∈ e.triggered, ∃ cells, Event.enter cells ∈ events ∧ c ∈ cells := by
  suffices ∀ (evs : List Event) (s : Option Entry) (x : Entry),
      evs.foldl (reportStep cfg t) s = some x → ∀ c ∈ x.triggered,
      (∃ old, s = some old ∧ c ∈ old.triggered) ∨
        ∃ cells, Event.enter cells ∈ evs ∧ c ∈ cells by
    intro c hc
    rcases this events none e h c hc with ⟨_, k, _⟩ | k
    · simp at k
    · exact k
  intro evs
  induction evs with
  | nil => exact fun s x hx c hc => .inl ⟨x, hx, hc⟩
  | cons ev evs ih =>
    intro s x hx c hc
    rcases ih _ x hx c hc with ⟨mid, hm, hcm⟩ | ⟨cells, hmem, hcc⟩
    · cases ev with
      | enter cells =>
        simp only [reportStep] at hm
        split at hm
        · exact .inl ⟨mid, hm, hcm⟩
        · simp only [Option.some.injEq] at hm
          subst hm
          rcases onEnter_only_adds cfg t s cells c hcm with k | k
          · cases s with
            | none => simp at k
            | some old => exact .inl ⟨old, rfl, k⟩
          · exact .inr ⟨cells, List.mem_cons_self, k⟩
      | leave cells b =>
        cases s with
        | none => simp [reportStep] at hm
        | some old => exact .inl ⟨old, rfl, (onLeave_subset cfg old mid cells b hm c hcm).1⟩
    · exact .inr ⟨cells, List.mem_cons_of_mem _ hmem, hcc⟩

/-- Right after cells met the leaving condition none of them is listed. -/
theorem run_after_leave (cfg : EventCfg) (t : T312Ctx) (events : List Event) (cells : List Nat)
    (b : Bool) (e : Entry) (h : reportRun cfg t (events ++ [.leave cells b]) = some e) :
    ∀ c ∈ cells, c ∉ e.triggered := by
  intro c hc hm
  simp only [reportRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  cases k : events.foldl (reportStep cfg t) none with
  | none => simp [k, reportStep] at h
  | some old =>
    rw [k] at h
    exact (onLeave_subset cfg old e cells b h c hm).2 hc

/-! ## Events of a conditional reconfiguration -/

open Conditional

/-- The fulfilled events after a sequence of evaluations. -/
def fulfilledAfter (observations : List EventObs) : List Nat :=
  observations.foldl stepFulfilled []

theorem mem_stepFulfilled (f : List Nat) (o : EventObs) (m : Nat) :
    m ∈ stepFulfilled f o ↔
      if o.measId = m then (o.modified || o.leaving) = false ∧ (o.entry = true ∨ m ∈ f)
      else m ∈ f := by
  unfold stepFulfilled
  by_cases k : o.measId = m
  · subst k
    cases c : (o.modified || o.leaving) <;> cases e : o.entry <;> simp
  · have k' : m ≠ o.measId := Ne.symm k
    cases c : (o.modified || o.leaving) <;> cases e : o.entry <;> simp [k, k']

/-- The evaluation that fulfilled `m` and was not cancelled since. -/
def LiveEntry (observations : List EventObs) (m : Nat) : Prop :=
  ∃ pre o post, observations = pre ++ o :: post ∧ o.measId = m ∧ o.entry = true ∧
    (o.modified || o.leaving) = false ∧
    ∀ q ∈ post, q.measId = m → (q.modified || q.leaving) = false

private theorem mem_foldl_stepFulfilled (m : Nat) (obs : List EventObs) (f : List Nat) :
    m ∈ obs.foldl stepFulfilled f ↔
      LiveEntry obs m ∨
        (m ∈ f ∧ ∀ q ∈ obs, q.measId = m → (q.modified || q.leaving) = false) := by
  induction obs generalizing f with
  | nil => simp [LiveEntry]
  | cons a as ih =>
    rw [List.foldl_cons, ih, mem_stepFulfilled]
    constructor
    · rintro (⟨pre, o, post, e, h⟩ | ⟨hm, hq⟩)
      · exact .inl ⟨a :: pre, o, post, by rw [e]; rfl, h⟩
      · by_cases k : a.measId = m
        · simp only [k, ite_true] at hm
          obtain ⟨c, e | old⟩ := hm
          · exact .inl ⟨[], a, as, rfl, k, e, c, hq⟩
          · refine .inr ⟨old, fun q hq' hid => ?_⟩
            rcases List.mem_cons.mp hq' with rfl | h
            · exact c
            · exact hq q h hid
        · simp only [k, ite_false] at hm
          refine .inr ⟨hm, fun q hq' hid => ?_⟩
          rcases List.mem_cons.mp hq' with rfl | h
          · exact absurd hid k
          · exact hq q h hid
    · rintro (⟨pre, o, post, e, hm, he, hc, hp⟩ | ⟨hm, hq⟩)
      · cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          refine .inr ⟨?_, hp⟩
          simp only [hm, ite_true]
          exact ⟨hc, .inl he⟩
        | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨_, e⟩ := e
          exact .inl ⟨bs, o, post, e, hm, he, hc, hp⟩
      · refine .inr ⟨?_, fun q h => hq q (List.mem_cons_of_mem _ h)⟩
        by_cases k : a.measId = m
        · simp only [k, ite_true]
          exact ⟨hq a List.mem_cons_self k, .inr hm⟩
        · simp only [k, ite_false]
          exact hm

/-- An event is fulfilled exactly when its entry condition held at some
evaluation and neither the leaving condition nor a modification came after. -/
theorem fulfilled_iff_live_entry (observations : List EventObs) (m : Nat) :
    m ∈ fulfilledAfter observations ↔ LiveEntry observations m := by
  simp [fulfilledAfter, mem_foldl_stepFulfilled]

/-- A triggered candidate has a live entry for each event it requires. -/
theorem triggered_candidate_has_live_entries (observations : List EventObs) (pscell : Option Nat)
    (pscellConds : Option (List Nat)) (v : Var) :
    ∀ e ∈ evaluate (fulfilledAfter observations) pscell pscellConds v, e.nesPair = false →
      ∀ m ∈ requiredMeasIds e, LiveEntry observations m :=
  fun e he hn m hm =>
    (fulfilled_iff_live_entry observations m).mp (evaluate_all_fulfilled _ _ _ _ e he hn m hm)

/-- A removed candidate is never triggered again. -/
theorem removed_never_triggered (f ids : List Nat) (pscell : Option Nat)
    (pscellConds : Option (List Nat)) (v : Var) :
    ∀ e ∈ evaluate f pscell pscellConds (remove ids v), e.id ∉ ids := by
  intro e he
  have h := (List.mem_filter.mp he).1
  simpa [remove] using (List.mem_filter.mp h).2

/-- The changes a reconfiguration makes to `VarConditionalReconfig`. -/
inductive Change where
  | addOrModify (u : Update)
  | release (ids : List Nat)

def applyChange (v : Var) : Change → Var
  | .addOrModify u => addMod v u
  | .release ids => remove ids v

/-- `condReconfigId` stays a key of the variable whatever is received. -/
theorem changes_keep_ids_unique (changes : List Change) (v : Var) (h : IdsUnique v) :
    IdsUnique (changes.foldl applyChange v) := by
  induction changes generalizing v with
  | nil => exact h
  | cons c cs ih =>
    refine ih _ ?_
    cases c with
    | addOrModify u => exact addMod_unique v u h
    | release ids => exact remove_unique ids v h

/-! ## LTM candidates -/

open Ltm

def CandidateIdsUnique (s : State) : Prop := (s.candidates.map (·.id)).Nodup

private theorem addModCandidate_unique (s : State) (c : Candidate) (h : CandidateIdsUnique s) :
    CandidateIdsUnique (addModCandidate s c).1 := by
  unfold CandidateIdsUnique at h ⊢
  simp only [addModCandidate]
  split
  · have k : (s.candidates.map (fun d => if d.id = c.id then received s c else d)).map (·.id) =
        s.candidates.map (·.id) := by
      rw [List.map_map]
      refine List.map_congr_left fun d _ => ?_
      simp only [Function.comp]
      split
      · next e => rw [received_id]; exact e.symm
      · rfl
    rw [k]
    exact h
  · next hn =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb e => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_singleton] at hb
    exact hn (List.any_eq_true.mpr ⟨d, hd, by simp [e, hb]⟩)

private theorem addModCandidate_only_adds (s : State) (c : Candidate) :
    ∀ d ∈ (addModCandidate s c).1.candidates, d ∈ s.candidates ∨ d.id = c.id := by
  intro d hd
  simp only [addModCandidate] at hd
  split at hd
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp hd
    split at e
    · exact .inr (e ▸ received_id s c)
    · exact .inl (e ▸ hx)
  · rcases List.mem_append.mp hd with k | k
    · exact .inl k
    · exact .inr (congrArg Candidate.id (List.mem_singleton.mp k))

private theorem foldl_candidates (addMod : List Candidate) (s : State) (acc : List Ltm.Action) :
    (addMod.foldl (fun st c => let x := addModCandidate st.1 c; (x.1, st.2 ++ [x.2]))
        (s, acc)).1 =
      addMod.foldl (fun s c => (addModCandidate s c).1) s := by
  induction addMod generalizing s acc with
  | nil => rfl
  | cons c cs ih => exact ih _ _

private theorem adds_unique (addMod : List Candidate) (s : State) (h : CandidateIdsUnique s) :
    CandidateIdsUnique (addMod.foldl (fun s c => (addModCandidate s c).1) s) := by
  induction addMod generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih _ (addModCandidate_unique s c h)

private theorem adds_only_add (addMod : List Candidate) (s : State) :
    ∀ d ∈ (addMod.foldl (fun s c => (addModCandidate s c).1) s).candidates,
      d ∈ s.candidates ∨ ∃ c ∈ addMod, d.id = c.id := by
  induction addMod generalizing s with
  | nil => exact fun d hd => .inl hd
  | cons c cs ih =>
    intro d hd
    rcases ih _ d hd with k | ⟨x, hx, e⟩
    · rcases addModCandidate_only_adds s c d k with k | k
      · exact .inl k
      · exact .inr ⟨c, List.mem_cons_self, k⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- The candidates after reception are those of the releases and additions. -/
private theorem receiveConfig_candidates (noReset ta sec : Option Nat) (release : List Nat)
    (addMod : List Candidate) (cond : Option (Field (List ExecutionCondition)))
    (other : List (Nat × Nat)) (s : State) :
    (receiveConfig noReset ta sec release addMod cond other s).1.candidates =
      (addMod.foldl (fun s c => (addModCandidate s c).1)
        (releaseCandidates release (storeSecurityId sec (storeIds noReset ta s)))).candidates := by
  have k : ∀ t x, (modifyExecutionConditions t x).1.candidates = x.candidates := by
    intro t x
    have h : ∀ y, (storeConditions t y).1.candidates = y.candidates := by
      intro y
      unfold storeConditions
      split
      · split <;> rfl
      · rfl
      · rfl
    exact h _
  unfold receiveConfig
  cases cond <;> simp only [k, foldl_candidates]

/-- Receiving an `LTM-Config` keeps `ltm-CandidateId` a key. -/
theorem receiveConfig_unique (noReset ta sec : Option Nat) (release : List Nat)
    (addMod : List Candidate) (cond : Option (Field (List ExecutionCondition)))
    (other : List (Nat × Nat)) (s : State) (h : CandidateIdsUnique s) :
    CandidateIdsUnique (receiveConfig noReset ta sec release addMod cond other s).1 := by
  unfold CandidateIdsUnique
  rw [receiveConfig_candidates]
  refine adds_unique _ _ ?_
  exact h.sublist (List.Sublist.map _ List.filter_sublist)

/-- A released candidate identity is only there afterwards if the same message
adds it again: releases are applied before additions. -/
theorem released_stays_out (noReset ta sec : Option Nat) (release : List Nat)
    (addMod : List Candidate) (cond : Option (Field (List ExecutionCondition)))
    (other : List (Nat × Nat)) (s : State) :
    ∀ c ∈ (receiveConfig noReset ta sec release addMod cond other s).1.candidates,
      c.id ∈ release → ∃ a ∈ addMod, c.id = a.id := by
  intro c hc hr
  rw [receiveConfig_candidates] at hc
  rcases adds_only_add _ _ c hc with k | k
  · have := (List.mem_filter.mp k).2
    simp [hr] at this
  · exact k

end FiveGLean.TS38331.MobilityRuns
