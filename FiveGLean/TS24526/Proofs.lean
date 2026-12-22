/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Select

/-!
# TS 24.526: properties of the URSP evaluation

* With distinct precedence values the result does not depend on the order in which the rules
  were received (determinism).
* The route comes from the first candidate rule, in precedence order, that gives one.
* The default rule is used only when no earlier stage gives a route.
* A request given to the NAS layer and accepted is one of the candidate requests.
* A relay is used only by a descriptor that allows it.

Status: formalized.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core

/-- Sorting a list by a key that is injective on it gives the same result for every
permutation of the list. -/
theorem mergeSort_key_perm {α : Type} (key : α → Nat) {l₁ l₂ : List α} (p : l₁.Perm l₂)
    (inj : ∀ a ∈ l₁, ∀ b ∈ l₁, key a = key b → a = b) :
    (l₁.mergeSort fun a b => key a ≤ key b) = (l₂.mergeSort fun a b => key a ≤ key b) := by
  have tr : ∀ a b c : α, decide (key a ≤ key b) → decide (key b ≤ key c) →
      decide (key a ≤ key c) := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at *; omega
  have tot : ∀ a b : α, (decide (key a ≤ key b) || decide (key b ≤ key a)) := by
    intro a b; simp; omega
  refine List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b) ?_ ?_ ?_ ?_
  · intro a b ha hb h1 h2
    rw [List.mem_mergeSort] at ha hb
    exact inj a ha b (p.mem_iff.mpr hb) (Nat.le_antisymm h1 h2)
  · exact (List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b)) tr tot l₁).imp
      (by simp)
  · exact (List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b)) tr tot l₂).imp
      (by simp)
  · exact (List.mergeSort_perm _ _).trans (p.trans (List.mergeSort_perm _ _).symm)

/-- Distinct precedence values identify the rules. -/
def Distinct (u : List Rule) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, a.precedence.toNat = b.precedence.toNat → a = b

theorem distinct_of_nodup {u : List Rule} (h : precedencesDistinct u = true) : Distinct u := by
  simp only [precedencesDistinct, decide_eq_true_eq] at h
  intro a ha b hb e
  have e' : a.precedence = b.precedence := UInt8.toNat_inj.mp e
  induction u with
  | nil => cases ha
  | cons x t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · exact absurd (by rw [← e', ha]) (h.1 b hb)
    · exact absurd (by rw [e', hb]) (h.1 a ha)
    · exact ih h.2 ha hb

theorem sortRules_perm {u₁ u₂ : List Rule} (p : u₁.Perm u₂) (d : Distinct u₁) :
    sortRules u₁ = sortRules u₂ :=
  mergeSort_key_perm (fun r : Rule => r.precedence.toNat) p d

theorem Distinct.filter {u : List Rule} (d : Distinct u) (f : Rule → Bool) :
    Distinct (u.filter f) := fun a ha b hb e =>
  d a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 e

theorem candidates_perm (re : Bytes → Bytes → Bool) (a : AppInfo) {u₁ u₂ : List Rule}
    (p : u₁.Perm u₂) (d : Distinct u₁) : candidates re a u₁ = candidates re a u₂ :=
  sortRules_perm (p.filter _) (d.filter _)

theorem defaults_perm (re : Bytes → Bytes → Bool) (a : AppInfo) {u₁ u₂ : List Rule}
    (p : u₁.Perm u₂) (d : Distinct u₁) : defaults re a u₁ = defaults re a u₂ :=
  sortRules_perm (p.filter _) (d.filter _)

/-- **Determinism.** Two URSPs with the same rules and distinct precedence values select the
same route, in whatever order the rules were received. -/
theorem select_perm (e : Env) (k : Kind) {u₁ u₂ : List Rule} (p : u₁.Perm u₂)
    (d : Distinct u₁) : e.select (stagesFor k u₁) = e.select (stagesFor k u₂) := by
  have h1 : e.stageRoute (.rules u₁) = e.stageRoute (.rules u₂) := by
    simp only [Env.stageRoute, candidates_perm e.re e.app p d]
  have h2 : e.stageRoute (.default u₁) = e.stageRoute (.default u₂) := by
    simp only [Env.stageRoute, defaults_perm e.re e.app p d]
  cases k <;>
    simp only [Env.select, stagesFor, stagesUe, stagesRg, stagesWagf, List.findSome?_cons,
      List.findSome?_nil, h1, h2]

/-- The route of a stage of rules comes from the first candidate, in precedence order, that
gives a route: all earlier candidates give none. -/
theorem stage_first (e : Env) (u : List Rule) (route : Route)
    (h : e.stageRoute (.rules u) = some route) :
    ∃ before r after, candidates e.re e.app u = before ++ r :: after ∧
      ruleRoute e.ctx e.app e.sessions e.nas r = some route ∧
      ∀ r' ∈ before, ruleRoute e.ctx e.app e.sessions e.nas r' = none :=
  List.findSome?_eq_some_iff.mp h

/-- A candidate is a non-default rule of the URSP that applies to the traffic. -/
theorem mem_candidates {re : Bytes → Bytes → Bool} {a : AppInfo} {u : List Rule} {r : Rule} :
    r ∈ candidates re a u ↔ r ∈ u ∧ r.isDefault = false ∧ r.applies re a = true := by
  simp [candidates, sortRules, List.mem_mergeSort, List.mem_filter]

/-- A UE with one URSP uses the default rule only when neither a non-default rule nor local
configuration gives a route. -/
theorem default_last (e : Env) (u : List Rule) (route : Route)
    (h : e.select (stagesUe u) = some route) :
    e.stageRoute (.rules u) = some route ∨
    (e.stageRoute (.rules u) = none ∧ e.localRoute = some route) ∨
    (e.stageRoute (.rules u) = none ∧ e.localRoute = none ∧
      e.stageRoute (.default u) = some route) := by
  have hl : e.stageRoute .localConfig = e.localRoute := rfl
  simp only [Env.select, stagesUe, List.findSome?_cons, List.findSome?_nil, hl] at h
  cases h1 : e.stageRoute (.rules u) with
  | some x => simp [h1] at h; simp [h]
  | none =>
    cases h2 : e.localRoute with
    | some x => simp [h1, h2] at h; simp [h]
    | none =>
      cases h3 : e.stageRoute (.default u) with
      | some x => simp [h1, h2, h3] at h; simp [h]
      | none => simp [h1, h2, h3] at h

/-- The request a descriptor ends with is one of its candidates and the NAS layer accepted
it. -/
theorem tryRequests_sound (est : Nas) (l : List Request) (q : Request)
    (h : tryRequests est l = some q) : q ∈ l ∧ est q = none := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | _ n ih =>
    have step : ∀ (f : Request → Bool) (p : Request) (rest : List Request), l = p :: rest →
        tryRequests est (rest.filter f) = some q → q ∈ l ∧ est q = none := by
      intro f p rest hl h'
      have hlt : (rest.filter f).length < n := by
        have := List.length_filter_le f rest
        subst hl hn
        simp only [List.length_cons]; omega
      obtain ⟨m, hq⟩ := ih _ hlt _ h' rfl
      exact ⟨hl ▸ List.mem_cons_of_mem _ (List.mem_filter.mp m).1, hq⟩
    cases l with
    | nil => simp [tryRequests] at h
    | cons p rest =>
      rw [tryRequests] at h
      split at h
      · rename_i hp
        cases h
        exact ⟨by simp, hp⟩
      · exact step _ p rest rfl h
      · exact step _ p rest rfl h
      · cases h

/-- Traffic goes through a layer-3 relay outside a PDU session only when the descriptor has
the relay offload indication or the multi-path preference. -/
theorem relay_only_if_allowed (x : Ctx) (a : AppInfo) (sessions : List Session) (rule : Rule)
    (est : Nas) (r : Rsd) :
    (existingRoute x a sessions r = some .relay → r.mayUseRelay = true) ∧
    (newRoute x a rule est r = some .relay → r.mayUseRelay = true) := by
  constructor
  · unfold existingRoute Rsd.mayUseRelay
    split
    · simp
    · split
      · rename_i h; intro _; simp only [Bool.and_eq_true] at h; simp [h.1.1]
      · simp
  · unfold newRoute Rsd.mayUseRelay
    split
    · split <;> simp
    · split
      · rename_i h; intro _; simp [h]
      · split <;> simp

/-- A W-AGF or 5G-RG never offloads by setting up a new route. -/
theorem no_new_offload_for_rg (x : Ctx) (a : AppInfo) (rule : Rule) (est : Nas) (r : Rsd)
    (hk : x.kind ≠ .ue) : newRoute x a rule est r ≠ some .offload ∧
      newRoute x a rule est r ≠ some .relay := by
  have : (x.kind == .ue) = false := by simpa using hk
  unfold newRoute
  simp only [this, Bool.false_and]
  constructor <;> (split <;> try simp) <;> (split <;> try simp) <;> (split <;> simp)

end FiveGLean.TS24526
