/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Choreographies over FIFO links, with a verified exhaustive check

A choreography is a global state (the states of all nodes), the messages in flight and a handler.
Every ordered pair of nodes has its own FIFO link: a step delivers the oldest message of any link,
so all interleavings between links are covered. A handler returning `none` means that the receiver
did not expect the message.

`check` explores every schedule. When it returns `true`, `check_sound` gives, for every reachable
state: the safety predicate holds, no delivery is unexpected, a state without any message in flight
satisfies the goal (no deadlock), and every schedule ends within the fuel bound.
-/

namespace FiveGLean.E2E

/-- A choreography over global node states `σ` and messages `μ`. -/
structure Choreo (σ μ : Type) where
  /-- Deliver a message; `none` if the receiver does not expect it. -/
  recv : σ → μ → Option (σ × List μ)
  /-- Do two messages travel on the same link? -/
  sameLink : μ → μ → Bool

variable {σ μ : Type}

/-- The deliverable messages (the oldest of each link), each with the other messages in flight. -/
def heads (same : μ → μ → Bool) : List μ → List (μ × List μ)
  | [] => []
  | m :: ms =>
    (m, ms) :: ((heads same ms).filter fun p => !same m p.1).map fun p => (p.1, m :: p.2)

theorem heads_eq_nil {same : μ → μ → Bool} {l : List μ} : heads same l = [] ↔ l = [] := by
  cases l <;> simp [heads]

namespace Explore

/-! ## Exploring a transition system given by a successor function

`none` in the successors of a state marks an error (an unexpected delivery). -/

variable {S : Type} (succ : S → List (Option S))

/-- One transition. -/
def Step (s t : S) : Prop := some t ∈ succ s

/-- `n` transitions. -/
inductive Steps : S → Nat → S → Prop
  | refl (s : S) : Steps s 0 s
  | head {s t u : S} {n : Nat} : Step succ s t → Steps t n u → Steps s (n + 1) u

/-- Explore every path from `s`, at most `fuel - 1` transitions deep: every state satisfies
`safe`, no successor is an error, and every state without successor satisfies `goal`. -/
def check (safe goal : S → Bool) : Nat → S → Bool
  | 0, _ => false
  | n + 1, s =>
    safe s &&
      match succ s with
      | [] => goal s
      | l => l.all fun
        | none => false
        | some t => check safe goal n t

/-- Is there a path from `s`, of at most `fuel` transitions, to a state satisfying `p`? -/
def somewhere (p : S → Bool) : Nat → S → Bool
  | 0, s => p s
  | n + 1, s =>
    p s || (succ s).any fun
      | none => false
      | some t => somewhere p n t

variable {succ} {safe goal : S → Bool}

theorem check_step {n : Nat} {s : S} (h : check succ safe goal (n + 1) s = true) :
    safe s = true ∧ (succ s = [] → goal s = true) ∧ none ∉ succ s ∧
      ∀ t, Step succ s t → check succ safe goal n t = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨hs, ?_⟩
  unfold Step
  cases hl : succ s with
  | nil => rw [hl] at h; exact ⟨fun _ => h, by simp, by simp⟩
  | cons a l =>
    rw [hl] at h
    refine ⟨by simp, ?_, ?_⟩
    · intro hm
      have := List.all_eq_true.mp h none hm
      simp at this
    · intro t ht
      exact List.all_eq_true.mp h (some t) ht

/-- What a successful exploration says about every state reachable from `s`: it is safe, no
successor is an error, if it has no successor the goal holds, and it was reached in fewer than
`fuel` transitions. -/
theorem check_sound {fuel k : Nat} {s t : S} (h : check succ safe goal fuel s = true)
    (hr : Steps succ s k t) :
    safe t = true ∧ none ∉ succ t ∧ (succ t = [] → goal t = true) ∧ k < fuel := by
  induction hr generalizing fuel with
  | refl s =>
    cases fuel with
    | zero => simp [check] at h
    | succ n =>
      obtain ⟨hs, hg, hn, -⟩ := check_step h
      exact ⟨hs, hn, hg, Nat.succ_pos n⟩
  | head hst _ ih =>
    cases fuel with
    | zero => simp [check] at h
    | succ n =>
      have := ih ((check_step h).2.2.2 _ hst)
      exact ⟨this.1, this.2.1, this.2.2.1, Nat.succ_lt_succ this.2.2.2⟩

/-- From the start some path reaches a state without successor, which satisfies the goal. -/
theorem check_completes {fuel : Nat} {s : S} (h : check succ safe goal fuel s = true) :
    ∃ k t, Steps succ s k t ∧ succ t = [] ∧ goal t = true := by
  induction fuel generalizing s with
  | zero => simp [check] at h
  | succ n ih =>
    obtain ⟨-, hg, hn, hst⟩ := check_step h
    cases hl : succ s with
    | nil => exact ⟨0, s, .refl s, hl, hg hl⟩
    | cons a l =>
      cases a with
      | none => exact absurd (by rw [hl]; exact .head _) hn
      | some t =>
        have hstep : Step succ s t := by unfold Step; rw [hl]; exact .head _
        obtain ⟨k, u, hu, he, hgu⟩ := ih (hst t hstep)
        exact ⟨k + 1, u, .head hstep hu, he, hgu⟩

theorem somewhere_sound {p : S → Bool} {fuel : Nat} {s : S}
    (h : somewhere succ p fuel s = true) : ∃ k t, Steps succ s k t ∧ p t = true := by
  induction fuel generalizing s with
  | zero => exact ⟨0, s, .refl s, h⟩
  | succ n ih =>
    simp only [somewhere, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨o, ho, h⟩
    · exact ⟨0, s, .refl s, h⟩
    · cases o with
      | none => simp at h
      | some t =>
        obtain ⟨k, u, hu, hp⟩ := ih h
        exact ⟨k + 1, u, .head ho hu, hp⟩

end Explore

namespace Choreo

/-- The successors of a configuration; `none` marks an unexpected delivery. -/
def succ (c : Choreo σ μ) (s : σ × List μ) : List (Option (σ × List μ)) :=
  (heads c.sameLink s.2).map fun p => (c.recv s.1 p.1).map fun r => (r.1, p.2 ++ r.2)

/-- One delivery. -/
abbrev Step (c : Choreo σ μ) : σ × List μ → σ × List μ → Prop := Explore.Step c.succ

/-- `n` deliveries. -/
abbrev Steps (c : Choreo σ μ) : σ × List μ → Nat → σ × List μ → Prop := Explore.Steps c.succ

/-- Explore every schedule from `s`, at most `fuel - 1` deliveries deep. -/
abbrev check (c : Choreo σ μ) (safe goal : σ → Bool) (fuel : Nat) (s : σ × List μ) : Bool :=
  Explore.check c.succ (fun s => safe s.1) (fun s => goal s.1) fuel s

/-- Is there a schedule from `s`, of at most `fuel` deliveries, that reaches a state satisfying
`p`? -/
abbrev somewhere (c : Choreo σ μ) (p : σ × List μ → Bool) (fuel : Nat) (s : σ × List μ) : Bool :=
  Explore.somewhere c.succ p fuel s

variable {c : Choreo σ μ} {safe goal : σ → Bool}

theorem succ_eq_nil {s : σ × List μ} : c.succ s = [] ↔ s.2 = [] := by
  simp [succ, heads_eq_nil]

/-- What a successful exploration says about every state reachable from `s`: it is safe, no
delivery is unexpected, if no message is in flight the goal holds, and it was reached in fewer than
`fuel` deliveries. -/
theorem check_sound {fuel k : Nat} {s t : σ × List μ} (h : c.check safe goal fuel s = true)
    (hr : c.Steps s k t) :
    safe t.1 = true ∧ none ∉ c.succ t ∧ (t.2 = [] → goal t.1 = true) ∧ k < fuel := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Explore.check_sound h hr
  exact ⟨h₁, h₂, fun he => h₃ (succ_eq_nil.mpr he), h₄⟩

/-- From every reachable state some schedule delivers all messages and reaches the goal. -/
theorem check_completes {fuel : Nat} {s : σ × List μ} (h : c.check safe goal fuel s = true) :
    ∃ k t, c.Steps s k t ∧ t.2 = [] ∧ goal t.1 = true := by
  obtain ⟨k, t, h₁, h₂, h₃⟩ := Explore.check_completes h
  exact ⟨k, t, h₁, succ_eq_nil.mp h₂, h₃⟩

theorem somewhere_sound {p : σ × List μ → Bool} {fuel : Nat} {s : σ × List μ}
    (h : c.somewhere p fuel s = true) : ∃ k t, c.Steps s k t ∧ p t = true :=
  Explore.somewhere_sound h

end Choreo

end FiveGLean.E2E
