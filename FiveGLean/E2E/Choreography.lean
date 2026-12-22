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

namespace Choreo

/-- The successors of a configuration; `none` marks an unexpected delivery. -/
def succ (c : Choreo σ μ) (s : σ × List μ) : List (Option (σ × List μ)) :=
  (heads c.sameLink s.2).map fun p => (c.recv s.1 p.1).map fun r => (r.1, p.2 ++ r.2)

/-- One delivery. -/
def Step (c : Choreo σ μ) (s t : σ × List μ) : Prop := some t ∈ c.succ s

/-- `n` deliveries. -/
inductive Steps (c : Choreo σ μ) : σ × List μ → Nat → σ × List μ → Prop
  | refl (s : σ × List μ) : Steps c s 0 s
  | head {s t u : σ × List μ} {n : Nat} : c.Step s t → Steps c t n u → Steps c s (n + 1) u

/-- Explore every schedule from `s`, at most `fuel - 1` deliveries deep. -/
def check (c : Choreo σ μ) (safe goal : σ → Bool) : Nat → σ × List μ → Bool
  | 0, _ => false
  | n + 1, s =>
    safe s.1 &&
      match c.succ s with
      | [] => goal s.1
      | l => l.all fun
        | none => false
        | some t => check c safe goal n t

variable {c : Choreo σ μ} {safe goal : σ → Bool}

theorem check_step {n : Nat} {s : σ × List μ} (h : c.check safe goal (n + 1) s = true) :
    safe s.1 = true ∧ (c.succ s = [] → goal s.1 = true) ∧ none ∉ c.succ s ∧
      ∀ t, c.Step s t → c.check safe goal n t = true := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  refine ⟨hs, ?_⟩
  unfold Step
  cases hl : c.succ s with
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
delivery is unexpected, if no message is in flight the goal holds, and it was reached in fewer than
`fuel` deliveries. -/
theorem check_sound {fuel k : Nat} {s t : σ × List μ} (h : c.check safe goal fuel s = true)
    (hr : c.Steps s k t) :
    safe t.1 = true ∧ none ∉ c.succ t ∧ (t.2 = [] → goal t.1 = true) ∧ k < fuel := by
  induction hr generalizing fuel with
  | refl s =>
    cases fuel with
    | zero => simp [check] at h
    | succ n =>
      obtain ⟨hs, hg, hn, -⟩ := check_step h
      refine ⟨hs, hn, fun he => hg ?_, Nat.succ_pos n⟩
      simp [succ, he, heads]
  | head hst _ ih =>
    cases fuel with
    | zero => simp [check] at h
    | succ n =>
      have := ih ((check_step h).2.2.2 _ hst)
      exact ⟨this.1, this.2.1, this.2.2.1, Nat.succ_lt_succ this.2.2.2⟩

/-- From every reachable state some schedule delivers all messages and reaches the goal. -/
theorem check_completes {fuel : Nat} {s : σ × List μ} (h : c.check safe goal fuel s = true) :
    ∃ k t, c.Steps s k t ∧ t.2 = [] ∧ goal t.1 = true := by
  induction fuel generalizing s with
  | zero => simp [check] at h
  | succ n ih =>
    obtain ⟨-, hg, hn, hst⟩ := check_step h
    cases hl : c.succ s with
    | nil =>
      refine ⟨0, s, .refl s, ?_, hg hl⟩
      simpa [succ, heads_eq_nil] using hl
    | cons a l =>
      cases a with
      | none => exact absurd (by rw [hl]; exact .head _) hn
      | some t =>
        have hstep : c.Step s t := by unfold Step; rw [hl]; exact .head _
        obtain ⟨k, u, hu, he, hgu⟩ := ih (hst t hstep)
        exact ⟨k + 1, u, .head hstep hu, he, hgu⟩

/-- Is there a schedule from `s`, of at most `fuel` deliveries, that reaches a state satisfying
`p`? -/
def somewhere (c : Choreo σ μ) (p : σ × List μ → Bool) : Nat → σ × List μ → Bool
  | 0, s => p s
  | n + 1, s =>
    p s || (c.succ s).any fun
      | none => false
      | some t => somewhere c p n t

theorem somewhere_sound {p : σ × List μ → Bool} {fuel : Nat} {s : σ × List μ}
    (h : c.somewhere p fuel s = true) : ∃ k t, c.Steps s k t ∧ p t = true := by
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

end Choreo

end FiveGLean.E2E
