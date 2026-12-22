/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# A supervised request: retransmission until a maximum, then abort

The PC5 signalling procedures of TS 24.554 share this pattern: a timer runs while a
request is unanswered, each expiry sends it again, and after an implementation-specific
number of retransmissions the procedure is aborted.
-/

namespace FiveGLean.TS24554.Link

inductive Supervision where
  | idle
  | running (retransmissions : Nat)
  | aborted
  deriving Repr, DecidableEq

namespace Supervision

def start : Supervision := .running 0

/-- Expiry: retransmit while allowed, otherwise abort. -/
def expire (max : Nat) : Supervision → Supervision
  | .running n => if n < max then .running (n + 1) else .aborted
  | s => s

/-- An answer or an abort stops the timer. -/
def stop : Supervision → Supervision
  | _ => .idle

def isRunning : Supervision → Bool
  | .running _ => true
  | _ => false

theorem expire_bounded (max n : Nat) (h : max ≤ n) : expire max (.running n) = .aborted := by
  simp [expire, Nat.not_lt.2 h]

/-- A supervision that expires `max + 1` times is aborted. -/
theorem expire_iterate (max : Nat) : (Nat.repeat (expire max) (max + 1) start) = .aborted := by
  have key : ∀ k, k ≤ max → Nat.repeat (expire max) k start = .running k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [Nat.repeat, ih (by omega), expire, ite_eq_left (show k < max by omega)]
  simp only [Nat.repeat, key max (Nat.le_refl _), expire, Nat.lt_irrefl, ite_false]

end Supervision

end FiveGLean.TS24554.Link
