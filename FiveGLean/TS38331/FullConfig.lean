/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.11: full configuration

`fullConfig` releases every dedicated radio configuration except the MCG
C-RNTI, the master key security and the bearer configurations, then applies
default values and releases the PDU sessions and MBS sessions, indicating the
release upwards only for those that the message does not add again.
-/

namespace FiveGLean.TS38331.FullConfig

open FiveGLean.Spec

/-- The user plane release indications: every PDU session that the message does
not add again is reported, immediately, or after the reconfiguration with sync
succeeds. -/
def releasedSessions (current added : List Nat) : List Nat := current.filter (· ∉ added)

theorem releasedSessions_disjoint (c a : List Nat) : ∀ p ∈ releasedSessions c a, p ∉ a := by
  intro p hp
  simp only [releasedSessions, List.mem_filter, decide_eq_true_eq] at hp
  exact hp.2

#guard releasedSessions [1, 2, 3] [2] = [1, 3]

end FiveGLean.TS38331.FullConfig
