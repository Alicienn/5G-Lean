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

/-- What a full configuration releases or keeps. -/
inductive Item where
  | mcgCrnti
  | masterSecurity
  | bearerConfigurations
  | loggedMeasurementConfig
  | successHoConfig
  | successPscellConfig
  | dedicated
  | common
  deriving Repr, DecidableEq

/-- The items that survive a full configuration. -/
@[req "REQ-38331-5.3.5.11-001" "REQ-38331-5.3.5.11-002" "REQ-38331-5.3.5.11-003"
  "REQ-38331-5.3.5.11-004"]
def kept : List Item :=
  [.mcgCrnti, .masterSecurity, .bearerConfigurations, .loggedMeasurementConfig,
    .successHoConfig, .successPscellConfig]

/-- A full configuration keeps what was configured for logging and reporting. -/
@[req "REQ-38331-5.3.5.11-005" "REQ-38331-5.3.5.11-006" "REQ-38331-5.3.5.11-007"]
theorem keeps_logging_configs :
    .loggedMeasurementConfig ∈ kept ∧ .successHoConfig ∈ kept ∧ .successPscellConfig ∈ kept := by
  decide

/-- Whether an item is released: every dedicated configuration except the kept
ones, and the common configuration with a reconfiguration with sync. -/
def released (withSync : Bool) : Item → Bool
  | .common => withSync
  | i => i ∉ kept

/-- A full configuration keeps the C-RNTI, the master security and the bearer
configurations, with or without sync. -/
theorem kept_not_released (s : Bool) : ∀ i ∈ kept, released s i = false := by
  intro i hi
  cases i <;> simp [released, kept] at hi ⊢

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
