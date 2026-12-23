/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.4.3: mobility from NR

The `MobilityFromNRCommand` towards E-UTRA or UTRA-FDD: what the UE does on
reception, on success and on failure.
-/

namespace FiveGLean.TS38331.MobNr

open FiveGLean.Spec

inductive Target where
  | eutra
  | utraFdd
  deriving Repr, DecidableEq

structure Command where
  target : Target
  nasSecurityParam : Bool := false
  voiceFallback : Bool := false
  emergencyFallback : Bool := false
  deriving Repr, DecidableEq

/-- The UE state the procedure reads and changes. -/
structure State where
  t310 : Bool := false
  t312 : Bool := false
  t316 : Option Nat := none
  t390 : Bool := false
  rlfReportForMcgRecovery : Bool := false
  rlfReportElapsedT316 : Option Nat := none
  rlfReportPscell : Option Nat := none
  rlfReportStored : Bool := false
  pscell : Option Nat := none
  successHoConfigured : Bool := false
  deriving Repr, DecidableEq

/-! ## Reception (5.4.3.3) -/

@[req "REQ-38331-5.4.3.3-002" "REQ-38331-5.4.3.3-003" "REQ-38331-5.4.3.3-008"]
def stopTimers (s : State) : State := { s with t310 := false, t312 := false, t390 := false }

/-- A running T316 stops; its elapsed time and the PSCell go into the RLF
report, or the report is cleared if it did not run. -/
@[req "REQ-38331-5.4.3.3-004" "REQ-38331-5.4.3.3-005" "REQ-38331-5.4.3.3-006"
  "REQ-38331-5.4.3.3-007"]
def stopT316 (s : State) : State :=
  match s.t316 with
  | some elapsed =>
    if s.rlfReportForMcgRecovery then
      { s with t316 := none, rlfReportElapsedT316 := some elapsed, rlfReportPscell := s.pscell }
    else { s with t316 := none }
  | none =>
    { s with rlfReportStored := false, rlfReportElapsedT316 := none, rlfReportPscell := none }

structure Outcome where
  state : State
  barringActionsPerformed : Bool
  towards : Target
  nasForwarded : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.4.3.3-001" "REQ-38331-5.4.3.3-009" "REQ-38331-5.4.3.3-014"]
def onCommand (s : State) (c : Command) : Outcome :=
  { state := stopTimers (stopT316 s), barringActionsPerformed := s.t390,
    towards := c.target, nasForwarded := c.nasSecurityParam }

@[req "REQ-38331-5.4.3.3-010" "REQ-38331-5.4.3.3-011" "REQ-38331-5.4.3.3-012"
  "REQ-38331-5.4.3.3-013"]
theorem command_targets_its_rat (s : State) (c : Command) :
    (onCommand s c).towards = c.target ∧ (onCommand s c).nasForwarded = c.nasSecurityParam :=
  ⟨rfl, rfl⟩

theorem no_radio_timer_after_command (s : State) (c : Command) :
    (onCommand s c).state.t310 = false ∧ (onCommand s c).state.t312 = false ∧
      (onCommand s c).state.t316 = none := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [onCommand, stopTimers, stopT316]
  cases s.t316 with
  | none => rfl
  | some e => dsimp only; split <;> rfl

/-! ## Success (5.4.3.4) -/

/-- What the source side releases, in order. -/
@[req "REQ-38331-5.4.3.4-003" "REQ-38331-5.4.3.4-005" "REQ-38331-5.4.3.4-006"
  "REQ-38331-5.4.3.4-007"]
def releaseSteps : List String :=
  ["reset MAC", "stop timers", "release ran-NotificationAreaInfo", "release AS security context",
    "release radio resources"]

@[req "REQ-38331-5.4.3.4-001" "REQ-38331-5.4.3.4-002" "REQ-38331-5.4.3.4-008"]
def onSuccess (s : State) (t : Target) (t316WasRunning : Bool) : List String :=
  (if !t316WasRunning && s.successHoConfigured && t == .eutra then
      ["determine successful handover report"] else [])
    ++ releaseSteps ++ ["release PDCP and SDAP entities"]

/-- All timers stop but the ones that outlive the RAT change. -/
@[req "REQ-38331-5.4.3.4-004"]
def survivingTimers (running : List Nat) : List Nat :=
  running.filter fun t => t == 325 || t == 330 || t == 400

theorem only_three_survive (l : List Nat) : ∀ t ∈ survivingTimers l, t = 325 ∨ t = 330 ∨ t = 400 := by
  intro t ht
  simpa [or_assoc] using (List.mem_filter.mp ht).2

theorem report_only_without_t316 (s : State) (t : Target) :
    "determine successful handover report" ∉ onSuccess s t true := by
  simp [onSuccess, releaseSteps]

/-! ## Failure (5.4.3.5) -/

inductive Failure where
  | cannotConnect
  | cannotComply
  | protocolError
  deriving Repr, DecidableEq

inductive Recovery where
  | toIdle
  /-- Back to the source configuration, then re-establishment. -/
  | reestablish
  deriving Repr, DecidableEq

structure CellSearch where
  suitableSelected : Bool
  /-- No suitable cell, but an acceptable one for an ongoing emergency
  call. -/
  acceptableForEmergency : Bool
  deriving Repr, DecidableEq

/-- A voice or emergency fallback that fails to connect looks for an E-UTRA
cell and goes to idle if it finds one; every other failure goes back to the
source and re-establishes. -/
@[req "REQ-38331-5.4.3.5-001" "REQ-38331-5.4.3.5-003" "REQ-38331-5.4.3.5-004"
  "REQ-38331-5.4.3.5-005"]
def recovery (f : Failure) (c : Command) (search : CellSearch) : Recovery :=
  if f = .cannotConnect ∧ (c.voiceFallback || c.emergencyFallback) = true
      ∧ (search.suitableSelected || search.acceptableForEmergency) = true then .toIdle
  else .reestablish

@[req "REQ-38331-5.4.3.5-002"]
def storesHoFailure (c : Command) (supportsReport : Bool) : Bool :=
  c.target == .eutra && supportsReport

theorem ordinary_mobility_reestablishes (f : Failure) (c : Command) (s : CellSearch)
    (h₁ : c.voiceFallback = false) (h₂ : c.emergencyFallback = false) :
    recovery f c s = .reestablish := by
  simp [recovery, h₁, h₂]

theorem idle_only_after_connection_failure (f : Failure) (c : Command) (s : CellSearch)
    (h : recovery f c s = .toIdle) : f = .cannotConnect := by
  unfold recovery at h
  split at h
  · rename_i hc
    exact hc.1
  · cases h

end FiveGLean.TS38331.MobNr
