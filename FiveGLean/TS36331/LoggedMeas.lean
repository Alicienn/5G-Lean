/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.6 to 5.6.8: logged measurements

Configuration received in RRC_CONNECTED, logging while T330 runs, release at
expiry. A logged entry is reduced to its relative time.

Not modelled: the contents of the entries, the area and trace settings and the
MBSFN measurements.
-/

namespace FiveGLean.TS36331.LoggedMeas

/-- `VarLogMeasConfig` with T330, and `VarLogMeasReport`. -/
structure State where
  /-- `loggingInterval`, when configured. -/
  config : Option Nat := none
  /-- Time units before T330 expires. -/
  t330 : Nat := 0
  /-- Time since the configuration was received. -/
  elapsed : Nat := 0
  /-- `areaConfiguration`, an abstract area, when included. -/
  area : Option Nat := none
  log : List Nat := []
  deriving Repr, DecidableEq

/-- `LoggedMeasurementConfiguration` (clause 5.6.6.3): discard the previous
configuration and log, store the new one and start T330. -/
@[req "REQ-36331-5.6.6.3-001" "REQ-36331-5.6.6.3-002" "REQ-36331-5.6.6.3-003"
  "REQ-36331-5.6.6.3-012"]
def configure (_s : State) (loggingInterval loggingDuration : Nat)
    (areaConfiguration : Option Nat) : State :=
  { config := some loggingInterval, t330 := loggingDuration, area := areaConfiguration }

/-- One time unit. While T330 runs the UE logs at the interval (clause
5.6.8.2), when the logging conditions hold and measurement results are
available for the interval (`resultsAvailable`); at expiry the configuration is released
(clause 5.6.6.4) and the log kept. -/
@[req "REQ-36331-5.6.6.4-002" "REQ-36331-5.6.8.2-003" "REQ-36331-5.6.8.2-012"]
def tick (s : State) (resultsAvailable : Bool) : State :=
  match s.config with
  | none => s
  | some i =>
    if s.t330 = 0 then { s with config := none }
    else
      let e := s.elapsed + 1
      { s with
          elapsed := e, t330 := s.t330 - 1,
          log := if resultsAvailable && e % i == 0 then s.log ++ [e] else s.log }

/-- Without a configuration nothing is logged. -/
theorem idle_unchanged (s : State) (b : Bool) (h : s.config = none) : tick s b = s := by
  simp [tick, h]

/-- A new configuration starts from an empty log. -/
theorem configure_clears (s : State) (i d : Nat) (a : Option Nat) :
    (configure s i d a).log = [] := rfl

/-- The log only grows. -/
theorem log_prefix (s : State) (b : Bool) : s.log <+: (tick s b).log := by
  unfold tick
  split
  · exact List.prefix_rfl
  · split
    · exact List.prefix_rfl
    · dsimp only
      split
      · exact List.prefix_append _ _
      · exact List.prefix_rfl

end FiveGLean.TS36331.LoggedMeas
