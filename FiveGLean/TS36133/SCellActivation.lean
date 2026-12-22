/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 7.7: SCell activation and deactivation delay (also applicable in EN-DC)

Delays are in subframes counted from the subframe `n` carrying the command.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- Processing configuration of the PDSCH carrying the command. -/
inductive CommandTiming where
  | normal
  | shortProcessing
  | slot
  /-- Subslot TTI with `nplus4set1`, `nplus6set1` or `nplus6set2`. -/
  | subslot
  /-- Subslot TTI with `nplus8set2`. -/
  | subslotNplus8
  deriving Repr, DecidableEq

/-- Whether short TTI is configured. -/
def CommandTiming.shortTti : CommandTiming → Bool
  | .slot | .subslot | .subslotNplus8 => true
  | .normal | .shortProcessing => false

/-- Activation delay `N_act` in subframes: 24, 23 with short processing time, 22 with short
TTI for a known SCell; 34, 33 and 32 for an unknown SCell detected on the first attempt. -/
@[req "REQ-36133-7.7.2-003" "REQ-36133-7.7.2-007"]
def activationDelay (known : Bool) (t : CommandTiming) : Nat :=
  (if known then 24 else 34) - (if t.shortTti then 2 else
    if t = .shortProcessing then 1 else 0)

/-- Latest subframe at which the CSI report and the activation actions are done. -/
def activationDeadline (n : Nat) (known : Bool) (t : CommandTiming) : Nat :=
  n + activationDelay known t

/-- A SCell is known if, in the `max(5 measCycleSCell, 5 DRX cycles)` before the command, a
valid measurement report was sent for it and it remains detectable, also during the
activation delay. Times in ms. -/
@[req "REQ-36133-7.7.2-004" "REQ-36133-7.7.2-005" "REQ-36133-7.7.2-006"]
def scellKnown (measCycleMs drxCycleMs : Nat) (reportAgeMs : Option Nat)
    (detectableSince detectableDuring : Bool) : Bool :=
  match reportAgeMs with
  | some a => decide (a ≤ max (5 * measCycleMs) (5 * drxCycleMs)) &&
      detectableSince && detectableDuring
  | none => false

/-- Deactivation delay `N_deact` in subframes: 8, 7 with short processing time, 6 with short
TTI; also on expiry of `sCellDeactivationTimer`. -/
@[req "REQ-36133-7.7.3-002"]
def deactivationDelay (t : CommandTiming) : Nat :=
  if t.shortTti then 6 else if t = .shortProcessing then 7 else 8

/-- Window, as offsets from `n`, inside which the PCell interruption of clause 7.8.2 occurs,
FDD PCell. -/
@[req "REQ-36133-7.7.2-011" "REQ-36133-7.7.3-003"]
def pcellInterruptionWindowFdd : CommandTiming → Nat × Nat
  | .normal => (5, 9)
  | .shortProcessing => (4, 8)
  | .slot => (3, 7)
  | .subslot => (2, 6)
  | .subslotNplus8 => (3, 7)

/-- The same for a TDD PCell; the clause lists no subslot configuration. -/
@[req "REQ-36133-7.7.2-012" "REQ-36133-7.7.3-004"]
def pcellInterruptionWindowTdd : CommandTiming → Option (Nat × Nat)
  | .normal => some (5, 11)
  | .shortProcessing => some (4, 10)
  | .slot => some (3, 9)
  | .subslot | .subslotNplus8 => none

/-- The UE reports CQI index 0 (out of range) for the SCell, when it has uplink resources,
from the start of the procedure until activation is complete. -/
@[req "REQ-36133-7.7.2-013"]
def mustReportOutOfRange (started completed hasUplinkResource : Bool) : Bool :=
  started && !completed && hasUplinkResource

/-! ## Properties -/

/-- A known SCell is activated exactly ten subframes faster than an unknown one. -/
theorem known_is_faster (t : CommandTiming) :
    activationDelay false t = activationDelay true t + 10 := by
  cases t <;> decide

/-- The interruption window always closes before the activation deadline. -/
theorem window_before_activation (known : Bool) (t : CommandTiming) :
    (pcellInterruptionWindowFdd t).2 < activationDelay known t ∧
      ∀ w ∈ pcellInterruptionWindowTdd t, w.2 < activationDelay known t := by
  cases known <;> cases t <;> simp [pcellInterruptionWindowFdd, pcellInterruptionWindowTdd,
    activationDelay, CommandTiming.shortTti]

/-- For deactivation the window closes no earlier than the deadline `N_deact`
(AMB-3613309). -/
theorem window_after_deactivation (t : CommandTiming) :
    deactivationDelay t ≤ (pcellInterruptionWindowFdd t).2 := by
  cases t <;> decide

#guard activationDelay true .shortProcessing = 23
#guard activationDelay false .slot = 32
#guard deactivationDelay .normal = 8

end FiveGLean.TS36133
