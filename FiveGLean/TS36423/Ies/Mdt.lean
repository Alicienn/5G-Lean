/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# MDT Configuration (TS 36.423 clause 9.2.56)

*Measurements to Activate* is a bit map; bit 1 is M1, bit 3 is M3 and so on. The conditions
say which further IEs are present, and when the M1 reporting is ignored.
-/

namespace FiveGLean.TS36423.Ies

/-- The bit number `n`, counted from 1, of *Measurements to Activate*. -/
def bit (m : List Bool) (n : Nat) : Bool := m.getD (n - 1) false

/-- The values of `M1 Reporting Trigger`. -/
inductive M1Trigger where
  | periodic
  | a2EventTriggered
  | a2EventTriggeredPeriodic
  deriving DecidableEq, Repr

/-- The M1 Reporting Trigger is ignored when M1 is not activated. -/
@[req "REQ-36423-9.2.56-001"]
def m1TriggerUsed (measurements : List Bool) (t : M1Trigger) : Option M1Trigger :=
  if bit measurements 1 then some t else none

/-- The first bit of the trigger is considered only when M1 or M6 is activated. -/
@[req "REQ-36423-9.2.56-002"]
def m1FirstBitConsidered (measurements : List Bool) : Bool :=
  bit measurements 1 || bit measurements 6

/-- The A2 event IE is present for M1 with an A2 triggered report. -/
@[req "REQ-36423-9.2.56-003"]
def ifM1A2 (measurements : List Bool) (t : M1Trigger) : Bool :=
  bit measurements 1 && (t == .a2EventTriggered || t == .a2EventTriggeredPeriodic)

/-- The periodic reporting IE is present for a periodic trigger. -/
@[req "REQ-36423-9.2.56-004"]
def ifM1Periodic (t : M1Trigger) : Bool := t == .periodic || t == .a2EventTriggeredPeriodic

/-- The configuration of M3, M4, M5, M6 and M7 is present when the bit of the measurement is
set. -/
@[req "REQ-36423-9.2.56-005" "REQ-36423-9.2.56-006" "REQ-36423-9.2.56-007"
  "REQ-36423-9.2.56-008"]
def ifMeasurementActivated (measurements : List Bool) (n : Nat) : Bool := bit measurements n

/-- The M8 configuration is present when the eighth bit is set. -/
@[req "REQ-36423-9.2.56-009"]
def ifM8 (measurements : List Bool) : Bool := ifMeasurementActivated measurements 8

theorem m1_unused (m : List Bool) (t : M1Trigger) (h : bit m 1 = false) :
    m1TriggerUsed m t = none ∧ ifM1A2 m t = false := by
  simp [m1TriggerUsed, ifM1A2, h]

end FiveGLean.TS36423.Ies
