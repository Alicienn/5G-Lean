/-
Copyright (c) 2026 FiveGLean contributors. All rights reserved.
-/
import FiveGLean.TS38133.ConditionalHandover

/-!
# Conditional handover test cases of annex A, derived from clause 6.1.4

The command is processed before the time period in which the event happens, so the delay counted
from the beginning of that period holds every term of `D_CHO` except `T_RRC`.
-/

namespace FiveGLean.TS38133.AnnexA

open FiveGLean.TS38133.ConditionalHandover

/-- `D_CHO` counted from the event period: the RRC delay has already elapsed. -/
def choLimitAfterCommand (tEvent tMeasure tExec tInterrupt : Nat) : Nat :=
  dCho 0 tEvent tMeasure tExec tInterrupt

/-- Adding the RRC delay gives back `D_CHO`. -/
theorem dCho_eq_rrc_add (r e m x i : Nat) : dCho r e m x i = r + choLimitAfterCommand e m x i := by
  unfold choLimitAfterCommand dCho; omega

/-- Event-based and distance-based tests: `T_measure` 800 ms, execution 10 ms and the same
frequency range interruption bound with association period 10 ms and SMTC 20 ms. -/
@[req "REQ-38133-A.14.2.1.3.3-001" "REQ-38133-A.19.2.2.1.3-001"]
theorem choTest_limit :
    choLimitAfterCommand 0 800 10 (choInterruptMax false 10 20) = 872 := by decide

/-- A.19.2.2.1 sends the command more than `T_RRC` (10 ms) before the period starts. -/
@[req "REQ-38133-A.19.2.2.1.2-002"]
theorem command_processed_before_period (sentBefore : Nat) (h : 10 < sentBefore) :
    dCho 10 0 800 10 (choInterruptMax false 10 20) - min sentBefore 10 = 872 := by
  have e : choInterruptMax false 10 20 = 62 := by decide
  rw [e, Nat.min_eq_right (by omega)]; rfl

end FiveGLean.TS38133.AnnexA
