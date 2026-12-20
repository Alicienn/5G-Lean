/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextUpdate

/-! Executable checks for Update SM Context activation, deactivation, and lookup. -/

namespace FiveGLean.TS29502

/-- A single active test context. -/
def updTestState : UpdState :=
  { context := some { id := 7, upState := .deactivated } }

#guard (UpdGeneral updTestState { contextId := 9, action := .general }).2.status == .notFound404
#guard ((UpdDeactivate updTestState 7).1.findContext 7).map UpdContext.upState == some .deactivated
#guard ((UpdDeactivate updTestState 7).1.findContext 7).map UpdContext.n3Endpoint == some none
#guard ((UpdCompleteActivation updTestState 7 11).1.findContext 7).map UpdContext.upState == some .activated
#guard ((UpdCompleteActivation updTestState 7 11).1.findContext 7).map UpdContext.n3Endpoint == some (some 11)
#guard (UpdSwitchPath updTestState 7 12).2.n2Endpoint == some 12

end FiveGLean.TS29502
