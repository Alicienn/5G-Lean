/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Atsss
import FiveGLean.TS29512.ConditionedRules
import FiveGLean.TS29512.MissionRules
import FiveGLean.TS29512.ServiceRules

/-! Executable checks of the PCC rule provisioning. -/

namespace FiveGLean.TS29512

#guard conditionedState 5 { condId := "c", activationTime := some 10 } == .inactive
#guard conditionedState 15
  { condId := "c", activationTime := some 10, deactivationTime := some 20 } == .active
#guard conditionError 0
  { condId := "c", activationTime := some 1, deactivationTime := some 1 } ==
  some "INCORRECT_COND_DATA"
#guard flowGbr ["ResShare"]
  [{ sharingKeyUl := some "k", gbrUl := 5 }, { sharingKeyUl := some "k", gbrUl := 7 }] == (7, 0)
#guard applyMap (fun _ => some 1) [("a", none)] "a" == none
#guard smfDetectionCheck (fun _ => true) true none (some true) "app" ==
  some "MUTE_CHG_NOT_ALLOWED"
#guard preemption true true (fun _ => none)
  { pccRuleId := "n", fiveQi := 1, arp := ⟨1, true, false⟩ }
  [{ pccRuleId := "o", fiveQi := 1, arp := ⟨5, false, true⟩, sharing := true }] ==
  .removeAndRetry "o"

end FiveGLean.TS29512
