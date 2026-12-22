/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateOther
import FiveGLean.TS29512.UpdateQosMon
import FiveGLean.TS29512.UpdateTsc

/-! Executable checks of the UpdateNotify models. -/

namespace FiveGLean.TS29512

private def v : SmfValidation :=
  { pccFailure := fun r => if r.pccRuleId == "bad" then
      some { failureCode := "UNK_RULE_ID" } else none }

private def note (l : List String) : SmPolicyNotification :=
  { resourceUri := "u", pccRules := l.map fun i => .provision { pccRuleId := i } }

#guard (smfUpdateNotify v [] {} (note ["a"])).2 == .noContent
#guard (smfUpdateNotify v [] {} (note ["a", "bad"])).2.status == 200
#guard (smfUpdateNotify v [] {} (note ["a", "bad"])).1.pccRules.map (·.pccRuleId) == ["a"]
#guard (smfUpdateNotify v [] {} (note ["bad"])).2.status == 400
#guard (smfUpdateNotify v [] { collidingProcedure := true } (note ["a"])).2
  == .pendingTransaction
#guard healthAnswer .unknown == (404, "POLICY_CONTEXT_NOT_FOUND")
#guard tscaiSurvival { offset := 0, rateRatio := some (2, 1) }
  { periodicity := some 10, surTimeInNumMsg := some 3 } == some 60
#guard removalProcedure ["a", "b"] ["a"] == some .modify
#guard removalProcedure ["a"] ["a"] == some .terminate

end FiveGLean.TS29512
