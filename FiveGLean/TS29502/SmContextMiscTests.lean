/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextMisc

/-! Executable checks for miscellaneous SM context procedures. -/

namespace FiveGLean.TS29502

#guard (miscServingAmfRequest "amf-new" true).servingNfId == some "amf-new"
#guard (miscActivationResponse false).upState == some .deactivated
#guard (miscActivationResponse true).upState == some .activating
#guard (miscEpsTo5gsResponse true "t1").n2Information == none
#guard (miscNoEpsForwarding false).status == 403
#guard miscReactivationRelease.release == true
#guard miscDuplicateSessionRelease.cause == some .duplicateSessionId
#guard (miscN9RemovalResponse true).status == 204
#guard (miscBufferedDlResponse false).status == 500
#guard (miscSuspendRequest false "loc" "time").isNone

example : (miscSuspendRequest true "loc" "time").isSome := by decide
example : miscMapEpsBearers [("b1", 5), ("b2", 7)] ["b2", "b1"] = [7, 5] := by decide

end FiveGLean.TS29502
