/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextMore

/-! Executable examples for TS 29.502 clauses 5.2.2.3.16-5.2.2.3.29. -/

namespace FiveGLean.TS29502

#guard moreSliceRelease.release == true
#guard moreCpOnlyRelease.cause == some MoreCause.cpOnlyNotApplicable
#guard (moreResumeRequest "cell-a" 10 { payload := "path-switch" } [] none).upCnxState == some MoreUpCnxState.activating
#guard (moreN9ForwardRequest "target-dl").dataForwarding == true
#guard (moreHandleResync { contexts := [{ sessionId := 1, restorationPending := true }] } 1).contexts == [{ sessionId := 1, restorationPending := false, resynchronized := true }]

end FiveGLean.TS29502
