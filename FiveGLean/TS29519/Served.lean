/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29519.Server
import FiveGLean.TS29519.PolicyOps
import FiveGLean.TS29519.ApplicationOps
import FiveGLean.TS29519.ExposureOps

/-!
# TS 29.519: the policy, application and exposure data served by the UDR of `Server`

Every method table of TS 29.519 gives a success code for each successful case, so that
`Server.serve_success_listed` applies to all of them.
-/

namespace FiveGLean.TS29519

/-- All the operations of clauses 5.2, 6.2 and 7.2. -/
def allOperations : List Operation :=
  Policy.operations ++ Application.operations ++ Exposure.operations

set_option maxRecDepth 20000 in
/-- Every operation lists the success codes that the server answers with. -/
theorem operations_answerable : ∀ o ∈ allOperations, Server.answerable o = true := by
  decide

end FiveGLean.TS29519
