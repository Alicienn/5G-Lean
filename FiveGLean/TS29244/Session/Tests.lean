/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Session.GenEstablishment
import FiveGLean.TS29244.Session.GenEstablishmentResponse
import FiveGLean.TS29244.Session.GenModification
import FiveGLean.TS29244.Session.GenResponses
import FiveGLean.TS29244.Session.GenReport
import FiveGLean.TS29244.Session.Rules

/-!
# Tests of the clause 7.5 session message tables
-/

namespace FiveGLean.TS29244.Session

open FiveGLean.TS29244

/-- No condition holds. -/
private def noCondition : Nat → Bool := fun _ => false

/-- A deletion of a PDR without the PDR ID is rejected, with it accepted. -/
example : removePDRInSessionModificationRequest.table.accepts .n4 noCondition [] = false ∧
    removePDRInSessionModificationRequest.table.accepts .n4 noCondition [56] = true := by decide

/-- A repeated single-instance IE is rejected. -/
example : removePDRInSessionModificationRequest.table.accepts .n4 noCondition [56, 56] = false := by decide

/-- An IE type that no row mentions is ignored. -/
example : removePDRInSessionModificationRequest.table.accepts .n4 noCondition [56, 4000] = true := by decide

/-- Onward update semantics. -/
example : replaceAll 3 (onlyIfChanged 3 3) = 3 ∧ replaceAll 3 (onlyIfChanged 3 7) = 7 := by decide

end FiveGLean.TS29244.Session
