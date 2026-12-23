/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.BetaTables

/-! # Tests of the offset tables -/

namespace FiveGLean.TS38213.BetaTables

#guard source (some 3) 5 = 3
#guard offsetSet true 1 0 = .cross1
#guard offsetSet false 1 0 = .same
#guard ueiriIndex 12 1 2 = 2
#guard kindAllowed false .cgUci = false

end FiveGLean.TS38213.BetaTables
