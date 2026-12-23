/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchCellLimits

/-!
# Tests for the per cell monitoring limits
-/

namespace FiveGLean.TS38213.PdcchCellLimits

#guard cellLimit 44 36 = 36
#guard twoPoolCellLimit 2 44 80 = 80
#guard groupTotal true 2 20 = 40
#guard capVariant 16 ⟨true, true, false⟩ = ⟨16, [15]⟩
#guard countedBwp false 1 2 = 2
#guard countingCell 0 true true (some 3) = some 0
#guard countingCell 0 true false (some 3) = some 3

end FiveGLean.TS38213.PdcchCellLimits
