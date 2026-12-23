/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type1Inputs

/-!
# Tests for the inputs of the Type-1 codebook
-/

namespace FiveGLean.TS38213.Type1In

#guard k1Union [4, 5] none = [4, 5, 1, 2, 3, 6, 7, 8]
#guard k1Format41 true none [3] = defaultK1
#guard referenceRow false 2 2 8 = some 4
#guard referenceRow true 2 4 8 = none
#guard secondSet [(3, true), (1, false), (2, true)] = [2, 3]
#guard deltaK0 [0, 1, 2] = [2, 1, 0]
#guard releaseLocation [3, 1] = some 1
#guard codeWords false false 1 2 = 2

end FiveGLean.TS38213.Type1In
