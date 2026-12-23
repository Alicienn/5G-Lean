/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.BlindDetection

/-!
# Tests for the blind detection capability
-/

namespace FiveGLean.TS38213.BlindDetection

#guard nCap none 5 = 5
#guard nCap (some 4) 5 = 4
#guard chosen [2, 3] 1 = some 3
#guard capR17 none 2 3 2 = 8
#guard splitOk 2 3 (some 5) 0
#guard !splitOk 4 3 none 6
#guard ueMaxOk 4 2 3 4
#guard !ueMaxOk 2 3 1 3
#guard overCapOk 40 44

end FiveGLean.TS38213.BlindDetection
