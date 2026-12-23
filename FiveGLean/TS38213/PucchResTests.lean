/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchRes

/-! # Tests of the PUCCH resource rules -/

namespace FiveGLean.TS38213.PucchRes

#guard commonHops 0 2 0 52 0 1 = (0, 51)
#guard commonHops 8 2 0 52 0 1 = (51, 0)
#guard commonHops 3 2 0 52 2 1 = (3, 48)
#guard interlaceIndex 1 7 4 10 = 2
#guard firstSymbolOverride 0 10 0 12 = 9
#guard firstSymbolOverride 1 14 0 12 = 12
#guard commonOcc true 7 12 = 1
#guard commonOcc false 7 12 = 0
#guard spsEntry (some 100) none 101 = 2
#guard spsEntry none none 1706 = 1
#guard useLevel16 2 1 ⟨0, 8, 0⟩ ⟨0, 8, 0⟩ ⟨0, 16, 1⟩ ⟨16, 16, 1⟩ true = true

end FiveGLean.TS38213.PucchRes
