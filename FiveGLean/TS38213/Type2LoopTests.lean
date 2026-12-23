/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2Loop

/-!
# Tests for the Type-2 codebook loops
-/

namespace FiveGLean.TS38213.Type2Loop

#guard (run 1 4 [[⟨some ⟨0, none, [true]⟩, false⟩], [⟨none, false⟩],
  [⟨some ⟨1, none, [false]⟩, false⟩]]).positions = [(0, true), (1, false)]
#guard (run 1 4 [[⟨some ⟨0, none, [true]⟩, true⟩]]).positions = []
#guard vTemp2 1 (some 3) = 3
#guard finalVTemp2 false 2 1 3 = 1
#guard bitsPerDai false true = 2
#guard nSps [true, false, true] = 2
#guard pointsToSlot 3 1 4 2 9
#guard needsNHarq 5 1 5

end FiveGLean.TS38213.Type2Loop
