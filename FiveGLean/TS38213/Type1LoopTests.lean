/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type1Loop

/-!
# Tests for the bit loop of the Type-1 codebook
-/

namespace FiveGLean.TS38213.Type1Loop

#guard bundledTwoTb true [⟨true, true, false⟩, ⟨true, false, false⟩, ⟨false, false, true⟩]
  = [true, false]
#guard bundledSpatial true [⟨true, true, false⟩] = [true]
#guard bundledOneTb false [⟨true, true, false⟩] = [false]
#guard cbgOccasion true 2 [true] [false, true] = [true, false, false, true]
#guard occasionCount [0, 1] [1, 2] = 3

end FiveGLean.TS38213.Type1Loop
