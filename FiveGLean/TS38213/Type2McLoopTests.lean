/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2McLoop

/-!
# Tests for the loop of DCI format 1_3
-/

namespace FiveGLean.TS38213.Type2McLoop

#guard cellsOfSets [[3, 1], [2]] = [1, 2, 3]
#guard repeatedCell 1 [5, 2] = [(1, 2), (1, 5)]
#guard position 2 4 1 2 1 = 11
#guard codebookSize 2 0 3 1 = 10
#guard nackAt [(1, true)] 1
#guard nHarqMc 1 4 2 [3] [[1, 1]] = 6
#guard vDaiLast [[1], [2, 3], []] = 3
#guard daiOfCount 4 5 = 1
#guard setBits 3 [[true], []] = [true, false, false]

end FiveGLean.TS38213.Type2McLoop
