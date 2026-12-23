/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PrachOccasions

/-! Worked examples of the PRACH occasion rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Prach

#guard occasionKind true false false false false == some .first
#guard occasionKind false true true true false == some .second
#guard occasionKind true false false false true == some .second
#guard occasionKind false false false false false == none
#guard gapOf true 15 == some 0
#guard gapOf false 15 == some 2
#guard gapOf false 960 == some 16
#guard validFirst 2 ⟨10, false, false, 7, 6⟩ == true
#guard validFirst 2 ⟨8, false, false, 7, 6⟩ == false
#guard msgAStart 2 64 3 1 == 35
#guard ssbsOfOccasion 2 1 [0, 1, 2, 3] 1 == [2, 3]
#guard ssbsOfOccasion 1 4 [0, 1] 5 == [1]
#guard cycleLength 2 1 4 == 2
#guard usedOccasions 1 4 2 19 == 16
#guard occasionOrder 4 2 1 1 3 == 29
#guard maskedPeriod 0 8 3 == true
#guard maskedPeriod 1 8 3 == false
#guard selectOccasion 1 [[10], [12, 14]] == some 14
#guard setStarts 2 8 none == [0, 2, 4, 6]
#guard setStarts 2 8 (some 3) == [0, 3, 6]
#guard orderGapUs 357 0 25 0 0 true == 882
#guard separationSymbols 3 == some 4

end FiveGLean.TS38213
