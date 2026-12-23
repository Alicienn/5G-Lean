/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PrachOccasions
import FiveGLean.TS38213.Type2Access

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
#guard ssbsOfOccasion 2 1 2 [0, 1, 2, 3] 1 == [2, 3]
#guard ssbsOfOccasion 1 4 8 [0, 1] 5 == [1]
#guard usedOccasions 1 4 2 19 == 16
-- three indexes, two per occasion, three occasions: two complete cycles, the second one
-- starting inside occasion 1
#guard (List.range 3).map (ssbsOfOccasion 2 1 3 [0, 1, 2]) == [[0, 1], [2, 0], [1, 2]]
-- two occasions hold one cycle and one leftover group, which is not mapped
#guard (List.range 2).map (ssbsOfOccasion 2 1 2 [0, 1, 2]) == [[0, 1], [2]]
#guard usedOccasions 2 1 3 2 == 2
#guard occasionOrder 4 2 1 1 3 == 29
#guard maskedPeriod 0 8 3 == true
#guard maskedPeriod 1 8 3 == false
#guard selectOccasion 1 [[10], [12, 14]] == some 14
#guard setStarts 2 8 none == [0, 2, 4, 6]
#guard setStarts 2 8 (some 3) == [0, 3, 6]
#guard orderGapUs 357 0 25 0 0 true == 882
#guard separationSymbols 3 == some 4

end FiveGLean.TS38213

namespace FiveGLean.TS38213

open Type2Access

#guard preamblesPerPo 64 10 == 7
#guard resourceOfPreamble 7 20 == 2
#guard resourceIndex 2 4 3 1 2 1 0 == 13
#guard poFirstRb 2 3 1 2 == 10
#guard msgAConfig none (some 4) == some 4
#guard msgBWindowStart [3, 10, 20] 9 == some 20
#guard successRarK 5 1 == some 8
#guard successRarK 4 0 == none
#guard rivBits 48 == 11
#guard adjustField false 48 == .inl 3
#guard adjustField false 273 == .inr 2
#guard insertZeros 12 2 3 0b110000000001 == 0b110000000000001
#guard nUlHop true 48 == 1
#guard hopOffset 100 2 == some (-25)
#guard msg3Mcs false 13 == (3, 1)
#guard repetitionSlots true (fun _ => false) 5 3 10 == [5, 6, 7]
#guard repetitionSlots false (fun s => s % 2 == 0) 5 3 10 == [6, 8, 10]

end FiveGLean.TS38213
