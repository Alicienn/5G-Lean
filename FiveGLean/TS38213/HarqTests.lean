/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqType1
import FiveGLean.TS38213.HarqType2

/-! Worked examples of the HARQ-ACK codebook rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Type1 Type2

/-! ### Code block groups -/

#guard cbgBits [[true, true], [true, false]] [false, false] == [true, false]
#guard cbgBits [[false], [true]] [true] == [true, true]
#guard tbCheck [true, true] false == [false, false]
#guard twoTbCbg 4 [true] [false, true] ==
  [true, false, false, false, false, true, false, false]

/-! ### Type-1 codebook -/

private def bundled : CellCfg := { twoTb := true, spatialBundling := true }
private def two : CellCfg := { twoTb := true }

#guard fallback [.pdsch10 1 true] == true
#guard fallback [.pdsch10 2 true] == false
#guard fallback [.spsPdsch, .spsPdsch] == true
#guard k1Set [[some 1, some 2, none], [some 2, some 4]] == [1, 2, 4]
#guard mode1Sets [1, 2, 3] [2, 5] == ([2], [1, 3], [5])
#guard k1T 1 0 [4] [⟨0, 0, 14⟩, ⟨1, 0, 14⟩] == [6, 4]
#guard k1T 0 1 [4] [⟨0, 0, 14⟩, ⟨1, 0, 14⟩] == [5, 4]
#guard occasionBits bundled (some { tb1 := true }) == [true]
#guard occasionBits two (some { tb1 := true }) == [true, false]
#guard codebook [(two, [none, some { tb1 := false, tb2 := some true }])] ==
  [false, false, false, true]
#guard nHarq [(two, [none, some { tb1 := true, tb2 := some true }])] == 2
#guard onPusch 0 [.other] == false

/-! ### Grouped codebook and offsets -/

#guard grouped false true [true] [false] [] == [true, false]
#guard grouped true true [false] [true] [] == [true, false]
#guard secondGroup (some true) false 1 (some 2) [true] == [false, false]
#guard betaSource { dci00 := true, dynamic := true } == .firstDynamic
#guard betaEntry 2 3 == some 4
#guard betaEntry 1 2 == none
#guard utoUpdate 0 [true, false] [false, false, true] == [true, false, true]
#guard utoUpdate 1 [false, true] [false, false] == [true, false]

end FiveGLean.TS38213
