/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SlotFormatRules
import FiveGLean.TS38213.CellDtx

/-! Worked examples of the clause 11.1 rules of TS 38.213. -/

namespace FiveGLean.TS38213

open SlotFormat SlotRules

#guard sfiFormat 0 == some (List.replicate 14 .D)
#guard sfiFormat 10 == some ("FUUUUUUUUUUUUU".toList.map Sym.ofChar)
#guard sfiFormat 56 == none
#guard isSbfd .F 0 27 14 == true
#guard isSbfd .U 0 27 14 == false
#guard repetitionKindsOk false [true, false] == false
#guard repetitionKindsOk true [true, false] == true
#guard cancelFull [20, 21] 18 2 == []
#guard cancelFull [22, 23] 18 2 == [22, 23]
#guard cancelPartial [19, 20, 21] 18 2 == [21]
#guard referenceCell [⟨3, 1, true⟩, ⟨1, 2, true⟩, ⟨0, 1, false⟩] none == some 1
#guard referenceCell [⟨3, 1, true⟩, ⟨1, 2, true⟩, ⟨0, 1, false⟩] (some 1) == some 3
#guard splitPaired 1 0 [10, 11, 12] == ([10, 11], [12])
#guard splitPaired 0 1 [10, 11, 12] == ([10], [11, 12])
#guard expandFormat [.D, .U] 1 == [.D, .D, .U, .U]
#guard ecpFormat ("DDDDDDDDDDFFUU".toList.map Sym.ofChar) ==
  "DDDDDDDDFFFU".toList.map Sym.ofChar

end FiveGLean.TS38213

namespace FiveGLean.TS38213

open CellDtx

#guard applyField ⟨some false, some true⟩ [true, false] == some ⟨some true, some false⟩
#guard applyField ⟨none, some true⟩ [false] == some ⟨none, some false⟩
#guard gapSlots 120 == some 24
#guard applySlot 10 3 0 1 == 26
#guard applySlot 10 6 1 0 == 8
#guard applySlotDrxNtn 10 6 1 0 4 == 12
#guard periodicity 1 1 == some (.burst 0)
#guard ssbStartSlot [2, 18, 34] 10 6 1 1 == some 18

end FiveGLean.TS38213
