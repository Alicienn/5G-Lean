/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SlotFormatRules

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
