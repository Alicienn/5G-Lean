/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.OnDemandSsb
import FiveGLean.TS38213.UplinkTiming

/-! Worked examples of the clause 4 rules of TS 38.213. -/

namespace FiveGLean.TS38213

open CellSearch UplinkTiming OnDemandSsb

#guard candidates .A ⟨2000, false, true⟩ == [2, 8, 16, 22]
#guard candidates .B ⟨3500, false, true⟩ == [4, 8, 16, 20, 32, 36, 44, 48]
#guard candidates .C ⟨2500, false, false⟩ == [2, 8, 16, 22, 30, 36, 44, 50]
#guard lMaxBar .D ⟨28000, false, false⟩ == 64
#guard lMaxBar .E ⟨28000, false, false⟩ == 64
#guard lMax true 20 == 8
#guard candidateIndex 64 5 7 == 61
#guard transmittedGrouped [true, false, true] [false, true] == [8, 10]
#guard windowOk 4 [0, 1, 6, 7] == true
#guard windowOk 4 [0, 4] == false
#guard activationSlot 100 4 1 == 111
#guard taAbsolute 1 3846 == some 1969152
#guard taAbsolute 0 3847 == none
#guard taAdjust 0 10000 30 == some 8976
#guard kSlots 0 3000 == 4
#guard applySlot 10 0 3000 0 0 == 15
#guard stopSlot 10 8 12 [11, 14] == some 11
#guard stopSlot 20 8 12 [11, 14] == some 20

end FiveGLean.TS38213
