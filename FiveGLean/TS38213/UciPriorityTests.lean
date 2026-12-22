/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.UciPriority
import FiveGLean.TS38213.PucchMux

/-! Worked examples of the clause 9 priority and PUCCH multiplexing rules of TS 38.213. -/

namespace FiveGLean.TS38213

open Uci PucchMux

/-! ### Priority and overlapping -/

#guard priorityIndex (.configuredGrant none) == 0
#guard priorityIndex (.dci (some 1)) == 1
#guard cancelledSymbols [0, 1, 2, 3, 4, 5] 3 7 == [3, 4, 5]
#guard cancelledSymbols [0, 1] 3 7 == []
#guard n2Halves true 1 == some 11
#guard n2Halves false 6 == some 576
#guard shiftedSlot 10 4 1 0 (some 3) == 20

private def cands : List Candidate :=
  [⟨2, 0, true, false, 0⟩, ⟨1, 7, true, false, 0⟩, ⟨1, 0, true, false, 1⟩]

#guard (choosePusch cands).map (·.start) == some 0
#guard (choosePusch cands).map (·.cell) == some 1
#guard uciSlots [3, 4, 5] [4, 9] == [4]

/-! ### PUCCH format, PRBs and SR bits -/

#guard selectFormat ⟨2, 2, false, false⟩ == some .f0
#guard selectFormat ⟨14, 20, true, false⟩ == some .f4
#guard selectFormat ⟨14, 20, true, true⟩ == some .f3
#guard minPrbs 16 100 8 2 2 35 == 9
#guard minPrbs 4 1000 8 2 2 8 == 4
#guard nextSmooth 7 16 == 8
#guard nextSmooth 11 16 == 12
#guard srBits 1 == 1
#guard srBits 4 == 3
#guard srValue [{ id := 1, positive := true }, { id := 2, positive := true, lrr := true }] == 2
#guard srValue [{ id := 1, positive := false }] == 0
#guard mixedMcs true false == 9
#guard slWins 2 true none (some 5) == false

end FiveGLean.TS38213
