/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type2SubCodebooks

/-!
# Tests for the Type-2 HARQ-ACK sub-codebooks
-/

namespace FiveGLean.TS38213.Type2Sub

-- The counter DAI orders by occasion, then serving cell, then PDSCH start time.
#guard before ⟨5, 3, 0⟩ ⟨0, 0, 1⟩
#guard before ⟨9, 0, 0⟩ ⟨0, 1, 0⟩
#guard before ⟨1, 2, 0⟩ ⟨4, 2, 0⟩
#guard multiCellPair 0 1 [3, 1, 2] = some ⟨0, 1, 1⟩
#guard multiCellPair 0 1 [] = none

-- Two DCI formats detected, the counter DAI of the last one is 3: one was missed.
#guard nHarq 4 1 3 [2] [1, 1] = 3
#guard nHarq 4 2 3 [2] [2, 2] = 6
-- The counter wraps modulo `T_D`: five DCI formats with a last value of 1.
#guard nHarq 4 1 1 [5] [5] = 5

#guard parameters 2 true false = (4, 2)
#guard parameters 1 true true = (2, 1)
#guard vLast 1 (some 3) (some 4) = 3
#guard vLast 2 (some 3) (some 4) = 4
#guard vLast 2 (some 3) none = 3
#guard vLast 2 none none = 0

-- A TBG whose PDSCHs all overlap uplink symbols is NACK.
#guard groupBit [(true, true)] = false
#guard groupBit [(true, false), (false, true)] = true
#guard groupBit [(false, true), (false, false)] = false
#guard multiPdschBits 4 [(false, true), (true, true)] = [true, false, false, false]
#guard groupBits 3 [[(false, true)]] = [true, false, false]
#guard splitCells [0, 1, 2] (fun c => c == 1) = ([0, 2], [1])
#guard perSubcodebook [(false, 1), (true, 2), (false, 3)] false = [1, 3]

end FiveGLean.TS38213.Type2Sub
