/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PdcchCounting

/-!
# Tests for the counting of PDCCH candidates
-/

namespace FiveGLean.TS38213.PdcchCounting

#guard (counted [⟨0, 0, ⟨[1, 2], 0, 40⟩⟩, ⟨1, 0, ⟨[1, 2], 0, 40⟩⟩, ⟨1, 1, ⟨[3], 0, 40⟩⟩]).map
  (·.index) = [0, 1]
#guard linkedCount false 3 = 3
#guard linkedCount true 1 = 1
#guard laterSpanCount true true 2 true = 1
#guard linkedCoresetsOk true true 1 1
#guard !linkedCoresetsOk true true 1 0
#guard type0Count true true = 2

end FiveGLean.TS38213.PdcchCounting
