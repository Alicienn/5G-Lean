/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.UciMuxTimeline

/-! # Tests of the multiplexing timeline -/

namespace FiveGLean.TS38213.UciMux

#guard unit 0 = 140288
#guard tProc1 8 0 0 = 9 * 140288
#guard tMax [3, 9, 2] = 9
#guard proc2Ok 100 10 [20, 90] = true
#guard proc2Ok 99 10 [20, 90] = false
#guard csiD 3 = 4
#guard poolOverlapAllowed false true false false = false

#guard (FiveGLean.TS38213.groupOf true ⟨0, 4, 0, .harq, .f2, true⟩
    [⟨0, 4, 1, .harq, .f2, true⟩, ⟨0, 4, 1, .harq, .f2, true⟩]).length = 1

end FiveGLean.TS38213.UciMux
