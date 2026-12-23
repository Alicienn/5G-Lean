/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SearchSpaceParams

/-!
# Tests for the search space set parameters
-/

namespace FiveGLean.TS38213.SsParams

#guard formatsOf .f41And42 = [.f41, .f42]
#guard formatsOf .ncr = [.f28]
#guard ussDciFormatsSl true false true false = [.f00, .f10, .f30]
#guard patternOk .dedicatedType1OrType3OrUss 2 [false, true, true, false]
#guard !patternOk .dedicatedType1OrType3OrUss 2 [true, false, true]
#guard !patternOk .type1Sib1 1 [true, true]
#guard monitoredInGroups 16 0 8 4 [true, false, false, false] 4
#guard !monitoredInGroups 16 0 8 4 [true, false, false, false] 8
#guard lateSpanOk 2 30
#guard !lateSpanOk 3 30
#guard occasionsSeparated 2 [0, 0, 2, 4]
#guard !occasionsSeparated 3 [0, 2]
#guard locationStart 10 (some 2) = 12
#guard nCi false false (some 3) none = 3
#guard nCi false true (some 3) none = 0
#guard mMax false 1 [2, 5, 3] = 5

end FiveGLean.TS38213.SsParams
