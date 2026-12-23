/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Mobility
import FiveGLean.TS38213.OnDemandSib1

/-!
# Tests for the mobility, on demand SIB1 and switching rules of clauses 15 and 21 to 24
-/

namespace FiveGLean.TS38213.Mobility

#guard intraFrequency true = .target
#guard interFrequency false false true = .unexpected
#guard interFrequency false true true = .target
#guard sourceCancellable 20 5 10 2
#guard sourceCancellable 16 5 10 2 = false
#guard prachGap 1 = 2
#guard prachGap 3 = 4
#guard bwpWithin (3, 9) (0, 20)
#guard afterSwitch [1, 2, 3] 2 = [2]
#guard dropServing true true false false false false false
#guard rachlessRv none = 0
#guard usableOccasions [(0, 4), (1, 5), (2, 4)] 4 = [0, 2]

end FiveGLean.TS38213.Mobility

namespace FiveGLean.TS38213.OnDemandSib1

#guard prachAllowed true 24 true
#guard prachAllowed false 11 true = false
#guard sib1Window 10 2 3 12
#guard sib1Window 10 2 3 15 = false
#guard onScell [false, true] 3
#guard pcellBlocked [(false, false), (true, false)]
#guard scellBlocked [(false, true)] = false

end FiveGLean.TS38213.OnDemandSib1
