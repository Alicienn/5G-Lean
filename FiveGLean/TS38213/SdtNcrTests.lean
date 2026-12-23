/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Sdt
import FiveGLean.TS38213.Ncr

/-!
# Tests for the small data transmission and repeater rules of clauses 19 and 20
-/

namespace FiveGLean.TS38213.Sdt

#guard assocPeriods 8 = some [1, 2, 4, 5, 8, 10, 16, 20, 40, 80]
#guard assocPeriods 2560 = some [1]
#guard assocPeriods 7 = none
#guard assocPeriod [1, 2, 4] 2 1 5 = some 4
#guard assocPeriod [1, 2] 1 1 5 = none
#guard mappedResources 10 4 1 = 8
#guard resourceNumber 2 1 4 = 9
#guard repetitionsValid [true, false] = false
#guard validNoTddOrTdd false false 6 2 [(0, 3)] none
#guard validNoTddOrTdd true false 4 2 [(0, 3)] (some 1) = false
#guard validNoTddOrTdd true true 0 2 [(0, 3)] none

end FiveGLean.TS38213.Sdt

namespace FiveGLean.TS38213.Ncr

#guard dlForwarding .flexible = false
#guard fwdMayTransmit true false false true = false
#guard backhaulRxSource false false = .lowestCoreset
#guard backhaulTxSource false true = .unifiedTci
#guard semiVsPeriodic false true 1 2 = 2
#guard semiVsPeriodic true true 1 2 = 1
#guard staticVsDynamic false 1 2 = 2
#guard latestDynamic [(3, 7), (5, 8), (4, 9)] = some 8
#guard beamsConsistent [2, 2]
#guard macCeSlot 10 1 = 17
#guard resourceSymbols 2 1 3 14 3 = [45, 46, 47]
#guard referenceSlot 4 2 3 2 = 9

end FiveGLean.TS38213.Ncr
