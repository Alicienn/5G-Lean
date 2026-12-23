/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Type0PdcchExt

/-!
# Tests for the rules of clause 13
-/

namespace FiveGLean.TS38213.Type0Pdcch

#guard pat23TableFor 240 120 = some .t14
#guard pat23Slot .t14 4 3 10 = (3, 9)
#guard pat23Slot .t14 0 3 10 = (3, 10)
#guard coreset0Scs true 30 120 = 120
#guard coreset0SharedOffset 4 false (secondOffset 10 12) = 6
#guard secondSsb true false 31 100 none 0 0 = some .noInformation
#guard secondSsb false false 15 100 none 2 3 = some (.noneInRange 98 103)
#guard secondSsb true false 24 100 (some 1) 0 0 = some (.nearest 101)
#guard secondSsb false true 12 100 (some 1) 0 0 = some (.nearest 103)
#guard sharedMonitoringSlots (· == 0) (fun i => [i, i + 1]) [0, 1] = [0, 1]
#guard mAllowed 1 1 = false
#guard mayIgnoreGscn false true

end FiveGLean.TS38213.Type0Pdcch
