/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.RedCap

/-!
# Tests for the reduced capability and half-duplex rules of clause 17
-/

namespace FiveGLean.TS38213.RedCap

#guard initialUlBwp 100 (some 50) 51 = some 50
#guard initialUlBwp 100 none 51 = none
#guard cyclicShiftIndex 13 6 = 1
#guard pucchPrb true 51 2 0 13 6 = 4
#guard pucchPrb false 51 2 0 13 6 = 46
#guard monitoringRequired false true = false
#guard maxPrbs 1 = some 12
#guard msg3Gap 0 1000 500 = 3000
#guard prachReady 1 1000 = 2250
#guard pucchGap 0 1000 = 2500
#guard dynamicCollision .puschOrPucch false false false = .receive
#guard dynamicCollision .srs false false true = .transmit
#guard dynamicCollision .puschOrPucch true true true = .either
#guard dynamicCollision .prach false true true = .either
#guard semiStaticCollision true false true = some .transmit
#guard semiStaticCollision false false false = some .receive
#guard semiStaticCollision false false true = none
#guard srsKept [3, 8, 12] 2 4 = [3]
#guard ulClearOfSsb 10 12 14 17 1 1

end FiveGLean.TS38213.RedCap
