/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchHarqRes

/-! # Tests of the HARQ-ACK PUCCH slot and resource -/

namespace FiveGLean.TS38213.PucchHarqRes

#guard ackSlot 10 (timingK none 4) = 14
#guard priRowHigh [1, 2, 3, 4, 5, 6] 1 = some 6
#guard n3x2 true 1 = some 9
#guard n3x2 false 3 = some 40
#guard harqResource (fun _ => none) 2 (fun _ => [7, 8]) (some 1) = some 8
#guard linkedLevel16 2 1 8 16 0 8 = true

end FiveGLean.TS38213.PucchHarqRes
