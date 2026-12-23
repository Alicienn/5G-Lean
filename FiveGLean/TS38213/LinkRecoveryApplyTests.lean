/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.LinkRecoveryApply

/-!
# Tests for the beams after a link recovery
-/

namespace FiveGLean.TS38213.Recovery

#guard applicationSymbol [10, 14] = some 42
#guard applicationMu 1 [0, 2] = 0
#guard pcellBeams ⟨1, 2, 3⟩ 7 8 100 42 = ⟨7, 8, 7⟩
#guard pcellBeams ⟨1, 2, 3⟩ 7 8 10 42 = ⟨1, 2, 3⟩
#guard scellBeams ⟨1, 2, 3⟩ (some 5) 42 42 = ⟨5, 5, 5⟩
#guard trpRxBeam false (some 1) none (some 3) = some 3
#guard pucchAfterRecovery 4 = ⟨0, 4, 0⟩
#guard smallestControlId [3, 1, 2] = some 1
#guard p0AlphaSet 1 (some 2) true = 2
#guard pucchScellUsesNewBeam false true true

end FiveGLean.TS38213.Recovery
