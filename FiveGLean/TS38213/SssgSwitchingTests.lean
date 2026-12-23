/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SssgSwitching

/-! # Tests of search space set group switching -/

namespace FiveGLean.TS38213.Sssg

#guard nextBoundary 20 25 1 = 56
#guard nextBoundary 20 25 4 = 56
#guard switchTwoBits 2 = .switchTo 2 true true
#guard skipTwoBits [5, 10, 20] 3 = .skip 20
#guard skipStart 27 = 28
#guard timerStep 3 10 false = 2

end FiveGLean.TS38213.Sssg
