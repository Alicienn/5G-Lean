/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.CsiOnPucch

/-! # Tests of CSI on PUCCH -/

namespace FiveGLean.TS38213.CsiPucch

#guard reported 4 (fun n => n * 10 ≤ 25) = 2
#guard pickResource [10, 20, 30] 15 = 1
#guard pickResource [10, 20, 30] 50 = 2
#guard interlaces 25 20 (some 10) 10 (some 10) = .both
#guard interlaces 45 20 (some 10) 10 (some 10) = .likeResourceSet 20
#guard subband 3 false (fun n => n = 0) (fun n => n ≤ 1) = .part1Only 1
#guard uciBits 2 1 [⟨0, 4, 3, false⟩, ⟨1, 5, 0, false⟩] 11 = 26
#guard qm 2 true = 2

end FiveGLean.TS38213.CsiPucch
