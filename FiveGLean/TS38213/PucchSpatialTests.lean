/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchSpatial

/-! # Tests of the PUCCH spatial setting -/

namespace FiveGLean.TS38213.PucchSpatial

#guard source ⟨false, 0, false, true, false, false, false⟩ = .defaultCoreset
#guard source ⟨false, 2, false, true, false, false, false⟩ = .macSelectedRelationInfo
#guard source ⟨false, 0, false, false, false, false, false⟩ = .unspecified
#guard filters 3 'a' 'b' = ['a', 'b']
#guard applySlot 4 10 = 35
#guard modulationOrder 3 true = 1

end FiveGLean.TS38213.PucchSpatial
