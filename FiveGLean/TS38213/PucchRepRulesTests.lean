/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PucchRepRules

/-! # Tests of the repeated PUCCH rules -/

namespace FiveGLean.TS38213.PucchRepRules

#guard slotFits (fun _ => .uplink) (fun _ => false) 2 4 = true
#guard slotFits (fun i => if i = 3 then .sbfd else .uplink) (fun _ => false) 2 4 = false
#guard choose ⟨.csiLow, 0, 0, 4⟩ [⟨.harq, 2, 0, 4⟩, ⟨.sr, 0, 0, 4⟩] = ⟨.harq, 2, 0, 4⟩
#guard choose ⟨.harq, 3, 0, 4⟩ [⟨.harq, 1, 0, 4⟩] = ⟨.harq, 1, 0, 4⟩
#guard puschSent 2 true true = false

end FiveGLean.TS38213.PucchRepRules
