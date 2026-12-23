/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SpsDeferral

/-! # Tests of SPS HARQ-ACK deferral -/

namespace FiveGLean.TS38213.SpsDefer

#guard defers true ⟨true, false, true⟩ = true
#guard defers true ⟨true, true, true⟩ = false
#guard secondSlot (fun s => if s = 7 then .pusch else .none_) 4 8 = some 7
#guard secondSlot (fun _ => .spsPucch false false true) 4 8 = none
#guard nHarq 3 2 5 1 0 = some 5

end FiveGLean.TS38213.SpsDefer
