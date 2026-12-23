/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Results of the checks of a replayed capture
-/

namespace FiveGLean.Interop

/-- One check of a capture. -/
structure Check where
  /-- Stable identifier of the rule that is checked, such as `nas.mac`. -/
  rule : String
  /-- The packet of the capture. -/
  packet : Nat
  ok : Bool
  detail : String := ""
  deriving Repr, Inhabited

end FiveGLean.Interop
