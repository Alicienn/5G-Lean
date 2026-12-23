/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# The change-of-node rule

TS 38.331 clause 11.2.3.
-/

namespace FiveGLean.TS38331.MbsAndSi

open FiveGLean.Spec

/-- Candidate cell lists may be left out when no node changes. -/
@[req "REQ-38331-11.2.3-006"]
def mayOmitCandidateCells (changeOfNode : Bool) : Bool := !changeOfNode

end FiveGLean.TS38331.MbsAndSi
