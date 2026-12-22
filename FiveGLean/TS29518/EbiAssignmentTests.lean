/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.EbiAssignment

/-! # Tests of the EBI Assignment model -/

namespace FiveGLean.TS29518.Ebi.Tests

open FiveGLean.TS29518.Ebi

private def pool : List Nat := [5, 6]
private def full : List Assigned := [⟨1, 5, 9⟩, ⟨2, 6, 2⟩]

-- No identity is free: the ARP is reported as failed.
#guard (step pool full { psi := 1, arps := [3] }).2.failed == [3]
-- A release is handled before the assignment, so the identity is reused.
#guard (step pool full { psi := 1, arps := [3], released := [5] }).2.assigned == [(5, 3)]
-- A session cannot release the identity of another session.
#guard (step pool full { psi := 1, arps := [], released := [6] }).2.released == []
-- The highest priority ARP is served first.
#guard (step [5] [] { psi := 1, arps := [8, 1] }).2.assigned == [(5, 1)]
#guard (revoke true 5 full).2 == [5]

end FiveGLean.TS29518.Ebi.Tests
