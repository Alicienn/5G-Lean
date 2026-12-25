/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.UlOverlap

/-!
# TS 38.321 clause 5.4.1: grants that are prioritized whatever overlaps them

A grant in a Random Access Response, addressed to the Temporary C-RNTI or determined for the
MSGA payload is a prioritized uplink grant with no condition on the overlapping grants or
scheduling requests.
-/

namespace FiveGLean.TS38321

/-- With `lch-basedPrioritization`, for a grant whose PUSCH can be transmitted: a grant received
in a Random Access Response, addressed to the Temporary C-RNTI, or determined for the MSGA
payload is considered a prioritized uplink grant, whatever other grants and SR transmissions
overlap it (clause 5.4.1). -/
@[req "REQ-38321-5.4.1-030"]
theorem lchBasedGrantOutcome_raGrant_prioritized (addr : GrantAddr) (gp : Option Nat)
    (others : List OvGrant) (srs : List OvSr)
    (ha : addr = .rar ∨ addr = .tempCRnti ∨ addr = .msgA) :
    ∃ r, lchBasedGrantOutcome true true addr gp others srs = some r ∧ r.prioritized = true := by
  rcases ha with rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩

end FiveGLean.TS38321
