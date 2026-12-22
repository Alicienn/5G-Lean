/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.133 clause 8.2.2: number of reporting criteria

The total number of reporting criteria (event, periodic, logged, no-reporting) that the UE
need not exceed, over E-UTRA intra-frequency, inter-frequency and per inter-RAT categories.
-/

namespace FiveGLean.TS36133

open FiveGLean.Spec

/-- Secondary carriers configured besides the PCell. -/
structure ServingConfig where
  /-- Configured SCell carrier frequencies (0 to 6). -/
  scells : Nat
  /-- A PSCell carrier frequency is configured (E-UTRA dual connectivity). -/
  pscell : Bool
  deriving Repr, DecidableEq

/-- Total for a UE without a PSCell: 26 with no SCell, then 9 per SCell up to 80 with six. -/
@[req "REQ-36133-8.2.2-003" "REQ-36133-8.2.2-004" "REQ-36133-8.2.2-005" "REQ-36133-8.2.2-006"]
def baseCriteria (scells : Nat) : Option Nat :=
  if scells ≤ 6 then some (26 + 9 * scells) else none

/-- Total for a UE with a PSCell: 35 alone, 44 with one SCell; no other case is listed. -/
@[req "REQ-36133-8.2.2-009" "REQ-36133-8.2.2-010"]
def pscellCriteria (scells : Nat) : Option Nat :=
  if scells ≤ 1 then some (35 + 9 * scells) else none

/-- Total of reporting criteria for a configuration. -/
def totalCriteria (c : ServingConfig) : Option Nat :=
  if c.pscell then pscellCriteria c.scells else baseCriteria c.scells

/-- Total for a UE supporting increased carrier monitoring (beyond 3 carriers). -/
def totalCriteriaIncMon (c : ServingConfig) : Option Nat :=
  if c.pscell then (if c.scells ≤ 1 then some (48 + 9 * c.scells) else none)
  else if c.scells ≤ 6 then some (39 + 9 * c.scells) else none

/-- Such a UE supports up to 20 inter-frequency criteria (instead of the 10 of
Table 8.2.2-1). -/
@[req "REQ-36133-8.2.2-011"]
def incMonInterFrequencyCriteria : Nat := 20

/-! ## Properties -/

/-- Incremental carrier monitoring always raises the total by exactly 13. -/
theorem incMon_adds_thirteen (c : ServingConfig) (n : Nat) (h : totalCriteria c = some n) :
    totalCriteriaIncMon c = some (n + 13) := by
  obtain ⟨s, p⟩ := c
  cases p <;>
    simp [totalCriteria, totalCriteriaIncMon, baseCriteria, pscellCriteria] at h ⊢ <;>
    omega

/-- A PSCell counts like one SCell. -/
theorem pscell_like_scell (n : Nat) (h : n ≤ 1) : pscellCriteria n = baseCriteria (n + 1) := by
  unfold pscellCriteria baseCriteria
  have h' : n + 1 ≤ 6 := by omega
  simp [h, h']; omega

#guard totalCriteria ⟨6, false⟩ = some 80
#guard totalCriteria ⟨1, true⟩ = some 44
#guard totalCriteriaIncMon ⟨0, false⟩ = some 39
#guard totalCriteriaIncMon ⟨6, false⟩ = some 93

end FiveGLean.TS36133
