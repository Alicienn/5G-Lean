/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.UE

/-!
# Clause 8: what every UE has to be able to handle

The limits are guaranteed minima: a configuration that stays within them must be accepted by any
UE. The last section links the number of DRBs to the radio bearer procedure of TS 38.331.
-/

namespace FiveGLean.TS38306

/-- Number of DRBs a UE supports: 8 for (e)RedCap UEs, 16 otherwise. -/
@[req "REQ-38306-8-001" "REQ-38306-8-002"]
def maxDrbs (redCap : Bool) : Nat := if redCap then 8 else 16

/-- Radio bearers counted against `maxDrbs`. -/
structure RadioBearerCount where
  /-- Data radio bearers. -/
  drbs : Nat
  /-- Multicast MRBs with one RLC entity. -/
  mrbOneRlc : Nat := 0
  /-- Multicast MRBs with two RLC entities, each counted as two (NOTE 4). -/
  mrbTwoRlc : Nat := 0
  deriving DecidableEq, Repr

/-- The number of radio bearers, as counted by NOTE 4. -/
def RadioBearerCount.count (c : RadioBearerCount) : Nat :=
  c.drbs + c.mrbOneRlc + 2 * c.mrbTwoRlc

/-- Within the DRB limit of the UE. -/
def RadioBearerCount.Ok (redCap : Bool) (c : RadioBearerCount) : Prop :=
  c.count ≤ maxDrbs redCap

/-- At most 8 DRBs with PDCP duplication and an RLC entity in the same MAC entity (NOTE 1). -/
def maxDuplicationDrbsPerMacEntity : Nat := 8

/-- Neighbour cells stored per `MeasObjectNR`, excluding the exclude-list cells. -/
@[req "REQ-38306-8-003"]
def minCellsPerMeasObjectNr : Nat := 32

/-- Exclude-list PCI ranges stored per `MeasObjectNR`. -/
@[req "REQ-38306-8-004"]
def minExcludedRangesPerMeasObjectNr : Nat := 8

/-- Exclude-list cells stored per `MeasObjectEUTRA`. -/
@[req "REQ-38306-8-005"]
def minExcludedCellsPerMeasObjectEutra : Nat := 32

/-- Neighbour cells stored per `MeasObjectEUTRA`. -/
@[req "REQ-38306-8-006"]
def minCellsPerMeasObjectEutra : Nat := 32

/-- Neighbour cells stored per `MeasObjectUTRA-FDD`. -/
@[req "REQ-38306-8-009"]
def minCellsPerMeasObjectUtraFdd : Nat := 32

/-- Neighbour cells stored in total over all measurement objects. -/
@[req "REQ-38306-8-007"]
def minCellTotal : Nat := 256

/-- A cell measured on both SSB and CSI-RS counts as two cells in the total. -/
@[req "REQ-38306-8-007"]
def cellWeight (ssb csiRs : Bool) : Nat := if ssb && csiRs then 2 else 1

/-- Frequencies for which the UE stores a deprioritisation request. -/
@[req "REQ-38306-8-008"]
def maxDeprioritisedFreqs : Nat := 8

/-- With CGI reporting, the reported cell counts against the per object limit, so one neighbour
fewer can be configured (NOTE 2). -/
def maxNeighboursWithCgi (perObject : Nat) : Nat := perObject - 1

/-- A UE that is not (e)RedCap accepts every radio bearer count a (e)RedCap UE accepts. -/
theorem redCap_drbs_le (c : RadioBearerCount) (h : c.Ok true) : c.Ok false :=
  Nat.le_trans h (by decide)

/-! ## DRBs added by the radio bearer configuration of TS 38.331 -/

open FiveGLean.TS38331

/-- The bearers of the UE are within the DRB limit. -/
def BearersWithinCapability (redCap : Bool) (b : Bearers) : Prop :=
  b.drbs.length ≤ maxDrbs redCap

/-- Applying a radio bearer configuration adds at most the DRBs of `drb-ToAddModList`. -/
theorem bearers_apply_length_le (b : Bearers) (c : RadioBearerConfig) :
    (b.apply c).drbs.length ≤ b.drbs.length + c.drbToAdd.length := by
  have hdups : ∀ l : List DrbId, l.eraseDups.length ≤ l.length := by
    intro l
    induction h : l.length using Nat.strongRecOn generalizing l with
    | _ n ih =>
      cases l with
      | nil => simp
      | cons x xs =>
        rw [List.eraseDups_cons, List.length_cons]
        have hlt : (xs.filter (fun y => !y == x)).length ≤ xs.length := List.length_filter_le _ _
        have := ih (xs.filter (fun y => !y == x)).length
          (by simp only [List.length_cons] at h; omega) _ rfl
        simp only [List.length_cons] at h
        omega
  simp only [Bearers.apply, List.length_append]
  refine Nat.add_le_add (List.length_filter_le _ _) (Nat.le_trans (hdups _) ?_)
  exact List.length_filter_le _ _

/-- A network that only adds DRBs while the total stays within the UE capability keeps the UE
within it. The `DRB-Identity` range of TS 38.331 (32 values) alone does not guarantee this. -/
theorem bearers_apply_within (redCap : Bool) (b : Bearers) (c : RadioBearerConfig)
    (h : b.drbs.length + c.drbToAdd.length ≤ maxDrbs redCap) :
    BearersWithinCapability redCap (b.apply c) :=
  Nat.le_trans (bearers_apply_length_le b c) h

#guard maxDrbs true == 8 && maxDrbs false == 16
#guard ({ drbs := 6, mrbTwoRlc := 2 } : RadioBearerCount).count == 10

end FiveGLean.TS38306
