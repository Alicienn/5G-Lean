/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clauses 6.3.7 and 6.3.8: MBMS and sidelink fields
-/

namespace FiveGLean.TS36331.Fields.Sidelink

open FiveGLean.TS36331.Fields

/-! ## MBSFN area and PMCH (6.3.7) -/

/-- The radio frames given by `mcch-RepetitionPeriod` and `mcch-Offset`. -/
def mcchRadioFrame (period offset sfn : Nat) : Bool := sfn % period == offset

/-- The subframes that may carry MCCH: those of `sf-AllocInfo` in the MCCH radio
frames. -/
@[req "REQ-36331-6.3.7-003" "REQ-36331-6.3.7-004"]
def mayCarryMcch (period offset : Nat) (sfAllocInfo : List Nat) (sfn subframe : Nat) : Bool :=
  mcchRadioFrame period offset sfn && sfAllocInfo.contains subframe

/-- Which MCS applies to a subframe of an MBSFN area. -/
inductive AppliedMcs where
  | signalling
  | data
  deriving Repr, DecidableEq

/-- `signallingMCS` applies to the subframes that may carry MCCH and to the
first subframe of each (P)MCH in its scheduling period; `dataMCS` applies to the
others. -/
@[req "REQ-36331-6.3.7-005" "REQ-36331-6.3.7-007"]
def mcsFor (maybeMcch firstOfMchPeriod : Bool) : AppliedMcs :=
  if maybeMcch || firstOfMchPeriod then .signalling else .data

theorem data_mcs_iff (a b : Bool) : mcsFor a b = .data ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp [mcsFor]

/-- With `subcarrierSpacingMBMS`, `non-MBSFNregionLength` is ignored. -/
@[req "REQ-36331-6.3.7-006"]
def nonMbsfnRegionUsed (spacingPresent : Bool) (length : Nat) : Option Nat :=
  if spacingPresent then none else some length

/-! ## Sidelink communication (6.3.8) -/

/-- The destinations served in one SC period: all of the pending ones with
`multipleTx`, one of them otherwise. -/
@[req "REQ-36331-6.3.8-002" "REQ-36331-6.3.8-003"]
def destinationsInScPeriod (multipleTx : Bool) (pending : List Nat) : List Nat :=
  if multipleTx then pending else pending.take 1

theorem without_multipleTx_at_most_one (p : List Nat) :
    (destinationsInScPeriod false p).length ≤ 1 := by
  simp [destinationsInScPeriod, List.length_take]
  omega

/-- A pool restriction of the resource reservation periods takes the place of
the one of `v2x-ResourceSelectionConfig`. -/
@[req "REQ-36331-6.3.8-005"]
def reservationPeriods (pool : Option (List Nat)) (selectionConfig : List Nat) : List Nat :=
  pool.getD selectionConfig

/-- A sidelink resource pool bound to a zone. -/
structure ZonePool where
  zone : Nat
  pool : Nat
  deriving Repr, DecidableEq

/-- The UE uses the pool configured for its zone. -/
@[req "REQ-36331-6.3.8-007"]
def poolOfZone (pools : List ZonePool) (zone : Nat) : Option ZonePool :=
  pools.find? (·.zone == zone)

theorem poolOfZone_has_zone (l : List ZonePool) (z : Nat) (p : ZonePool)
    (h : poolOfZone l z = some p) : p.zone = z := by
  have := List.find?_some h
  simpa using this

/-- The threshold applied, out of the list of 64, chosen by the priority in the
decoded SCI and the priority in the SCI to be transmitted; `index` is the rule
of TS 36.213. -/
@[req "REQ-36331-6.3.8-009"]
def selectThreshold (thresholds : List Nat) (index : Nat → Nat → Nat)
    (decodedPriority txPriority : Nat) : Option Nat :=
  if thresholds.length == 64 then thresholds[index decodedPriority txPriority]? else none

/-- The frequencies with discovery transmission resources: the original field
and the additions of `discTxInfoInterFreqListAdd`. -/
@[req "REQ-36331-6.3.8-012"]
def discTxFrequencies (original : Option Nat) (added : List Nat) : List Nat :=
  original.toList ++ added

/-- Resources for discovery announcements: a pool to select from, or resources
assigned to this UE. -/
inductive DiscResources where
  | pool (candidates : List Nat)
  | scheduled (assigned : Nat)
  deriving Repr, DecidableEq

/-- Whether the UE may announce on `resource`. -/
@[req "REQ-36331-6.3.8-013" "REQ-36331-6.3.8-014"]
def mayAnnounceOn (config : DiscResources) (resource : Nat) : Bool :=
  match config with
  | .pool c => c.contains resource
  | .scheduled a => resource == a

/-! ## V2X sidelink (6.3.8) -/

/-- The V2X transmission pool: the exceptional one in exceptional conditions. -/
@[req "REQ-36331-6.3.8-019" "REQ-36331-6.3.8-020"]
def v2xTxPool {α : Type} (exceptionalConditions : Bool) (normal exceptional : α) : α :=
  if exceptionalConditions then exceptional else normal

/-- `allowedRetxNumberPSSCH`. -/
inductive AllowedRetx where
  | n0
  | n1
  | both
  deriving Repr, DecidableEq

/-- The numbers of retransmissions the UE may use. -/
@[req "REQ-36331-6.3.8-021"]
def retransmissionChoices : AllowedRetx → List Nat
  | .n0 => [0]
  | .n1 => [1]
  | .both => [0, 1]

@[req "REQ-36331-6.3.8-022"]
def subchannelCountValid (minimum maximum count : Nat) : Bool :=
  minimum ≤ count && count ≤ maximum

/-- The UE may become a synchronisation reference when the RSRP of its reference
cell is below `syncTxThreshIC`. -/
@[req "REQ-36331-6.3.8-031"]
def maySendSlss (rsrp threshold : Int) : Bool := rsrp < threshold

end FiveGLean.TS36331.Fields.Sidelink
