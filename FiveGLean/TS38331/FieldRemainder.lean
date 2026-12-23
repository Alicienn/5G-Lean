/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.ListRules

/-!
# TS 38.331 clauses 6.3.2, 6.5 and 6.6.2: remaining field descriptions

Search space switch triggers, SSB bitmaps, the default DC location of uplink
carrier aggregation, the short message and the sidelink RRC fields.
-/

namespace FiveGLean.TS38331.FieldRest

open FiveGLean.Spec

/-! ## Physical layer fields (6.3.2) -/

/-- The entries of the two release lists act as one list. -/
@[req "REQ-38331-6.3.2-494"]
def releaseTriggers (configured release releaseExt : List Nat) : List Nat :=
  configured.filter fun t => !(release ++ releaseExt).contains t

theorem either_list_releases (c r e : List Nat) (t : Nat) (h : t ∈ r ∨ t ∈ e) :
    t ∉ releaseTriggers c r e := by
  unfold releaseTriggers
  rw [List.mem_filter]
  rintro ⟨_, hn⟩
  simp at hn
  cases h with
  | inl h => exact hn.1 h
  | inr h => exact hn.2 h

/-- During the SRS of a PUSCH-less SCell the UE may suspend the uplink of the
indicated serving cell, one with PUSCH of the same cell group. -/
@[req "REQ-38331-6.3.2-499" "REQ-38331-6.3.2-500"]
def mayInterrupt (indicated cell : Nat) (hasPusch sameCellGroup srsOngoing : Bool) : Bool :=
  indicated == cell && hasPusch && sameCellGroup && srsOngoing

/-- The SSB indices a bitmap says may be sent: bit `k` (from 1) stands for
index `k - 1`. -/
@[req "REQ-38331-6.3.2-511" "REQ-38331-6.3.2-512"]
def ssbIndices (bits : List Bool) : List Nat :=
  (bits.mapIdx fun i b => (i, b)).filterMap fun p => if p.2 then some p.1 else none

theorem ssb_index_iff (bits : List Bool) (i : Nat) :
    i ∈ ssbIndices bits ↔ bits[i]? = some true := by
  unfold ssbIndices
  simp only [List.mem_filterMap, List.mem_mapIdx]
  constructor
  · rintro ⟨p, ⟨k, hk, rfl⟩, h⟩
    split at h
    · rename_i hb
      cases h
      simpa [hk] using hb
    · cases h
  · intro h
    obtain ⟨hi, hb⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨(i, true), ⟨i, hi, by rw [hb]⟩, rfl⟩

@[req "REQ-38331-6.3.2-513"]
def taReportTriggersSr (configured reportTriggered : Bool) : Bool := configured && reportTriggered

/-- The later periodicity field replaces the earlier one. -/
@[req "REQ-38331-6.3.2-514"]
def periodicity (base : Nat) (v1530 : Option Nat) : Nat := v1530.getD base

/-! ## Default Tx DC location (6.3.2) -/

structure Carrier where
  /-- Lower edge of the lowest subcarrier and upper edge of the highest. -/
  low : Nat
  high : Nat
  /-- Lowest subcarrier spacing of the carrier. -/
  scs : Nat
  deriving Repr, DecidableEq

/-- The mathematical centre of the UE bandwidth, between the lowest edge of the
component indicated as lowest and the highest edge of the one indicated as
highest; both may be the same component. -/
@[req "REQ-38331-6.3.2-517"]
def centre (lowest highest : Carrier) : Nat := (lowest.low + highest.high) / 2

/-- The carrier that ends below `frequency` and is nearest to it. -/
def nearestLower (carriers : List Carrier) (frequency : Nat) : Option Carrier :=
  (carriers.filter (·.high < frequency)).foldl (fun best c =>
    match best with
    | none => some c
    | some b => if b.high < c.high then some c else some b) none

/-- When the centre falls where no carrier defines a subcarrier grid, the
spacing of the grid that is extended to it: the lowest one of the nearest lower
carrier. -/
@[req "REQ-38331-6.3.2-518"]
def extendedGridScs (carriers : List Carrier) (frequency : Nat) : Option Nat :=
  if carriers.any fun c => decide (c.low ≤ frequency ∧ frequency ≤ c.high) then none
  else (nearestLower carriers frequency).map (·.scs)

/-- With one active uplink carrier and the default location set to it, one DC
location is reported for the intra-band combination. -/
@[req "REQ-38331-6.3.2-516"]
def dcLocations (activeUplinks : Nat) (defaultFromActive : Bool) (locations : List Nat) :
    List Nat :=
  if activeUplinks = 1 && defaultFromActive then locations.take 1 else locations

/-- For each CC group there is one entry per entry of `CC-CombinationList`, in
the same order. -/
@[req "REQ-38331-6.3.2-519"]
def perGroupEntries {α β : Type} (combinations : List α) (entries : List β) :
    Option (List (α × Option β)) :=
  ListRules.paired combinations (some entries)

/-- `bwp-Id` is not reported for a serving cell reported as deactivated. -/
@[req "REQ-38331-6.3.2-520"]
def reportedBwpId (reportedDeactivated : Bool) (bwpId : Nat) : Option Nat :=
  if reportedDeactivated then none else some bwpId

/-- The PCell is never reported as deactivated. -/
@[req "REQ-38331-6.3.2-521"]
def mayReportDeactivated (isPCell : Bool) : Bool := !isPCell

/-- `secondPA-TxDirectCurrent` is absent when either carrier is deactivated. -/
@[req "REQ-38331-6.3.2-522"]
def secondPaAllowed (firstDeactivated secondDeactivated : Bool) : Bool :=
  !firstDeactivated && !secondDeactivated

/-! ## The short message (6.5) -/

/-- A connected UE with a paging search space on the active BWP looks for
`adaptiveRAResources` in at least one paging occasion per modification period,
occasions only for UEs that support paging adaptation not counting. `monitored`
says for each monitored occasion whether it is of that kind. -/
@[req "REQ-38331-6.5-002"]
def adaptiveRaMonitoringValid (connected pagingSearchSpace : Bool) (monitored : List Bool) :
    Bool :=
  !(connected && pagingSearchSpace) || monitored.any fun adaptationOnly => !adaptationOnly

/-- Bits 6 to 8 of the short message are not used in this release: the UE
ignores them. Bits are numbered from 1. -/
@[req "REQ-38331-6.5-003"]
def usedBits (received : List Nat) : List Nat := received.filter fun b => decide (b ≤ 5)

/-! ## Sidelink RRC fields (6.6.2) -/

/-- A requested SIB type: a SIB, or one of `sibNotReq11` to `sibNotReq1`. -/
inductive RequestedSib where
  | sib (number : Nat)
  | notRequested (number : Nat)
  deriving Repr, DecidableEq

/-- A relay ignores the values `sibNotReq11` to `sibNotReq1`: they request no
SIB. -/
@[req "REQ-38331-6.6.2-001"]
def requestedSibs (values : List RequestedSib) : List Nat :=
  values.filterMap fun
    | .sib n => some n
    | .notRequested _ => none

#guard requestedSibs [.sib 14, .notRequested 3, .sib 2] = [14, 2]

/-- The later logical channel identity replaces the earlier one. -/
@[req "REQ-38331-6.6.2-002"]
def logicalChannel (r16 : Nat) (v1800 : Option Nat) : Nat := v1800.getD r16

@[req "REQ-38331-6.6.2-003"]
def presenceUnchanged {α : Type} (established : Bool) (old new : Option α) : Bool :=
  !established || old.isSome == new.isSome

/-- With full configuration, the new sidelink configuration replaces the
stored one instead of changing it. -/
@[req "REQ-38331-6.6.2-004"]
def applySidelink (full : Bool) (stored new : List (Nat × Nat)) : List (Nat × Nat) :=
  if full then new else new ++ stored.filter fun s => !new.any (·.1 == s.1)

theorem full_config_forgets (s n : List (Nat × Nat)) : applySidelink true s n = n := rfl

/-- The split delay budget of the first hop: an upper bound of the delay of
each listed QoS flow. Each entry holds a `sl-QoS-FlowIdentity` and its own
`sl-SplitPacketDelayBudget` in units of 0.5 ms; the result is in microseconds. -/
@[req "REQ-38331-6.6.2-008"]
def splitBudgetMicros (entries : List (Nat × Nat)) : List (Nat × Nat) :=
  entries.map fun (flow, units) => (flow, units * 500)

end FiveGLean.TS38331.FieldRest
