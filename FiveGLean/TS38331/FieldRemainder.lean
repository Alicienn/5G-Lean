/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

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
indicated PUSCH cell of the same cell group. -/
@[req "REQ-38331-6.3.2-499" "REQ-38331-6.3.2-500"]
def mayInterrupt (indicated cell : Nat) (sameCellGroup srsOngoing : Bool) : Bool :=
  indicated == cell && sameCellGroup && srsOngoing

/-- An SRS-RSRP measurement resource is one of the SRS resources. -/
@[req "REQ-38331-6.3.2-510"]
def srsRsrpResource (resources : List Nat) (id : Nat) : Option Nat :=
  resources.find? (· == id)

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

/-- The mathematical centre of the UE bandwidth, between the lowest and the
highest frequency components. -/
@[req "REQ-38331-6.3.2-517"]
def centre (carriers : List Carrier) : Nat :=
  ((carriers.map (·.low)).min?.getD 0 + (carriers.map (·.high)).max?.getD 0) / 2

/-- The centre rounded down to the grid of the given spacing, which is that of
the nearest lower carrier if the centre falls between carriers. -/
@[req "REQ-38331-6.3.2-518"]
def onGrid (carriers : List Carrier) (frequency : Nat) : Nat :=
  let below := carriers.filter (·.low ≤ frequency)
  let scs := (below.getLast?.map (·.scs)).getD 1
  frequency / scs * scs

theorem grid_not_above (cs : List Carrier) (f : Nat) : onGrid cs f ≤ f := Nat.div_mul_le_self _ _

/-- With one active uplink carrier and the default location set to it, one DC
location is reported for the intra-band combination. -/
@[req "REQ-38331-6.3.2-516"]
def dcLocations (activeUplinks : Nat) (defaultFromActive : Bool) (locations : List Nat) :
    List Nat :=
  if activeUplinks = 1 && defaultFromActive then locations.take 1 else locations

@[req "REQ-38331-6.3.2-519"]
def perGroupValid {α β : Type} (combinations : List α) (entries : List β) : Bool :=
  entries.length == combinations.length

/-- A deactivated cell is not reported as such twice, the PCell is never
deactivated, and the two carrier entry is absent if either carrier is
deactivated. -/
@[req "REQ-38331-6.3.2-520" "REQ-38331-6.3.2-521"]
def mayReportDeactivated (isPCell reportedDeactivated : Bool) : Bool :=
  !isPCell && !reportedDeactivated

@[req "REQ-38331-6.3.2-522"]
def twoCarrierPresent (firstDeactivated secondDeactivated : Bool) : Bool :=
  !firstDeactivated && !secondDeactivated

/-! ## The short message (6.5) -/

@[req "REQ-38331-6.5-001"]
def mayStopMonitoringPaging (bit : Bool) : Bool := bit

/-- A connected UE that supports paging adaptation or not watches for the
indication at least once per modification period, in the occasions it may
monitor. -/
@[req "REQ-38331-6.5-002"]
def watchesAdaptiveRa (connected adaptationOnlyOccasion supportsAdaptation : Bool) : Bool :=
  connected && (!adaptationOnlyOccasion || supportsAdaptation)

/-- Bits not used in this release are ignored. -/
@[req "REQ-38331-6.5-003"]
def usedBits (bits used : List Nat) : List Nat := bits.filter used.contains

/-! ## Sidelink RRC fields (6.6.2) -/

/-- A relay ignores the spare SIB request values: no SIB is requested. -/
@[req "REQ-38331-6.6.2-001"]
def requestedSibs (values : List (Option Nat)) : List Nat := values.filterMap id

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

/-- A field the UE does not send, and ignores when it receives it. -/
@[req "REQ-38331-6.6.2-005" "REQ-38331-6.6.2-006"]
def withoutReserved {α : Type} (_received : Option α) : Option α := none

@[req "REQ-38331-6.6.2-007"]
def drxAssistance (preference : Option (List Nat)) : List Nat := preference.getD []

/-- The split delay budget of the first hop bounds the delay of the listed
flows, in units of 0.5 ms. -/
@[req "REQ-38331-6.6.2-008"]
def splitBudgetMicros (units : Nat) (flows : List Nat) : List (Nat × Nat) :=
  flows.map (·, units * 500)

end FiveGLean.TS38331.FieldRest
