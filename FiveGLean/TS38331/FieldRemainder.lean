/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.ListRules
import FiveGLean.TS38331.SmallProcedures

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

/-- During SRS transmission on a PUSCH-less SCell (a serving cell without
PUSCH), the UE may suspend the uplink of the serving cell that
`srs-SwitchFromServCellIndex` indicates, a cell with PUSCH of the same cell
group. -/
@[req "REQ-38331-6.3.2-499" "REQ-38331-6.3.2-500"]
def mayInterrupt (indicated cell : Nat) (hasPusch sameCellGroup srsOngoing srsCellHasPusch : Bool) :
    Bool :=
  indicated == cell && hasPusch && sameCellGroup && srsOngoing && !srsCellHasPusch

#guard mayInterrupt 3 3 true true true false
#guard !mayInterrupt 3 3 true true true true

/-- The SSB indices a bitmap says may be sent: bit `k` (from 1) stands for
index `k - 1`. -/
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

/-- `longBitmap` with shared spectrum channel access in FR2-2: the candidate
SS/PBCH blocks of the SMTC measurement duration that the UE assumes may be
transmitted. Bit `k` (from 1) stands for SS/PBCH block index `k - 1`, the
candidate index modulo `N_SSB^QCL` (TS 38.213 clause 4.1); the others are
assumed not transmitted. -/
@[req "REQ-38331-6.3.2-511"]
def longBitmapMayBeTransmitted (sharedSpectrumChannelAccessInFr22 : Bool)
    (longBitmap : List Bool) (nQcl : Nat)
    (candidateIndexesInSmtcMeasurementDuration : List Nat) : Option (List Nat) :=
  if sharedSpectrumChannelAccessInFr22 then
    some (candidateIndexesInSmtcMeasurementDuration.filter fun candidate =>
      longBitmap[candidate % nQcl]?.getD false)
  else none

/-- `mediumBitmap` with shared spectrum channel access, as `longBitmap`. -/
@[req "REQ-38331-6.3.2-512"]
def mediumBitmapMayBeTransmitted (sharedSpectrumChannelAccess : Bool)
    (mediumBitmap : List Bool) (nQcl : Nat)
    (candidateIndexesInSmtcMeasurementDuration : List Nat) : Option (List Nat) :=
  if sharedSpectrumChannelAccess then
    some (candidateIndexesInSmtcMeasurementDuration.filter fun candidate =>
      mediumBitmap[candidate % nQcl]?.getD false)
  else none

#guard longBitmapMayBeTransmitted true [false, true] 2 [4, 5] = some [5]
#guard mediumBitmapMayBeTransmitted false [false, true] 2 [4, 5] = none

/-- The `dl-UL-TransmissionPeriodicity` that applies: once the `-v1530` field is
signalled, the field without suffix is ignored. -/
@[req "REQ-38331-6.3.2-514"]
def dlUlTransmissionPeriodicity (dlUlTransmissionPeriodicityNoSuffix : Nat)
    (dlUlTransmissionPeriodicityV1530 : Option Nat) : Nat :=
  dlUlTransmissionPeriodicityV1530.getD dlUlTransmissionPeriodicityNoSuffix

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

def perGroupEntries {α β : Type} (combinations : List α) (entries : List β) :
    Option (List (α × Option β)) :=
  ListRules.paired combinations (some entries)

/-- For each CC group there is one entry per entry of `CC-CombinationList`, in
the same order. -/
@[req "REQ-38331-6.3.2-519"]
def ccGroupEntries {α β : Type} (ccCombinationList : List α) (ccGroups : List (List β)) :
    Option (List (List (α × Option β))) :=
  ccGroups.mapM (perGroupEntries ccCombinationList)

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
def adaptiveRaMonitoringValid (connected pagingSearchSpace : Bool) (monitored : List Bool) :
    Bool :=
  !(connected && pagingSearchSpace) || monitored.any fun adaptationOnly => !adaptationOnly

/-- Bits 6 to 8 of the short message are not used in this release: the UE
ignores them. Bits are numbered from 1. -/
@[req "REQ-38331-6.5-003"]
def usedShortMessageBits (received : List Nat) : List Nat :=
  received.filter fun b => decide (b ≤ 5)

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

def presenceUnchanged {α : Type} (established : Bool) (old new : Option α) : Bool :=
  !established || old.isSome == new.isSome

/-- `sl-OutOfOrderDelivery` of `RRCReconfigurationSidelink` keeps its presence
once the sidelink radio bearer is established. -/
@[req "REQ-38331-6.6.2-003"]
def outOfOrderDeliveryPresenceValid {α : Type} (sidelinkRadioBearerEstablished : Bool)
    (oldSlOutOfOrderDelivery newSlOutOfOrderDelivery : Option α) : Bool :=
  presenceUnchanged sidelinkRadioBearerEstablished oldSlOutOfOrderDelivery
    newSlOutOfOrderDelivery

/-- `sl-ResetConfig` asks for full configuration: the sidelink reset
configuration procedure (5.8.9.1.10) clears what the UE holds for the
destination before the rest of the message applies. -/
@[req "REQ-38331-6.6.2-004"]
def resetForFullConfig (reset endToEndU2u : Bool) (d : SmallProc.SidelinkDestination) :
    SmallProc.SidelinkDestination :=
  if reset then SmallProc.sidelinkReset endToEndU2u d else d

/-- Whether the delay that a packet of a QoS flow experiences on the first PC5
hop, between the L2 U2U Relay UE and the L2 U2U Remote UE, respects the split
delay budget of that flow. Each entry holds a `sl-QoS-FlowIdentity` and its
`sl-SplitPacketDelayBudget`, an upper bound in units of 0.5 ms. `none` for a
flow that is not listed. -/
@[req "REQ-38331-6.6.2-008"]
def withinSplitBudget (entries : List (Nat × Nat)) (flow firstHopDelayMicros : Nat) :
    Option Bool :=
  (entries.lookup flow).map fun units => decide (firstHopDelayMicros ≤ units * 500)

#guard withinSplitBudget [(1, 4), (2, 10)] 2 5000 = some true
#guard withinSplitBudget [(1, 4), (2, 10)] 1 2001 = some false
#guard withinSplitBudget [(1, 4)] 3 0 = none

end FiveGLean.TS38331.FieldRest
