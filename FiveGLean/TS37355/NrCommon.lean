/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Common

/-!
# TS 37.355 clause 6.4.3: common NR positioning elements

DL-PRS assistance data, TRP identification, integrity bounds, on demand DL-PRS requests and
UE capability consistency. The integrity bounds multiply the standard deviation by the size of
`normInv(IRallocation / 2)` (see AMB-3735503).
-/

namespace FiveGLean.TS37355.NrCommon

open FiveGLean.Spec

/-! ## Using DL-PRS assistance data -/

/-- What LPP tells the lower layers when DL-PRS processing starts. -/
inductive LowerLayerAction where
  | startPrsMeasurements
  | informPrsLocation (pointA : Nat) (occasions : List Nat)
  deriving Repr, DecidableEq

@[req "REQ-37355-6.4.3-001"]
def startDlPrs (pointA : Nat) (occasions : List Nat) : List LowerLayerAction :=
  [.startPrsMeasurements, .informPrsLocation pointA occasions]

/-- The target may assume that the DL-PRS subframe of a TRP starts within the search window around
its expected time. -/
@[req "REQ-37355-6.4.3-002"]
def inSearchWindow (expected uncertainty received : Int) : Prop :=
  expected - uncertainty ≤ received ∧ received ≤ expected + uncertainty

instance (e u r : Int) : Decidable (inSearchWindow e u r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A field is present for all the DL-PRS of one transmission point or for none. -/
@[req "REQ-37355-6.4.3-003"]
def sameTpPresence (entries : List (Nat × Bool)) : Prop :=
  ∀ a ∈ entries, ∀ b ∈ entries, a.1 = b.1 → a.2 = b.2

/-- What a target may assume to be present for a transmission point sending DL-PRS only. -/
@[req "REQ-37355-6.4.3-004"]
def assumedSignals (prsOnlyTp : Bool) : List String :=
  if prsOnlyTp then ["DL-PRS"] else ["DL-PRS", "other signals and physical channels"]

/-- A DL-PRS identifier designates one TRP: no TRP appears under two identifiers. -/
@[req "REQ-37355-6.4.3-005"]
def oneIdPerTrp (assignment : List (Nat × String)) : Prop :=
  ∀ a ∈ assignment, ∀ b ∈ assignment, a.2 = b.2 → a.1 = b.1

/-- Cell identities are added when the physical cell identity alone is ambiguous. -/
@[req "REQ-37355-6.4.3-006" "REQ-37355-6.4.3-024" "REQ-37355-6.4.3-031"]
def needsDisambiguation (physCellId : Nat) (trps : List Nat) : Bool :=
  decide (1 < trps.count physCellId)

/-! ## Integrity bounds -/

/-- The bound `mean + K * stdDev`, with `k` the size of `normInv(IRallocation / 2)`, scaled by
1000, in units of the mean. -/
def scaledBound (mean stdDev : Int) (k : Nat) : Int := mean * 1000 + k * stdDev

/-- The bound is above the mean when the standard deviation is not negative, and grows with K (the
smaller the allocated integrity risk, the larger K). -/
theorem scaledBound_ge_mean (mean stdDev : Int) (k : Nat) (h : 0 ≤ stdDev) :
    mean * 1000 ≤ scaledBound mean stdDev k := by
  have := Int.mul_nonneg (Int.natCast_nonneg k) h
  simp only [scaledBound]
  omega

theorem scaledBound_mono (mean stdDev : Int) {k k' : Nat} (h : 0 ≤ stdDev) (hk : k ≤ k') :
    scaledBound mean stdDev k ≤ scaledBound mean stdDev k' := by
  have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hk) h
  simp only [scaledBound]
  omega

/-- The bound is defined for allocations strictly between the minimum and maximum of the integrity
service parameters. `normInv` returns the size of `normInv(x)` scaled by 1000. -/
def integrityBound (normInv : Nat → Nat) (irMin irMax allocation : Nat) (mean stdDev : Int) :
    Option Int :=
  if irMin < allocation ∧ allocation < irMax then
    some (scaledBound mean stdDev (normInv (allocation / 2)))
  else none

theorem integrityBound_range (f : Nat → Nat) (lo hi a : Nat) (m s b : Int)
    (h : integrityBound f lo hi a m s = some b) : lo < a ∧ a < hi := by
  unfold integrityBound at h
  split at h
  · assumption
  · cases h

/-- Bound on the mean azimuth and the mean elevation of a DL-PRS beam. -/
@[req "REQ-37355-6.4.3-008" "REQ-37355-6.4.3-009"]
def beamDirectionBounds (f : Nat → Nat) (lo hi a : Nat) (azimuth elevation : Int × Int) :
    Option Int × Option Int :=
  (integrityBound f lo hi a azimuth.1 azimuth.2, integrityBound f lo hi a elevation.1 elevation.2)

/-- Bounds on the relative time difference and on the beam power. -/
@[req "REQ-37355-6.4.3-032" "REQ-37355-6.4.3-037"]
def timeAndPowerBounds (f : Nat → Nat) (lo hi a : Nat) (rtd power : Int × Int) :
    Option Int × Option Int :=
  (integrityBound f lo hi a rtd.1 rtd.2, integrityBound f lo hi a power.1 power.2)

/-- A list whose optional bounds repeat the previous ones when absent: the first entry must carry
them. -/
@[req "REQ-37355-6.4.3-007" "REQ-37355-6.4.3-035" "REQ-37355-6.4.3-036"]
def carriedByFirst {α : Type} : List (Option α) → Bool
  | [] => true
  | x :: _ => x.isSome

/-- The values in force for each entry: its own or those of the previous entry. -/
def resolve {α : Type} : Option α → List (Option α) → List (Option α)
  | _, [] => []
  | prev, x :: l => x.or prev :: resolve (x.or prev) l

/-- When the first entry carries a value, every entry has one. -/
theorem resolve_all_present {α : Type} :
    ∀ (l : List (Option α)) (prev : Option α), prev.isSome → ∀ y ∈ resolve prev l, y.isSome
  | [], _, _, y, hy => by simp [resolve] at hy
  | x :: l, prev, hp, y, hy => by
    have hx : (x.or prev).isSome := by cases x <;> simp [hp]
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact resolve_all_present l _ hx y hy

@[req "REQ-37355-6.4.3-007"]
theorem carriedByFirst_resolve {α : Type} (l : List (Option α)) (h : carriedByFirst l = true) :
    ∀ y ∈ resolve none l, y.isSome := by
  cases l with
  | nil => simp [resolve]
  | cons x l =>
    cases x with
    | none => simp [carriedByFirst] at h
    | some v =>
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rfl
      · exact resolve_all_present l _ rfl y hy

/-! ## DL-PRS resource configuration -/

/-- A DL-PRS resource set with repetition, in slots. -/
structure ResourceSet where
  repetitionFactor : Nat
  periodicity : Nat
  duration : Nat
  mutingBitmap : List Bool := []
  combSize : Nat
  layerCombSize : Nat
  deriving Repr

/-- The span of the repeated resources stays within the period, the muting bitmap matches the
repetition factor and the comb size is that of the frequency layer. -/
@[req "REQ-37355-6.4.3-010" "REQ-37355-6.4.3-011" "REQ-37355-6.4.3-012"]
def ResourceSet.consistent (r : ResourceSet) : Bool :=
  decide (r.duration ≤ r.periodicity) &&
    (r.mutingBitmap.isEmpty || decide (r.mutingBitmap.length = r.repetitionFactor)) &&
    decide (r.combSize = r.layerCombSize)

/-- With the later version of the symbol offset the earlier one is ignored. -/
@[req "REQ-37355-6.4.3-013"]
def symbolOffset (r16 v1800 : Option Nat) : Option Nat := v1800.or r16

theorem symbolOffset_new (a : Option Nat) (b : Nat) : symbolOffset a (some b) = some b := rfl

/-! ## Time windows -/

/-- The measurements performed in a time window: every one whose bit is set. -/
@[req "REQ-37355-6.4.3-014" "REQ-37355-6.4.3-015"]
def measurementsInWindow {α : Type} (bits : List (Bool × α)) : List α :=
  (bits.filter (·.1)).map (·.2)

theorem measurementsInWindow_all {α : Type} (l : List α) :
    measurementsInWindow (l.map fun x => (true, x)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all [measurementsInWindow]

/-! ## Capability consistency -/

/-- A UE that provides capabilities for several of DL-TDOA, DL-AoD and Multi-RTT gives the same
values for the common capabilities in each. -/
@[req "REQ-37355-6.4.3-016" "REQ-37355-6.4.3-023"]
def consistentCapabilities (tdoa aod multiRtt : Option (List Nat)) : Prop :=
  ∀ a ∈ [tdoa, aod, multiRtt].filterMap id, ∀ b ∈ [tdoa, aod, multiRtt].filterMap id, a = b

/-- A spare field is not looked at. -/
@[req "REQ-37355-6.4.3-017" "REQ-37355-6.4.3-045" "REQ-37355-6.4.3-043"]
def ignoring {α β : Type} (read : α → β) (m : α × Option Nat) : β := read m.1

theorem ignoring_spare {α β : Type} (read : α → β) (a : α) (x y : Option Nat) :
    ignoring read (a, x) = ignoring read (a, y) := rfl

/-- The comb sizes of single symbol DL-PRS that a UE with the one symbol processing capabilities
supports, in RRC inactive, connected and in the processing window. -/
@[req "REQ-37355-6.4.3-018" "REQ-37355-6.4.3-019" "REQ-37355-6.4.3-020"]
def oneSymbolCombSizes : List Nat := [2, 4, 6, 12]

/-- The processing values of bandwidth aggregation do not exceed those of single resources: the
symbols N, the time T and the resources per slot. -/
@[req "REQ-37355-6.4.3-021" "REQ-37355-6.4.3-022"]
def aggregationWithinSingle (n nSingle t tSingle perSlot perSlotSingle : Nat) : Bool :=
  (decide (n ≤ nSingle) || decide (tSingle ≤ t)) && decide (perSlot ≤ perSlotSingle)

/-! ## Fields that replace others -/

/-- Fields present after another field that says to ignore them are not used. -/
@[req "REQ-37355-6.4.3-025" "REQ-37355-6.4.3-026"]
def usedFields {α : Type} (ignoreRest : Bool) (first : α) (rest : List α) : List α :=
  if ignoreRest then [first] else first :: rest

/-- The per resource QCL information replaces the registration one. -/
@[req "REQ-37355-6.4.3-027"]
def qclInformation {α : Type} (perResource registration : Option α) : Option α :=
  perResource.or registration

/-- The duration of a DL-PRS request: the sum of its fields, of which at least one is present. -/
structure PrsDuration where
  seconds : Option Nat := none
  minutes : Option Nat := none
  hours : Option Nat := none
  deriving Repr

@[req "REQ-37355-6.4.3-028"]
def PrsDuration.total (d : PrsDuration) : Option Nat :=
  if d.seconds.isNone && d.minutes.isNone && d.hours.isNone then none
  else some (d.seconds.getD 0 + 60 * d.minutes.getD 0 + 3600 * d.hours.getD 0)

theorem PrsDuration.total_isSome (d : PrsDuration) :
    d.total.isSome = (d.seconds.isSome || d.minutes.isSome || d.hours.isSome) := by
  unfold PrsDuration.total
  obtain ⟨s, m, h⟩ := d
  cases s <;> cases m <;> cases h <;> rfl

/-- The methods whose assistance data may carry shared DL-PRS information. -/
inductive NrMethod where
  | multiRtt
  | dlAod
  | dlTdoa
  | dlAiml
  deriving DecidableEq, Repr

/-- Data shared by several methods is put in the element of the first of them only. -/
@[req "REQ-37355-6.4.3-029" "REQ-37355-6.4.3-033"]
def holder : List NrMethod → Option NrMethod := List.head?

/-- The methods of a message that carry the shared data: exactly one when any method is provided. -/
def carriers (methods : List NrMethod) : List NrMethod := (holder methods).toList

theorem carriers_single (methods : List NrMethod) (h : methods ≠ []) :
    (carriers methods).length = 1 := by
  cases methods with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- The value 32 of the number of assistance data deliveries means an unlimited number, ended by
an Abort. -/
@[req "REQ-37355-6.4.3-030"]
def deliveries (n : Nat) : Common.StopCondition := if n = 32 then .untilAbort else .afterReports n

/-- The system frame offset of the SSB lies within the SSB periodicity. -/
@[req "REQ-37355-6.4.3-034"]
def sfnOffsetValid (ssbPeriodicityMs sfnOffset : Nat) : Bool :=
  decide (sfnOffset * 10 < ssbPeriodicityMs)

/-- With an associated TRP, the location of the TRP is taken from it and not repeated. -/
@[req "REQ-37355-6.4.3-038"]
def trpLocationFields (associated : Option Nat) (location cartesian : Option Int) :
    Option Int × Option Int :=
  if associated.isSome then (none, none) else (location, cartesian)

/-- A cell may have one TRP only. -/
@[req "REQ-37355-6.4.3-039"]
def singleTrpCell (cell : Nat) : List (Nat × Nat) := [(cell, 0)]

/-- Coordinates seen under an associated identifier still hold while the identifier is the same. -/
@[req "REQ-37355-6.4.3-040"]
def coordinatesStillValid (stored current : Option Nat) : Bool :=
  stored.isSome && stored == current

/-- The UE includes the maximum number of path loss estimates when it supports any of the open loop
power control features based on DL-PRS or SSB. -/
@[req "REQ-37355-6.4.3-041" "REQ-37355-6.4.3-042"]
def includePathLossMaximum (prsServing ssbNeighbour prsNeighbour : Bool) : Bool :=
  prsServing || ssbNeighbour || prsNeighbour

/-- The features of an SRS carrier outside the initial uplink bandwidth part: the bandwidth may
differ from that of CORESET zero and SSB, and the carrier aggregation field requires both. -/
structure PosSrsSupport where
  withoutBwpRestriction : Bool
  differentCentre : Bool
  bwAggregationInactive : Bool
  deriving DecidableEq, Repr

@[req "REQ-37355-6.4.3-044" "REQ-37355-6.4.3-046"]
def PosSrsSupport.complete (s : PosSrsSupport) : PosSrsSupport :=
  if s.bwAggregationInactive then
    { s with withoutBwpRestriction := true, differentCentre := true }
  else s

theorem PosSrsSupport.complete_requires (s : PosSrsSupport)
    (h : s.bwAggregationInactive = true) :
    s.complete.withoutBwpRestriction = true ∧ s.complete.differentCentre = true := by
  simp [PosSrsSupport.complete, h]

/-- A location relative to a reference point. -/
@[req "REQ-37355-6.4.3-047"]
def relativeTo (reference offset : Int × Int × Int) : Int × Int × Int :=
  (reference.1 + offset.1, reference.2.1 + offset.2.1, reference.2.2 + offset.2.2)

end FiveGLean.TS37355.NrCommon
