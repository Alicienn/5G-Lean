/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 7.7: which power headroom report is sent, and for which transmission

The formulas of the reports are in `PowerControlExt.lean`; this file models the rules around
them: the cut-off that makes a report actual or reference, the slot chosen when carriers have
different numerologies, the second PUSCH that is not considered, the reference parameter sets,
and the reports with two SRS resource sets or two TCI states. Times are symbol or slot indices.
-/

namespace FiveGLean.TS38213.Phr

/-! ### Actual or reference -/

/-- Triggered by DCI: what the UE received up to the PDCCH monitoring occasion of the first DCI
scheduling an initial transmission after the trigger counts as actual. -/
@[req "REQ-38213-7.7-004"]
def actualByDci (knownMonitoringOccasion firstDciOccasion : Nat) : Bool :=
  decide (knownMonitoringOccasion ≤ firstDciOccasion)

/-- On a configured grant: what was received until `T'_proc,2` before the first uplink symbol
of the PUSCH counts. -/
@[req "REQ-38213-7.7-005"]
def actualByConfiguredGrant (knownSymbol puschFirstSymbol tProc2 : Nat) : Bool :=
  decide (knownSymbol + tProc2 ≤ puschFirstSymbol)

theorem actualByConfiguredGrant_mono (k p t t' : Nat) (h : t' ≤ t)
    (ha : actualByConfiguredGrant k p t = true) : actualByConfiguredGrant k p t' = true := by
  simp only [actualByConfiguredGrant, decide_eq_true_eq] at ha ⊢; omega

/-- With `phr-ModeOtherCG = virtual`, or NR-DC in one frequency range, the headroom assumes the
other cell group does not transmit. -/
@[req "REQ-38213-7.7-012" "REQ-38213-7.7-013"]
def otherCgPower (virtualMode nrdcSameFr : Bool) (other : Nat) : Nat :=
  if virtualMode || nrdcSameFr then 0 else other

/-- The cells a report of a cell group or PUCCH group covers. -/
@[req "REQ-38213-7.7-015" "REQ-38213-7.7-016" "REQ-38213-7.7-019" "REQ-38213-7.7-020"]
def groupCells (cells : List (Nat × Nat)) (group : Nat) : List Nat :=
  (cells.filter fun c => c.2 == group).map (·.1)

theorem groupCells_subset (cells : List (Nat × Nat)) (g x : Nat) (h : x ∈ groupCells cells g) :
    ∃ c ∈ cells, c.1 = x ∧ c.2 = g := by
  unfold groupCells at h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  rw [List.mem_filter] at hc
  exact ⟨c, hc.1, rfl, by simpa using hc.2⟩

/-! ### Which slot and which PUSCH -/

/-- A time interval of symbols `[start, stop)`. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Span.overlaps (a b : Span) : Bool := decide (a.start < b.stop) && decide (b.start < a.stop)

def Span.within (a b : Span) : Bool := decide (b.start ≤ a.start) && decide (a.stop ≤ b.stop)

/-- E-UTRA Dual Connectivity PHR: the first NR slot fully inside the E-UTRA subframe when the
durations differ, the first overlapping one when they are equal. -/
@[req "REQ-38213-7.7-023" "REQ-38213-7.7-024"]
def dcPhrSlot (sameDuration : Bool) (subframe : Span) (nrSlots : List Span) : Option Span :=
  nrSlots.find? fun s => if sameDuration then s.overlaps subframe else s.within subframe

/-- A report in a slot of the carrier with the smaller SCS covers the first PUSCH on the first
slot of the other carrier that lies fully inside it. -/
@[req "REQ-38213-7.7.1-012"]
def finerSlot (slot : Span) (others : List Span) : Option Span := others.find? (·.within slot)

/-- With equal SCS it covers the overlapping slot. -/
@[req "REQ-38213-7.7.1-013"]
def sameScsSlot (slot : Span) (others : List Span) : Option Span := others.find? (·.overlaps slot)

/-- With repetition Type B whose nominal repetition spans several slots: the first of the other
carrier's slots that overlaps them. -/
@[req "REQ-38213-7.7.1-014"]
def typeBSlot (nominal : List Span) (others : List Span) : Option Span :=
  others.find? fun o => nominal.any (·.overlaps o)

/-- A second PUSCH overlapping the first one is not considered: when the first is scheduled by a
DCI format, if the second DCI comes in a later PDCCH monitoring occasion than the earliest DCI
format after the trigger; when the first is on a configured grant, if the second starts less than
`T'_proc,2` before the first or later. -/
@[req "REQ-38213-7.7.1-016" "REQ-38213-7.7.1-017" "REQ-38213-7.7.1-018"
  "REQ-38213-7.7.1-020"]
def ignoresSecondPusch (overlaps : Bool) (firstDciOccasion secondDciOccasion : Option Nat)
    (firstStart secondStart tProc2 : Nat) : Bool :=
  overlaps && match firstDciOccasion with
  | some d => secondDciOccasion.any (fun o => decide (d < o))
  | none => decide (firstStart < secondStart + tProc2)

/-! ### Reference parameter sets -/

/-- `P_O` / `α` set identifier, path loss RS identifier and loop of a reference PUSCH. -/
structure RefSet where
  alphaSetId : Nat
  plRsId : Nat
  loop : Nat
  deriving Repr, DecidableEq

/-- Without `ul-powerControl`: nominal `P_O(0)`, `p0-PUSCH-AlphaSetId` 0, path loss RS 0 and
loop 0. -/
@[req "REQ-38213-7.7.1-033"]
def defaultRefSet : RefSet := ⟨0, 0, 0⟩

/-- The set of a reference PUSCH for SRS resource set `set` (1 or 2): for the second set
identifiers 1 and loop 1 when two adjustment states are provided; with path loss updates, the
RS id of `sri-PUSCH-PowerControlId` 0 of the set's mapping. -/
@[req "REQ-38213-7.7.1-047" "REQ-38213-7.7.1-049" "REQ-38213-7.7.1-052"
  "REQ-38213-7.7.1-053"]
def refSet (set : Nat) (twoStates : Bool) (updated : Option Nat) : RefSet :=
  if set = 1 then ⟨0, updated.getD 0, 0⟩
  else ⟨1, updated.getD 1, if twoStates then 1 else 0⟩

theorem refSet_first (t : Bool) : refSet 1 t none = defaultRefSet := rfl

/-- With `ul-powerControl` and TCI states, the parameters come from the `p0AlphaSetforPUSCH`
and path loss RS of the k-th indicated state, the first one when `twoPHRMode` is absent. -/
@[req "REQ-38213-7.7.1-034" "REQ-38213-7.7.1-035" "REQ-38213-7.7.1-036"
  "REQ-38213-7.7.1-048"]
def tciOfReport (twoPhrMode : Bool) (indicated : List Nat) (k : Nat) : Option Nat :=
  if twoPhrMode then indicated[k]? else indicated.head?

/-- A secondary cell without `preambleReceivedTargetPower` takes that of the primary cell's
non-supplementary carrier. -/
@[req "REQ-38213-7.7.1-037"]
def refTarget (own primaryNonSul : Option Int) : Option Int := own.or primaryNonSul

/-- The uplink carrier assumed by a reference report: the one of `pusch-Config`, with
`pusch-Config` on both that of `pucch-Config`, without `pucch-Config` the non-supplementary
carrier. -/
@[req "REQ-38213-7.7.1-038" "REQ-38213-7.7.1-039" "REQ-38213-7.7.1-040"]
def refCarrier (puschOn : List Nat) (pucchOn : Option Nat) (nonSupplementary : Nat) :
    Option Nat :=
  match puschOn with
  | [c] => some c
  | [] => none
  | _ => some (pucchOn.getD nonSupplementary)

/-- The Type 3 reference follows the same carrier rule. -/
@[req "REQ-38213-7.7.3-008" "REQ-38213-7.7.3-009"]
def refSrsCarrier (pucchOn : Option Nat) (nonSupplementary : Nat) : Nat :=
  pucchOn.getD nonSupplementary

/-! ### Two SRS resource sets -/

/-- What the second report of `twoPHRMode` is based on. -/
inductive SecondReport
  /-- the first repetition of the other set overlapping the slot -/
  | actual
  /-- a reference transmission of the other set -/
  | reference
  deriving Repr, DecidableEq

/-- Without `twoPHRMode` one report is given, for the first repetition of either set that
overlaps the slot. -/
@[req "REQ-38213-7.7.1-041" "REQ-38213-7.7.1-042"]
def reportCount (twoPhrMode : Bool) : Nat := if twoPhrMode then 2 else 1

/-- With `twoPHRMode` the second report is actual when the other set has a repetition in the
slot, and a reference otherwise. -/
@[req "REQ-38213-7.7.1-043" "REQ-38213-7.7.1-044" "REQ-38213-7.7.1-045"
  "REQ-38213-7.7.1-046"]
def secondReport (otherSetInSlot : Bool) : SecondReport :=
  if otherSetInSlot then .actual else .reference

/-- Both reports are reference reports: the first with the first set, the second with the
second. -/
@[req "REQ-38213-7.7.1-051" "REQ-38213-7.7.1-054"]
def bothReference : Nat × Nat := (1, 2)

/-! ### Two TCI states (multi-panel) -/

/-- A report of one of two TCI states and whether it is based on an actual transmission. -/
structure PanelReport where
  tci : Nat
  actual : Bool
  deriving Repr, DecidableEq

/-- With multi-panel schemes and `twoPHRMode`: one report per indicated TCI state, actual for
the states the PUSCH uses, a reference for the others. -/
@[req "REQ-38213-7.7.1-061" "REQ-38213-7.7.1-062" "REQ-38213-7.7.1-063"
  "REQ-38213-7.7.1-064"]
def panelReports (usesFirst usesSecond : Bool) : PanelReport × PanelReport :=
  (⟨1, usesFirst⟩, ⟨2, usesSecond⟩)

/-- Without `twoPHRMode`, with multi-panel schemes, one report for the first TCI state. -/
@[req "REQ-38213-7.7.1-076"]
def singlePanelReport : PanelReport := ⟨1, true⟩

/-- With `sTx-2Panel` and two CORESET pools, overlapping actual PUSCHs report the one of
`coresetPoolIndex` 0. -/
@[req "REQ-38213-7.7.1-071"]
def poolOfReport (pools : List Nat) : Option Nat :=
  if pools.contains 0 then some 0 else pools.head?

/-- With `phr-AssumedPUSCH-Reporting` the second `P_CMAX` assumes the other transform precoder
setting. -/
@[req "REQ-38213-7.7.1-078" "REQ-38213-7.7.1-079"]
def assumedPrecoder (actualEnabled : Bool) : Bool := !actualEnabled

theorem assumedPrecoder_differs (b : Bool) : assumedPrecoder b ≠ b := by
  cases b <;> decide

end FiveGLean.TS38213.Phr
