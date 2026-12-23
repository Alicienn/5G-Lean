/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.10.6: contents of the successful handover report

Target cell measurements, the causes that triggered the report, the source
frequency averages, neighbours, and the CHO with candidate SCG entries.
-/

namespace FiveGLean.TS38331.SuccessHoContent

open FiveGLean.Spec

/-! ## Target cell -/

inductive Target where
  | nr (cgi : Option Nat) (pci arfcn : Nat)
  | eutra (cgi : Option Nat) (pci arfcn : Nat)
  deriving Repr, DecidableEq

structure TargetInfo where
  cell : Target
  cellLevel : List Int
  ssbAndCsiIndexes : List (Nat × Int) := []
  l1Indexes : List (Nat × Int) := []
  timeSinceCho : Option Nat := none
  deriving Repr, DecidableEq

structure NrTarget where
  cellLevel : List Int
  indexes : List (Nat × Int)
  l1Available : Bool := false
  l1 : List (Nat × Int) := []
  /-- Conditional handover: configuration and execution times. -/
  conditional : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.10.6-014" "REQ-38331-5.7.10.6-015" "REQ-38331-5.7.10.6-016"
  "REQ-38331-5.7.10.6-017"]
def nrTargetInfo (cell : Target) (t : NrTarget) : TargetInfo :=
  { cell, cellLevel := t.cellLevel, ssbAndCsiIndexes := t.indexes,
    l1Indexes := if t.l1Available then t.l1 else [],
    timeSinceCho := t.conditional.map fun (configured, executed) => executed - configured }

/-- For mobility to E-UTRA only the identity and cell level results go. -/
@[req "REQ-38331-5.7.10.6-018" "REQ-38331-5.7.10.6-019"]
def eutraTargetInfo (cgi : Option Nat) (pci arfcn : Nat) (cellLevel : List Int) : TargetInfo :=
  { cell := .eutra cgi pci arfcn, cellLevel }

/-! ## Causes -/

structure Timing where
  t304Ratio : Nat := 0
  t304Threshold : Option Nat := none
  t310Ratio : Nat := 0
  t310Threshold : Option Nat := none
  t312Running : Bool := false
  t312Ratio : Nat := 0
  t312Threshold : Option Nat := none
  dapsSourceFailureReporting : Bool := false
  dapsSourceRlf : Bool := false
  rachBased : Bool := true
  syncReconfiguration : Bool := true
  deriving Repr, DecidableEq

def over (ratio : Nat) (threshold : Option Nat) : Bool := threshold.any (· < ratio)

inductive Cause where
  | t304
  | t310
  | t312
  | sourceDapsFailure
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.10.6-020" "REQ-38331-5.7.10.6-022" "REQ-38331-5.7.10.6-023"
  "REQ-38331-5.7.10.6-024"]
def causes (t : Timing) : List Cause :=
  (if t.syncReconfiguration && over t.t304Ratio t.t304Threshold then [.t304] else [])
    ++ (if over t.t310Ratio t.t310Threshold then [.t310] else [])
    ++ (if t.t312Running && over t.t312Ratio t.t312Threshold then [.t312] else [])
    ++ (if t.syncReconfiguration && t.dapsSourceFailureReporting && t.dapsSourceRlf
      then [.sourceDapsFailure] else [])

/-- Random access information accompanies a slow RACH-based handover. -/
@[req "REQ-38331-5.7.10.6-021"]
def includesRaInfo (t : Timing) : Bool := (causes t).contains .t304 && t.rachBased

theorem no_threshold_no_cause : causes {} = [] := by decide

theorem rach_less_has_no_ra_info (t : Timing) (h : t.rachBased = false) :
    includesRaInfo t = false := by
  simp [includesRaInfo, h]

/-! ## RSSI and neighbours -/

/-- The average of the samples collected until the completion message. -/
@[req "REQ-38331-5.7.10.6-025" "REQ-38331-5.7.10.6-026"]
def rssiAverage (samples : List Int) : Option Int :=
  if samples.isEmpty then none else some (samples.sum / samples.length)

structure Neighbour where
  pci : Nat
  level : Int
  choCandidate : Bool := false
  deriving Repr, DecidableEq

/-- Best first, without source and target. -/
@[req "REQ-38331-5.7.10.6-027" "REQ-38331-5.7.10.6-028" "REQ-38331-5.7.10.6-029"
  "REQ-38331-5.7.10.6-030"]
def neighbours (source target : Nat) (cells : List Neighbour) : List Neighbour :=
  (cells.filter fun c => c.pci != source && c.pci != target).mergeSort fun a b => b.level ≤ a.level

theorem no_source_or_target (s t : Nat) (cs : List Neighbour) :
    ∀ c ∈ neighbours s t cs, c.pci ≠ s ∧ c.pci ≠ t := by
  intro c h
  have m := (List.mem_filter.mp (List.mem_mergeSort.mp h)).2
  simpa using m

/-- A neighbour that was an A3 or A5 conditional candidate is marked. -/
@[req "REQ-38331-5.7.10.6-031"]
def markCandidates (candidates : List Nat) (cells : List Neighbour) : List Neighbour :=
  cells.map fun c => { c with choCandidate := candidates.contains c.pci }

@[req "REQ-38331-5.7.10.6-032"]
def rachLessFlag (ltmSwitch rachLess : Bool) : Bool := ltmSwitch && rachLess

/-! ## CHO with candidate SCG -/

inductive First where
  | cho
  | cpac
  | neither
  deriving Repr, DecidableEq

structure ScgEntry where
  choAt : Option Nat := none
  cpacAt : Option Nat := none
  pCell : Nat
  psCell : Nat
  /-- A CHO-only configuration received later for the same PCell, with what was
  fulfilled then. -/
  choOnlyLater : Option First := none
  deriving Repr, DecidableEq

structure ScgReport where
  first : Option First
  between : Option Nat
  pCell : Nat
  psCell : Nat
  whenChoOnly : Option First
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.10.6-033" "REQ-38331-5.7.10.6-034" "REQ-38331-5.7.10.6-035"
  "REQ-38331-5.7.10.6-036"]
def scgReport (e : ScgEntry) : ScgReport :=
  let (first, between) := match e.choAt, e.cpacAt with
    | some a, some b => (some (if a ≤ b then First.cho else .cpac), some (max a b - min a b))
    | some _, none => (some .cho, none)
    | none, some _ => (some .cpac, none)
    | none, none => (none, none)
  { first, between, pCell := e.pCell, psCell := e.psCell, whenChoOnly := e.choOnlyLater }

@[req "REQ-38331-5.7.10.6-037"]
theorem cho_only_status_carried (e : ScgEntry) : (scgReport e).whenChoOnly = e.choOnlyLater := rfl

theorem between_needs_both (e : ScgEntry) (h : (scgReport e).between.isSome = true) :
    e.choAt.isSome = true ∧ e.cpacAt.isSome = true := by
  obtain ⟨a, b, _, _, _⟩ := e
  cases a <;> cases b <;> simp_all [scgReport]

/-- What made the UE make a successful handover report. -/
structure ReportConfig where
  sourceSuccessHoConfig : Bool := true
  targetT304Threshold : Option Nat := none
  deriving Repr, DecidableEq

/-- Once reported, the source's configuration and the target's T304 threshold
are released. -/
@[req "REQ-38331-5.7.10.6-038"]
def releaseAfterReport (c : ReportConfig) : ReportConfig :=
  { c with sourceSuccessHoConfig := false, targetT304Threshold := none }

theorem reported_once (c : ReportConfig) :
    (releaseAfterReport c).sourceSuccessHoConfig = false ∧
      (releaseAfterReport c).targetT304Threshold = none :=
  ⟨rfl, rfl⟩

/-! ## Examples -/

#guard causes { t304Ratio := 80, t304Threshold := some 60 } = [.t304]
#guard rssiAverage [-80, -90] = some (-85)
#guard (scgReport { choAt := some 9, cpacAt := some 4, pCell := 1, psCell := 2 }).first =
  some .cpac

end FiveGLean.TS38331.SuccessHoContent
