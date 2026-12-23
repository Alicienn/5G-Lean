/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.7.10.6: contents of the successful handover report

Target cell measurements, the causes that triggered the report, the source
frequency averages, neighbours, and the CHO with candidate SCG entries. The
neighbour ordering and the candidate SCG entries are also used by the successful
PSCell change report (5.7.10.7).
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

/-- The linear average of the RSSI samples (linear power) collected until the
completion message, for a frequency with `measRSSI-ReportConfig`. -/
@[req "REQ-38331-5.7.10.6-025" "REQ-38331-5.7.10.6-026"]
def rssiAverage (configured : Bool) (samples : List Nat) : Option Nat :=
  if configured && !samples.isEmpty then some (samples.sum / samples.length) else none

/-- A measured neighbour with the available quantities. -/
structure Measured where
  pci : Nat
  rsrp : Option Int := none
  rsrq : Option Int := none
  sinr : Option Int := none
  choCandidate : Bool := false
  deriving Repr, DecidableEq

def atMost : Option Int → Option Int → Bool
  | none, _ => true
  | some _, none => false
  | some x, some y => decide (x ≤ y)

/-- Highest RSRP first if RSRP is available, else highest RSRQ, else highest
SINR. -/
def orderBest (cells : List Measured) : List Measured :=
  let key : Measured → Option Int :=
    if cells.any (·.rsrp.isSome) then (·.rsrp)
    else if cells.any (·.rsrq.isSome) then (·.rsrq) else (·.sinr)
  cells.mergeSort fun a b => atMost (key b) (key a)

def without (excluded : List Nat) (cells : List Measured) : List Measured :=
  cells.filter fun c => !excluded.contains c.pci

/-- The SS/PBCH based neighbour list, without the source and target cells. -/
@[req "REQ-38331-5.7.10.6-027" "REQ-38331-5.7.10.7-020"]
def ssbNeighbours (excluded : List Nat) (ssb : List Measured) : List Measured :=
  orderBest (without excluded ssb)

/-- The CSI-RS based neighbour list, of the cells not yet in the SS/PBCH one. -/
@[req "REQ-38331-5.7.10.6-028" "REQ-38331-5.7.10.7-021"]
def csiNeighbours (excluded : List Nat) (ssbListed csi : List Measured) : List Measured :=
  orderBest ((without excluded csi).filter fun c => !ssbListed.any (·.pci == c.pci))

theorem no_excluded_cell (excluded : List Nat) (ssb : List Measured) :
    ∀ c ∈ ssbNeighbours excluded ssb, c.pci ∉ excluded := by
  intro c hc
  simp [ssbNeighbours, orderBest, without, List.mem_filter] at hc
  exact hc.2

/-- The E-UTRA neighbours, RSRP first if available, else RSRQ. -/
@[req "REQ-38331-5.7.10.6-030"]
def eutraNeighbours (cells : List Measured) : List Measured :=
  orderBest (cells.map fun c => { c with sinr := none })

/-- An MCG LTM candidate with the L1-RSRP of its measured SS/PBCH blocks. -/
structure L1Cell where
  pci : Nat
  ssbRsrp : List Int
  deriving Repr, DecidableEq

/-- The LTM candidates other than source and target, the one with the highest
L1-RSRP of any block first. -/
@[req "REQ-38331-5.7.10.6-029"]
def l1Neighbours (source target : Nat) (cells : List L1Cell) : List L1Cell :=
  (cells.filter fun c => c.pci != source && c.pci != target).mergeSort fun a b =>
    atMost b.ssbRsrp.max? a.ssbRsrp.max?

/-- A neighbour that was a conditional candidate is marked. -/
@[req "REQ-38331-5.7.10.6-031" "REQ-38331-5.7.10.7-022"]
def markCandidates (candidates : List Nat) (cells : List Measured) : List Measured :=
  cells.map fun c => { c with choCandidate := candidates.contains c.pci }

/-- `rach-Less`, from a UE that supports the report for MCG LTM, for a
RACH-less switch. -/
@[req "REQ-38331-5.7.10.6-032"]
def rachLessFlag (supported ltmSwitch rachLess : Bool) : Bool := supported && ltmSwitch && rachLess

/-! ## CHO with candidate SCG -/

inductive First where
  | cho
  | cpac
  | neither
  deriving Repr, DecidableEq

/-- Which execution condition was fulfilled first. -/
@[req "REQ-38331-5.7.10.6-033" "REQ-38331-5.7.10.7-023"]
def firstFulfilled : Option Nat → Option Nat → Option First
  | some a, some b => some (if a ≤ b then .cho else .cpac)
  | some _, none => some .cho
  | none, some _ => some .cpac
  | none, none => none

/-- The time between the fulfilments of the two conditions, when both were. -/
@[req "REQ-38331-5.7.10.6-034" "REQ-38331-5.7.10.7-024"]
def timeBetween : Option Nat → Option Nat → Option Nat
  | some a, some b => some (max a b - min a b)
  | _, _ => none

/-- A candidate cell: global identity if available, PCI and carrier. -/
structure Candidate where
  cgi : Option Nat
  pci : Nat
  arfcn : Nat
  deriving Repr, DecidableEq

def Candidate.identity (c : Candidate) : Nat ⊕ (Nat × Nat) :=
  match c.cgi with
  | some g => .inl g
  | none => .inr (c.pci, c.arfcn)

/-- `pCellId` and `psCellId` of the candidate pair of an entry. -/
@[req "REQ-38331-5.7.10.6-035" "REQ-38331-5.7.10.6-036" "REQ-38331-5.7.10.7-025"
  "REQ-38331-5.7.10.7-026"]
def candidateIds (pCell psCell : Candidate) : (Nat ⊕ (Nat × Nat)) × (Nat ⊕ (Nat × Nat)) :=
  (pCell.identity, psCell.identity)

/-- For a conditional handover configuration received later for the same
PCell: what was fulfilled then. -/
@[req "REQ-38331-5.7.10.6-037"]
def fulfilledWhenChoOnly (later : Option (Bool × Bool)) : Option First :=
  later.map fun (cho, cpac) => if cho then .cho else if cpac then .cpac else .neither

structure ScgEntry where
  choAt : Option Nat := none
  cpacAt : Option Nat := none
  pCell : Candidate
  psCell : Candidate
  /-- Whether each condition was fulfilled when a CHO-only configuration came
  later for the same PCell. -/
  choOnlyLater : Option (Bool × Bool) := none
  deriving Repr, DecidableEq

structure ScgReport where
  first : Option First
  between : Option Nat
  cells : (Nat ⊕ (Nat × Nat)) × (Nat ⊕ (Nat × Nat))
  whenChoOnly : Option First

def scgReport (e : ScgEntry) : ScgReport :=
  ⟨firstFulfilled e.choAt e.cpacAt, timeBetween e.choAt e.cpacAt, candidateIds e.pCell e.psCell,
    fulfilledWhenChoOnly e.choOnlyLater⟩

theorem between_needs_both (a b : Option Nat) (h : (timeBetween a b).isSome = true) :
    a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [timeBetween]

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
#guard rssiAverage true [80, 90] = some 85
#guard firstFulfilled (some 9) (some 4) = some .cpac
#guard timeBetween (some 9) (some 4) = some 5

end FiveGLean.TS38331.SuccessHoContent
