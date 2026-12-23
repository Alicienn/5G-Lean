/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.20 and 5.6.24: idle and inactive measurement
configuration and measurements, NB-IoT ANR measurements

`FiveGLean/TS36331/IdleMeas.lean` has the cell selection of the results; this
module covers how the stored configuration follows the system information, the
sorting quantities, the beam results, the validity area and ANR.
-/

namespace FiveGLean.TS36331.Procs.IdleAndAnr

/-! ## The stored configuration (5.6.20.1a) -/

/-- An NR carrier of `VarMeasIdleConfig`. -/
structure NrCarrier where
  frequency : Nat
  spacingKHz : Nat
  ssbConfig : Option Nat := none
  /-- The SSB configuration was received in `RRCConnectionRelease`. -/
  ssbFromRelease : Bool := false
  deriving Repr, DecidableEq

/-- The carrier list of the SIB, stored or removed: it follows SIB5 when the
release carried no list and the UE is capable. -/
@[req "REQ-36331-5.6.20.1-001" "REQ-36331-5.6.20.1-002" "REQ-36331-5.6.20.1-003"]
def followSib5Eutra {α : Type} (releaseGaveList capable : Bool) (sib5 stored : Option α) :
    Option α :=
  if releaseGaveList || !capable then stored else sib5

@[req "REQ-36331-5.6.20.1-004" "REQ-36331-5.6.20.1-005"]
def followSib5Nr {α : Type} (releaseGaveList capable : Bool) (sib5 stored : Option α) :
    Option α :=
  followSib5Eutra releaseGaveList capable sib5 stored

theorem sib5_without_list_removes (α : Type) (s : Option α) :
    followSib5Eutra false true (none : Option α) s = none := rfl

/-- The SSB configuration found for a carrier in a list of SIB carriers. -/
def ssbIn (list : List NrCarrier) (c : NrCarrier) : Option Nat :=
  (list.find? fun e => e.frequency == c.frequency && e.spacingKHz == c.spacingKHz).bind
    (·.ssbConfig)

/-- A carrier without SSB configuration from the release takes it from SIB5,
otherwise from SIB24, otherwise keeps none. -/
@[req "REQ-36331-5.6.20.1-006" "REQ-36331-5.6.20.1-007" "REQ-36331-5.6.20.1-008"
  "REQ-36331-5.6.20.1-009"]
def updateSsb (sib5 sib24 : List NrCarrier) (c : NrCarrier) : NrCarrier :=
  if c.ssbFromRelease then c
  else { c with ssbConfig := ssbIn sib5 c <|> ssbIn sib24 c }

@[req "REQ-36331-5.6.20.1-010"]
theorem updateSsb_removes_stale (sib5 sib24 : List NrCarrier) (c : NrCarrier)
    (h : c.ssbFromRelease = false) (h5 : ssbIn sib5 c = none) (h24 : ssbIn sib24 c = none) :
    (updateSsb sib5 sib24 c).ssbConfig = none := by
  simp [updateSsb, h, h5, h24]

theorem release_ssb_is_kept (sib5 sib24 : List NrCarrier) (c : NrCarrier)
    (h : c.ssbFromRelease = true) : updateSsb sib5 sib24 c = c := by
  simp [updateSsb, h]

/-! ## Measuring (5.6.20.2) -/

/-- The sorting quantity. -/
inductive Quantity where
  | rsrp
  | rsrq
  deriving Repr, DecidableEq

/-- RSRQ when the report quantity is `rsrq`, RSRP otherwise; the same choice for
E-UTRA cells, NR cells and beams. -/
@[req "REQ-36331-5.6.20.2-004" "REQ-36331-5.6.20.2-005" "REQ-36331-5.6.20.2-012"
  "REQ-36331-5.6.20.2-013"]
def cellSortingQuantity (reportsRsrqOnly : Bool) : Quantity :=
  if reportsRsrqOnly then .rsrq else .rsrp

@[req "REQ-36331-5.6.20.2-019" "REQ-36331-5.6.20.2-020"]
def beamSortingQuantity (reportsRsrqOnly : Bool) : Quantity :=
  cellSortingQuantity reportsRsrqOnly

/-- The E-UTRA carriers measured while T331 runs: with `idleModeMeasurements`
in SIB2, those the UE can aggregate with the serving carrier. -/
@[req "REQ-36331-5.6.20.2-002" "REQ-36331-5.6.20.2-003"]
def measuredCarriers {α : Type} (t331Running sib2Allows : Bool) (supports : α → Bool)
    (configured : List α) : List α :=
  if t331Running && sib2Allows then configured.filter supports else []

/-- The NR carriers: with `idleModeMeasurementsNR` in SIB2, those with an SSB
configuration that the UE supports for (NG)EN-DC with the serving carrier. -/
@[req "REQ-36331-5.6.20.2-011"]
def measuredCarriersNr (t331Running sib2Allows : Bool) (supports : NrCarrier → Bool)
    (configured : List NrCarrier) : List NrCarrier :=
  measuredCarriers t331Running sib2Allows (fun c => c.ssbConfig.isSome && supports c)
    configured

/-- A measured cell. -/
structure Cell where
  pci : Nat
  value : Int
  deriving Repr, DecidableEq

/-- The applicable cells: the listed ones, or the strongest up to the maximum
number. -/
@[req "REQ-36331-5.6.20.2-014" "REQ-36331-5.6.20.2-015"]
def applicableCells (cellList : Option (List Nat)) (maximum : Nat) (strongestFirst : List Cell) :
    List Cell :=
  match cellList with
  | some l => strongestFirst.filter fun c => l.contains c.pci
  | none => strongestFirst.take maximum

/-- Results reported: above the quality threshold when one is configured, all
otherwise. -/
@[req "REQ-36331-5.6.20.2-016" "REQ-36331-5.6.20.2-017"]
def aboveThreshold (threshold : Option Int) (cells : List Cell) : List Cell :=
  match threshold with
  | some t => cells.filter fun c => t < c.value
  | none => cells

theorem aboveThreshold_values (t : Int) (l : List Cell) :
    ∀ c ∈ aboveThreshold (some t) l, t < c.value := by
  intro c hc
  simp only [aboveThreshold, List.mem_filter, decide_eq_true_iff] at hc
  exact hc.2

/-- With E-UTRA carriers measured, the serving cell result holds the
quantities of `reportQuantities`. -/
@[req "REQ-36331-5.6.20.2-008"]
def servingResultEutra (measuresEutra : Bool) (reportQuantities : List Quantity)
    (measured : Quantity → Int) : List (Quantity × Int) :=
  if measuresEutra then reportQuantities.map fun q => (q, measured q) else []

/-- With NR carriers measured, the serving cell result holds both RSRP and
RSRQ, whatever the report quantities are. -/
@[req "REQ-36331-5.6.20.2-023"]
def servingResultNr (measuresNr : Bool) (measured : Quantity → Int) : List (Quantity × Int) :=
  if measuresNr then [(.rsrp, measured .rsrp), (.rsrq, measured .rsrq)] else []

theorem servingResultNr_covers (q : Quantity) (measured : Quantity → Int) :
    (q, measured q) ∈ servingResultNr true measured := by
  cases q <;> simp [servingResultNr]

/-- A beam and the value of the sorting quantity, the best first. -/
structure Beam where
  index : Nat
  value : Int
  deriving Repr, DecidableEq

/-- The reported beam indexes: the best one, then those above
`threshRS-Index`, at most `maxReportRS-Index`. -/
@[req "REQ-36331-5.6.20.2-021"]
def beamIndexes (maximum : Nat) (threshold : Option Int) : List Beam → List Nat
  | [] => []
  | best :: rest =>
    ((best :: (match threshold with
      | some t => rest.filter fun b => t < b.value
      | none => rest)).map (·.index)).take maximum

theorem beamIndexes_bounded (m : Nat) (t : Option Int) (l : List Beam) :
    (beamIndexes m t l).length ≤ m := by
  cases l with
  | nil => simp [beamIndexes]
  | cons b r =>
    simp only [beamIndexes, List.length_take]
    exact Nat.min_le_left _ _

/-- The beam measurement values are added when
`reportRS-IndexResultsNR` is true. -/
@[req "REQ-36331-5.6.20.2-022"]
def beamResults (report : Bool) (beams : List Beam) : List (Nat × Option Int) :=
  beams.map fun b => (b.index, if report then some b.value else none)

/-! ## End of the configuration (5.6.20.3, 5.6.20.4) -/

/-- `VarMeasIdleConfig` with T331. -/
structure IdleState where
  configured : Bool := true
  t331 : Bool := true
  deriving Repr, DecidableEq

/-- At the expiry or stop of T331 the configuration is released. -/
@[req "REQ-36331-5.6.20.3-001" "REQ-36331-5.6.20.3-002"]
def release (_s : IdleState) : IdleState := ⟨false, false⟩

/-- The validity area: entries of frequency and, optionally, cells. -/
abbrev ValidityArea := List (Nat × Option (List Nat))

def inValidityArea (area : ValidityArea) (frequency pci : Nat) : Bool :=
  area.any fun e => e.1 == frequency && (e.2.map (·.contains pci)).getD true

/-- A cell (re)selection while T331 runs: leaving the validity area list, or any
inter-RAT one, stops T331 and releases the configuration. -/
@[req "REQ-36331-5.6.20.4-001" "REQ-36331-5.6.20.4-002" "REQ-36331-5.6.20.4-003"]
def onReselection (s : IdleState) (interRat : Bool) (area : Option ValidityArea)
    (frequency pci : Nat) : IdleState :=
  if s.t331 && (interRat || (area.map fun a => !inValidityArea a frequency pci).getD false)
  then release s else s

@[req "REQ-36331-5.6.20.4-006" "REQ-36331-5.6.20.4-007"]
theorem inter_rat_releases (s : IdleState) (a : Option ValidityArea) (f p : Nat)
    (h : s.t331 = true) : onReselection s true a f p = ⟨false, false⟩ := by
  simp [onReselection, release, h]

theorem outside_area_releases (s : IdleState) (a : ValidityArea) (f p : Nat)
    (ht : s.t331 = true) (h : inValidityArea a f p = false) :
    onReselection s false (some a) f p = ⟨false, false⟩ := by
  simp [onReselection, release, ht, h]

/-- With `validityArea` configured instead, reselecting to a cell that the area
of its carrier frequency does not list stops T331 and releases; a frequency
without area does not. -/
@[req "REQ-36331-5.6.20.4-004" "REQ-36331-5.6.20.4-005"]
def onReselectionValidityArea (s : IdleState) (cellsOfFrequency : Option (List Nat))
    (pci : Nat) : IdleState :=
  if s.t331 && (cellsOfFrequency.map fun cells => !cells.contains pci).getD false
  then release s else s

theorem inside_area_keeps (s : IdleState) (a : ValidityArea) (f p : Nat)
    (h : inValidityArea a f p = true) : onReselection s false (some a) f p = s := by
  simp [onReselection, h]

/-! ## NB-IoT ANR measurements (5.6.24) -/

/-- The strongest cell found on a carrier of `anr-CarrierList`. -/
structure Found where
  pci : Nat
  nrsrp : Int
  cgiInfo : Nat
  deriving Repr, DecidableEq

structure AnrCarrier where
  frequency : Nat
  excluded : List Nat := []
  strongest : Option Found := none
  deriving Repr, DecidableEq

structure AnrEntry where
  frequency : Nat
  physCellId : Option Nat
  measResult : Option Int
  lastServing : Option Int
  cgiInfo : Option Nat
  deriving Repr, DecidableEq

/-- An entry per configured carrier: the strongest cell unless excluded, with
its global identity when above the quality threshold. -/
@[req "REQ-36331-5.6.24.1-003" "REQ-36331-5.6.24.1-004" "REQ-36331-5.6.24.1-005"
  "REQ-36331-5.6.24.1-007"]
def anrEntry (threshold lastServing : Int) (c : AnrCarrier) : AnrEntry :=
  match c.strongest.filter fun f => !c.excluded.contains f.pci with
  | none => ⟨c.frequency, none, none, none, none⟩
  | some f =>
    ⟨c.frequency, some f.pci, some f.nrsrp, some lastServing,
      if threshold < f.nrsrp then some f.cgiInfo else none⟩

theorem cgi_only_above_threshold (t l : Int) (c : AnrCarrier) (g : Nat)
    (h : (anrEntry t l c).cgiInfo = some g) :
    ∃ f, c.strongest = some f ∧ t < f.nrsrp ∧ f.cgiInfo = g := by
  unfold anrEntry at h
  split at h
  · cases h
  · next f hf =>
    split at h
    · next ht =>
      exact ⟨f, (Option.filter_eq_some_iff.mp hf).1, ht, Option.some.inj h⟩
    · cases h

/-- For a strongest cell that is not excluded, the entry holds the last results
of the serving cell and those of the cell, with its global identity exactly when
above the quality threshold. -/
@[req "REQ-36331-5.6.24.1-008" "REQ-36331-5.6.24.1-009" "REQ-36331-5.6.24.1-010"]
theorem anrEntry_fields (t l : Int) (c : AnrCarrier) (f : Found)
    (hf : c.strongest = some f) (hx : f.pci ∉ c.excluded) :
    (anrEntry t l c).lastServing = some l ∧ (anrEntry t l c).measResult = some f.nrsrp ∧
      (anrEntry t l c).cgiInfo = if t < f.nrsrp then some f.cgiInfo else none := by
  simp [anrEntry, hf, Option.filter, hx]

theorem excluded_cell_is_not_reported (t l : Int) (c : AnrCarrier) (f : Found)
    (hf : c.strongest = some f) (hx : f.pci ∈ c.excluded) :
    (anrEntry t l c).physCellId = none := by
  simp [anrEntry, hf, Option.filter, hx]

/-- The report: the serving cell results, the entries and the time since the
configuration was received; the configuration is then released. -/
structure AnrReport where
  serving : Int
  entries : List AnrEntry
  relativeTimeStamp : Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.6.24.1-001" "REQ-36331-5.6.24.1-002" "REQ-36331-5.6.24.1-011"
  "REQ-36331-5.6.24.1-012"]
def performAnr (threshold serving : Int) (carriers : List AnrCarrier)
    (configuredAt now : Nat) : AnrReport × Option (List AnrCarrier) :=
  (⟨serving, carriers.map (anrEntry threshold serving), now - configuredAt⟩, none)

/-- The UE may discard ANR data 96 hours after the configuration, at power off,
detach or on entering another RAT. -/
@[req "REQ-36331-5.6.24.1-006"]
def mayDiscardAnr (hoursSinceConfiguration : Nat) (powerOffOrDetach otherRat : Bool) : Bool :=
  96 ≤ hoursSinceConfiguration || powerOffOrDetach || otherRat

end FiveGLean.TS36331.Procs.IdleAndAnr
