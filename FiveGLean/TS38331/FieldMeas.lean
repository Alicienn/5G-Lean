/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: measurement related fields

Fields of the measurement objects, reporting configurations, CSI reporting,
high speed operation and measurement results: how the UE uses them, what
replaces what, and in which messages a result may appear.
-/

namespace FiveGLean.TS38331.FieldMeas

open FiveGLean.Spec

/-! ## Measurement objects -/

@[req "REQ-38331-6.3.2-195"]
def cliBandwidth (configured activeBwp : Nat) : Nat := min configured activeBwp

theorem cli_within_bwp (c b : Nat) : cliBandwidth c b ≤ b := Nat.min_le_right ..

@[req "REQ-38331-6.3.2-196" "REQ-38331-6.3.2-197"]
def rsrqAssumptions (twoPorts wideband : Bool) : Nat × Bool := (if twoPorts then 2 else 1, wideband)

/-- A wider RSRQ bandwidth may be used only from 50 resource blocks. -/
@[req "REQ-38331-6.3.2-198"]
def widebandAllowed (flag : Bool) (allowedBandwidthRb : Nat) : Bool :=
  !flag || decide (50 ≤ allowedBandwidthRb)

@[req "REQ-38331-6.3.2-199" "REQ-38331-6.3.2-200" "REQ-38331-6.3.2-201"]
def measuredBand (objectBand : Nat) (_pscellThere : Bool) : Nat := objectBand

/-- Without `rmtc-SubframeOffset` the UE draws one uniformly from the period. -/
@[req "REQ-38331-6.3.2-202"]
def rmtcOffset (configured : Option Nat) (draw period : Nat) : Nat :=
  configured.getD (draw % period)

theorem drawn_offset_in_period (draw period : Nat) (h : 0 < period) :
    rmtcOffset none draw period < period := Nat.mod_lt _ h

/-- SSB index derivation from the timing of any detected cell; CSI-RS
resources then need it. -/
@[req "REQ-38331-6.3.2-203" "REQ-38331-6.3.2-204"]
def deriveSsbValid (csiRsWithSsb deriveSsbIndexFromCell : Bool) : Bool :=
  !csiRsWithSsb || deriveSsbIndexFromCell

/-! ## Reporting configurations -/

structure ReportFlags where
  bestPerFrequency : Bool := false
  onlyWhenBestChanged : Option Nat := none
  reportOnLeave : Bool := false
  useT312 : Bool := false
  deriving Repr, DecidableEq

/-- Report only when the best cell, or the two best cells, changed. -/
@[req "REQ-38331-6.3.2-388" "REQ-38331-6.3.2-389" "REQ-38331-6.3.2-395"]
def shouldReport (f : ReportFlags) (previousBest best : List Nat) : Bool :=
  match f.onlyWhenBestChanged with
  | some n => previousBest.take n != best.take n
  | none => true

theorem unchanged_best_not_reported (f : ReportFlags) (n : Nat) (l : List Nat)
    (h : f.onlyWhenBestChanged = some n) : shouldReport f l l = false := by
  simp [shouldReport, h]

@[req "REQ-38331-6.3.2-390" "REQ-38331-6.3.2-391" "REQ-38331-6.3.2-394" "REQ-38331-6.3.2-384"]
def reportsOnLeave (flag leftCondition : Bool) : Bool := flag && leftCondition

@[req "REQ-38331-6.3.2-392" "REQ-38331-6.3.2-396" "REQ-38331-6.3.2-393"]
def rsIndexContents (withMeasurements : Bool) (indices : List (Nat × Int)) :
    List (Nat × Option Int) :=
  indices.map fun i => (i.1, if withMeasurements then some i.2 else none)

/-- The delay measurements ignore the cell quantities and cell count. -/
@[req "REQ-38331-6.3.2-397" "REQ-38331-6.3.2-398"]
def cellQuantities {α : Type} (delayMeasurement : Bool) (quantities : α) (none' : α) : α :=
  if delayMeasurement then none' else quantities

@[req "REQ-38331-6.3.2-399" "REQ-38331-6.3.2-400"]
def sftdInGaps (useIdlePeriods ssbConfigured : Bool) : Bool := useIdlePeriods && ssbConfigured

/-- Cell individual offsets of the reporting configuration replace those of the
measurement object. -/
@[req "REQ-38331-6.3.2-401" "REQ-38331-6.3.2-387"]
def cellOffset (fromObject : Int) (fromReport : Option Int) : Int := fromReport.getD fromObject

/-- UTRA-FDD quantities replace `reportQuantity`. -/
@[req "REQ-38331-6.3.2-385" "REQ-38331-6.3.2-386"]
def interRatQuantity {α : Type} (base : α) (utra : Option α) : α := utra.getD base

/-! ## CSI reporting -/

/-- Versions of a CSI report field: the newest present one counts. -/
@[req "REQ-38331-6.3.2-098" "REQ-38331-6.3.2-099"]
def newest {α : Type} (base : α) (extensions : List (Option α)) : α :=
  (extensions.filterMap id).getLastD base

theorem newest_without_extension {α : Type} (b : α) : newest b [none, none] = b := rfl

@[req "REQ-38331-6.3.2-094" "REQ-38331-6.3.2-095" "REQ-38331-6.3.2-097"]
def csiSubbands (subbandCqi subbandPmi : Bool) (bands : List Nat) : List Nat × List Nat :=
  (if subbandCqi then bands else [], if subbandPmi then bands else [])

/-- Without a reporting band the subband fields are ignored; some fields are
only configured with others. -/
@[req "REQ-38331-6.3.2-096" "REQ-38331-6.3.2-103" "REQ-38331-6.3.2-104"]
def usedWith {α : Type} (requirement : Bool) (value : Option α) : Option α :=
  if requirement then value else none

/-- The report slot offset is the one the DCI selects from the configured
list; for 480 and 960 kHz the extended lists replace the others. -/
@[req "REQ-38331-6.3.2-100" "REQ-38331-6.3.2-101" "REQ-38331-6.3.2-105" "REQ-38331-6.3.2-102"]
def reportSlotOffset (scsIs480Or960 : Bool) (base extended : List Nat) (dci : Nat) : Option Nat :=
  (if scsIs480Or960 && !extended.isEmpty then extended else base)[dci]?

/-! ## CSI-RS resources for mobility -/

structure MobilityResource where
  associatedSsb : Option Nat := none
  cellTiming : Option Nat := none
  refServCell : Nat := 0
  deriving Repr, DecidableEq

inductive TimingSource where
  | ssb (index : Nat)
  | cell (id : Nat)
  | servingCell (index : Nat)
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-112" "REQ-38331-6.3.2-113" "REQ-38331-6.3.2-110"]
def timing (r : MobilityResource) : TimingSource :=
  match r.associatedSsb, r.cellTiming with
  | some s, _ => .ssb s
  | none, some c => .cell c
  | none, none => .servingCell r.refServCell

/-- The timing serving cell is only needed when some resource has no SSB and
is in the band of the resources. -/
@[req "REQ-38331-6.3.2-109" "REQ-38331-6.3.2-111" "REQ-38331-6.3.2-114"]
def refServCellValid (present sameBand : Bool) (resources : List MobilityResource) : Bool :=
  !present || (sameBand && resources.any fun r => r.associatedSsb.isNone)

/-- The number of ports set in the bitmap depends on the row of the table. -/
@[req "REQ-38331-6.3.2-115" "REQ-38331-6.3.2-116"]
def bitmapValid (bitmap : List Bool) (allowed : Nat) : Bool := (bitmap.filter id).length ≤ allowed

/-! ## High speed operation -/

structure HighSpeed where
  signalled : Bool
  supported : Bool
  deriving Repr, DecidableEq

/-- Each enhancement applies when signalled and supported. -/
@[req "REQ-38331-6.3.2-153" "REQ-38331-6.3.2-154" "REQ-38331-6.3.2-156" "REQ-38331-6.3.2-157"]
def enhanced (h : HighSpeed) : Bool := h.signalled && h.supported

@[req "REQ-38331-6.3.2-158" "REQ-38331-6.3.2-159" "REQ-38331-6.3.2-160" "REQ-38331-6.3.2-161"]
def enhancedRrm (signals : List HighSpeed) : List Bool := signals.map enhanced

@[req "REQ-38331-6.3.2-162" "REQ-38331-6.3.2-163" "REQ-38331-6.3.2-164"]
theorem unsupported_never_enhanced (h : HighSpeed) (hs : h.supported = false) :
    enhanced h = false := by simp [enhanced, hs]

inductive Deployment where
  | unidirectional
  | bidirectional
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-155"]
def deployment (field : Option Bool) : Option Deployment :=
  field.map fun bidirectional => if bidirectional then .bidirectional else .unidirectional

/-! ## LTM CSI reporting -/

inductive LtmReportType where
  | gnbScheduled
  | eventTriggered
  | executionCondition
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-170" "REQ-38331-6.3.2-171"]
def measuredCandidates (configured : Option (List Nat)) (associated : List Nat) : List Nat :=
  configured.getD associated

/-- `ltm-ReportContent-r18` is ignored in a candidate, with event triggering
and with an early CSI report configuration. -/
@[req "REQ-38331-6.3.2-172" "REQ-38331-6.3.2-173"]
def reportContentUsed (inCandidate earlyCsi : Bool) (t : LtmReportType) : Bool :=
  !inCandidate && t != .eventTriggered && !earlyCsi

@[req "REQ-38331-6.3.2-174" "REQ-38331-6.3.2-175" "REQ-38331-6.3.2-176"]
def ltmOffset (semiPersistentOnPusch includeSpCell : Bool) (offset : Int) : Int × Bool :=
  (if semiPersistentOnPusch then 0 else offset, includeSpCell)

/-! ## Gaps, idle measurements and results -/

@[req "REQ-38331-6.3.2-190"]
def gapLength (mgl : Nat) (mglR16 : Option Nat) : Nat := mglR16.getD mgl

/-- The first listed band that the UE supports represents the frequency. -/
@[req "REQ-38331-6.3.2-191" "REQ-38331-6.3.2-192"]
def bandFor (listed : List Nat) (supported : List Nat) : Option Nat :=
  listed.find? supported.contains

theorem band_is_supported (l s : List Nat) (b : Nat) (h : bandFor l s = some b) :
    b ∈ s ∧ b ∈ l := by
  refine ⟨?_, List.mem_of_find?_eq_some h⟩
  simpa using List.find?_some h

@[req "REQ-38331-6.3.2-193" "REQ-38331-6.3.2-194"]
def idleBeams (includeBeams withMeasurements : Bool) (beams : List (Nat × Int)) :
    List (Nat × Option Int) :=
  if includeBeams then rsIndexContents withMeasurements beams else []

inductive Report where
  | successHandover
  | successPsCell
  | radioLinkFailure
  | scgFailure
  deriving Repr, DecidableEq

/-- Which reports may carry each kind of result field. -/
@[req "REQ-38331-6.3.2-205" "REQ-38331-6.3.2-206"]
def successFieldAllowed (onlyRlf : Bool) (r : Report) : Bool :=
  if onlyRlf then r = .radioLinkFailure else r = .successHandover || r = .successPsCell

@[req "REQ-38331-6.3.2-208" "REQ-38331-6.3.2-209"]
def failureFieldAllowed : Report → Bool
  | .radioLinkFailure | .scgFailure => true
  | _ => false

/-- Distances are rounded down to steps of 50 m. -/
@[req "REQ-38331-6.3.2-207"]
def distanceStep (metres : Nat) : Nat := metres / 50

theorem distance_floor (d : Nat) : distanceStep d * 50 ≤ d ∧ d < (distanceStep d + 1) * 50 := by
  unfold distanceStep
  omega

/-! ## Examples -/

#guard cellOffset 3 (some 5) = 5
#guard bandFor [78, 41] [41, 77] = some 41
#guard reportSlotOffset true [1, 2] [4, 8] 1 = some 8
#guard distanceStep 149 = 2

end FiveGLean.TS38331.FieldMeas
