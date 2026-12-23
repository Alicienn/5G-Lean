/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: the remaining field descriptions

CSI resources and triggers, DM-RS bundling, lists identified by two IEs,
rate matching bitmaps, reference time, system information change rules and
identities.
-/

namespace FiveGLean.TS38331.FieldMisc

open FiveGLean.Spec

/-! ## Lists extended by a second list -/

/-- A list and its size extension form one list: an entry created through one
can be modified or released through the other. -/
@[req "REQ-38331-6.3.2-245" "REQ-38331-6.3.2-493"]
def singleList {α : Type} (main sizeExt : List (Nat × α)) : List (Nat × α) := main ++ sizeExt

/-- Modify an entry of the single list by identity, whichever list created
it. -/
def modify {α : Type} (entries : List (Nat × α)) (id : Nat) (value : α) : List (Nat × α) :=
  entries.map fun e => if e.1 == id then (e.1, value) else e

theorem modify_keeps_ids {α : Type} (l : List (Nat × α)) (i : Nat) (v : α) :
    (modify l i v).map (·.1) = l.map (·.1) := by
  unfold modify
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  dsimp only [Function.comp]
  split <;> rfl

/-- A CORESET configured with the identity of the common one replaces it. -/
@[req "REQ-38331-6.3.2-246"]
def coresetFor {α : Type} (dedicated : Option α) (common : α) : α := dedicated.getD common

/-! ## Extended fields -/

@[req "REQ-38331-6.3.2-001" "REQ-38331-6.3.2-082" "REQ-38331-6.3.2-375" "REQ-38331-6.3.2-300"]
def extendedValue {α : Type} (base : α) (extended : Option α) : α := extended.getD base

@[req "REQ-38331-6.3.2-301" "REQ-38331-6.3.2-302" "REQ-38331-6.3.2-226"]
def spatialRelationId (base : Nat) (v1610 : Option Nat) : Nat := v1610.getD base

/-- A field present in an LTM candidate or with an LTM report configuration is
ignored. -/
@[req "REQ-38331-6.3.2-236" "REQ-38331-6.3.2-086" "REQ-38331-6.3.2-117"]
def ignoredForLtm {α : Type} (ltm : Bool) (value : Option α) : Option α :=
  if ltm then none else value

@[req "REQ-38331-6.3.2-106" "REQ-38331-6.3.2-177" "REQ-38331-6.3.2-178" "REQ-38331-6.3.2-090"]
def replacedBy {α : Type} (replacement : Option α) (value : Option α) : Option α :=
  if replacement.isSome then replacement else value

/-! ## CSI resources, triggers and reports -/

@[req "REQ-38331-6.3.2-060"]
def cliRssiResource (configured : Bool) (resource : Nat) : Option Nat :=
  if configured then some resource else none

@[req "REQ-38331-6.3.2-083" "REQ-38331-6.3.2-084"]
def csiRequestAllowed (sameFrequencyRange activeTime : Bool) : Bool :=
  sameFrequencyRange || activeTime

@[req "REQ-38331-6.3.2-085" "REQ-38331-6.3.2-087" "REQ-38331-6.3.2-089"]
def qclSource {α : Type} (applyIndicated : Bool) (indicated qclInfo : α) : α :=
  if applyIndicated then indicated else qclInfo

/-- The CSI-IM resource set has as many resources as the NZP-CSI-RS set. -/
@[req "REQ-38331-6.3.2-088"]
def csiImMatches (csiIm nzp : List Nat) : Bool := csiIm.length == nzp.length

@[req "REQ-38331-6.3.2-091"]
def csiRsBandwidth (configured bwp : Nat) : Nat := min configured bwp

@[req "REQ-38331-6.3.2-093"]
def loggedCsi (periodicity : Nat) (slot : Nat) : Bool := slot % periodicity == 0

/-- With group based beam reporting a periodic or semi-persistent
configuration holds two resource sets. -/
@[req "REQ-38331-6.3.2-107" "REQ-38331-6.3.2-108"]
def groupReportingValid (groupBased : Bool) (resourceSets : Nat) : Bool :=
  !groupBased || resourceSets == 2

/-- In a pair, one resource is in each group. -/
@[req "REQ-38331-6.3.2-237"]
def pairValid (pair : Nat × Nat) (group1 group2 : List Nat) : Bool :=
  group1.contains pair.1 && group2.contains pair.2

/-- Without the repetition flag set to on, the UE may not assume one spatial
filter. -/
@[req "REQ-38331-6.3.2-238"]
def mayAssumeSameFilter (repetition : Option Bool) : Bool := repetition == some true

/-! ## DM-RS bundling -/

@[req "REQ-38331-6.3.2-118" "REQ-38331-6.3.2-120"]
def bundlingValid (value maximum : Nat) : Bool := decide (value ≤ maximum)

/-- The default time domain window is the shorter of the transmission and the
maximum duration. -/
@[req "REQ-38331-6.3.2-119" "REQ-38331-6.3.2-121" "REQ-38331-6.3.2-122"]
def bundlingWindow (configured : Option Nat) (transmission maximum : Nat) : Nat :=
  configured.getD (min transmission maximum)

theorem default_window_valid (t m : Nat) : bundlingValid (bundlingWindow none t m) m = true := by
  simp [bundlingValid, bundlingWindow, Nat.min_le_right]

@[req "REQ-38331-6.3.2-123" "REQ-38331-6.3.2-124" "REQ-38331-6.3.2-125" "REQ-38331-6.3.2-311"]
def groupHopping (cellSpecific ueDisables msg3 : Bool) : Bool :=
  cellSpecific && (msg3 || !ueDisables)

@[req "REQ-38331-6.3.2-126"]
theorem msg3_keeps_cell_setting (d : Bool) : groupHopping true d true = true := by
  simp [groupHopping]

/-! ## Resource blocks and rate matching -/

@[req "REQ-38331-6.3.2-376" "REQ-38331-6.3.2-377"]
def rateMatched (resourceBlocks symbols : List Bool) : List (Nat × Nat) :=
  (resourceBlocks.zipIdx.filter (·.1)).flatMap fun rb =>
    (symbols.zipIdx.filter (·.1)).map fun s => (rb.2, s.2)

/-- A bit that is not set matches nothing. -/
theorem nothing_without_bits (symbols : List Bool) : rateMatched [false] symbols = [] := rfl

@[req "REQ-38331-6.3.2-277" "REQ-38331-6.3.2-314"]
def harqBits (configured : Nat) (bits : List Bool) : List Bool := bits.take configured

/-- The time domain allocation is the one the grant or assignment selects. -/
@[req "REQ-38331-6.3.2-278" "REQ-38331-6.3.2-315"]
def selectedAllocation {α : Type} (list : List α) (index : Nat) : Option α := list[index]?

/-! ## Forwarding, positioning and measurement gaps -/

/-- All resources of a forwarding set have the same periodicity. -/
@[req "REQ-38331-6.3.2-220" "REQ-38331-6.3.2-221"]
def samePeriodicity (periods : List Nat) : Bool := periods.all fun p => periods.all (p == ·)

@[req "REQ-38331-6.3.2-225"]
def prsSetFits (duration periodicity : Nat) : Bool := decide (duration ≤ periodicity)

@[req "REQ-38331-6.3.2-165"]
def measPrsOffset (mapping startTime : Nat) : Nat := mapping + startTime

@[req "REQ-38331-6.3.2-239"]
def odSsbPeriodValid (value : Nat) (ssbPeriodicity : Option Nat) : Bool :=
  ssbPeriodicity.all (value ≤ ·)

/-! ## Gap requirement indications -/

@[req "REQ-38331-6.3.2-222" "REQ-38331-6.3.2-223" "REQ-38331-6.3.2-224"]
def servingCellIndication (interruptionFreeBwp : Bool) (measured : String) : String :=
  if interruptionFreeBwp then "no-gap" else measured

/-! ## Identity ranges -/

structure PciRange where
  start : Nat
  range : Option Nat := none
  deriving Repr, DecidableEq

/-- The identities of a range; without `range` only the first one. -/
@[req "REQ-38331-6.3.2-242" "REQ-38331-6.3.2-243"]
def pcis (r : PciRange) : List Nat := (List.range (r.range.getD 1)).map (r.start + ·)

theorem default_range (s : Nat) : pcis { start := s } = [s] := rfl

/-- Ranges of one field may overlap: the identity set is their union. -/
@[req "REQ-38331-6.3.2-241" "REQ-38331-6.3.2-169"]
def allPcis (ranges : List PciRange) : List Nat := (ranges.flatMap pcis).eraseDups

/-! ## Reference time -/

@[req "REQ-38331-6.3.2-378" "REQ-38331-6.3.2-379"]
def timeReference (dlInformation uePdcDisabled rxTxRequested : Bool) : Bool :=
  dlInformation && (uePdcDisabled || rxTxRequested)

/-- In an NTN cell the indicated time holds at the reference point: the UE
takes the propagation delay into account. -/
@[req "REQ-38331-6.3.2-380"]
def ntnUeTime (indicated delayToReferencePoint : Nat) : Nat := indicated + delayToReferencePoint

/-! ## Changes that are not notified -/

inductive SiField where
  | referenceTime
  | rachResources
  | repetitionResources
  | broadcastStatus
  | other
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-381" "REQ-38331-6.3.2-490" "REQ-38331-6.3.2-491" "REQ-38331-6.3.2-492"]
def notified (f : SiField) : Bool := f == .other

/-! ## Activation and release -/

@[req "REQ-38331-6.3.2-058" "REQ-38331-6.3.2-059"]
def releaseCfrSps (configured released : List Nat) : List Nat :=
  configured.filter fun i => !released.contains i

@[req "REQ-38331-6.3.2-382" "REQ-38331-6.3.2-383"]
def repetitionScheme (slotBased fdmTdm received : Bool) : Bool × Bool :=
  if received then (false, false) else (slotBased, fdmTdm)

@[req "REQ-38331-6.3.2-372" "REQ-38331-6.3.2-373" "REQ-38331-6.3.2-374"]
def monitoredRs (configured : List (Nat × Bool)) (maxPerSet : Nat) : List Nat :=
  if configured.length ≤ maxPerSet then configured.map (·.1)
  else (configured.filter (·.2)).map (·.1)

@[req "REQ-38331-6.3.2-288"]
def tacCountValid (tacs : List (List Nat)) (maximum : Nat) : Bool :=
  decide (tacs.flatten.eraseDups.length ≤ maximum)

@[req "REQ-38331-6.3.2-299" "REQ-38331-6.3.2-313"]
def withinListLimit (entries maximum : Nat) : Bool := decide (entries ≤ maximum)

/-- An absent additional PRB offset is zero. -/
@[req "REQ-38331-6.3.2-298"]
def additionalPrbOffset (configured : Option Nat) : Nat := configured.getD 0

@[req "REQ-38331-6.3.2-312"]
def ignoredIfReceived {α : Type} (_value : Option α) : Option α := none

/-! ## Miscellaneous field rules -/

@[req "REQ-38331-6.3.2-002"]
def samePropertiesOf (associated1 associated2 : Nat) : Bool := associated1 == associated2

@[req "REQ-38331-6.3.2-061" "REQ-38331-6.3.2-062" "REQ-38331-6.3.2-063"]
def conditionalAfterFailure (firstSelectionCandidate : Bool) (skCounters : List Nat) :
    Option Nat :=
  if firstSelectionCandidate then skCounters.head? else none

inductive OffsetTemp where
  | finite (db : Nat)
  | infinity
  deriving Repr, DecidableEq

/-- `Qoffsettemp`, with its value when the field is absent. -/
@[req "REQ-38331-6.3.2-081"]
def qOffsetTemp : Option Nat → OffsetTemp
  | none => .infinity
  | some d => .finite d

@[req "REQ-38331-6.3.2-138"]
def ephemerisFormat (stateVector : Bool) : String :=
  if stateVector then "ECEF position and velocity" else "ECI orbital parameters"

@[req "REQ-38331-6.3.2-139"]
def redCapExclusive (redCap eRedCap : Bool) : Bool := !(redCap && eRedCap)

@[req "REQ-38331-6.3.2-179" "REQ-38331-6.3.2-219"]
def sameOrderLists {α : Type} (first second : List α) : Bool := first.length == second.length

/-! ## Examples -/

#guard pcis { start := 4, range := some 3 } = [4, 5, 6]
#guard bundlingWindow none 8 4 = 4
#guard rateMatched [true, false] [false, true] = [(0, 1)]

end FiveGLean.TS38331.FieldMisc
