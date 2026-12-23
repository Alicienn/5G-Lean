/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PrachOccasions

/-!
# TS 38.213 clause 8.1: PRACH triggering, configuration, adaptation and ordering

The validity of occasions, the SS/PBCH block mapping and the repetition sets are in
`PrachOccasions`.
-/

namespace FiveGLean.TS38213.PrachRules

/-! ### Triggering and configuration -/

inductive Trigger | higherLayers | pdcchOrder | ltmCommand
  deriving Repr, DecidableEq

structure Config where
  preambleIndex : Nat
  scsKhz : Nat
  targetPowerDbm : Int
  raRnti : Option Nat
  resource : Nat

/-- Higher layers, a PDCCH order or an LTM cell switch command trigger PRACH; the configuration
is the cell PRACH configuration plus preamble index, SCS, target power, RA-RNTI and resource. -/
@[req "REQ-38213-8.1-001" "REQ-38213-8.1-002" "REQ-38213-8.1-003" "REQ-38213-8.1-004"]
def configure (_t : Trigger) (c : Config) : Config := c

/-- The PRACH uses the selected format and power, on one occasion or on a set of repetitions
with the same spatial filter. -/
@[req "REQ-38213-8.1-006"]
def occasionsUsed (repetitions : Nat) (set : List Nat) : List Nat := set.take repetitions

theorem occasionsUsed_length (r : Nat) (s : List Nat) : (occasionsUsed r s).length ≤ r :=
  List.length_take_le _ _

/-! ### `rach-ConfigAdapt` -/

/-- Adaptation parameters are optional, and both configurations use the same preamble
format. -/
@[req "REQ-38213-8.1-007" "REQ-38213-8.1-009"]
def formatsOk (common : Nat) (adapt : Option Nat) : Bool := adapt.all (· == common)

/-- Table 8.1-0: mask index `i` of 0 to 3 is the first half, quarter, eighth or sixteenth of
the association periods of `K_mask` association pattern periods. -/
@[req "REQ-38213-8.1-010" "REQ-38213-8.1-011" "REQ-38213-8.1-012"]
def maskFraction (index : Nat) : Option Nat := if index < 4 then some (2 ^ (index + 1)) else none

theorem maskFraction_table : maskFraction 0 = some 2 ∧ maskFraction 1 = some 4 ∧
    maskFraction 2 = some 8 ∧ maskFraction 3 = some 16 := ⟨rfl, rfl, rfl, rfl⟩

/-- Adapted occasions are available when a DCI format 1_0 with P-RNTI or C-RNTI indicates it;
with P-RNTI for `validityDurationForRACH-Adaptation` from the first frame of the SI
modification period. -/
@[req "REQ-38213-8.1-017" "REQ-38213-8.1-018"]
def adaptedAvailable (indicated : Bool) (start duration frame : Nat) : Bool :=
  indicated && start ≤ frame && frame < start + duration

/-! ### Which SS/PBCH blocks are referred to -/

/-- With `OD-SSB-Config` the SS/PBCH blocks are the union of the on-demand ones and of those of
`ssb-PositionsInBurst`; with `ssb-BurstPeriodicityList` the serving cell periodicity. -/
@[req "REQ-38213-8.1-019" "REQ-38213-8.1-020" "REQ-38213-8.1-022" "REQ-38213-8.1-023"]
def referredSsbs (provided : Option (List Nat)) (onDemand : List Nat) : List Nat :=
  match provided with
  | none => onDemand.eraseDups
  | some p => (p ++ onDemand).eraseDups

@[req "REQ-38213-8.1-021"]
def referredPeriodicity (burstList : Bool) (serving configured : Nat) : Nat :=
  if burstList then serving else configured

/-! ### SS/PBCH blocks per occasion -/

/-- A PRACH mask index restricts the transmission to a subset of the occasions of the SS/PBCH
block within a mapping cycle. -/
@[req "REQ-38213-8.1-026" "REQ-38213-8.1-029"]
def maskedOccasions (mask : Nat → Bool) (occasions : List Nat) : List Nat := occasions.filter mask

/-- The source of `N` (SS/PBCH blocks per occasion) depends on the procedure. -/
inductive Procedure
  | type2Separate | featureCombination | linkRecovery | dedicatedCfra | candidateCell
  deriving Repr, DecidableEq

@[req "REQ-38213-8.1-027" "REQ-38213-8.1-028" "REQ-38213-8.1-034" "REQ-38213-8.1-035"]
def ssbPerRoSource : Procedure → String
  | .type2Separate => "msgA-SSB-PerRACH-OccasionAndCB-PreamblesPerSSB"
  | .featureCombination => "ssb-perRACH-OccasionAndCB-PreamblesPerSSB"
  | .linkRecovery => "ssb-perRACH-Occasion (BeamFailureRecoveryConfig)"
  | .dedicatedCfra => "ssb-perRACH-Occasion (RACH-ConfigDedicated)"
  | .candidateCell => "ssb-PerRACH-Occasion-r18"

@[req "REQ-38213-8.1-036"]
theorem ssbPerRoSource_candidate :
    ssbPerRoSource .candidateCell = "ssb-PerRACH-Occasion-r18" := rfl

/-- SS/PBCH blocks are mapped separately to the adapted occasions and to the others. -/
@[req "REQ-38213-8.1-040"]
def mappings (common adapted : List Nat) : List (List Nat) := [common, adapted]

/-! ### PDCCH order and ordering of occasions -/

/-- With a non zero preamble index the mask index gives the occasion among those of the
indicated SS/PBCH block, on the indicated cell. -/
@[req "REQ-38213-8.1-056"]
def orderedOccasion (preamble mask : Nat) (occasionsOfSsb : List Nat) : Option Nat :=
  if preamble = 0 then none else occasionsOfSsb[mask]?

/-- Occasions of the indicated preamble are ordered by frequency index, then time index in the
slot, then slot: the key of clause 8.1. -/
@[req "REQ-38213-8.1-064" "REQ-38213-8.1-065" "REQ-38213-8.1-066" "REQ-38213-8.1-067"]
def orderKey (nFreq nTime freq time slot : Nat) : Nat :=
  Prach.occasionOrder nFreq nTime freq time slot

/-- The sets of repetition occasions are formed per time period with the same ordering
(frequency first, then time), per frequency resource index. -/
@[req "REQ-38213-8.1-071" "REQ-38213-8.1-073" "REQ-38213-8.1-074" "REQ-38213-8.1-075"]
def setStarts (nRep total : Nat) (offset : Option Nat) : List Nat := Prach.setStarts nRep total offset

@[req "REQ-38213-8.1-076" "REQ-38213-8.1-077" "REQ-38213-8.1-078"]
theorem setStarts_fit (nRep total : Nat) (offset : Option Nat) (s : Nat)
    (h : s ∈ setStarts nRep total offset) : s + nRep ≤ total :=
  Prach.setStarts_fit nRep total offset s h

/-- In CFRA with repetitions the group offset is that of the feature combination with the same
repetition number. -/
@[req "REQ-38213-8.1-081"]
def cfraOffset (offsets : List (Nat × Nat)) (repetitions : Nat) : Option Nat :=
  offsets.lookup repetitions

/-- With `csirs-ResourceList`, `ra-OccasionList` gives the occasions of the CSI-RS, indexed
anew in each association pattern period. -/
@[req "REQ-38213-8.1-082" "REQ-38213-8.1-083"]
def csiRsOccasions (occasions : List Nat) (perPeriod : Nat) : List Nat :=
  occasions.map (· % perPeriod)

/-! ### SS/PBCH block index of a candidate block -/

/-- For unpaired spectrum the SS/PBCH block index is the one of the configuration that applies
to the cell: the cell ones, or those of the LTM candidate cell. -/
@[req "REQ-38213-8.1-085" "REQ-38213-8.1-087" "REQ-38213-8.1-089"]
def ssbIndexOf (candidateCell : Bool) (cell ltm : List Nat) (i : Nat) : Option Nat :=
  if candidateCell then ltm[i]? else cell[i]?

@[req "REQ-38213-8.1-094" "REQ-38213-8.1-104"]
theorem ssbIndexOf_candidate (cell ltm : List Nat) (i : Nat) :
    ssbIndexOf true cell ltm i = ltm[i]? := rfl

/-- An occasion that starts in an SBFD symbol and ends in a non-SBFD one is valid only with
`sbfd-RACH-DualConfig` and `sbfd-RACH-DualConfig-ValidRO-AcrossSymbolTypes`. -/
@[req "REQ-38213-8.1-100"]
def acrossSymbolTypesValid (crosses dualConfig acrossAllowed : Bool) : Bool :=
  !crosses || (dualConfig && acrossAllowed)

end FiveGLean.TS38213.PrachRules
