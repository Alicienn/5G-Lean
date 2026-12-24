/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.McsSelect
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FieldPhy

/-!
# TS 38.331 clause 6.3.2: configured grant and PDSCH configuration fields

Most of these descriptions say which of two versions of a field counts. A
later release adds an extended field; a UE that reads it ignores the original.
That rule is `override`, and each family of fields is an instance of it.
-/

namespace FiveGLean.TS38331.FieldSched

open FiveGLean.Spec

/-- The value of an extended field replaces the original one. -/
def override {α : Type} (original : α) (extended : Option α) : α := extended.getD original

theorem override_present {α : Type} (a b : α) : override a (some b) = b := rfl

theorem override_absent {α : Type} (a : α) : override a none = a := rfl

/-! ## Configured grant -/

structure ConfiguredGrant where
  slots : Nat
  harqOffset : Nat
  harqOffset2 : Nat
  harqProcesses : Nat
  periodicity : Nat
  precodingAndLayers : Nat
  repK : Nat
  timeDomainAllocation : Nat
  timeDomainOffset : Nat
  deriving Repr, DecidableEq

structure Extensions where
  slots : Option Nat := none
  harqOffset : Option Nat := none
  harqOffset2 : Option Nat := none
  harqProcesses : Option Nat := none
  periodicity : Option Nat := none
  precodingAndLayers : Option Nat := none
  repK : Option Nat := none
  timeDomainAllocation : Option Nat := none
  timeDomainOffset : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-066" "REQ-38331-6.3.2-067" "REQ-38331-6.3.2-068" "REQ-38331-6.3.2-072"]
def effectiveHarq (c : ConfiguredGrant) (e : Extensions) : Nat × Nat × Nat × Nat :=
  (override c.slots e.slots, override c.harqOffset e.harqOffset,
    override c.harqOffset2 e.harqOffset2, override c.harqProcesses e.harqProcesses)

@[req "REQ-38331-6.3.2-074" "REQ-38331-6.3.2-075" "REQ-38331-6.3.2-076" "REQ-38331-6.3.2-078"]
def effectiveTransmission (c : ConfiguredGrant) (e : Extensions) : Nat × Nat × Nat × Nat :=
  (override c.periodicity e.periodicity, override c.precodingAndLayers e.precodingAndLayers,
    override c.repK e.repK, override c.timeDomainAllocation e.timeDomainAllocation)

@[req "REQ-38331-6.3.2-079"]
def effectiveOffset (c : ConfiguredGrant) (e : Extensions) : Nat :=
  override c.timeDomainOffset e.timeDomainOffset

inductive GrantType where
  /-- Type 1, the grant is in the RRC configuration. -/
  | type1
  /-- Type 2, the grant is in a PDCCH addressed to the CS-RNTI. -/
  | type2
  deriving Repr, DecidableEq

inductive GrantCarrier where
  | rrc
  | pdcchCsRnti
  deriving Repr, DecidableEq

/-- Where the actual uplink grant comes from. -/
@[req "REQ-38331-6.3.2-064"]
def grantSource : GrantType → GrantCarrier
  | .type1 => .rrc
  | .type2 => .pdcchCsRnti

inductive ResourceAllocation where
  | type0
  | type1
  | dynamicSwitch
  deriving Repr, DecidableEq

inductive UciOnPusch where
  | dynamic
  | semiStatic
  deriving Repr, DecidableEq

/-- The resource allocation and UCI fields of a Type 1 grant. -/
structure Type1 where
  allocation : ResourceAllocation
  uci : UciOnPusch
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-077" "REQ-38331-6.3.2-080"]
def Type1.Valid (g : Type1) : Bool := g.allocation != .dynamicSwitch && g.uci == .semiStatic

/-- With two SRS resource sets, the set of repetition `k` out of `repetitions`
of a configured grant: two repetitions use one set each, more are mapped
cyclically or in pairs. -/
@[req "REQ-38331-6.3.2-069"]
def srsSetOfRepetition (twoSets cyclicMapping : Bool) (repetitions k : Nat) : Nat :=
  if twoSets then FieldPhy.puschSrsSetIndex cyclicMapping repetitions k else 0

/-- The MCS table of a configured grant: `mcs-Table` and
`mcs-TableTransformPrecoder` of `ConfiguredGrantConfig`, `none` if absent, go
into the selection of TS 38.214 clause 6.1.4.1. -/
@[req "REQ-38331-6.3.2-070" "REQ-38331-6.3.2-071"]
def cgMcsTable (cfg : TS38214.PuschMcsCfg)
    (mcsTable mcsTableTransformPrecoder : Option TS38214.McsSel) (transformPrecoding : Bool) :
    TS38214.PuschMcsRule :=
  TS38214.puschMcsSelect
    { cfg with cgMcsTable := mcsTable, cgMcsTableTp := mcsTableTransformPrecoder }
    transformPrecoding .configuredGrant

/-- The number of HARQ processes that the UE takes from `ConfiguredGrantConfig`:
`nrofHARQ-Processes`, or its `-v1700` extension, is ignored in a configured grant
used for UE initiated CSI reporting in mode B. -/
@[req "REQ-38331-6.3.2-073"]
def configuredHarqProcesses (csiReportingModeB : Bool) (c : ConfiguredGrant) (e : Extensions) :
    Option Nat :=
  if csiReportingModeB then none else some (override c.harqProcesses e.harqProcesses)

theorem mode_b_ignores (c : ConfiguredGrant) (e : Extensions) :
    configuredHarqProcesses true c e = none := rfl

#guard configuredHarqProcesses false
  ⟨1, 0, 0, 4, 10, 1, 1, 0, 0⟩ { harqProcesses := some 8 } = some 8

/-! ## PDSCH configuration -/

/-- The fields of `PDSCH-Config` that are absent when it is used for an MBS
common frequency resource. -/
def cfrAbsentFields : List String :=
  ["tci-StatesToAddModList", "tci-StatesToReleaseList", "zp-CSI-RS-ResourceToAddModList",
    "minimumSchedulingOffsetK0", "antennaPortsFieldPresenceDCI-1-2",
    "aperiodicZP-CSI-RS-ResourceSetsToAddModListDCI-1-2",
    "aperiodicZP-CSI-RS-ResourceSetsToReleaseListDCI-1-2",
    "dmrs-DownlinkForPDSCH-MappingTypeA-DCI-1-2", "dmrs-DownlinkForPDSCH-MappingTypeB-DCI-1-2",
    "dmrs-SequenceInitializationDCI-1-2", "harq-ProcessNumberSizeDCI-1-2", "mcs-TableDCI-1-2",
    "numberOfBitsForRV-DCI-1-2", "pdsch-AggregationFactor",
    "pdsch-TimeDomainAllocationListDCI-1-2", "prb-BundlingTypeDCI-1-2", "priorityIndicatorDCI-1-2",
    "rateMatchPatternGroup1DCI-1-2", "rateMatchPatternGroup2DCI-1-2",
    "resourceAllocationType1GranularityDCI-1-2", "vrb-ToPRB-InterleaverDCI-1-2",
    "referenceOfSLIVDCI-1-2", "resourceAllocationDCI-1-2", "dataScramblingIdentityPDSCH2-r16",
    "repetitionSchemeConfig", "pdsch-ConfigDCI-1-3",
    "pdsch-TimeDomainAllocationListForMultiPDSCH-DCI-1-3"]

structure Pdsch where
  forCfr : Bool
  /-- The names of the fields present. -/
  fields : List String := []
  maxMimoLayers : Nat
  /-- `maxMIMO-Layers` of `PDSCH-ServingCellConfig`. -/
  servingCellLimit : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-263" "REQ-38331-6.3.2-269" "REQ-38331-6.3.2-270"]
def Pdsch.Valid (p : Pdsch) : Bool :=
  (!p.forCfr || p.fields.all fun f => !cfrAbsentFields.contains f)
    && decide (p.maxMimoLayers ≤ p.servingCellLimit)

theorem valid_layers (p : Pdsch) (h : p.Valid = true) : p.maxMimoLayers ≤ p.servingCellLimit := by
  simp only [Pdsch.Valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The `beamAppTime` shared by the serving cells of a
`simultaneousU-TCI-UpdateList`, with the subcarrier spacing it is based on: the
smallest one of the active bandwidth parts. `none` if the cells do not have the
same value. -/
@[req "REQ-38331-6.3.2-264"]
def beamAppTimeOfSimultaneousUTciUpdateList
    (beamAppTimeOfServingCells activeBwpScsOfServingCells : List Nat) : Option (Nat × Nat) :=
  match beamAppTimeOfServingCells, activeBwpScsOfServingCells.min? with
  | v :: rest, some scs => if rest.all (· == v) then some (v, scs) else none
  | _, _ => none

/-- The DM-RS settings that may differ between mapping types A and B. -/
structure DmRs where
  type : Nat
  additionalPosition : Nat
  maxLength : Nat
  others : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-265" "REQ-38331-6.3.2-266"]
def mappingTypesConsistent (a b : DmRs) : Bool := a.others == b.others

/-- The MCS table of a PDSCH: `mcs-Table` (DCI formats 1_0, 1_1 and 1_3) and
`mcs-TableDCI-1-2` (format 1_2) of `PDSCH-Config`, `none` if absent, go into the
selection of TS 38.214 clause 5.1.3.1. -/
@[req "REQ-38331-6.3.2-272" "REQ-38331-6.3.2-273"]
def pdschMcsTable (cfg : TS38214.PdschMcsCfg) (mcsTable mcsTableDci12 : Option TS38214.McsSel)
    (ctx : TS38214.PdschCtx) : TS38214.PdschMcsTable × Nat :=
  TS38214.pdschMcsSelect { cfg with mcsTable, mcsTableDci12 } ctx

/-- A rate match pattern configured with the same identity in an MBS CFR and its
BWP has the same configuration. Patterns are pairs of identity and
configuration. -/
def samePatterns (cfr bwp : List (Nat × Nat)) : Bool :=
  cfr.all fun p => bwp.all fun q => p.1 != q.1 || p.2 == q.2

/-- The number of configured rate match patterns: a shared one counts once. -/
def patternCount (cfr bwp : List (Nat × Nat)) : Nat :=
  ((cfr ++ bwp).map (·.1)).eraseDups.length

/-- The total number of rate match patterns of an MBS CFR and its BWP, `none` if
a shared identity has two different configurations, which is not allowed. -/
@[req "REQ-38331-6.3.2-275"]
def totalPatternCount (cfr bwp : List (Nat × Nat)) : Option Nat :=
  if samePatterns cfr bwp then some (patternCount cfr bwp) else none

#guard totalPatternCount [(1, 7), (2, 8)] [(1, 7)] = some 2
#guard totalPatternCount [(1, 7)] [(1, 9)] = none

/-- A ZP CSI-RS resource is referred to from only one type of resource set. -/
@[req "REQ-38331-6.3.2-276"]
def zpCsiRsResourcesInOneSetType (aperiodic semiPersistent periodic : List Nat) : Bool :=
  aperiodic.all (fun r => !semiPersistent.contains r && !periodic.contains r)
    && semiPersistent.all fun r => !periodic.contains r

theorem one_set_type_disjoint (a s p : List Nat) (h : zpCsiRsResourcesInOneSetType a s p = true) :
    ∀ r ∈ a, r ∉ s ∧ r ∉ p := by
  simp only [zpCsiRsResourcesInOneSetType, Bool.and_eq_true] at h
  intro r hr
  simpa using List.all_eq_true.mp h.1 r hr

/-! ## Examples -/

#guard override 3 (some 5) = 5
#guard (Pdsch.Valid { forCfr := true, maxMimoLayers := 4, servingCellLimit := 4 })
#guard !(Pdsch.Valid { forCfr := false, maxMimoLayers := 8, servingCellLimit := 4 })
#guard !(Pdsch.Valid { forCfr := true, fields := ["mcs-TableDCI-1-2"],
                       maxMimoLayers := 4, servingCellLimit := 4 })
#guard patternCount [(1, 7), (2, 8)] [(1, 7)] = 2
#guard zpCsiRsResourcesInOneSetType [1] [2] [3]

end FiveGLean.TS38331.FieldSched
