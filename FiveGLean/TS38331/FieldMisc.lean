/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FieldPhy
import FiveGLean.TS38331.SubsequentCpac

/-!
# TS 38.331 clause 6.3.2: the remaining field descriptions

CSI resources and triggers, DM-RS bundling, lists identified by two IEs,
rate matching bitmaps, reference time, system information change rules and
identities.
-/

namespace FiveGLean.TS38331.FieldMisc

open FiveGLean.Spec

/-! ## Lists extended by a second list -/

/-- Releases, then additions or modifications, on a list of entries keyed by
identity. -/
def applyChanges {α : Type} (entries : List (Nat × α)) (toAddMod : List (Nat × α))
    (toRelease : List Nat) : List (Nat × α) :=
  (entries.filter fun e => !toRelease.contains e.1 && !(toAddMod.map (·.1)).contains e.1)
    ++ toAddMod

/-- A list and its size extension are one list: the additions and releases of
both apply to the same entries. -/
def applyBothLists {α : Type} (entries : List (Nat × α)) (toAddMod toAddModSizeExt : List (Nat × α))
    (toRelease toReleaseSizeExt : List Nat) : List (Nat × α) :=
  applyChanges entries (toAddMod ++ toAddModSizeExt) (toRelease ++ toReleaseSizeExt)

/-- The CORESETs of a `PDCCH-Config` after its two add or modify lists and its
two release lists. -/
@[req "REQ-38331-6.3.2-245"]
def applyControlResourceSetLists {α : Type} (controlResourceSets : List (Nat × α))
    (controlResourceSetToAddModList controlResourceSetToAddModListSizeExt : List (Nat × α))
    (controlResourceSetToReleaseList controlResourceSetToReleaseListSizeExt : List Nat) :
    List (Nat × α) :=
  applyBothLists controlResourceSets controlResourceSetToAddModList
    controlResourceSetToAddModListSizeExt controlResourceSetToReleaseList
    controlResourceSetToReleaseListSizeExt

/-- The same for the spatial relation infos of a `PUCCH-Config`. -/
@[req "REQ-38331-6.3.2-293"]
def applySpatialRelationInfoLists {α : Type} (spatialRelationInfos : List (Nat × α))
    (spatialRelationInfoToAddModList spatialRelationInfoToAddModListSizeExt : List (Nat × α))
    (spatialRelationInfoToReleaseList spatialRelationInfoToReleaseListSizeExt : List Nat) :
    List (Nat × α) :=
  applyBothLists spatialRelationInfos spatialRelationInfoToAddModList
    spatialRelationInfoToAddModListSizeExt spatialRelationInfoToReleaseList
    spatialRelationInfoToReleaseListSizeExt

/-- The same for the search space switch triggers. -/
@[req "REQ-38331-6.3.2-493"]
def applySwitchTriggerLists {α : Type} (switchTriggers : List (Nat × α))
    (switchTriggerToAddModList switchTriggerToAddModListSizeExt : List (Nat × α))
    (switchTriggerToReleaseList switchTriggerToReleaseListSizeExt : List Nat) : List (Nat × α) :=
  applyBothLists switchTriggers switchTriggerToAddModList switchTriggerToAddModListSizeExt
    switchTriggerToReleaseList switchTriggerToReleaseListSizeExt

theorem released_by_either_list {α : Type} (e a b : List (Nat × α)) (r r' : List Nat) (i : Nat)
    (h : i ∈ r ∨ i ∈ r') (ha : i ∉ a.map (·.1)) (hb : i ∉ b.map (·.1)) :
    i ∉ (applyBothLists e a b r r').map (·.1) := by
  intro hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  unfold applyBothLists applyChanges at hx
  rcases List.mem_append.mp hx with hx | hx
  · have := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_append, not_or] at this
    exact h.elim this.1.1 this.1.2
  · rcases List.mem_append.mp hx with hx | hx
    · exact ha (List.mem_map_of_mem hx)
    · exact hb (List.mem_map_of_mem hx)

/-- The CORESET that the UE uses for a `ControlResourceSetId`: the one of
`PDCCH-Config` if it has that identity, also when the common CORESET of
`PDCCH-ConfigCommon` or of SIB20 has the same one, which therefore does not
update it. -/
@[req "REQ-38331-6.3.2-246"]
def controlResourceSetFor {α : Type} (pdcchConfigControlResourceSets : List (Nat × α))
    (pdcchConfigCommonOrSib20ControlResourceSets : List (Nat × α))
    (controlResourceSetId : Nat) : Option α :=
  (pdcchConfigControlResourceSets.lookup controlResourceSetId).or
    (pdcchConfigCommonOrSib20ControlResourceSets.lookup controlResourceSetId)

/-! ## Extended fields -/

/-- When the extension with the extended value range is signalled, the original
field is set to value 7. -/
@[req "REQ-38331-6.3.2-001"]
def originalEmissionValid (original : Nat) (extended : Option Nat) : Bool :=
  extended.isNone || original == 7

/-- `controlResourceSetId` of a `ControlResourceSet` is ignored when
`controlResourceSetId-v1610` is present. -/
@[req "REQ-38331-6.3.2-082"]
def usedControlResourceSetIdV1610 (controlResourceSetId : Nat)
    (controlResourceSetIdV1610 : Option Nat) : Nat :=
  controlResourceSetIdV1610.getD controlResourceSetId

/-- `controlResourceSetId` of a `RateMatchPattern` is ignored when
`controlResourceSetId-r16` is present. -/
@[req "REQ-38331-6.3.2-375"]
def usedControlResourceSetIdR16 (controlResourceSetId : Nat)
    (controlResourceSetIdR16 : Option Nat) : Nat :=
  controlResourceSetIdR16.getD controlResourceSetId

/-- `pucch-PathLossReferenceRS-Id` is ignored when
`pucch-PathLossReferenceRS-Id-v1610` is configured. -/
@[req "REQ-38331-6.3.2-300"]
def usedPucchPathlossReferenceRsId (pucchPathlossReferenceRsId : Nat)
    (pucchPathlossReferenceRsIdV1610 : Option Nat) : Nat :=
  pucchPathlossReferenceRsIdV1610.getD pucchPathlossReferenceRsId

/-- `dl-PRS-ResourceSymbolOffset-r17` is ignored when
`dl-PRS-ResourceSymbolOffset-v1800` is present. -/
@[req "REQ-38331-6.3.2-226"]
def usedDlPrsResourceSymbolOffset (dlPrsResourceSymbolOffsetR17 : Nat)
    (dlPrsResourceSymbolOffsetV1800 : Option Nat) : Nat :=
  dlPrsResourceSymbolOffsetV1800.getD dlPrsResourceSymbolOffsetR17

#guard usedControlResourceSetIdV1610 3 (some 14) = 14
#guard usedPucchPathlossReferenceRsId 2 none = 2

@[req "REQ-38331-6.3.2-301" "REQ-38331-6.3.2-302"]
def spatialRelationId (pucchSpatialRelationInfoId : Nat)
    (pucchSpatialRelationInfoIdV1610 : Option Nat) : Nat :=
  pucchSpatialRelationInfoIdV1610.getD pucchSpatialRelationInfoId

/-- `powerControlOffset` of an NZP CSI-RS resource received in an
`LTM-Candidate` is ignored. -/
@[req "REQ-38331-6.3.2-236"]
def usedPowerControlOffset (receivedInLtmCandidate : Bool) (powerControlOffset : Option Int) :
    Option Int :=
  if receivedInLtmCandidate then none else powerControlOffset

/-- A field that another configured field makes the UE ignore. -/
def ignoredWhenPresent {α β : Type} (other : Option β) (value : Option α) : Option α :=
  if other.isSome then none else value

/-- For aperiodic reporting, `associatedReportConfigInfoList` is ignored when
`ltm-AssociatedReportConfigInfo` is configured. -/
@[req "REQ-38331-6.3.2-086"]
def usedAssociatedReportConfigInfoList {α β : Type} (ltmAssociatedReportConfigInfo : Option β)
    (associatedReportConfigInfoList : Option α) : Option α :=
  ignoredWhenPresent ltmAssociatedReportConfigInfo associatedReportConfigInfoList

/-- For semi-persistent reporting on PUSCH, `associatedReportConfigInfo` is
ignored when `ltm-AssociatedReportConfigInfo` is configured. -/
@[req "REQ-38331-6.3.2-117"]
def usedAssociatedReportConfigInfo {α β : Type} (ltmAssociatedReportConfigInfo : Option β)
    (associatedReportConfigInfo : Option α) : Option α :=
  ignoredWhenPresent ltmAssociatedReportConfigInfo associatedReportConfigInfo

/-- `csi-RS-ResourceSetList` is ignored when `cli-MeasResourceSetList` is
configured. -/
@[req "REQ-38331-6.3.2-106"]
def usedCsiRsResourceSetList {α β : Type} (cliMeasResourceSetList : Option β)
    (csiRsResourceSetList : Option α) : Option α :=
  ignoredWhenPresent cliMeasResourceSetList csiRsResourceSetList

/-- The fields that `resourcesForChannelCLI` makes the UE ignore. -/
structure CliOverridden where
  resourcesForChannel : Option Nat := none
  csiImResourcesForInterference : Option Nat := none
  nzpCsiRsResourcesForInterference : Option Nat := none
  resourcesForChannel2 : Option Nat := none
  resourcesForChannelTdcp : Option Nat := none
  applyIndicatedTciState : Option Nat := none
  csiReportSubConfigTriggerList : Option (List Nat) := none
  deriving Repr, DecidableEq

/-- What the UE reads of those fields: none of them when
`resourcesForChannelCLI` is present. -/
@[req "REQ-38331-6.3.2-090"]
def afterCliResources {β : Type} (resourcesForChannelCli : Option β)
    (fields : CliOverridden) : CliOverridden :=
  if resourcesForChannelCli.isSome then {} else fields

/-- `ltm-SSB-ResourceSet` is ignored when a CSI-IM or NZP CSI-RS resource set is
present. -/
@[req "REQ-38331-6.3.2-177" "REQ-38331-6.3.2-178"]
def usedLtmSsbSet {α β γ : Type} (csiIm : Option β) (nzpCsiRs : Option γ) (ssb : Option α) :
    Option α :=
  ignoredWhenPresent csiIm (ignoredWhenPresent nzpCsiRs ssb)

/-! ## CSI resources, triggers and reports -/

structure CsiRequest where
  triggerCell : Nat
  puschCell : Nat
  /-- The reported cell is in the frequency range of the triggering cell. -/
  sameFrequencyRange : Bool
  reportedInActiveTime : Bool
  deriving Repr, DecidableEq

/-- The serving cell with the aperiodic CSI trigger is the one of the PUSCH
scheduled for the report. The reported cell may be in either frequency range. -/
@[req "REQ-38331-6.3.2-083"]
def csiRequestValid (r : CsiRequest) : Bool := r.triggerCell == r.puschCell

theorem reported_cell_in_any_range (r : CsiRequest) (sameRange : Bool) :
    csiRequestValid { r with sameFrequencyRange := sameRange } = csiRequestValid r := rfl

/-- Whether the network follows the recommendation not to trigger a CSI request
for a serving cell of the other frequency range while that cell is outside its
Active Time. A request that does not is still valid. -/
@[req "REQ-38331-6.3.2-084"]
def csiRequestAsRecommended (r : CsiRequest) : Bool :=
  r.sameFrequencyRange || r.reportedInActiveTime

/-- With `delayOffsetCompensation` and the Type II CJT codebook the UE
compensates from the latest of the linked reports of quantity `cjtc-Dd`. -/
@[req "REQ-38331-6.3.2-085"]
def compensationSource {α : Type} (delayOffsetCompensation typeIICjt : Bool) (reports : List α)
    (linked isCjtcDd : α → Bool) (reportSlot : α → Nat) : Option α :=
  if delayOffsetCompensation && typeIICjt then
    (reports.filter fun r => linked r && isCjtcDd r).foldl
      (fun latest r => if latest.all (reportSlot · < reportSlot r) then some r else latest) none
  else none

/-- The QCL information of the two sets of resources for channel measurement. -/
structure ChannelQcl (α : Type) where
  resourcesForChannel : α
  resourcesForChannel2 : α
  deriving Repr, DecidableEq

/-- Without `applyIndicatedTCI-State` and `applyIndicatedTCI-State2` the UE uses
`qcl-info` for `ResourcesForChannel` and `qcl-info2` for
`ResourcesForChannel2`. -/
@[req "REQ-38331-6.3.2-087"]
def channelQclWithoutIndicated {α : Type}
    (applyIndicatedTciState applyIndicatedTciState2 : Bool) (qclInfo qclInfo2 : α) :
    Option (ChannelQcl α) :=
  if !applyIndicatedTciState && !applyIndicatedTciState2 then
    some { resourcesForChannel := qclInfo, resourcesForChannel2 := qclInfo2 }
  else none

/-- For an aperiodic CSI-RS, a set of resources without its `qcl-info` field and
without its `applyIndicatedTCI-State` flag takes the QCL information of the
indicated TCI state. `qcl-info` goes with `applyIndicatedTCI-State` for
`ResourcesForChannel`, `qcl-info2` with `applyIndicatedTCI-State2` for
`ResourcesForChannel2`. `none` for a set that this rule does not concern. -/
@[req "REQ-38331-6.3.2-089"]
def aperiodicQclFromIndicated {α : Type}
    (aperiodicCsiRs applyIndicatedTciState applyIndicatedTciState2 : Bool)
    (qclInfo qclInfo2 : Option α) (indicatedTciStateQcl : α) : ChannelQcl (Option α) :=
  { resourcesForChannel :=
      if aperiodicCsiRs && qclInfo.isNone && !applyIndicatedTciState then
        some indicatedTciStateQcl
      else none,
    resourcesForChannel2 :=
      if aperiodicCsiRs && qclInfo2.isNone && !applyIndicatedTciState2 then
        some indicatedTciStateQcl
      else none }

#guard aperiodicQclFromIndicated true true false (none : Option Nat) none 7
  = { resourcesForChannel := none, resourcesForChannel2 := some 7 }
#guard aperiodicQclFromIndicated true false false (some 3) none 7
  = { resourcesForChannel := none, resourcesForChannel2 := some 7 }

/-- The CSI-IM resource set has as many resources as the NZP-CSI-RS set. -/
@[req "REQ-38331-6.3.2-088"]
def csiImMatches (csiIm nzp : List Nat) : Bool := csiIm.length == nzp.length

@[req "REQ-38331-6.3.2-091"]
def csiRsBandwidth (configured bwp : Nat) : Nat := min configured bwp

/-- CSI measurements are logged in every `loggingPeriodicity`-th occasion of the
logged CSI resources, which occur every `resourcePeriodicity` slots from slot
`offset`: `loggingPeriodicity` is a multiple of the resource periodicity. -/
@[req "REQ-38331-6.3.2-093"]
def loggedCsi (loggingPeriodicity resourcePeriodicity offset slot : Nat) : Bool :=
  slot % resourcePeriodicity == offset && slot / resourcePeriodicity % loggingPeriodicity == 0

#guard (List.range 30).filter (loggedCsi 2 5 1) = [1, 11, 21]

/-- With group based beam reporting in the `CSI-ReportConfig` that uses the
resource configuration for channel measurement, the network configures two
resource sets, each of CSI SSB or NZP CSI-RS resources. -/
@[req "REQ-38331-6.3.2-107"]
def ssbSetsValid (groupBasedBeamReportingV1710 resourcesForChannelMeasurement : Bool)
    (ssbSets nzpSets : Nat) : Bool :=
  !(groupBasedBeamReportingV1710 && resourcesForChannelMeasurement) || ssbSets + nzpSets == 2

/-- The same for NZP CSI-RS resource sets, for periodic and semi-persistent
resources. -/
@[req "REQ-38331-6.3.2-108"]
def nzpSetsValid (periodicOrSemiPersistent groupBased : Bool) (nzpSets ssbSets : Nat) : Bool :=
  !(periodicOrSemiPersistent && groupBased) || nzpSets + ssbSets == 2

/-- In a pair, one resource is in group 1 and the other one in group 2. -/
@[req "REQ-38331-6.3.2-237"]
def pairValid (pair : Nat × Nat) (group1 group2 : List Nat) : Bool :=
  (group1.contains pair.1 && group2.contains pair.2)
    || (group2.contains pair.1 && group1.contains pair.2)

#guard pairValid (3, 1) [1] [3]

/-- Without the repetition flag set to on, the UE may not assume one spatial
filter. -/
@[req "REQ-38331-6.3.2-238"]
def mayAssumeSameFilter (repetition : Option Bool) : Bool := repetition == some true

/-! ## DM-RS bundling -/

/-- The length of the PUCCH time domain window for DMRS bundling does not exceed
the maximum DMRS bundling duration for PUCCH that the UE reports
(TS 38.306). -/
@[req "REQ-38331-6.3.2-118"]
def pucchTimeDomainWindowValid (pucchTimeDomainWindowLength maxDmrsBundlingDurationPucch : Nat) :
    Bool :=
  decide (pucchTimeDomainWindowLength ≤ maxDmrsBundlingDurationPucch)

/-- The same for the PUSCH time domain window and the maximum DMRS bundling
duration for PUSCH. -/
@[req "REQ-38331-6.3.2-120"]
def puschTimeDomainWindowValid (puschTimeDomainWindowLength maxDmrsBundlingDurationPusch : Nat) :
    Bool :=
  decide (puschTimeDomainWindowLength ≤ maxDmrsBundlingDurationPusch)

/-- The PUCCH time domain window: the configured length, else the shorter of
the duration of all PUCCH repetitions and the maximum DMRS bundling duration for
PUCCH, both in consecutive slots. -/
@[req "REQ-38331-6.3.2-119"]
def pucchTimeDomainWindow (pucchTimeDomainWindowLength : Option Nat)
    (allPucchRepetitionsDuration maxDmrsBundlingDurationPucch : Nat) : Nat :=
  pucchTimeDomainWindowLength.getD
    (min allPucchRepetitionsDuration maxDmrsBundlingDurationPucch)

/-- The same for PUSCH repetition type A or B, over all PUSCH repetitions. -/
@[req "REQ-38331-6.3.2-121"]
def puschRepetitionTimeDomainWindow (puschTimeDomainWindowLength : Option Nat)
    (allPuschRepetitionsDuration maxDmrsBundlingDurationPusch : Nat) : Nat :=
  puschTimeDomainWindowLength.getD
    (min allPuschRepetitionsDuration maxDmrsBundlingDurationPusch)

/-- The same for TB processing over multiple slots, over the whole TBoMS
transmission including its repetitions. -/
@[req "REQ-38331-6.3.2-122"]
def tbomsTimeDomainWindow (puschTimeDomainWindowLength : Option Nat)
    (tbomsDurationWithRepetitions maxDmrsBundlingDurationPusch : Nat) : Nat :=
  puschTimeDomainWindowLength.getD
    (min tbomsDurationWithRepetitions maxDmrsBundlingDurationPusch)

theorem default_window_valid (t m : Nat) :
    pucchTimeDomainWindowValid (pucchTimeDomainWindow none t m) m = true := by
  simp [pucchTimeDomainWindowValid, pucchTimeDomainWindow, Nat.min_le_right]

/-- Group hopping of DMRS with transform precoding: the cell parameter
`groupHoppingEnabledTransformPrecoding` configures it, and the UE specific field
disables it for PUSCH transmissions except Msg3. `none` without transform
precoding, which these two parameters do not concern. -/
@[req "REQ-38331-6.3.2-125" "REQ-38331-6.3.2-311" "REQ-38331-6.3.2-126"]
def transformPrecodedGroupHopping (transformPrecoder groupHoppingEnabledTransformPrecoding
    sequenceGroupHoppingDisabled msg3 : Bool) : Option Bool :=
  if transformPrecoder then
    some (groupHoppingEnabledTransformPrecoding && (msg3 || !sequenceGroupHoppingDisabled))
  else none

theorem msg3_keeps_cell_setting (c d : Bool) :
    transformPrecodedGroupHopping true c d true = some c := by
  simp [transformPrecodedGroupHopping]

/-! ## Resource blocks and rate matching -/

@[req "REQ-38331-6.3.2-376" "REQ-38331-6.3.2-377"]
def rateMatched (resourceBlocks symbols : List Bool) : List (Nat × Nat) :=
  (resourceBlocks.zipIdx.filter (·.1)).flatMap fun rb =>
    (symbols.zipIdx.filter (·.1)).map fun s => (rb.2, s.2)

/-- A bit that is not set matches nothing. -/
theorem nothing_without_bits (symbols : List Bool) : rateMatched [false] symbols = [] := rfl

/-- The bits of `downlinkHARQ-FeedbackDisabled` that the UE reads: those of the
configured HARQ process IDs. -/
@[req "REQ-38331-6.3.2-277"]
def usedDownlinkHarqFeedbackDisabled (configuredHarqProcesses : Nat)
    (downlinkHarqFeedbackDisabled : List Bool) : List Bool :=
  downlinkHarqFeedbackDisabled.take configuredHarqProcesses

/-- The bits of `uplinkHARQ-mode` that the UE reads: those of the configured
HARQ process IDs. -/
@[req "REQ-38331-6.3.2-314"]
def usedUplinkHarqMode (configuredHarqProcesses : Nat) (uplinkHarqMode : List Bool) : List Bool :=
  uplinkHarqMode.take configuredHarqProcesses

/-- The PDSCH time domain allocation that the UE applies for a DL assignment:
the entry of the configured list that the assignment indicates. -/
@[req "REQ-38331-6.3.2-278"]
def pdschAllocationForDlAssignment {Allocation : Type}
    (pdschTimeDomainAllocationList : List Allocation) (indicatedByDlAssignment : Nat) :
    Option Allocation :=
  pdschTimeDomainAllocationList[indicatedByDlAssignment]?

/-- The same for PUSCH and an UL grant. -/
@[req "REQ-38331-6.3.2-315"]
def puschAllocationForUlGrant {Allocation : Type}
    (puschTimeDomainAllocationList : List Allocation) (indicatedByUlGrant : Nat) :
    Option Allocation :=
  puschTimeDomainAllocationList[indicatedByUlGrant]?

/-! ## Forwarding, positioning and measurement gaps -/

/-- All periodic forwarding resources of one resource set have the same
periodicity. -/
@[req "REQ-38331-6.3.2-220"]
def periodicFwdSetOnePeriodicity (periodicFwdResourcePeriodicities : List Nat) : Bool :=
  periodicFwdResourcePeriodicities.all fun p =>
    periodicFwdResourcePeriodicities.all (p == ·)

/-- All semi-persistent forwarding resources of one resource set have the same
periodicity. -/
@[req "REQ-38331-6.3.2-221"]
def semiPersistentFwdSetOnePeriodicity (semiPersistentFwdResourcePeriodicities : List Nat) : Bool :=
  semiPersistentFwdResourcePeriodicities.all fun p =>
    semiPersistentFwdResourcePeriodicities.all (p == ·)

/-- A DL-PRS resource set with repeated resources does not span longer than the
periodicity of `periodicityAndOffset`; both in slots. -/
@[req "REQ-38331-6.3.2-225"]
def repeatedPrsSetWithinPeriodicity (repetitionFactor prsResourceSetDuration periodicity : Nat) :
    Bool :=
  decide (1 < repetitionFactor → prsResourceSetDuration ≤ periodicity)

/-- Whether a `measPRS-Offset` leaves the UE the additional time it needs to
start the PRS measurements on the other carrier before the positioning occasion
there, whose start is mapped to subframe `otherCarrierOccasionStart` of the
serving cell. Offsets and subframes are modulo 40, and the time is in
subframes. -/
@[req "REQ-38331-6.3.2-165"]
def measPrsOffsetValid (measPrsOffset additionalStartTime otherCarrierOccasionStart : Nat) : Bool :=
  decide (additionalStartTime ≤
    (otherCarrierOccasionStart % 40 + 40 - measPrsOffset % 40) % 40)

#guard measPrsOffsetValid 38 4 2
#guard !measPrsOffsetValid 2 4 2

@[req "REQ-38331-6.3.2-239"]
def odSsbPeriodValid (absoluteFrequencySsbConfigured : Bool)
    (odSsbPeriodicity ssbPeriodicityServingCell : Nat) : Bool :=
  !absoluteFrequencySsbConfigured || odSsbPeriodicity ≤ ssbPeriodicityServingCell

/-! ## Gap requirement indications -/

inductive NeedReport where
  | gaps
  | ncsg
  | interruption
  deriving Repr, DecidableEq

def NeedReport.noGapValue : NeedReport → String
  | .gaps => "no-gap"
  | .ncsg => "nogap-noncsg"
  | .interruption => "no-gap-no-interruption"

/-- For a serving cell of a band with `bwpOperationMeasWithoutInterrupt` each
report has its own value that says that no gap is needed. -/
@[req "REQ-38331-6.3.2-222" "REQ-38331-6.3.2-223" "REQ-38331-6.3.2-224"]
def servingCellIndication (report : NeedReport)
    (servingCell bandSupportsBwpOperationMeasWithoutInterrupt : Bool) (measured : String) :
    String :=
  if servingCell && bandSupportsBwpOperationMeasWithoutInterrupt then report.noGapValue
  else measured

/-! ## Identity ranges -/

structure PciRange where
  start : Nat
  range : Option Nat := none
  deriving Repr, DecidableEq

/-- The identities of a range; without `range` only the first one. -/
@[req "REQ-38331-6.3.2-242"]
def pcis (r : PciRange) : List Nat := (List.range (r.range.getD 1)).map (r.start + ·)

theorem default_range (s : Nat) : pcis { start := s } = [s] := rfl

/-- The identities of several ranges, which may overlap. -/
def allPcis (ranges : List PciRange) : List Nat := (ranges.flatMap pcis).eraseDups

/-- `neighV-Shift` is absent with `neighCellId`; without it the field is
mandatory when the list has several entries. -/
@[req "REQ-38331-6.3.2-169"]
def vShiftValid (neighCellIdPresent vShiftPresent : Bool) (entries : Nat) : Bool :=
  if neighCellIdPresent then !vShiftPresent else decide (entries ≤ 1) || vShiftPresent

/-! ## Reference time -/

/-- The time of `DLInformationTransfer` may be pre-compensated for propagation
delay, so not referenced at the network, when UE side compensation is
deactivated or a UE Rx-Tx measurement is requested. -/
@[req "REQ-38331-6.3.2-378" "REQ-38331-6.3.2-379"]
def mayBePreCompensated (dlInformationTransfer uePdcDeactivated rxTxRequested : Bool) : Bool :=
  dlInformationTransfer && (uePdcDeactivated || rxTxRequested)

/-- In an NTN cell the indicated time holds at the uplink time synchronization
reference point, so the UE adds the propagation delay between itself and that
point to determine the time at the UE. `none` outside an NTN cell, where this
rule says nothing. -/
@[req "REQ-38331-6.3.2-380"]
def ntnUeTime (ntnCell : Bool) (indicated delayToReferencePoint : Nat) : Option Nat :=
  if ntnCell then some (indicated + delayToReferencePoint) else none

#guard ntnUeTime true 100 7 == some 107
#guard ntnUeTime false 100 7 == none

/-! ## Changes that are not notified -/

inductive SiField where
  | referenceTimeInfoInSib9
  | siRequestResources
  | siRequestResourcesRepetitionNum2
  | siRequestResourcesRepetitionNum4
  | siRequestResourcesRepetitionNum8
  | siBroadcastStatus
  | other
  deriving Repr, DecidableEq

/-- Whether a change of the field leads to a system information change
notification. -/
@[req "REQ-38331-6.3.2-490" "REQ-38331-6.3.2-491" "REQ-38331-6.3.2-492"]
def notified (f : SiField) : Bool := f == .other

/-- A change of `referenceTimeInfo` in SIB9 does not modify `valueTag`. -/
def modifiesValueTag (f : SiField) : Bool := f != .referenceTimeInfoInSib9

/-- A change of `referenceTimeInfo` received in SIB9 leads neither to a change
notification nor to a new `valueTag`. -/
@[req "REQ-38331-6.3.2-381"]
theorem reference_time_excluded :
    notified .referenceTimeInfoInSib9 = false ∧
      modifiesValueTag .referenceTimeInfoInSib9 = false := by decide

/-! ## Activation and release -/

/-- `locationAndBandwidthMulticast` is a resource indicator value in a grid of
275 resource blocks. -/
@[req "REQ-38331-6.3.2-058"]
def multicastBandwidth (riv : Nat) : Nat × Nat := FieldPhy.decodeRiv riv

structure RepetitionScheme (α β : Type) where
  fdmTdm : Option α := none
  slotBased : Option β := none

/-- Receiving `fdm-TDM` releases `slotBased`. -/
@[req "REQ-38331-6.3.2-382"]
def receiveFdmTdm {α β : Type} (_s : RepetitionScheme α β) (v : α) : RepetitionScheme α β :=
  { fdmTdm := some v, slotBased := none }

/-- Receiving `slotBased` releases `fdm-TDM`. -/
@[req "REQ-38331-6.3.2-383"]
def receiveSlotBased {α β : Type} (_s : RepetitionScheme α β) (v : β) : RepetitionScheme α β :=
  { fdmTdm := none, slotBased := some v }

/-- After a reconfiguration with `failureDetectionSetN`, the reference signals
of a set are all activated if the set has at most
`maxBFD-RS-resourcesPerSetPerBWP` of them, else all deactivated. -/
@[req "REQ-38331-6.3.2-372"]
def activatedFailureRs (reconfiguredDetectionSets : List (List Nat))
    (maxBfdRsPerSetPerBwp : Nat) : List Nat :=
  reconfiguredDetectionSets.flatMap fun set =>
    if set.length ≤ maxBfdRsPerSetPerBwp then set else []

inductive RlmPurpose where
  | beamFailure
  | rlf
  | both
  deriving Repr, DecidableEq

/-- The reference signal that the UE monitors for cell radio link failure and
for beam failure. -/
structure RsMonitoring (α : Type) where
  cellRadioLinkFailure : Option α := none
  beamFailure : Option α := none
  deriving Repr, DecidableEq

/-- What the UE uses a detection resource for, by its `purpose`. -/
@[req "REQ-38331-6.3.2-373" "REQ-38331-6.3.2-374"]
def monitoredFor {α : Type} (detectionResource : α) : RlmPurpose → RsMonitoring α
  | .beamFailure => { beamFailure := some detectionResource }
  | .rlf => { cellRadioLinkFailure := some detectionResource }
  | .both => { cellRadioLinkFailure := some detectionResource,
               beamFailure := some detectionResource }

/-- `maxTAC` -/
def maxTAC : Nat := 12

/-- The different tracking area codes over the `PLMN-IdentityInfo`s do not
exceed `maxTAC`. -/
@[req "REQ-38331-6.3.2-288"]
def tacCountValid (tacsPerPlmnIdentityInfo : List (List Nat)) : Bool :=
  decide (tacsPerPlmnIdentityInfo.flatten.eraseDups.length ≤ maxTAC)

/-- An absent additional PRB offset is zero. -/
@[req "REQ-38331-6.3.2-298"]
def additionalPrbOffset (configured : Option Nat) : Nat := configured.getD 0

/-! ## Miscellaneous field rules -/

/-- The UE may assume similar properties of the downlink beams of values with
the same `AssociatedId`. -/
@[req "REQ-38331-6.3.2-002"]
def mayAssumeSimilarBeams (associated1 associated2 : Nat) : Bool := associated1 == associated2

/-- When a conditional reconfiguration containing `subsequentCondReconfig` is
executed, a `securityCellSetId` other than the serving one updates the security
key. -/
@[req "REQ-38331-6.3.2-061"]
def needsSecurityUpdate (executed containsSubsequentCondReconfig : Bool)
    (securityCellSetId servingSecurityCellSetId : Option Nat) : Bool :=
  executed && containsSubsequentCondReconfig && securityCellSetId.isSome
    && servingSecurityCellSetId != securityCellSetId

/-- With `attemptCondReconfig`, the first cell selection after a failure
executes the conditional reconfiguration when it selects a candidate. -/
@[req "REQ-38331-6.3.2-062"]
def executesAfterFailure
    (attemptCondReconfig selectedCellIsTargetCandidate firstCellSelectionAfterFailure : Bool) :
    Bool :=
  attemptCondReconfig && selectedCellIsTargetCandidate && firstCellSelectionAfterFailure

/-- For inter-SN subsequent CPAC, the `sk-Counter` that the procedure selects
is one of the list configured for the security cell set, and the key is derived
with it. -/
@[req "REQ-38331-6.3.2-063"]
theorem sk_counter_from_configured_list (set v : Nat) (s : SubsequentCpac.SkState)
    (h : SubsequentCpac.Action.selectSkCounter v ∈ (SubsequentCpac.skStep (some set) s).2) :
    (∃ c ∈ s.lists, c.1 = set ∧ v ∈ c.2) ∧
      SubsequentCpac.Action.keyUpdate ∈ (SubsequentCpac.skStep (some set) s).2 := by
  simp only [SubsequentCpac.skStep] at h ⊢
  split at h
  · simp at h
  · next hne =>
    split at h
    · next w hw =>
      simp only [SubsequentCpac.useSkCounter, List.mem_cons, List.not_mem_nil,
        SubsequentCpac.Action.selectSkCounter.injEq, reduceCtorEq, or_false] at h
      subst h
      obtain ⟨c, hc, hv⟩ := Option.bind_eq_some_iff.mp hw
      refine ⟨⟨c, List.mem_of_find?_eq_some hc, ?_, List.mem_of_head? hv⟩, ?_⟩
      · simpa using List.find?_some hc
      · simp [hne, SubsequentCpac.useSkCounter]
    · simp at h

inductive OffsetTemp where
  | finite (db : Nat)
  | infinity
  deriving Repr, DecidableEq

/-- `Qoffsettemp`, with its value when the field is absent. -/
@[req "REQ-38331-6.3.2-081"]
def qOffsetTemp : Option Nat → OffsetTemp
  | none => .infinity
  | some d => .finite d

@[req "REQ-38331-6.3.2-139"]
def redCapExclusive (redCap eRedCap : Bool) : Bool := !(redCap && eRedCap)

/-- The k-th candidate of `ltm-CandidateIdList` goes with the k-th entry of
`ltm-SSB-ResourceList`. -/
@[req "REQ-38331-6.3.2-179"]
def ssbAssociation {α β : Type} (candidateIds : List α) (ssbResources : List β) : List (α × β) :=
  candidateIds.zip ssbResources

theorem association_by_position {α β : Type} (c : List α) (r : List β) (k : Nat) (a : α) (b : β)
    (h₁ : c[k]? = some a) (h₂ : r[k]? = some b) : (ssbAssociation c r)[k]? = some (a, b) := by
  simp [ssbAssociation, List.getElem?_zip_eq_some, h₁, h₂]

/-- `nr-NS-PmaxList-v1760` has one entry for each entry of the list without
suffix, in the same order. -/
@[req "REQ-38331-6.3.2-219"]
def nsPmaxEntries {α β : Type} (nsPmaxList : List α) (v1760 : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired nsPmaxList v1760

/-! ## Examples -/

#guard pcis { start := 4, range := some 3 } = [4, 5, 6]
#guard pucchTimeDomainWindow none 8 4 = 4
#guard rateMatched [true, false] [false, true] = [(0, 1)]
#guard activatedFailureRs [[1, 2], [3]] 2 = [1, 2, 3]
#guard activatedFailureRs [[1, 2], [3]] 1 = [3]

end FiveGLean.TS38331.FieldMisc
