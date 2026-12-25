/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.CeSemantics
import FiveGLean.TS38321.BsTables
import FiveGLean.Core.Spec

/-!
# TS 38.321 clause 6.1.3: receiver and sender rules of the control element fields

The codecs of `Ce` give the fields of a control element as drawn. This module reads them the way
the specification says they are used:

* receiver rules "the MAC entity shall ignore the field" that depend on the configuration: the
  configuration is a parameter and the result is `none` when the field is ignored;
* the meaning of the Si bits, of the CORESET Pool ID bit and the DCI codepoint given by the
  ordinal position of an activated state;
* the presence of the Resource Serving Cell ID and Resource BWP ID fields as a function of C;
* the rules by which a sender sets the P, Pi and Pk bits of the power headroom reports;
* the Buffer Size and Bit Rate tables and the selection of the Buffer Size table;
* the entries of the Delay Status Report and UL Rate Control control elements.
-/

namespace FiveGLean.TS38321

open FiveGLean.Spec

/-! ## Receiver rules: ignore the field when the configuration says so -/

/-- The value of a field when it is not ignored: `none` when the field is ignored. -/
def unlessIgnored (used : Bool) (v : Bool) : Option Bool := if used then some v else none

/-- `C_i` of the one-octet SCell Activation/Deactivation CE; ignored when there is no SCell
configured with `SCellIndex i`. -/
@[req "REQ-38321-6.1.3.10-001"]
def SCellActivationDeactivationOneOctet.activatedIf (configured : Nat → Bool)
    (x : SCellActivationDeactivationOneOctet) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- As `activatedIf`, for the four-octet SCell Activation/Deactivation CE. -/
@[req "REQ-38321-6.1.3.10-001"]
def SCellActivationDeactivationFourOctets.activatedIf (configured : Nat → Bool)
    (x : SCellActivationDeactivationFourOctets) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- `C_i` of the one-octet Enhanced SCell Activation/Deactivation CE; ignored when there is no
SCell configured with `SCellIndex i`. -/
@[req "REQ-38321-6.1.3.55-001"]
def EnhancedSCellActivationDeactivationOneOctet.activatedIf (configured : Nat → Bool)
    (x : EnhancedSCellActivationDeactivationOneOctet) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- `C_i` of the four-octet Enhanced SCell Activation/Deactivation CE (`1 ≤ i ≤ 31`). -/
def EnhancedSCellActivationDeactivationFourOctets.activated
    (x : EnhancedSCellActivationDeactivationFourOctets) (i : Nat) : Bool :=
  if 1 ≤ i ∧ i ≤ 7 then bitAt x.c7to1 (i - 1)
  else if 8 ≤ i ∧ i ≤ 15 then bitAt x.c15to8 (i - 8)
  else if 16 ≤ i ∧ i ≤ 23 then bitAt x.c23to16 (i - 16)
  else if 24 ≤ i ∧ i ≤ 31 then bitAt x.c31to24 (i - 24)
  else false

/-- The TRS ID field of SCell `i` in the four-octet Enhanced SCell Activation/Deactivation CE:
included when `C_i = 1`, absent when `C_i = 0`; the fields follow the `C_i` set in ascending order
of `i`. -/
@[req "REQ-38321-6.1.3.55-002" "REQ-38321-6.1.3.55-003"]
def EnhancedSCellActivationDeactivationFourOctets.trsIdOf
    (x : EnhancedSCellActivationDeactivationFourOctets) (i : Nat) : Option Nat :=
  if x.activated i then (x.items[(List.range i).countP x.activated]?).map (·.trsId) else none

/-- As `activatedIf`, for the four-octet Enhanced SCell Activation/Deactivation CE. -/
@[req "REQ-38321-6.1.3.55-001"]
def EnhancedSCellActivationDeactivationFourOctets.activatedIf (configured : Nat → Bool)
    (x : EnhancedSCellActivationDeactivationFourOctets) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- `C_i` of the Sidelink Configured Grant Confirmation CE; ignored when no configured grant
Type 2 with index `i` is configured. -/
@[req "REQ-38321-6.1.3.34-001"]
def SidelinkConfiguredGrantConfirmation.confirmedIf (configured : Nat → Bool)
    (x : SidelinkConfiguredGrantConfirmation) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.confirmed i)

/-- `T_i` of the Aperiodic CSI Trigger State Subselection CE; ignored when the list has no entry
with index `i` (`listSize` entries). -/
@[req "REQ-38321-6.1.3.13-001"]
def AperiodicCsiTriggerStateSubselection.selectedIf (listSize : Nat)
    (x : AperiodicCsiTriggerStateSubselection) (i : Nat) : Option Bool :=
  unlessIgnored (decide (i < listSize)) (x.selected i)

/-- `T_i` of the TCI States Activation/Deactivation for UE-specific PDSCH CE; ignored when there
is no TCI state with `TCI-StateId i`. -/
@[req "REQ-38321-6.1.3.14-001"]
def TciStatesActivationDeactivationPdsch.activatedIf (configured : Nat → Bool)
    (x : TciStatesActivationDeactivationPdsch) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- The CORESET pool to which the TCI States Activation/Deactivation CE applies: pool 1 when the
CORESET Pool ID bit is set, pool 0 otherwise (6.1.3.14). The field is ignored when
`coresetPoolIndex` is not configured for any CORESET, and when the Serving Cell is in a cell list
that contains more than one Serving Cell. -/
@[req "REQ-38321-6.1.3.14-005" "REQ-38321-6.1.3.14-006" "REQ-38321-6.1.3.14-007"]
def TciStatesActivationDeactivationPdsch.coresetPool (coresetPoolIndexConfigured : Bool)
    (cellListSize : Nat) (x : TciStatesActivationDeactivationPdsch) : Option Nat :=
  if coresetPoolIndexConfigured && decide (cellListSize ≤ 1) then
    some (if x.coresetPoolId = 1 then 1 else 0)
  else none

/-- `S_i` of the SP CSI reporting on PUCCH Activation/Deactivation CE (`0 ≤ i ≤ 3`): 1 activates
the Semi-Persistent CSI report configuration `i`, 0 deactivates it. -/
@[req "REQ-38321-6.1.3.16-002" "REQ-38321-6.1.3.16-003"]
def SpCsiReportingPucchActivationDeactivation.activated
    (x : SpCsiReportingPucchActivationDeactivation) (i : Nat) : Bool :=
  i ≤ 3 && bitAt x.s i

/-- As `activated`, ignoring `S_i` when the number `n` of report configurations (of type
`semiPersistentOnPUCCH` in the indicated BWP) is less than `i + 1`. -/
@[req "REQ-38321-6.1.3.16-001"]
def SpCsiReportingPucchActivationDeactivation.activatedIf (n : Nat)
    (x : SpCsiReportingPucchActivationDeactivation) (i : Nat) : Option Bool :=
  unlessIgnored (decide (i + 1 ≤ n)) (x.activated i)

/-- Whether `S_i = 0` also deactivates all sub-configurations of the report configuration `i`:
when it is configured with `csi-ReportSubConfigToAddModList`. -/
@[req "REQ-38321-6.1.3.16-004"]
def SpCsiReportingPucchActivationDeactivation.deactivatesSubConfigs (hasSubConfigList : Nat → Bool)
    (x : SpCsiReportingPucchActivationDeactivation) (i : Nat) : Bool :=
  decide (i ≤ 3) && !bitAt x.s i && hasSubConfigList i

/-- `S_i` of the PUCCH spatial relation Activation/Deactivation CE (`0 ≤ i ≤ 7`): 1 activates the
PUCCH Spatial Relation Info with `PUCCH-SpatialRelationInfoId` `i + 1`, 0 deactivates it. -/
def PucchSpatialRelationActivationDeactivation.activated
    (x : PucchSpatialRelationActivationDeactivation) (i : Nat) : Bool :=
  i ≤ 7 && bitAt x.s i

/-- The `PUCCH-SpatialRelationInfoId`s that are activated. -/
@[req "REQ-38321-6.1.3.18-002" "REQ-38321-6.1.3.18-003"]
def PucchSpatialRelationActivationDeactivation.activeIds
    (x : PucchSpatialRelationActivationDeactivation) : List Nat :=
  ((List.range 8).filter x.activated).map (· + 1)

/-- As `activated`, ignoring `S_i` when no PUCCH Spatial Relation Info with
`PUCCH-SpatialRelationInfoId` `i + 1` is configured (`configured` takes the identifier). -/
@[req "REQ-38321-6.1.3.18-001"]
def PucchSpatialRelationActivationDeactivation.activatedIf (configured : Nat → Bool)
    (x : PucchSpatialRelationActivationDeactivation) (i : Nat) : Option Bool :=
  unlessIgnored (configured (i + 1)) (x.activated i)

/-- `S_i` of the Enhanced SP CSI reporting on PUCCH Activation/Deactivation CE. -/
@[req "REQ-38321-6.1.3.80-002" "REQ-38321-6.1.3.80-003"]
def EnhancedSpCsiReportingPucchActivationDeactivation.activated
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) (i : Nat) : Bool :=
  i ≤ 3 && bitAt x.s i

/-- As `activated`, ignoring `S_i` when fewer than `i + 1` report configurations exist. -/
@[req "REQ-38321-6.1.3.80-001"]
def EnhancedSpCsiReportingPucchActivationDeactivation.activatedIf (n : Nat)
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) (i : Nat) : Option Bool :=
  unlessIgnored (decide (i + 1 ≤ n)) (x.activated i)

/-- The N octets follow the S bits set, in ascending order: the position of the octet of `S_i`
among them. -/
def EnhancedSpCsiReportingPucchActivationDeactivation.octetIndex
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) (i : Nat) : Nat := popcount x.s i

/-- The CE has one N octet per `S_i` set. -/
def EnhancedSpCsiReportingPucchActivationDeactivation.Consistent
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) : Prop :=
  x.items.length = popcount x.s 4

instance (x : EnhancedSpCsiReportingPucchActivationDeactivation) : Decidable x.Consistent := by
  unfold EnhancedSpCsiReportingPucchActivationDeactivation.Consistent; infer_instance

/-- `N_{i,x}`: 1 activates the Semi-Persistent CSI report sub-configuration `x` of the report
configuration `i`, 0 deactivates it. The octet is present only when `S_i` is set, otherwise the
result is `none`. -/
@[req "REQ-38321-6.1.3.80-005" "REQ-38321-6.1.3.80-006"]
def EnhancedSpCsiReportingPucchActivationDeactivation.subActivated
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) (i k : Nat) : Option Bool :=
  if x.activated i && decide (k ≤ 7) then
    (x.items[x.octetIndex i]?).map fun o => bitAt o.n k
  else none

/-- As `subActivated`, ignoring `N_{i,x}` when the report configuration has fewer than `x + 1`
sub-configurations (`nSub i`). -/
@[req "REQ-38321-6.1.3.80-004"]
def EnhancedSpCsiReportingPucchActivationDeactivation.subActivatedIf (nSub : Nat → Nat)
    (x : EnhancedSpCsiReportingPucchActivationDeactivation) (i k : Nat) : Option Bool :=
  if k + 1 ≤ nSub i then x.subActivated i k else none

/-- `C_i` of the Aggregated SP Positioning SRS Activation/Deactivation CE (`1 ≤ i ≤ 3`): 1
activates the Positioning SRS Resource Set that corresponds to `C_i`, 0 deactivates it. -/
@[req "REQ-38321-6.1.3.83-001" "REQ-38321-6.1.3.83-002" "REQ-38321-5.18.37-001"]
def AggregatedSpPositioningSrsActivationDeactivation.activated
    (x : AggregatedSpPositioningSrsActivationDeactivation) (i : Nat) : Bool :=
  match i with
  | 1 => x.c1 == 1
  | 2 => x.c2 == 1
  | 3 => x.c3 == 1
  | _ => false

/-- `C_i` of the one-octet On-demand SSB Activation/Deactivation CE (`1 ≤ i ≤ 7`): 1 activates
the on-demand SSB transmission on the SCell with `SCellIndex i`, 0 deactivates it. -/
@[req "REQ-38321-6.1.3.88-003" "REQ-38321-5.18.42-001"]
def OnDemandSsbActivationDeactivationOneOctet.activated
    (x : OnDemandSsbActivationDeactivationOneOctet) (i : Nat) : Bool :=
  1 ≤ i && i ≤ 7 && bitAt x.c (i - 1)

/-- As `activated`, ignoring `C_i` when no SCell is configured with `SCellIndex i`. -/
@[req "REQ-38321-6.1.3.88-001"]
def OnDemandSsbActivationDeactivationOneOctet.activatedIf (configured : Nat → Bool)
    (x : OnDemandSsbActivationDeactivationOneOctet) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- The on-demand SSB configuration index of SCell `i`: the items follow the `C_i` set, in
ascending order of `i`. -/
@[req "REQ-38321-6.1.3.88-002"]
def OnDemandSsbActivationDeactivationOneOctet.configIndex
    (x : OnDemandSsbActivationDeactivationOneOctet) (i : Nat) : Option Nat :=
  if x.activated i then (x.items[popcount x.c (i - 1)]?).map (·.configIndex) else none

/-- `C_i` of the four-octet On-demand SSB Activation/Deactivation CE (`1 ≤ i ≤ 31`). -/
@[req "REQ-38321-6.1.3.88-003" "REQ-38321-5.18.42-001"]
def OnDemandSsbActivationDeactivationFourOctets.activated
    (x : OnDemandSsbActivationDeactivationFourOctets) (i : Nat) : Bool :=
  if 1 ≤ i ∧ i ≤ 7 then bitAt x.c7to1 (i - 1)
  else if 8 ≤ i ∧ i ≤ 15 then bitAt x.c15to8 (i - 8)
  else if 16 ≤ i ∧ i ≤ 23 then bitAt x.c23to16 (i - 16)
  else if 24 ≤ i ∧ i ≤ 31 then bitAt x.c31to24 (i - 24)
  else false

/-- As `activated`, ignoring `C_i` when no SCell is configured with `SCellIndex i`. -/
@[req "REQ-38321-6.1.3.88-001"]
def OnDemandSsbActivationDeactivationFourOctets.activatedIf (configured : Nat → Bool)
    (x : OnDemandSsbActivationDeactivationFourOctets) (i : Nat) : Option Bool :=
  unlessIgnored (configured i) (x.activated i)

/-- The on-demand SSB configuration index applied to SCell `i` by the four-octet CE: the
items follow the `C_i` set, in ascending order of `i`. -/
@[req "REQ-38321-6.1.3.88-002"]
def OnDemandSsbActivationDeactivationFourOctets.configIndex
    (x : OnDemandSsbActivationDeactivationFourOctets) (i : Nat) : Option Nat :=
  if x.activated i then (x.items[(List.range i).countP x.activated]?).map (·.configIndex)
  else none

/-! ## Presence of the Resource Serving Cell ID and Resource BWP ID fields -/

/-- A cell and BWP pair. -/
abbrev CellBwp := Nat × Nat

/-- Enhanced SP/AP SRS Spatial Relation Indication: A/D is ignored when the indicated SRS
resource set is an AP SRS resource set. -/
@[req "REQ-38321-6.1.3.26-001"]
def EnhancedSpApSrsSpatialRelationIndication.activationIf (isAp : Bool)
    (x : EnhancedSpApSrsSpatialRelationIndication) : Option Bool :=
  unlessIgnored (!isAp) (x.activate == 1)

/-- The Resource Serving Cell ID and Resource BWP ID of an item: present when C = 1, otherwise
absent (and to be ignored). -/
@[req "REQ-38321-6.1.3.26-002"]
def EnhancedSpApSrsSpatialRelationIndication.resourceCellBwp?
    (x : EnhancedSpApSrsSpatialRelationIndication)
    (it : EnhancedSpApSrsSpatialRelationIndicationItem) : Option CellBwp :=
  if x.c = 1 then some (it.resourceServingCellId, it.resourceBwpId) else none

/-- The cell and BWP of the resource of an item: when C = 0 the SRS Resource Set's Cell ID and
BWP ID also indicate the cell and the BWP of all resources. -/
def EnhancedSpApSrsSpatialRelationIndication.resourceCellBwp
    (x : EnhancedSpApSrsSpatialRelationIndication)
    (it : EnhancedSpApSrsSpatialRelationIndicationItem) : CellBwp :=
  (x.resourceCellBwp? it).getD (x.srsResourceSetCellId, x.srsResourceSetBwpId)

/-- The C field of the Serving Cell set based SRS Spatial Relation Indication CE is the C bit of
its first item (octet 2 of figure 6.1.3.29-1). -/
def ServingCellSetSrsSpatialRelationIndication.cFlag
    (x : ServingCellSetSrsSpatialRelationIndication) : Nat :=
  match x.items with
  | [] => 0
  | it :: _ => it.c

/-- Resource Serving Cell ID and Resource BWP ID of an item: present when C = 1. -/
@[req "REQ-38321-6.1.3.29-001"]
def ServingCellSetSrsSpatialRelationIndication.resourceCellBwp?
    (x : ServingCellSetSrsSpatialRelationIndication)
    (it : ServingCellSetSrsSpatialRelationIndicationItem) : Option CellBwp :=
  if x.cFlag = 1 then some (it.resourceServingCellId, it.resourceBwpId) else none

/-- SP/AP SRS TCI State Indication: A/D is ignored for an AP SRS resource set. -/
@[req "REQ-38321-6.1.3.59-001"]
def SpApSrsTciStateIndication.activationIf (isAp : Bool) (x : SpApSrsTciStateIndication) :
    Option Bool :=
  unlessIgnored (!isAp) (x.activate == 1)

/-- TCI State Serving Cell ID and TCI State BWP ID of an item: present when C = 1. -/
@[req "REQ-38321-6.1.3.59-002"]
def SpApSrsTciStateIndication.tciStateCellBwp? (x : SpApSrsTciStateIndication)
    (it : SpApSrsTciStateIndicationItem) : Option CellBwp :=
  if x.c = 1 then some (it.tciStateServingCellId, it.tciStateBwpId) else none

/-- TCI State Serving Cell ID and TCI State BWP ID of an item of the Serving Cell Set based SRS TCI
State Indication CE: present when the C bit of the item is 1. -/
@[req "REQ-38321-6.1.3.60-001"]
def ServingCellSetSrsTciStateIndicationItem.tciStateCellBwp?
    (it : ServingCellSetSrsTciStateIndicationItem) : Option CellBwp :=
  if it.c = 1 then some (it.tciStateServingCellId, it.tciStateBwpId) else none

/-! ## DCI codepoints from the ordinal position -/

/-- The DCI CSI request codepoint of the CSI Trigger State `i`: the ordinal position among the
states with `T_i = 1`, the first being codepoint 1. -/
@[req "REQ-38321-6.1.3.13-003" "REQ-38321-6.1.3.13-002"]
def AperiodicCsiTriggerStateSubselection.codepoint (x : AperiodicCsiTriggerStateSubselection)
    (i : Nat) : Option Nat :=
  if x.selected i then some (1 + (List.range i).countP x.selected) else none

/-- The DCI Transmission Configuration Indication codepoint of the TCI state `i`: the ordinal
position among the activated states, the first being codepoint 0. A bit for which there is no TCI
state with that `TCI-StateId` (`configured`) is ignored: it has no codepoint and is not counted. -/
@[req "REQ-38321-6.1.3.14-004" "REQ-38321-6.1.3.14-002" "REQ-38321-6.1.3.14-003"]
def TciStatesActivationDeactivationPdsch.codepoint (configured : Nat → Bool)
    (x : TciStatesActivationDeactivationPdsch) (i : Nat) : Option Nat :=
  if configured i && x.activated i then
    some ((List.range i).countP fun j => configured j && x.activated j)
  else none

/-- The TCI state IDs of a TCI codepoint of the Enhanced TCI States Activation/Deactivation CE:
`ID_{i,1}`, and `ID_{i,2}` when `C_i = 1`. -/
def EnhancedTciStatesActivationDeactivationPdschItem.states
    (it : EnhancedTciStatesActivationDeactivationPdschItem) : List Nat :=
  if it.c = 1 then [it.tciStateId1, it.tciStateId2] else [it.tciStateId1]

/-- The TCI codepoints of the Enhanced TCI States Activation/Deactivation CE with their TCI state
IDs: the codepoint is the ordinal position of the set, the first being codepoint 0. -/
@[req "REQ-38321-6.1.3.24-001"]
def EnhancedTciStatesActivationDeactivationPdsch.codepoints
    (x : EnhancedTciStatesActivationDeactivationPdsch) : List (Nat × List Nat) :=
  x.items.mapIdx fun k it => (k, it.states)

/-! ## Rules by which a sender sets the P, Pi and Pk bits -/

/-- The P bit when `mpe-Reporting-FR2` is configured and the Serving Cell operates on FR2: 0 if
the applied P-MPR (to meet MPE requirements) is less than P-MPR_00, 1 otherwise. Otherwise the
rule does not apply (`none`). -/
@[req "REQ-38321-6.1.3.8-001" "REQ-38321-6.1.3.9-002" "REQ-38321-6.1.3.48-001"
  "REQ-38321-6.1.3.49-001" "REQ-38321-6.1.3.50-001" "REQ-38321-6.1.3.51-002"
  "REQ-38321-6.1.3.78-001" "REQ-38321-6.1.3.79-002"]
def mpePBit (mpeReportingConfigured fr2 pmprBelowPmpr00 : Bool) : Option Nat :=
  if mpeReportingConfigured && fr2 then some (if pmprBelowPmpr00 then 0 else 1) else none

/-- The P bit otherwise: 1 if the PCMAX,f,c field would have had a different value had no power
backoff due to power management been applied, 0 if no power backoff is applied. -/
def backoffPBit (backoffChangesPcmax : Bool) : Nat := if backoffChangesPcmax then 1 else 0

/-- The complete rule for the P bit. -/
def pBit (mpeReportingConfigured fr2 pmprBelowPmpr00 backoffChangesPcmax : Bool) : Nat :=
  (mpePBit mpeReportingConfigured fr2 pmprBelowPmpr00).getD (backoffPBit backoffChangesPcmax)

/-- `mpe-Reporting-FR2` is not configured or the Serving Cell operates on FR1: the P bit of the
Single, Multiple Entry and Enhanced PHR MAC CEs is 1 exactly when `PCMAX,f,c` would have had a
different value without the power backoff due to power management. -/
@[req "REQ-38321-6.1.3.8-002" "REQ-38321-6.1.3.9-003" "REQ-38321-6.1.3.48-002"
  "REQ-38321-6.1.3.49-002"]
theorem pBit_no_mpe (configured fr2 below changes : Bool)
    (h : configured = false ∨ fr2 = false) :
    pBit configured fr2 below changes = if changes then 1 else 0 := by
  cases h <;> simp [pBit, mpePBit, backoffPBit, *]

/-- The same rule for the P bit of the PHR MAC CEs for multiple TRP and with assumed PUSCH. -/
@[req "REQ-38321-6.1.3.50-002" "REQ-38321-6.1.3.51-003" "REQ-38321-6.1.3.78-002"
  "REQ-38321-6.1.3.79-003"]
theorem pBit_no_mpe_trp_assumedPusch (configured fr2 below changes : Bool)
    (h : configured = false ∨ fr2 = false) :
    pBit configured fr2 below changes = if changes then 1 else 0 :=
  pBit_no_mpe configured fr2 below changes h

/-- The Pi bit of the Enhanced Single/Multiple Entry PHR: the MPE rule with
`mpe-Reporting-FR2-r17`; there is no other rule. -/
@[req "REQ-38321-6.1.3.48-003" "REQ-38321-6.1.3.49-003"]
def mpePiBit (mpeReportingR17Configured fr2 pmprBelowPmpr00 : Bool) : Option Nat :=
  if mpeReportingR17Configured && fr2 then some (if pmprBelowPmpr00 then 0 else 1) else none

/-- The Pk bit of the STx2P PHR: the MPE rule with the P-MPR associated with `PCMAX,f,c,k`. -/
@[req "REQ-38321-6.1.3.81-001" "REQ-38321-6.1.3.82-002"]
def mpePkBit (mpeReportingConfigured fr2 pmprBelowPmpr00 : Bool) : Option Nat :=
  if mpeReportingConfigured && fr2 then some (if pmprBelowPmpr00 then 0 else 1) else none

/-- The Pk bit otherwise: 1 if `PCMAX,f,c,k` would have had a different value without power
backoff due to power management. -/
def backoffPkBit (backoffChangesPcmax : Bool) : Nat := if backoffChangesPcmax then 1 else 0

/-- The complete rule for the Pk bit of the STx2P PHR MAC CEs: the MPE rule when
`mpe-Reporting-FR2` is configured and the Serving Cell operates on FR2, otherwise whether
`PCMAX,f,c,k` would have had a different value without the power backoff due to power
management. -/
@[req "REQ-38321-6.1.3.81-002" "REQ-38321-6.1.3.82-003"]
def pkBit (mpeReportingConfigured fr2 pmprBelowPmpr00 backoffChangesPcmax : Bool) : Nat :=
  (mpePkBit mpeReportingConfigured fr2 pmprBelowPmpr00).getD (backoffPkBit backoffChangesPcmax)

/-- The P field of a Single Entry PHR is set as the specification says. -/
def SingleEntryPhr.PCorrect (mpeReportingConfigured fr2 pmprBelowPmpr00 backoffChangesPcmax : Bool)
    (x : SingleEntryPhr) : Prop :=
  x.p = pBit mpeReportingConfigured fr2 pmprBelowPmpr00 backoffChangesPcmax

instance (m f p b : Bool) (x : SingleEntryPhr) : Decidable (x.PCorrect m f p b) := by
  unfold SingleEntryPhr.PCorrect; infer_instance

/-! ## Buffer Size and Bit Rate tables -/

/-- The level of the 5-bit Buffer Size field of a Short BSR (table 6.1.3.1-1). -/
def ShortBsr.level (x : ShortBsr) : Option BsLevel := ceBsTable5[x.bufferSize]?

/-- The Buffer Size field to report for `amount` bytes, and the BT bit when the Refined Long BSR
format is used. If the LCG is configured with `additionalBS-TableAllowed` and the amount is within
the buffer sizes of table 6.1.3.1-3, that table is used (BT = 1); otherwise table 6.1.3.1-2 is
used (BT = 0). The first component is BT, the second the index to write. -/
@[req "REQ-38321-6.1.3.72-002"]
def bufferSizeChoice (additionalBsTableAllowed : Bool) (amount : Nat) : Nat × Option Nat :=
  match additionalBsTableAllowed, levelIndex bsTableRefined amount with
  | true, some i => (1, some i)
  | _, _ => (0, levelIndex ceBsTable8 amount)

/-- The level of a Buffer Size field given the BT bit: table 6.1.3.1-3 when BT = 1, table
6.1.3.1-2 otherwise. -/
def bufferSizeLevel (bt index : Nat) : Option BsLevel :=
  if bt = 1 then bsTableRefined[index]? else ceBsTable8[index]?

/-- The levels reported by a Refined Long BSR: for each LCG reported, in ascending order of the
LCG, with the table chosen by its BT bit. -/
def RefinedLongBsr.levels (x : RefinedLongBsr) : List (Nat × Option BsLevel) :=
  ((List.range 8).filter fun i => bitAt x.lcgBitmap i).zip x.items |>.map fun (i, it) =>
    (i, bufferSizeLevel (if bitAt x.bufferTableBitmap i then 1 else 0) it.bufferSize)

/-- The Refined Long BSR is consistent: one Buffer Size per LCG reported. -/
def RefinedLongBsr.Consistent (x : RefinedLongBsr) : Prop :=
  x.items.length = popcount x.lcgBitmap 8

instance (x : RefinedLongBsr) : Decidable x.Consistent := by
  unfold RefinedLongBsr.Consistent; infer_instance

/-- The Bit Rate field to report for a rate in kbit/s (table 6.1.3.86-1). -/
@[req "REQ-38321-6.1.3.86-001"]
def bitRateIndex (rate : Nat) : Option Nat := levelIndex bitRateTable rate

/-- The level of a Bit Rate field. -/
def bitRateLevel (index : Nat) : Option BsLevel := bitRateTable[index]?

/-- `F_i` (`0 ≤ i ≤ 15`) of the UL Rate Control CE: a bit rate for the i-th QoS flow is
included. -/
def UlRateControl.reported (x : UlRateControl) (i : Nat) : Bool :=
  if i < 8 then bitAt x.f7to0 i else i < 16 && bitAt x.f15to8 (i - 8)

/-- The QoS flows (by index `i`) whose bit rate is included, in ascending order, with the bit
rate field. -/
def UlRateControl.entries (x : UlRateControl) : List (Nat × Nat) :=
  ((List.range 16).filter x.reported).zip (x.items.map (·.bitRate))

/-- One Bit Rate field per `F_i` set, and no reserved codepoint (251 to 255) used. -/
def UlRateControl.Consistent (x : UlRateControl) : Prop :=
  x.items.length = popcount x.f7to0 8 + popcount x.f15to8 8 ∧
  ∀ it ∈ x.items, it.bitRate < 251

instance (x : UlRateControl) : Decidable x.Consistent := by
  unfold UlRateControl.Consistent; infer_instance

/-! ## Delay Status Report -/

/-- The LCGs reported, in ascending order of `LCG_i`. -/
def dsrLcgs (bitmap : Nat) : List Nat := (List.range 8).filter fun i => bitAt bitmap i

/-- Each entry takes two consecutive octets (figure 6.1.3.72-1). -/
@[req "REQ-38321-6.1.3.72-004"]
theorem SingleEntryDsr.entry_two_octets : SingleEntryDsr.fmt.item.width = 16 := by decide

/-- Each entry takes two consecutive octets (figure 6.1.3.72-2). -/
@[req "REQ-38321-6.1.3.72-006"]
theorem MultipleEntryDsr.entry_two_octets : MultipleEntryDsr.fmt.item.width = 16 := by decide

/-- The Single Entry DSR entries paired with their LCG: the entries of the different LCGs are in
ascending order of `LCG_i`. -/
@[req "REQ-38321-6.1.3.72-005"]
def SingleEntryDsr.entries (x : SingleEntryDsr) : List (Nat × SingleEntryDsrItem) :=
  (dsrLcgs x.lcgBitmap).zip x.items

/-- One entry per LCG reported. -/
def SingleEntryDsr.Consistent (x : SingleEntryDsr) : Prop :=
  x.items.length = popcount x.lcgBitmap 8

instance (x : SingleEntryDsr) : Decidable x.Consistent := by
  unfold SingleEntryDsr.Consistent; infer_instance

/-- A Single Entry DSR includes the delay status of all LCGs which have pending DSRs. -/
@[req "REQ-38321-6.1.3.72-003"]
def SingleEntryDsr.Complete (pending : Nat → Bool) (x : SingleEntryDsr) : Prop :=
  ∀ i, i < 8 → pending i = true → bitAt x.lcgBitmap i = true

instance (pending : Nat → Bool) (x : SingleEntryDsr) : Decidable (x.Complete pending) := by
  unfold SingleEntryDsr.Complete; infer_instance

/-- The entries of the Multiple Entry DSR, grouped by LCG: a group ends with the entry whose EXT
is 0 (EXT = 1 announces another entry, for the next reporting threshold, of the same LCG). -/
def groupDsrEntries : List MultipleEntryDsrItem → List MultipleEntryDsrItem →
    List (List MultipleEntryDsrItem)
  | acc, [] => if acc = [] then [] else [acc.reverse]
  | acc, it :: rest =>
    if it.ext = 0 then (acc.reverse ++ [it]) :: groupDsrEntries [] rest
    else groupDsrEntries (it :: acc) rest

/-- The Multiple Entry DSR groups paired with their LCG: the delay status of the different LCGs
is in ascending order of `LCG_i`. -/
@[req "REQ-38321-6.1.3.72-009"]
def MultipleEntryDsr.groups (x : MultipleEntryDsr) : List (Nat × List MultipleEntryDsrItem) :=
  (dsrLcgs x.lcgBitmap).zip (groupDsrEntries [] x.items)

/-- One group per LCG reported, the last entry having EXT = 0. -/
def MultipleEntryDsr.Consistent (x : MultipleEntryDsr) : Prop :=
  (groupDsrEntries [] x.items).length = popcount x.lcgBitmap 8 ∧
  (x.items.getLast?.map (·.ext)).getD 0 = 0

instance (x : MultipleEntryDsr) : Decidable x.Consistent := by
  unfold MultipleEntryDsr.Consistent; infer_instance

/-- A Multiple Entry DSR includes the delay status of all LCGs which have pending DSRs. -/
@[req "REQ-38321-6.1.3.72-003"]
def MultipleEntryDsr.Complete (pending : Nat → Bool) (x : MultipleEntryDsr) : Prop :=
  ∀ i, i < 8 → pending i = true → bitAt x.lcgBitmap i = true

instance (pending : Nat → Bool) (x : MultipleEntryDsr) : Decidable (x.Complete pending) := by
  unfold MultipleEntryDsr.Complete; infer_instance

/-- Remaining Time is present only if the Buffer Size is not zero (otherwise reserved, 0). -/
def DsrEntryPresent (bufferSize : Nat) : Bool := bufferSize != 0

/-- The BT bit of a DSR entry is present only if the LCG is configured with
`additionalBS-TableAllowed` and the Buffer Size is not zero. -/
def dsrBt? (additionalBsTableAllowed : Bool) (bt bufferSize : Nat) : Option Nat :=
  if additionalBsTableAllowed && DsrEntryPresent bufferSize then some bt else none

/-- The TRS information indicated to lower layers for SCell `i` (5.9): the TRS ID that a received
Enhanced SCell Activation/Deactivation MAC CE indicates for it, when the SCell was deactivated
prior to receiving that CE. The CE indicates a TRS ID only for an SCell that it activates. -/
@[req "REQ-38321-5.9-003"]
def scellTrsToLowerLayers (received : Ce) (i : Nat) (wasDeactivated : Bool) : Option Nat :=
  if !wasDeactivated then none
  else match received with
    | .enhancedSCellActivationDeactivationOneOctet x => x.trsIdOf i
    | .enhancedSCellActivationDeactivationFourOctets x => x.trsIdOf i
    | _ => none

end FiveGLean.TS38321
