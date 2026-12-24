/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.CellSearch
import FiveGLean.TS38213.Type0PdcchExt
import FiveGLean.TS38331.ListRules
import FiveGLean.TS38331.Completion
import FiveGLean.TS38331.ResumeContent
import FiveGLean.TS38331.ConnectionDetail
import FiveGLean.TS38331.IdleMeas

/-!
# TS 38.331 clause 6.2.2: field descriptions of the RRC messages

The constraints the message descriptions put on what is sent, as decidable
predicates, and what the UE does with a field or its absence.
-/

namespace FiveGLean.TS38331.FieldMsg

open FiveGLean.Spec

/-! ## System information requests and segmented messages -/

inductive GnssId where
  | sbas
  | other (code : Nat)
  deriving Repr, DecidableEq

/-- The part of `PosSIB-ReqInfo` that names the satellite system. -/
structure PosSibRequest where
  gnssId : Option GnssId := none
  sbasId : Option Nat := none
  deriving Repr, DecidableEq

/-- With `sbas-id` included, `gnss-id` is `sbas`. -/
@[req "REQ-38331-6.2.2-003"]
def PosSibRequest.Valid (r : PosSibRequest) : Prop :=
  r.sbasId.isSome = true → r.gnssId = some .sbas

instance : DecidablePred PosSibRequest.Valid := fun _ => by unfold PosSibRequest.Valid; infer_instance

/-- A segment, with the size of the encoded RRC message PDU that carries it. -/
structure MessageSegment where
  segmentNumber : Nat
  encodedRrcMessagePduSize : Nat
  deriving Repr, DecidableEq

/-- The network transmits the segments of a DL DCCH message with continuously
increasing `segmentNumber`. -/
@[req "REQ-38331-6.2.2-004"]
def dlSegmentsInOrder : (transmitted : List MessageSegment) → Bool
  | [] => true
  | [_] => true
  | first :: second :: rest =>
    second.segmentNumber == first.segmentNumber + 1 && dlSegmentsInOrder (second :: rest)

/-- The segment in the container of a `DLDedicatedMessageSegment` is small enough
for its RRC message PDU to fit in the PDCP SDU size limit. -/
@[req "REQ-38331-6.2.2-005"]
def dlSegmentContainerFits (pdcpSduSizeLimit : Nat) (dlSegment : MessageSegment) : Bool :=
  dlSegment.encodedRrcMessagePduSize ≤ pdcpSduSizeLimit

/-- The same for the segment in the container of a `ULDedicatedMessageSegment`. -/
@[req "REQ-38331-6.2.2-091"]
def ulSegmentContainerFits (pdcpSduSizeLimit : Nat) (ulSegment : MessageSegment) : Bool :=
  ulSegment.encodedRrcMessagePduSize ≤ pdcpSduSizeLimit

/-! ## `LoggedMeasurementConfiguration` -/

structure LoggingArea where
  area16 : Option Nat := none
  area17 : Option Nat := none
  cagList : Option Nat := none
  snpnList : Option Nat := none
  ntnList : Option Nat := none
  deriving Repr, DecidableEq

/-- SNPN areas are not combined with PLMN ones, and NTN areas are not combined
with terrestrial ones. -/
@[req "REQ-38331-6.2.2-010" "REQ-38331-6.2.2-012"]
def LoggingArea.Valid (a : LoggingArea) : Prop :=
  (a.snpnList.isSome → a.area16 = none ∧ a.area17 = none ∧ a.cagList = none) ∧
    (a.ntnList.isSome → a.area16 = none ∧ a.area17 = none)

instance : DecidablePred LoggingArea.Valid := fun _ => by unfold LoggingArea.Valid; infer_instance

inductive Scope where
  | snpn (l : Nat)
  | ntn (l : Nat)
  /-- Public network area, and the non-public one inside it. -/
  | areas (publicArea : Option Nat) (nonPublic : Option Nat)
  deriving Repr, DecidableEq

/-- Which list sets the cells the UE logs in: SNPN or NTN lists take over; else
the Release 17 area replaces the Release 16 one, and without a CAG list the same
area serves both kinds of network. The geographic restriction of an NTN list also
applies next to an SNPN list (`loggingAllowedByNtnList`). -/
@[req "REQ-38331-6.2.2-006" "REQ-38331-6.2.2-007" "REQ-38331-6.2.2-008"
  "REQ-38331-6.2.2-009"]
def scope (a : LoggingArea) : Scope :=
  match a.snpnList, a.ntnList with
  | some l, _ => .snpn l
  | none, some l => .ntn l
  | none, none =>
    let area := a.area17.or a.area16
    .areas area (a.cagList.or area)

/-- With `areaConfigurationNTN-List` the UE logs only inside the areas of the
list, whatever other list is configured. `insideNtnList` says whether the UE is
inside an area of a list. -/
@[req "REQ-38331-6.2.2-011"]
def loggingAllowedByNtnList (a : LoggingArea) (insideNtnList : Nat → Bool) : Bool :=
  a.ntnList.all insideNtnList

theorem release17_area_wins (a : LoggingArea) (x : Nat) (h₁ : a.snpnList = none)
    (h₂ : a.ntnList = none) (h₃ : a.area17 = some x) :
    scope a = .areas (some x) (a.cagList.or (some x)) := by
  simp [scope, h₁, h₂, h₃]

/-! ## MBS configuration -/

/-- Without `pdsch-ConfigMTCH` the PDSCH of broadcast MTCH is acquired with
`pdsch-ConfigMCCH`. -/
@[req "REQ-38331-6.2.2-013"]
def broadcastMtchPdschConfig {α : Type} (pdschConfigMtch : Option α) (pdschConfigMcch : α) : α :=
  pdschConfigMtch.getD pdschConfigMcch

/-- Without `pdsch-ConfigMTCH` the PDSCH of multicast MTCH is acquired with
`pdsch-ConfigMCCH` of SIB24. -/
@[req "REQ-38331-6.2.2-016"]
def multicastMtchPdschConfig {α : Type} (pdschConfigMtch : Option α)
    (pdschConfigMcchInSib24 : α) : α :=
  pdschConfigMtch.getD pdschConfigMcchInSib24

/-- Whether `cell` provides the services, as far as the neighbour list says:
`none` when the list is absent. -/
def neighbourProvides (list : Option (List Nat)) (cell : Nat) : Option Bool :=
  list.map (·.contains cell)

/-- The MBS broadcast services of `mbs-SessionInfoList` that the UE assumes a
neighbour cell not to provide because `mbs-NeighbourCellList` is empty. -/
@[req "REQ-38331-6.2.2-014"]
def broadcastServicesAbsentFromNeighbour (mbsSessionInfoList : List Nat)
    (mbsNeighbourCellList : Option (List Nat)) (_neighbourCell : Nat) : List Nat :=
  if mbsNeighbourCellList == some [] then mbsSessionInfoList else []

/-- The same for the multicast services of `mbs-SessionInfoListMulticast` in
`MBSMulticastConfiguration`. -/
@[req "REQ-38331-6.2.2-015"]
def multicastServicesAbsentFromNeighbour (mbsSessionInfoListMulticast : List Nat)
    (mbsNeighbourCellList : Option (List Nat)) (_neighbourCell : Nat) : List Nat :=
  if mbsNeighbourCellList == some [] then mbsSessionInfoListMulticast else []

/-! ## `MIB` -/

inductive Sib1Pointer where
  /-- The table indices of CORESET#0 and of the search space of SIB1. -/
  | coreset0 (controlResourceSetZero searchSpaceZero : Nat)
  /-- Where another SS/PBCH block with SIB1 is, or the range without one; `none`
  when the value gives neither. -/
  | searchElsewhere (info : Option TS38213.Type0Pdcch.SecondSsb)
  deriving Repr, DecidableEq

/-- How the UE reads `pdcch-ConfigSIB1`, from `k_SSB` as given by
`ssb-SubcarrierOffset` (TS 38.213 clause 13): the SIB1 resources of this cell, or,
when the offset says that SIB1 is absent, the GSCN of an SS/PBCH block with SIB1
relative to the GSCN `gscnRef` of this block, or the GSCN range without one. -/
@[req "REQ-38331-6.2.2-017" "REQ-38331-6.2.2-020"]
def sib1Pointer (fr1 fr22 : Bool) (kSsb pdcchConfigSib1 : Nat) (gscnRef : Int) : Sib1Pointer :=
  if TS38213.CellSearch.coreset0Present fr1 kSsb then
    .coreset0 (pdcchConfigSib1 / 16) (pdcchConfigSib1 % 16)
  else
    .searchElsewhere (TS38213.Type0Pdcch.secondSsb fr1 fr22 kSsb gscnRef
      (if fr1 then TS38213.Type0Pdcch.gscnOffsetFr1 kSsb pdcchConfigSib1
        else TS38213.Type0Pdcch.gscnOffsetFr2 kSsb pdcchConfigSib1)
      (pdcchConfigSib1 / 16 : Nat) (pdcchConfigSib1 % 16 : Nat))

#guard sib1Pointer true false 0 0x21 100 = .coreset0 2 1
#guard sib1Pointer true false 24 3 100 = .searchElsewhere (some (.nearest 104))
#guard sib1Pointer true false 31 0x21 100 = .searchElsewhere (some (.noneInRange 98 101))

/-- The offset may get one more most significant bit from the PBCH. -/
@[req "REQ-38331-6.2.2-018"]
def ssbSubcarrierOffset (ssbSubcarrierOffsetInMib : Nat) (pbchExtensionBit : Bool) : Nat :=
  (if pbchExtensionBit then 16 else 0) + ssbSubcarrierOffsetInMib

theorem offset_below_32 (b : Nat) (e : Bool) (h : b < 16) : ssbSubcarrierOffset b e < 32 := by
  unfold ssbSubcarrierOffset
  split <;> omega

/-! ## `RRCReconfiguration` and `RRCResume` -/

/-- The `dedicatedPosSysInfoDelivery` of each `RRCReconfiguration` message:
more than 32 segments of one positioning SIB type are spread over several
messages. -/
@[req "REQ-38331-6.2.2-022" "REQ-38331-6.2.2-023"]
def posSibMessages {α : Type} (segmentsOfSamePosSibType : List α) : List (List α) :=
  if segmentsOfSamePosSibType.length ≤ 32 then [segmentsOfSamePosSibType]
  else segmentsOfSamePosSibType.take 32 :: posSibMessages (segmentsOfSamePosSibType.drop 32)
termination_by segmentsOfSamePosSibType.length
decreasing_by simp; omega

theorem pos_sib_messages_lossless {α : Type} (l : List α) : (posSibMessages l).flatten = l := by
  induction l using posSibMessages.induct with
  | case1 l h => rw [posSibMessages]; simp [h]
  | case2 l h ih => rw [posSibMessages]; simp [h, ih]

theorem pos_sib_messages_small {α : Type} (l : List α) :
    ∀ m ∈ posSibMessages l, m.length ≤ 32 := by
  induction l using posSibMessages.induct with
  | case1 l h => rw [posSibMessages]; simp [h]
  | case2 l h ih =>
    rw [posSibMessages]
    simp only [h, ite_false, List.mem_cons]
    rintro m (rfl | hm)
    · exact List.length_take_le _ _
    · exact ih m hm

inductive FlowControl where
  | perBhRlcChannel
  | perRoutingId
  | both
  deriving Repr, DecidableEq

/-- The flow control feedback that the IAB-node shall provide. -/
structure FlowControlFeedback where
  perBhRlcChannel : Bool
  perRoutingId : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.2-024"]
def iabNodeFeedback : FlowControl → FlowControlFeedback
  | .perBhRlcChannel => { perBhRlcChannel := true, perRoutingId := false }
  | .perRoutingId => { perBhRlcChannel := false, perRoutingId := true }
  | .both => { perBhRlcChannel := true, perRoutingId := true }

structure Reconfiguration where
  radioBearerConfig : Bool := false
  enDc : Bool := false
  overSrb3 : Bool := false
  srb4 : Bool := false
  /-- `sl-L2RemoteUE-Config` is configured and not released. -/
  remoteUe : Bool := false
  deriving Repr, DecidableEq

/-- In (NG)EN-DC `radioBearerConfig` comes only over SRB3. -/
@[req "REQ-38331-6.2.2-027"]
def Reconfiguration.Valid (r : Reconfiguration) : Prop :=
  r.enDc = true → r.radioBearerConfig = true → r.overSrb3 = true

instance : DecidablePred Reconfiguration.Valid := fun _ => by
  unfold Reconfiguration.Valid; infer_instance

/-- The recommendation not to configure SRB4 on an L2 remote UE. -/
@[req "REQ-38331-6.2.2-028"]
def Reconfiguration.FollowsSrb4Recommendation (r : Reconfiguration) : Prop :=
  r.remoteUe = true → r.srb4 = false

instance : DecidablePred Reconfiguration.FollowsSrb4Recommendation := fun _ => by
  unfold Reconfiguration.FollowsSrb4Recommendation; infer_instance

/-- The logged CSI measurements after a reconfiguration: a reconfiguration with
sync discards them unless it has `retainLoggedMeasurements`. -/
@[req "REQ-38331-6.2.2-029"]
def csiLogsAfter {α : Type} (reconfigurationWithSync retainLoggedMeasurements : Bool)
    (varCsiLogMeasReport : List α) : List α :=
  if reconfigurationWithSync && !retainLoggedMeasurements then [] else varCsiLogMeasReport

theorem retained_logs_survive {α : Type} (w : Bool) (l : List α) : csiLogsAfter w true l = l := by
  simp [csiLogsAfter]

/-- What `needForInterruptionConfigNR` asks for: the interruption lists of
`NeedForGapsInfoNR`, in `RRCReconfigurationComplete` (5.3.5.3) and in
`RRCResumeComplete` (5.3.13.4). -/
@[req "REQ-38331-6.2.2-026" "REQ-38331-6.2.2-038"]
def interruptionReports (needForInterruption : Bool) (c : Completion.Ctx)
    (m : Reception.Message) (d : Reception.Config) (gaps : List ResumeContent.GapEntry)
    (interrupts : Nat → Bool) : List Completion.Item × List (Option Bool) :=
  (Completion.gapInfo { c with interruptionEnabled := needForInterruption } m d,
    ResumeContent.needForInterruption needForInterruption gaps interrupts)

/-- The key that the new `KgNB` is derived from. -/
inductive KgnbSource where
  | kamf
  | currentKgnbOrNh
  deriving Repr, DecidableEq

/-- With a `masterKeyUpdate` the UE derives a new `KgNB` in both cases:
`keySetChangeIndicator` chooses between `KAMF` and the current `KgNB` or NH.
`none` means no `masterKeyUpdate` is received. -/
@[req "REQ-38331-6.2.2-025"]
def masterKeySource (keySetChangeIndicator : Option Bool) : Option KgnbSource :=
  keySetChangeIndicator.map fun change => if change then .kamf else .currentKgnbOrNh

/-- The measurement results that go into `RRCResumeComplete`. -/
structure ResumeCompleteResults (α β : Type) where
  idleInactiveMeasurements : Option α
  reselectionMeasurements : Option β
  deriving Repr, DecidableEq

/-- The UE reports the idle/inactive and the reselection measurements that it
is asked for and that are available. -/
@[req "REQ-38331-6.2.2-037" "REQ-38331-6.2.2-039"]
def resumeCompleteResults {α β : Type} (idleModeMeasurementReq reselectionMeasurementReq : Bool)
    (availableIdleInactive : Option α) (availableReselection : Option β) :
    ResumeCompleteResults α β :=
  { idleInactiveMeasurements := if idleModeMeasurementReq then availableIdleInactive else none,
    reselectionMeasurements := if reselectionMeasurementReq then availableReselection else none }

/-- The MCG SCells and the SCG configurations of the UE Inactive AS Context. -/
structure InactiveAsConfig (α β : Type) where
  mcgSCells : Option α
  scgConfiguration : Option β
  deriving Repr, DecidableEq

/-- A resume restores from the UE Inactive AS Context what the fields ask for
and the context has stored. -/
@[req "REQ-38331-6.2.2-040" "REQ-38331-6.2.2-041"]
def restoredOnResume {α β : Type} (restoreMcgSCells restoreScg : Bool)
    (ueInactiveAsContext : InactiveAsConfig α β) : InactiveAsConfig α β :=
  { mcgSCells := if restoreMcgSCells then ueInactiveAsContext.mcgSCells else none,
    scgConfiguration := if restoreScg then ueInactiveAsContext.scgConfiguration else none }

/-! ## `RRCRelease` -/

/-- A PEI capable UE updates its last used cell with the current cell, unless
`noLastCellUpdate` is present or AS security is not activated. -/
@[req "REQ-38331-6.2.2-030" "REQ-38331-6.2.2-031" "REQ-38331-6.2.2-032"]
def lastUsedCell (peiCapable noLastCellUpdate securityActivated : Bool) (old current : Nat) : Nat :=
  if peiCapable && !noLastCellUpdate && securityActivated then current else old

theorem last_used_cell_needs_security (p n : Bool) (o c : Nat) : lastUsedCell p n false o c = o := by
  simp [lastUsedCell]

/-- Whether an `RRCRelease` with `suspendConfig` that answers a resume request
triggered by the NAS layer may carry `redirectedCarrierInfo`: based on the UE
capability. `none` for any other release, a case that this rule does not limit. -/
@[req "REQ-38331-6.2.2-033"]
def mayRedirectAndSuspend (capabilityForRedirectedCarrierInfo rrcReleaseHasSuspendConfig
    answersRrcResumeRequestOrResumeRequest1 resumeTriggeredByNasLayer : Bool) : Option Bool :=
  if rrcReleaseHasSuspendConfig && answersRrcResumeRequestOrResumeRequest1
      && resumeTriggeredByNasLayer then
    some capabilityForRedirectedCarrierInfo
  else none

/-- What the UE may adjust by itself. -/
structure AutonomousAdjustment where
  timingAdvance : Bool
  storedRsrp : Bool
  deriving Repr, DecidableEq

/-- The UE may adjust the timing advance and the stored RSRP by itself after a
cell reselection within the validity area, when the field enables it. -/
@[req "REQ-38331-6.2.2-035"]
def autonomousAdjustmentAllowed
    (autonomousTaAdjustmentEnabled afterCellReselection withinValidityArea : Bool) :
    AutonomousAdjustment :=
  let allowed := autonomousTaAdjustmentEnabled && afterCellReselection && withinValidityArea
  { timingAdvance := allowed, storedRsrp := allowed }

/-- `resumeIndication` starts the resume procedure once the release is
received. -/
@[req "REQ-38331-6.2.2-036"]
def resumesAfterRelease (releaseReceived resumeIndication : Bool) : Bool :=
  releaseReceived && resumeIndication

/-- A node is an IAB node or a mobile one, not both. -/
@[req "REQ-38331-6.2.2-042" "REQ-38331-6.2.2-043"]
def nodeIndicationsValid (iab mobileIab : Bool) : Bool := !(iab && mobileIab)

/-! ## `SIB1` -/

inductive RxBranches where
  | one
  | two
  deriving Repr, DecidableEq

/-- An eRedCap UE with one number of receive branches ignores the eRedCap
barring field of the other number when its own field says `notBarred`; the
result is the number of branches of the ignored field. -/
@[req "REQ-38331-6.2.2-046" "REQ-38331-6.2.2-047"]
def ignoredERedCapBarringField (eRedCapUeRxBranches : RxBranches)
    (cellBarredERedCap1RxNotBarred cellBarredERedCap2RxNotBarred : Bool) : Option RxBranches :=
  match eRedCapUeRxBranches with
  | .two => if cellBarredERedCap2RxNotBarred then some .one else none
  | .one => if cellBarredERedCap1RxNotBarred then some .two else none

/-- The same for a RedCap UE and the RedCap barring fields. -/
@[req "REQ-38331-6.2.2-048" "REQ-38331-6.2.2-049"]
def ignoredRedCapBarringField (redCapUeRxBranches : RxBranches)
    (cellBarredRedCap1RxNotBarred cellBarredRedCap2RxNotBarred : Bool) : Option RxBranches :=
  match redCapUeRxBranches with
  | .two => if cellBarredRedCap2RxNotBarred then some .one else none
  | .one => if cellBarredRedCap1RxNotBarred then some .two else none

/-- `cellBarred2RxXR` is configured only on bands that mandate four receive
antennas. -/
@[req "REQ-38331-6.2.2-044"]
def cellBarred2RxXrValid (cellBarred2RxXrPresent bandMandates4Rx : Bool) : Bool :=
  !cellBarred2RxXrPresent || bandMandates4Rx

/-- `intraFreqReselection2RxXR` is configured only on bands that mandate four
receive antennas. -/
@[req "REQ-38331-6.2.2-057"]
def intraFreqReselection2RxXrValid (intraFreqReselection2RxXrPresent bandMandates4Rx : Bool) :
    Bool :=
  !intraFreqReselection2RxXrPresent || bandMandates4Rx

/-- Whether a 2Rx XR UE treats the cell as barred. Without `cellBarred2RxXR` on
a band that mandates four antennas it is not barred; `none` for other UEs and
bands, about which this rule says nothing. -/
@[req "REQ-38331-6.2.2-045"]
def xrTwoRxBarred (twoRxXrUe bandMandates4Rx : Bool) (cellBarred2RxXr : Option Bool) :
    Option Bool :=
  if twoRxXrUe then
    match cellBarred2RxXr with
    | some barred => some barred
    | none => if bandMandates4Rx then some false else none
  else none

theorem xr_not_barred_without_field : xrTwoRxBarred true true none = some false := rfl

/-- The extended DRX cycles in use: for CN paging, and for RAN paging in
milliseconds. -/
structure Edrx where
  cnPagingCycleMs : Option Nat := none
  ranPagingCycleMs : Option Nat := none
  deriving Repr, DecidableEq

/-- Extended DRX stops where the cell does not allow it: for CN paging without
`eDRX-AllowedIdle`, for RAN paging with a cycle of at most 10.24 s without
`eDRX-AllowedInactive-r17`, and with a longer one without `-r18`. -/
@[req "REQ-38331-6.2.2-050" "REQ-38331-6.2.2-051" "REQ-38331-6.2.2-052"]
def edrxAfter (eDrxAllowedIdle eDrxAllowedInactiveR17 eDrxAllowedInactiveR18 : Bool)
    (e : Edrx) : Edrx :=
  { cnPagingCycleMs := if eDrxAllowedIdle then e.cnPagingCycleMs else none,
    ranPagingCycleMs := e.ranPagingCycleMs.filter fun cycle =>
      if cycle ≤ 10240 then eDrxAllowedInactiveR17 else eDrxAllowedInactiveR18 }

#guard edrxAfter true true false ⟨none, some 10240⟩ = ⟨none, some 10240⟩
#guard edrxAfter true true false ⟨none, some 20480⟩ = ⟨none, none⟩

/-- The system information of a cell, the hyper SFN apart from the rest. -/
structure SiContent where
  hyperSfn : Nat
  rest : List Nat
  deriving Repr, DecidableEq

/-- A change of hyper SFN is not a change of system information. -/
@[req "REQ-38331-6.2.2-054"]
def siChanged (old new : SiContent) : Bool := old.rest != new.rest

theorem hsfn_alone_no_change (a b : Nat) (rest : List Nat) :
    siChanged ⟨a, rest⟩ ⟨b, rest⟩ = false := by
  simp [siChanged]


/-- The availability of NR reselection measurements that the UE announces when
it establishes a connection (5.3.3.4) and when it resumes one (5.3.13.4). -/
@[req "REQ-38331-6.2.2-058"]
def reselectionAvailability (setup : ConnDetail.CompleteCtx)
    (resume : ResumeContent.Reselection) : Bool × Bool :=
  ((ConnDetail.measAvailability setup).2, ResumeContent.reselectionAvailable resume)

/-- A UE configured for E-UTRA idle/inactive measurements: the carriers it
measures while camping on a cell whose SIB1 asks for them (5.7.8), and what it
announces when it establishes or resumes a connection there. -/
@[req "REQ-38331-6.2.2-055"]
def eutraIdleDuties (setup : ConnDetail.CompleteCtx) (resume : ResumeContent.IdleReport)
    (st : IdleMeas.IdleState) (neDcWith : Nat → Bool)
    (configured : List IdleMeas.EutraCarrier) :
    List IdleMeas.EutraCarrier × Bool × List ResumeContent.IdleItem :=
  (IdleMeas.eutraMeasurements st setup.sib1IdleEutra neDcWith configured,
    (ConnDetail.measAvailability setup).1, ResumeContent.idleAnnouncement resume)

/-- The same for NR idle/inactive measurements. -/
@[req "REQ-38331-6.2.2-056"]
def nrIdleDuties {α : Type} (setup : ConnDetail.CompleteCtx) (resume : ResumeContent.IdleReport)
    (st : IdleMeas.IdleState) (caOrDcWith : Nat → Nat → Bool)
    (configured : List (IdleMeas.NrCarrier α)) :
    List (Nat × Nat) × Bool × List ResumeContent.IdleItem :=
  (IdleMeas.nrMeasurements st setup.sib1IdleNr caOrDcWith configured,
    (ConnDetail.measAvailability setup).1, ResumeContent.idleAnnouncement resume)

@[req "REQ-38331-6.2.2-059"]
def accessCategory1Info {α : Type}
    (uacAc1SelectAssistInfoR16 uacAccessCategory1SelectionAssistanceInfo : Option α) : Option α :=
  uacAc1SelectAssistInfoR16.or uacAccessCategory1SelectionAssistanceInfo

/-! ## `SidelinkUEInformationNR` -/

/-- `sl-TxResourceReqList-v1700` has the entries of `sl-TxResourceReqList-r16`,
in the same order. -/
@[req "REQ-38331-6.2.2-062"]
def slTxResourceReqLists {α β : Type} (slTxResourceReqListR16 : List α)
    (slTxResourceReqListV1700 : Option (List β)) : Option (List (α × Option β)) :=
  ListRules.paired slTxResourceReqListR16 slTxResourceReqListV1700

/-- `sl-QoS-InfoList-v1800` has the entries of `sl-QoS-InfoList-r16`, in the same
order. -/
@[req "REQ-38331-6.2.2-063"]
def slQosInfoLists {α β : Type} (slQosInfoListR16 : List α)
    (slQosInfoListV1800 : Option (List β)) : Option (List (α × Option β)) :=
  ListRules.paired slQosInfoListR16 slQosInfoListV1800

/-- A list of synchronisation references goes with a list of interested
frequencies: one entry per frequency, in the same order. `none` when the numbers
differ, also when the references are left out. -/
def syncList {α : Type} (interestedFreqList : List Nat) (syncTypes : List α) :
    Option (List (Nat × α)) :=
  if syncTypes.length = interestedFreqList.length then
    some (interestedFreqList.zip syncTypes)
  else none

/-- `sl-TypeTxSyncList` has one entry per frequency of `sl-TxInterestedFreqList`. -/
@[req "REQ-38331-6.2.2-064"]
def slTypeTxSyncList {α : Type} (slTxInterestedFreqList : List Nat) (slTypeTxSync : List α) :
    Option (List (Nat × α)) :=
  syncList slTxInterestedFreqList slTypeTxSync

/-- `sl-PosTypeTxSyncList` has one entry per frequency of
`sl-PosTxInterestedFreqList`. -/
@[req "REQ-38331-6.2.2-066"]
def slPosTypeTxSyncList {α : Type} (slPosTxInterestedFreqList : List Nat)
    (slPosTypeTxSync : List α) : Option (List (Nat × α)) :=
  syncList slPosTxInterestedFreqList slPosTypeTxSync

/-- `sl-PosTypeTxSyncList2` has one entry per frequency of
`sl-PosTxInterestedFreqList2`. -/
@[req "REQ-38331-6.2.2-067"]
def slPosTypeTxSyncList2 {α : Type} (slPosTxInterestedFreqList2 : List Nat)
    (slPosTypeTxSync2 : List α) : Option (List (Nat × α)) :=
  syncList slPosTxInterestedFreqList2 slPosTypeTxSync2

/-- The frequencies of one list are among those of another. -/
def subsetOfInterest (listed interested : List Nat) : Bool :=
  listed.all interested.contains

/-- The frequencies of `sl-PosRxInterestedFreqList2` are among those of
`sl-RxInterestedFreqList`. -/
@[req "REQ-38331-6.2.2-061"]
def posRxInterestedFreqList2Valid (slPosRxInterestedFreqList2 slRxInterestedFreqList : List Nat) :
    Bool :=
  subsetOfInterest slPosRxInterestedFreqList2 slRxInterestedFreqList

/-- The frequencies of `sl-PosTxInterestedFreqList2` are among those of
`sl-TxInterestedFreqList`. -/
@[req "REQ-38331-6.2.2-065"]
def posTxInterestedFreqList2Valid (slPosTxInterestedFreqList2 slTxInterestedFreqList : List Nat) :
    Bool :=
  subsetOfInterest slPosTxInterestedFreqList2 slTxInterestedFreqList

/-! ## `UEAssistanceInformation` -/

structure Assistance where
  drxShort : Option Nat := none
  drxLong : Option Nat := none
  /-- `burstArrivalTime` is in this report or was reported before. -/
  burstArrivalReported : Bool := false
  jitter : Bool := false
  /-- `pdu-SetIdentification` is set to true in this report. -/
  pduSetIdentified : Bool := false
  /-- `pdu-SetIdentification` was set to true before for the same QoS flow. -/
  pduSetIdentifiedBefore : Bool := false
  psiIdentified : Bool := false
  deriving Repr, DecidableEq

/-- The preferred long cycle is a multiple of the short one; jitter comes with
or after a burst arrival time; PSI identification implies PDU Set
identification. -/
@[req "REQ-38331-6.2.2-072" "REQ-38331-6.2.2-074" "REQ-38331-6.2.2-075"]
def Assistance.Valid (a : Assistance) : Prop :=
  (∀ s ∈ a.drxShort, ∀ l ∈ a.drxLong, l % s = 0) ∧
    (a.jitter = true → a.burstArrivalReported = true) ∧
    (a.psiIdentified = true → a.pduSetIdentified = true ∨ a.pduSetIdentifiedBefore = true)

instance : DecidablePred Assistance.Valid := fun _ => by unfold Assistance.Valid; infer_instance

/-- The bands listed, possibly the PCell's too, bind the network when it
configures them. -/
structure RestrictedBand where
  band : Nat
  maxMimoLayersDl : Option Nat := none
  maxMimoLayersUl : Option Nat := none
  maxBandwidthDl : Option Nat := none
  maxBandwidthUl : Option Nat := none
  deriving Repr, DecidableEq

structure ConfiguredBand where
  band : Nat
  mimoLayersDl : Nat
  mimoLayersUl : Nat
  bandwidthDl : Nat
  bandwidthUl : Nat
  deriving Repr, DecidableEq

def RestrictedBand.allows (r : RestrictedBand) (c : ConfiguredBand) : Bool :=
  r.maxMimoLayersDl.all (decide <| c.mimoLayersDl ≤ ·)
    && r.maxMimoLayersUl.all (decide <| c.mimoLayersUl ≤ ·)
    && r.maxBandwidthDl.all (decide <| c.bandwidthDl ≤ ·)
    && r.maxBandwidthUl.all (decide <| c.bandwidthUl ≤ ·)

/-- The configured carriers contain the bands of an entry: a band that the entry
lists twice stands for two carriers of that band (intra-band carrier
aggregation). `configuredBands` has one element per carrier. -/
def containsBands (entryBands configuredBands : List Nat) : Bool :=
  entryBands.all fun b => entryBands.count b ≤ configuredBands.count b

/-- Each restriction of an entry is met by a carrier of its own. -/
def restrictionsMet : List RestrictedBand → List ConfiguredBand → Bool
  | [], _ => true
  | r :: rs, carriers =>
    carriers.any fun c => c.band == r.band && r.allows c && restrictionsMet rs (carriers.erase c)

/-- A configured combination that contains the bands of an entry of
`musim-AffectedBandsList` stays within its MIMO layers and bandwidths. -/
@[req "REQ-38331-6.2.2-068"]
def affectedBandsRespected (affected : List (List RestrictedBand))
    (configured : List ConfiguredBand) : Bool :=
  affected.all fun entry =>
    !containsBands (entry.map (·.band)) (configured.map (·.band))
      || restrictionsMet entry configured
        && configured.all fun c =>
          !(entry.any (·.band == c.band)) || entry.any fun r => r.band == c.band && r.allows c

/-- No configured combination contains all bands of an entry of
`musim-AvoidedBandsList`. -/
@[req "REQ-38331-6.2.2-070"]
def avoidedBandsRespected (avoided : List (List Nat)) (configuredBands : List Nat) : Bool :=
  avoided.all fun entry => !containsBands entry configuredBands

/-- Without `musim-GapKeepPreference` only the colliding gap of higher priority
is left. `none`: with the preference this rule says nothing. -/
@[req "REQ-38331-6.2.2-071"]
def gapsKeptWithoutPreference (musimGapKeepPreference : Bool)
    (higherPriorityCollidingGap _lowerPriorityCollidingGap : Nat) : Option (List Nat) :=
  if musimGapKeepPreference then none else some [higherPriorityCollidingGap]

/-! ## `UEInformationRequest` and `UEInformationResponse` -/

inductive Ask where
  | connEstFail
  | csiLog
  | flightPath
  | idleMeas
  | logMeas
  | mobilityHistory
  | randomAccess
  | reselectionMeas
  | radioLinkFailure
  | successHo
  | successPsCell
  deriving Repr, DecidableEq

def allAsks : List Ask :=
  [.connEstFail, .csiLog, .flightPath, .idleMeas, .logMeas, .mobilityHistory, .randomAccess,
    .reselectionMeas, .radioLinkFailure, .successHo, .successPsCell]

/-- The reports in `UEInformationResponse`: those that the request asks for and
that the UE has. -/
def reportsIn (requested available : Ask → Bool) : List Ask :=
  allAsks.filter fun a => requested a && available a

theorem reported_iff_requested_and_available (requested available : Ask → Bool) (a : Ask) :
    a ∈ reportsIn requested available ↔ requested a = true ∧ available a = true := by
  have : a ∈ allAsks := by cases a <;> decide
  simp [reportsIn, this]

/-- The connection establishment failure report follows the request. -/
@[req "REQ-38331-6.2.2-076"]
theorem connection_failure_report_follows_request (requested available : Ask → Bool) :
    Ask.connEstFail ∈ reportsIn requested available ↔
      requested .connEstFail = true ∧ available .connEstFail = true :=
  reported_iff_requested_and_available requested available .connEstFail

/-- The logged CSI measurements report follows the request. -/
@[req "REQ-38331-6.2.2-077"]
theorem csi_log_report_follows_request (requested available : Ask → Bool) :
    Ask.csiLog ∈ reportsIn requested available ↔
      requested .csiLog = true ∧ available .csiLog = true :=
  reported_iff_requested_and_available requested available .csiLog

/-- The idle/inactive measurements report follows the request. -/
@[req "REQ-38331-6.2.2-079"]
theorem idle_measurement_report_follows_request (requested available : Ask → Bool) :
    Ask.idleMeas ∈ reportsIn requested available ↔
      requested .idleMeas = true ∧ available .idleMeas = true :=
  reported_iff_requested_and_available requested available .idleMeas

/-- The logged measurements report follows the request. -/
@[req "REQ-38331-6.2.2-080"]
theorem logged_measurement_report_follows_request (requested available : Ask → Bool) :
    Ask.logMeas ∈ reportsIn requested available ↔
      requested .logMeas = true ∧ available .logMeas = true :=
  reported_iff_requested_and_available requested available .logMeas

/-- The mobility history report follows the request. -/
@[req "REQ-38331-6.2.2-081"]
theorem mobility_history_report_follows_request (requested available : Ask → Bool) :
    Ask.mobilityHistory ∈ reportsIn requested available ↔
      requested .mobilityHistory = true ∧ available .mobilityHistory = true :=
  reported_iff_requested_and_available requested available .mobilityHistory

/-- The random access report follows the request. -/
@[req "REQ-38331-6.2.2-082"]
theorem random_access_report_follows_request (requested available : Ask → Bool) :
    Ask.randomAccess ∈ reportsIn requested available ↔
      requested .randomAccess = true ∧ available .randomAccess = true :=
  reported_iff_requested_and_available requested available .randomAccess

/-- The reselection measurements report follows the request. -/
@[req "REQ-38331-6.2.2-083"]
theorem reselection_measurement_report_follows_request (requested available : Ask → Bool) :
    Ask.reselectionMeas ∈ reportsIn requested available ↔
      requested .reselectionMeas = true ∧ available .reselectionMeas = true :=
  reported_iff_requested_and_available requested available .reselectionMeas

/-- The radio link failure, successful handover and successful PSCell change
reports follow the request in the same way. -/
@[req "REQ-38331-6.2.2-084" "REQ-38331-6.2.2-085" "REQ-38331-6.2.2-086"]
theorem failure_reports_follow_request (requested available : Ask → Bool) :
    ∀ a ∈ [Ask.radioLinkFailure, .successHo, .successPsCell],
      (a ∈ reportsIn requested available ↔ requested a = true ∧ available a = true) :=
  fun a _ => reported_iff_requested_and_available requested available a

/-- `flightPathInfoReq`. -/
structure FlightPathRequest where
  maxWayPointNumber : Nat
  includeTimeStamp : Bool
  deriving Repr, DecidableEq

structure WayPoint where
  location : Nat
  timeStamp : Option Nat := none
  deriving Repr, DecidableEq

/-- The `flightPathInfoReport`: present when it is requested and the UE has
flight path information, with up to `maxWayPointNumber` way points, and their
time stamps only if the request includes them. -/
@[req "REQ-38331-6.2.2-078"]
def flightPathReport (request : Option FlightPathRequest) (available : List WayPoint) :
    Option (List WayPoint) :=
  match request with
  | none => none
  | some r =>
    if available.isEmpty then none
    else some ((available.take r.maxWayPointNumber).map fun w =>
      if r.includeTimeStamp then w else { w with timeStamp := none })

#guard flightPathReport (some ⟨1, false⟩) [⟨7, some 3⟩, ⟨8, none⟩] = some [⟨7, none⟩]

/-- With no SSB of the serving cell above `absThreshSS-BlocksConsolidation`, or
no threshold, the `numberOfGoodSSB` of the serving cell is one. -/
@[req "REQ-38331-6.2.2-087"]
def servingCellNumberOfGoodSsb (absThreshSsBlocksConsolidation : Option Int)
    (servingCellSsbQuantities : List Int) : Nat :=
  max 1 (match absThreshSsBlocksConsolidation with
    | some t => (servingCellSsbQuantities.filter fun q => decide (t < q)).length
    | none => 1)

theorem at_least_one_good_ssb (t : Option Int) (s : List Int) :
    1 ≤ servingCellNumberOfGoodSsb t s :=
  Nat.le_max_left _ _

/-- `perRAInfoList-v1660` and `-v1800` have one entry for each entry of
`perRAInfoList-r16`, in the same order. -/
@[req "REQ-38331-6.2.2-088"]
def perRaInfoLists {α β γ : Type} (perRaInfoListR16 : List α)
    (perRaInfoListV1660 : Option (List β)) (perRaInfoListV1800 : Option (List γ)) :
    Option (List (α × Option β) × List (α × Option γ)) :=
  (ListRules.paired perRaInfoListR16 perRaInfoListV1660).bind fun a =>
    (ListRules.paired perRaInfoListR16 perRaInfoListV1800).map (a, ·)

/-- `timeSinceSdt-Execution` is capped at 172800 seconds. -/
@[req "REQ-38331-6.2.2-089"]
def timeSinceSdtExecution (secondsSinceSdtExecution : Nat) : Nat :=
  min secondsSinceSdtExecution 172800

/-- `distanceFromReference1` counts steps of 50 m, rounded down. -/
@[req "REQ-38331-6.2.2-090"]
def distanceFromReference1 (actualDistanceMetres : Nat) : Nat := actualDistanceMetres / 50

theorem distance_rounded_down (m : Nat) : distanceFromReference1 m * 50 ≤ m :=
  Nat.div_mul_le_self _ _

/-! ## Examples -/

#guard dlSegmentsInOrder [⟨0, 9000⟩, ⟨1, 100⟩]
#guard !dlSegmentsInOrder [⟨1, 100⟩, ⟨0, 9000⟩]
#guard dlSegmentContainerFits 9000 ⟨0, 9000⟩ && !ulSegmentContainerFits 9000 ⟨0, 9001⟩
#guard loggingAllowedByNtnList { snpnList := some 1, ntnList := some 2 } (· == 2)
#guard !loggingAllowedByNtnList { snpnList := some 1, ntnList := some 2 } (fun _ => false)
#guard affectedBandsRespected [[⟨78, some 4, none, none, none⟩, ⟨78, some 2, none, none, none⟩]]
  [⟨78, 8, 1, 100, 100⟩]
#guard affectedBandsRespected [[⟨78, some 4, none, none, none⟩, ⟨78, some 2, none, none, none⟩]]
  [⟨78, 4, 1, 100, 100⟩, ⟨78, 2, 1, 100, 100⟩]
#guard !affectedBandsRespected [[⟨78, some 4, none, none, none⟩, ⟨78, some 2, none, none, none⟩]]
  [⟨78, 4, 1, 100, 100⟩, ⟨78, 4, 1, 100, 100⟩]
#guard avoidedBandsRespected [[78, 78]] [78]
#guard !avoidedBandsRespected [[78, 78]] [78, 78]
#guard scope { area16 := some 1, cagList := some 2 } = .areas (some 1) (some 2)
#guard servingCellNumberOfGoodSsb (some (-90)) [-100, -95] = 1
#guard decide (Assistance.Valid { drxShort := some 8, drxLong := some 40 })

end FiveGLean.TS38331.FieldMsg
