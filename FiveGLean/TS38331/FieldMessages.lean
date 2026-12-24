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

/-- Segments are transmitted with increasing numbers, so the receiver can
concatenate them as they arrive, and each PDU fits in one PDCP SDU. -/
@[req "REQ-38331-6.2.2-004" "REQ-38331-6.2.2-005" "REQ-38331-6.2.2-091"]
def segmentsValid (pdcpSduSizeLimit : Nat) (transmitted : List MessageSegment) : Bool :=
  transmitted.map (·.segmentNumber) == List.range transmitted.length
    && transmitted.all fun s => s.encodedRrcMessagePduSize ≤ pdcpSduSizeLimit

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

/-- Where the UE logs: SNPN or NTN lists take over; else the Release 17 area
replaces the Release 16 one, and without a CAG list the same area serves both
kinds of network. -/
@[req "REQ-38331-6.2.2-006" "REQ-38331-6.2.2-007" "REQ-38331-6.2.2-008"
  "REQ-38331-6.2.2-009"]
def scope (a : LoggingArea) : Scope :=
  match a.snpnList, a.ntnList with
  | some l, _ => .snpn l
  | none, some l => .ntn l
  | none, none =>
    let area := a.area17.or a.area16
    .areas area (a.cagList.or area)

@[req "REQ-38331-6.2.2-011"]
theorem ntn_area_only (a : LoggingArea) (l : Nat) (h₁ : a.snpnList = none)
    (h₂ : a.ntnList = some l) : scope a = .ntn l := by
  simp [scope, h₁, h₂]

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

/-- More than 32 segments of one positioning SIB type are spread over several
messages. -/
@[req "REQ-38331-6.2.2-022" "REQ-38331-6.2.2-023"]
def posSibMessages {α : Type} (segments : List α) : List (List α) :=
  if segments.length ≤ 32 then [segments]
  else segments.take 32 :: posSibMessages (segments.drop 32)
termination_by segments.length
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

@[req "REQ-38331-6.2.2-024"]
def feedbackKinds : FlowControl → Bool × Bool
  | .perBhRlcChannel => (true, false)
  | .perRoutingId => (false, true)
  | .both => (true, true)

structure Reconfiguration where
  radioBearerConfig : Bool := false
  enDc : Bool := false
  overSrb3 : Bool := false
  srb4 : Bool := false
  /-- `sl-L2RemoteUE-Config` is configured and not released. -/
  remoteUe : Bool := false
  deriving Repr, DecidableEq

/-- In (NG)EN-DC `radioBearerConfig` comes only over SRB3, and SRB4 is not
configured on an L2 remote UE. -/
@[req "REQ-38331-6.2.2-027" "REQ-38331-6.2.2-028"]
def Reconfiguration.Valid (r : Reconfiguration) : Prop :=
  (r.enDc = true → r.radioBearerConfig = true → r.overSrb3 = true) ∧
    (r.remoteUe = true → r.srb4 = false)

instance : DecidablePred Reconfiguration.Valid := fun _ => by
  unfold Reconfiguration.Valid; infer_instance

/-- The logged CSI measurements after a reconfiguration: a reconfiguration with
sync discards them unless it has `retainLoggedMeasurements`. -/
@[req "REQ-38331-6.2.2-029"]
def csiLogsAfter {α : Type} (withSync retainLoggedMeasurements : Bool) (logs : List α) : List α :=
  if withSync && !retainLoggedMeasurements then [] else logs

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

/-- The idle mode or reselection results that go into `RRCResumeComplete`. -/
@[req "REQ-38331-6.2.2-037" "REQ-38331-6.2.2-039"]
def resumeCompleteResults {α : Type} (requested : Bool) (available : Option α) : Option α :=
  if requested then available else none

/-- What a resume restores from the UE Inactive AS Context: the field asks for
it and the context has it stored. -/
@[req "REQ-38331-6.2.2-040" "REQ-38331-6.2.2-041"]
def restoredFromContext {α : Type} (restore : Bool) (stored : Option α) : Option α :=
  if restore then stored else none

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
def mayRedirectAndSuspend (capable answersResume fromNas : Bool) : Option Bool :=
  if answersResume && fromNas then some capable else none

/-- The UE may adjust the timing advance and the stored RSRP by itself after a
cell reselection within the validity area, when the field enables it. -/
@[req "REQ-38331-6.2.2-035"]
def mayAdjustTaAlone (enabled afterReselection inValidityArea : Bool) : Bool :=
  enabled && afterReselection && inValidityArea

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

/-- Which `cellBarred` field of the other number of receive branches a (e)RedCap
UE ignores: the one for `n` branches is ignored by a UE with the other number
when its own field says `notBarred`. -/
@[req "REQ-38331-6.2.2-046" "REQ-38331-6.2.2-047" "REQ-38331-6.2.2-048"
  "REQ-38331-6.2.2-049"]
def ignoredBarringField (ue : RxBranches) (oneRxNotBarred twoRxNotBarred : Bool) :
    Option RxBranches :=
  match ue with
  | .two => if twoRxNotBarred then some .one else none
  | .one => if oneRxNotBarred then some .two else none

/-- `cellBarred2RxXR` and `intraFreqReselection2RxXR` are configured only on
bands that mandate four receive antennas. -/
@[req "REQ-38331-6.2.2-044" "REQ-38331-6.2.2-057"]
def xrFieldValid (present bandMandates4Rx : Bool) : Bool := !present || bandMandates4Rx

/-- Whether a two antenna XR UE treats the cell as barred. Without
`cellBarred2RxXR` on a band that mandates four antennas it is not barred; on
another band this rule says nothing (`none`). -/
@[req "REQ-38331-6.2.2-045"]
def xrTwoRxBarred (bandMandates4Rx : Bool) (field : Option Bool) : Option Bool :=
  match field with
  | some barred => some barred
  | none => if bandMandates4Rx then some false else none

theorem xr_not_barred_without_field : xrTwoRxBarred true none = some false := rfl

structure Edrx where
  idle : Bool := false
  inactiveShort : Bool := false
  inactiveLong : Bool := false
  deriving Repr, DecidableEq

/-- Extended DRX stops where the cell does not allow it. -/
@[req "REQ-38331-6.2.2-050" "REQ-38331-6.2.2-051" "REQ-38331-6.2.2-052"]
def edrxAfter (allowedIdle allowedShort allowedLong : Bool) (e : Edrx) : Edrx :=
  ⟨e.idle && allowedIdle, e.inactiveShort && allowedShort, e.inactiveLong && allowedLong⟩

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
def accessCategory1Info {α : Type} (r16 legacy : Option α) : Option α := r16.or legacy

/-! ## `SidelinkUEInformationNR` -/

/-- A list extension has one entry per entry of the base list, in the same
order: the two are read entry by entry. -/
@[req "REQ-38331-6.2.2-062" "REQ-38331-6.2.2-063"]
def parallelList {α β : Type} (base : List α) (ext : Option (List β)) :
    Option (List (α × Option β)) :=
  ListRules.paired base ext

/-- A list of synchronisation references goes with a list of interested
frequencies: one entry per frequency, in the same order. `none` when the numbers
differ, also when the references are left out. This is the rule of
`sl-TypeTxSyncList` and of both positioning lists. -/
@[req "REQ-38331-6.2.2-064" "REQ-38331-6.2.2-066" "REQ-38331-6.2.2-067"]
def syncList {α : Type} (interestedFreqList : List Nat) (syncTypes : List α) :
    Option (List (Nat × α)) :=
  if syncTypes.length = interestedFreqList.length then
    some (interestedFreqList.zip syncTypes)
  else none

/-- The frequencies a sidelink field lists, for reception or for transmission,
are among those of the matching list of interested frequencies. -/
@[req "REQ-38331-6.2.2-061" "REQ-38331-6.2.2-065"]
def subsetOfInterest (gapFrequencies interested : List Nat) : Bool :=
  gapFrequencies.all interested.contains

/-! ## `UEAssistanceInformation` -/

structure Assistance where
  drxShort : Option Nat := none
  drxLong : Option Nat := none
  /-- `burstArrivalTime` is in this report or was reported before. -/
  burstArrivalReported : Bool := false
  jitter : Bool := false
  /-- `pdu-SetIdentification` is true now or was set to true before for the same
  QoS flow. -/
  pduSetIdentified : Bool := false
  psiIdentified : Bool := false
  deriving Repr, DecidableEq

/-- The preferred long cycle is a multiple of the short one; jitter comes with
or after a burst arrival time; PSI identification implies PDU Set
identification. -/
@[req "REQ-38331-6.2.2-072" "REQ-38331-6.2.2-074" "REQ-38331-6.2.2-075"]
def Assistance.Valid (a : Assistance) : Prop :=
  (∀ s ∈ a.drxShort, ∀ l ∈ a.drxLong, l % s = 0) ∧
    (a.jitter = true → a.burstArrivalReported = true) ∧
    (a.psiIdentified = true → a.pduSetIdentified = true)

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

/-- A configured combination that contains the bands of an entry of
`musim-AffectedBandsList` stays within its MIMO layers and bandwidths. -/
@[req "REQ-38331-6.2.2-068"]
def affectedBandsRespected (affected : List (List RestrictedBand))
    (configured : List ConfiguredBand) : Bool :=
  affected.all fun entry =>
    !(entry.all fun r => configured.any (·.band == r.band))
      || entry.all fun r => configured.all fun c => c.band != r.band || r.allows c

/-- No configured combination contains all bands of an entry of
`musim-AvoidedBandsList`. -/
@[req "REQ-38331-6.2.2-070"]
def avoidedBandsRespected (avoided : List (List Nat)) (configured : List Nat) : Bool :=
  avoided.all fun entry => !(entry.all configured.contains)

/-- Without the keep preference, the colliding gap of lower priority goes. -/
@[req "REQ-38331-6.2.2-071"]
def keptGaps (keepBoth : Bool) (higher lower : Nat) : List Nat :=
  if keepBoth then [higher, lower] else [higher]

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
@[req "REQ-38331-6.2.2-076" "REQ-38331-6.2.2-077" "REQ-38331-6.2.2-079"]
def reportsIn (requested available : Ask → Bool) : List Ask :=
  allAsks.filter fun a => requested a && available a

@[req "REQ-38331-6.2.2-080" "REQ-38331-6.2.2-081" "REQ-38331-6.2.2-082"
  "REQ-38331-6.2.2-083"]
theorem reported_iff_requested_and_available (requested available : Ask → Bool) (a : Ask) :
    a ∈ reportsIn requested available ↔ requested a = true ∧ available a = true := by
  have : a ∈ allAsks := by cases a <;> decide
  simp [reportsIn, this]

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

/-- With no SSB above the consolidation threshold, or no threshold, the number
of good SSBs is one. -/
@[req "REQ-38331-6.2.2-087"]
def numberOfGoodSsb (threshold : Option Int) (ssbs : List Int) : Nat :=
  max 1 (match threshold with
    | some t => (ssbs.filter fun s => decide (t < s)).length
    | none => 1)

theorem at_least_one_good_ssb (t : Option Int) (s : List Int) : 1 ≤ numberOfGoodSsb t s :=
  Nat.le_max_left _ _

/-- `perRAInfoList-v1660` and `-v1800` have one entry for each entry of
`perRAInfoList-r16`, in the same order. -/
@[req "REQ-38331-6.2.2-088"]
def perRaInfoLists {α β γ : Type} (base : List α) (v1660 : Option (List β))
    (v1800 : Option (List γ)) : Option (List (α × Option β) × List (α × Option γ)) :=
  (ListRules.paired base v1660).bind fun a => (ListRules.paired base v1800).map (a, ·)

/-- Times are capped at 48 hours. -/
@[req "REQ-38331-6.2.2-089"]
def cappedSeconds (s : Nat) : Nat := min s 172800

/-- Distances are reported in steps of 50 m, rounded down. -/
@[req "REQ-38331-6.2.2-090"]
def distanceStep (metres : Nat) : Nat := metres / 50

theorem distance_rounded_down (m : Nat) : distanceStep m * 50 ≤ m := Nat.div_mul_le_self _ _

/-! ## Examples -/

#guard segmentsValid 9000 [⟨0, 9000⟩, ⟨1, 100⟩] = true
#guard scope { area16 := some 1, cagList := some 2 } = .areas (some 1) (some 2)
#guard numberOfGoodSsb (some (-90)) [-100, -95] = 1
#guard decide (Assistance.Valid { drxShort := some 8, drxLong := some 40 })

end FiveGLean.TS38331.FieldMsg
