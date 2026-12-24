/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS37213.Energy
import FiveGLean.TS38214.Sidelink.Sensing
import FiveGLean.TS38331.FieldPhy
import FiveGLean.TS38331.SidelinkSync
import FiveGLean.TS38214.McsSelect
import FiveGLean.TS38214.RateMatch

/-!
# TS 38.331 clauses 6.3.5 and 6.3.6: sidelink and MBS field descriptions
-/

namespace FiveGLean.TS38331.FieldSlMbs

open FiveGLean.Spec

/-! ## Sidelink bandwidth parts, grants and channel access (6.3.5) -/

/-- The first starting symbol of a sidelink slot, `sym0` when
`sl-StartingSymbolFirst` is not configured. -/
@[req "REQ-38331-6.3.5-001"]
def firstStartingSymbol (slStartingSymbolFirst : Option Nat) : Nat :=
  slStartingSymbolFirst.getD 0

/-- Two PSCCH/PSSCH transmissions of a slot, one from each starting symbol,
each given by its first symbol and its number of symbols, end on the same
symbol. -/
@[req "REQ-38331-6.3.5-002"]
def sameEndSymbol (first second : Nat × Nat) : Bool :=
  first.1 + first.2 == second.1 + second.2

#guard sameEndSymbol (0, 14) (7, 7)
#guard !sameEndSymbol (0, 14) (7, 6)

/-- The later release of a value replaces the earlier one, whose MCS bounds or
index are ignored. -/
def superseding {α : Type} (r16 : α) (later : Option α) : α := later.getD r16

theorem later_wins {α : Type} (a b : α) : superseding a (some b) = b := rfl

/-- The minimum and maximum MCS value of an MCS table. -/
structure McsRange where
  minimumMcs : Nat
  maximumMcs : Nat
  deriving Repr, DecidableEq

/-- The MCS range of the 64QAM table that the UE takes from
`SL-CBR-PriorityTxConfigList`: the `-r16` one is ignored when `-v1650` has
one. -/
@[req "REQ-38331-6.3.5-003"]
def cbrPriorityMcsRange64Qam (mcsRange64QamCbrPriorityTxConfigListR16 : McsRange)
    (mcsRange64QamCbrPriorityTxConfigListV1650 : Option McsRange) : McsRange :=
  superseding mcsRange64QamCbrPriorityTxConfigListR16 mcsRange64QamCbrPriorityTxConfigListV1650

/-- The MCS ranges of the associated MCS table that the UE takes from
`sl-ParametersAboveThres` and from `sl-ParametersBelowThres`. -/
@[req "REQ-38331-6.3.5-013"]
def mcsRangesByCbrThreshold
    (mcsRangeParametersAboveThresR16 mcsRangeParametersBelowThresR16 : McsRange)
    (mcsRangeParametersAboveThresV1650 mcsRangeParametersBelowThresV1650 : Option McsRange) :
    McsRange × McsRange :=
  (superseding mcsRangeParametersAboveThresR16 mcsRangeParametersAboveThresV1650,
    superseding mcsRangeParametersBelowThresR16 mcsRangeParametersBelowThresV1650)

/-- The `sl-RLC-BearerConfigIndex` that the UE takes. -/
@[req "REQ-38331-6.3.5-028"]
def rlcBearerConfigIndex (slRlcBearerConfigIndexR16 : Nat)
    (slRlcBearerConfigIndexV1800 : Option Nat) : Nat :=
  superseding slRlcBearerConfigIndexR16 slRlcBearerConfigIndexV1800

/-- Synchronisation transmission (5.8.5.2) with `networkControlledSyncTx` as
the field has it. -/
@[req "REQ-38331-6.3.5-004"]
def transmitsSync (networkControlledSyncTx : Option Bool) (c : SlSync.TxConditions) : Bool :=
  SlSync.transmitsSsb { c with networkControlled := networkControlledSyncTx }

/-- A configured grant index is not reused for a PRS resource pool grant. -/
@[req "REQ-38331-6.3.5-005"]
def grantIndicesDistinct (data positioning : List Nat) : Bool :=
  positioning.all fun i => !data.contains i

/-- The energy detection threshold of a UE that initiates a channel occupancy
with other UEs, or that shares one (TS 37.213 clause 4.5.5): the configured
UE-to-UE sharing threshold (in dBm) when the occupancy is shared and other
technologies may be present, else the threshold `own` of the UE. -/
@[req "REQ-38331-6.3.5-007" "REQ-38331-6.3.5-008"]
def edThreshold (noOtherTech sharesOrIndicates : Bool) (configured : Option Int)
    (own : TS37213.MilliDb) : TS37213.MilliDb :=
  match configured with
  | some dBm => TS37213.slSharingMax noOtherTech sharesOrIndicates (dBm * 1000) own
  | none => own

#guard edThreshold false true (some (-72)) (-62000) = -72000
#guard edThreshold true true (some (-72)) (-62000) = -62000

/-- HARQ feedback on a logical channel needs PSFCH in some pool. -/
@[req "REQ-38331-6.3.5-010"]
def PsfchValid (harqChannels : List Bool) (poolsWithPsfch : List Bool) : Prop :=
  true ∈ harqChannels → true ∈ poolsWithPsfch

instance (a b : List Bool) : Decidable (PsfchValid a b) := by unfold PsfchValid; infer_instance

def presenceUnchanged {α : Type} (established : Bool) (old new : Option α) : Bool :=
  !established || old.isSome == new.isSome

/-- `sl-OutOfOrderDelivery` of `SL-PDCP-Config` keeps its presence once the
radio bearer is established. -/
@[req "REQ-38331-6.3.5-011"]
def outOfOrderDeliveryPresenceValid {α : Type} (radioBearerEstablished : Bool)
    (oldSlOutOfOrderDelivery newSlOutOfOrderDelivery : Option α) : Bool :=
  presenceUnchanged radioBearerEstablished oldSlOutOfOrderDelivery newSlOutOfOrderDelivery

/-! ## Sensing thresholds and resource pools (6.3.5) -/

/-- Sub-channel counts allowed on PSSCH. -/
@[req "REQ-38331-6.3.5-014"]
def subchannelsAllowed (minimum maximum used : Nat) : Bool := minimum ≤ used && used ≤ maximum

/-- Whether the delay that a packet experiences respects the packet delay
budget, an upper bound configured in units of 0.5 ms. -/
@[req "REQ-38331-6.3.5-015" "REQ-38331-6.3.5-029"]
def withinDelayBudget (units delayMicros : Nat) : Bool := decide (delayMicros ≤ units * 500)

#guard withinDelayBudget 4 2000
#guard !withinDelayBudget 4 2001

/-- Whether the leaving condition met for a frequency starts the sidelink
measurement reporting procedure: with `sl-ReportOnLeave`, for a frequency of
`sl-FrequencyTriggeredList`. -/
@[req "REQ-38331-6.3.5-016"]
def reportsOnLeaveOfSlFrequency (slReportOnLeave : Bool)
    (slFrequencyTriggeredList : List Nat) (leavingFrequency : Nat) : Bool :=
  slReportOnLeave && slFrequencyTriggeredList.contains leavingFrequency

/-- Without any dedicated A2X pool, a non-dedicated pool may serve A2X. -/
@[req "REQ-38331-6.3.5-018"]
def mayUseNonDedicatedForA2x (dedicatedA2x : List Bool) : Bool := !dedicatedA2x.contains true

/-- The `occasions` candidate PSFCH occasions are associated with as many
different PRB sets. -/
@[req "REQ-38331-6.3.5-019" "REQ-38331-6.3.5-021"]
def occasionsMatchSets (occasions : Nat) (prbSets : List (List Nat)) : Bool :=
  prbSets.length == occasions && prbSets.eraseDups.length == occasions

/-- The number of candidate PSFCH occasions of a PSCCH/PSSCH transmission, one
(`o1`) when not configured. -/
@[req "REQ-38331-6.3.5-020"]
def numberOfCandidateOccasions (configured : Option Nat) : Nat := configured.getD 1

/-- The resources near a reserved one that the UE may avoid when
`sl-Type1-LBT-BlockingOption1` is configured: up to `n` before it when the
reservation has higher priority (a smaller L1 value), and up to `m` after it
when its symbols overlap the LBT of the resource. -/
@[req "REQ-38331-6.3.5-022"]
def mayAvoid (option1 : Bool) (n m reserved resource ownPriority reservedPriority : Nat)
    (overlapsLbt : Bool) : Bool :=
  option1 &&
    ((decide (reservedPriority < ownPriority) &&
        decide (resource < reserved ∧ reserved ≤ resource + n)) ||
      (overlapsLbt && decide (reserved < resource ∧ resource ≤ reserved + m)))

theorem nothing_avoided_without_cause (o : Bool) (n m r x p : Nat) :
    mayAvoid o n m r x p p false = false := by
  simp [mayAvoid]

/-- With `sl-Type1-LBT-BlockingOption2` configured, the UE may put first the
slots before the reserved one from which its channel occupancy can be shared with
the reservation; `prioritize` is its choice. -/
@[req "REQ-38331-6.3.5-023"]
def preferred (option2 prioritize : Bool) (reserved : Nat) (sharesTo : Nat → Bool)
    (slots : List Nat) : List Nat :=
  let first := fun s => decide (s < reserved) && sharesTo s
  if option2 && prioritize then slots.filter first ++ slots.filter (fun s => !first s)
  else slots

#guard preferred true true 5 (fun _ => true) [7, 3] = [3, 7]
#guard preferred true false 5 (fun _ => true) [7, 3] = [7, 3]

/-- Whether dynamic co-channel coexistence with LTE sidelink excludes the candidate resource
`c`. With `sl-NRPSSCH-EUTRA-ThresRSRP-List` (`pssch`) the UE runs steps 5LTE1, 5LTE2, 5LTE3 and
6LTE of TS 38.214 clause 8.1.4; without it, it does not perform them and none of them excludes
anything. The thresholds of that list and of `sl-NRPSFCH-EUTRA-ThresRSRP-List` (`psfch`) are
selected by the priority in the decoded E-UTRA SCI and the priority to be transmitted. -/
@[req "REQ-38331-6.3.5-024" "REQ-38331-6.3.5-025" "REQ-38331-6.3.5-026"]
def lteCoexistenceExcludes (pssch psfch : Option (List Int)) (poolOverlapsLte : Bool)
    (ownGrant : Option (Nat × (TS38214.Sidelink.Candidate → Bool))) (alsoLower hasPsfch : Bool)
    (offset : Int) (prioTx : Nat) (res : List TS38214.Sidelink.LteReservation)
    (c : TS38214.Sidelink.Candidate) : Bool :=
  match pssch with
  | none => false
  | some list =>
    let th := fun pi pj => TS38214.Sidelink.lteThresholds list psfch pi pj
    TS38214.Sidelink.excluded5Lte1 poolOverlapsLte res c
      || TS38214.Sidelink.excluded5Lte2 ownGrant prioTx alsoLower c
      || TS38214.Sidelink.excluded5Lte3 hasPsfch (fun pi pj => (th pi pj).2) prioTx res c
      || TS38214.Sidelink.excluded6Lte (fun pi pj => (th pi pj).1) offset prioTx res c

#guard lteCoexistenceExcludes (some []) none true none false false 0 1
  [⟨1, 0, true, fun _ => true, fun _ => false⟩] ⟨0, 0, 0⟩
#guard !lteCoexistenceExcludes none none true none false false 0 1
  [⟨1, 0, true, fun _ => true, fun _ => false⟩] ⟨0, 0, 0⟩

def sdapDefaultsValid (defaults : List Bool) : Bool := defaults.count true ≤ 1

/-- A configured instance of `SL-SDAP-Config`: its destination and
`sl-DefaultRB`. -/
structure SlSdapConfig where
  destination : Nat
  slDefaultRb : Bool
  deriving Repr, DecidableEq

/-- Among the `SL-SDAP-Config` instances of a destination, `sl-DefaultRB` is
true in at most one (and, being a Boolean, false in all others). -/
@[req "REQ-38331-6.3.5-030"]
def slDefaultRbValid (configured : List SlSdapConfig) (destination : Nat) : Bool :=
  sdapDefaultsValid
    ((configured.filter fun c => c.destination == destination).map (·.slDefaultRb))

#guard slDefaultRbValid [⟨1, true⟩, ⟨2, true⟩] 1
#guard !slDefaultRbValid [⟨1, true⟩, ⟨1, true⟩] 1

#guard sdapDefaultsValid [false, true, false] = true
#guard sdapDefaultsValid [true, true] = false

/-! ## MBS broadcast and multicast (6.3.6) -/

/-- The location and bandwidth of the common frequency resource is a resource
indicator value in a grid of 275 resource blocks. -/
@[req "REQ-38331-6.3.6-002" "REQ-38331-6.3.6-004"]
def cfrAllocation (riv : Nat) : Nat × Nat := FieldPhy.decodeRiv riv

inductive Neighbours where
  | providedIn (cells : List Nat)
  | notProvided
  | unknown
  deriving Repr, DecidableEq

/-- What the UE knows of a service in neighbour cells: an empty neighbour list
says that none provides it; otherwise a missing per-service field says
nothing. -/
@[req "REQ-38331-6.3.6-006" "REQ-38331-6.3.6-007" "REQ-38331-6.3.6-009"
  "REQ-38331-6.3.6-010"]
def neighboursOfService (serviceCells : Option (List Nat)) (neighbourList : Option (List Nat)) :
    Neighbours :=
  match serviceCells, neighbourList with
  | some cs, _ => .providedIn cs
  | none, some [] => .notProvided
  | none, _ => .unknown

theorem unknown_without_information : neighboursOfService none none = .unknown := rfl

inductive Direction where
  | uplink
  | downlink
  deriving Repr, DecidableEq

/-- The ROHC profiles that the UE applies for a multicast or broadcast radio
bearer: the configured ones, in downlink. -/
@[req "REQ-38331-6.3.6-005"]
def rohcProfiles (configured : Option (List Nat)) : Direction → List Nat
  | .downlink => configured.getD []
  | .uplink => []

/-- Without PTM DRX (no `mtch-SchedulingInfo` for the G-RNTI) the UE monitors
every slot of the MTCH search space for that G-RNTI. -/
@[req "REQ-38331-6.3.6-008" "REQ-38331-6.3.6-011"]
def monitorsMtch (mtchSchedulingInfo : Nat → Option (Nat → Bool)) (mtchSearchSpace : Nat → Bool)
    (gRnti slot : Nat) : Bool :=
  mtchSearchSpace slot && (mtchSchedulingInfo gRnti).all (· slot)

theorem no_drx_every_occasion (i : Nat → Option (Nat → Bool)) (s : Nat → Bool) (g n : Nat)
    (h : i g = none) : monitorsMtch i s g n = s n := by
  simp [monitorsMtch, h]

/-- The LTE CRS patterns that a PDSCH of `PDSCH-ConfigBroadcast` is rate matched
around: the one that `lte-CRS-ToMatchAround` gives, whatever the
`coresetPoolIndex` (TS 38.214 clause 5.1.4.2). -/
@[req "REQ-38331-6.3.6-012"]
def pdschConfigBroadcastCrsBlocked (lteCrsToMatchAround : Option Nat)
    (coresetPoolIndex : Nat) : List Nat :=
  TS38214.rmLteCrsBlocked { legacy := lteCrsToMatchAround.toList } coresetPoolIndex

#guard pdschConfigBroadcastCrsBlocked (some 3) 0 = [3]
#guard pdschConfigBroadcastCrsBlocked none 1 = []

/-- The MCS table of a PDSCH configured by `PDSCH-ConfigBroadcast`: its
`mcs-Table`, `none` if absent, goes into the selection of TS 38.214 clause
5.1.3.1 both for MBS broadcast and for MBS multicast in RRC_INACTIVE. -/
@[req "REQ-38331-6.3.6-014"]
def pdschConfigBroadcastMcsTable (cfg : TS38214.PdschMcsCfg)
    (mcsTable : Option TS38214.McsSel) (ctx : TS38214.PdschCtx) :
    TS38214.PdschMcsTable × Nat :=
  TS38214.pdschMcsSelect
    { cfg with mcsTableBroadcast := mcsTable, mcsTableMbsMulticast := mcsTable } ctx

end FiveGLean.TS38331.FieldSlMbs
