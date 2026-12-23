/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Scheduling
import FiveGLean.TS36300.Measurement

/-!
# TS 36.300 clauses 16 and 18: radio resource management, UE assistance and UE capabilities
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## Mobility and resource control (16.1.3 to 16.1.7) -/

/-- Thresholds and hysteresis that define the best cell in idle mode. -/
structure ReselectionParameters where
  threshold : Int
  hysteresis : Nat
  deriving DecidableEq, Repr

/-- A neighbour replaces the serving cell when it exceeds the threshold and beats the serving
cell by more than the hysteresis. -/
@[req "REQ-36300-16.1.3-001"]
def reselectTo (p : ReselectionParameters) (serving neighbour : Int) : Bool :=
  decide (p.threshold < neighbour) && decide (serving + p.hysteresis < neighbour)

theorem no_ping_pong_on_tie (p : ReselectionParameters) (x : Int) : reselectTo p x x = false := by
  simp [reselectTo]
  omega

/-- The handover decision uses UE and eNB measurements and may weigh neighbour load, traffic
distribution, resources and operator policy. -/
structure HoInputs where
  ueMeasurement : Int
  enbMeasurement : Int
  targetLoadPercent : Nat
  transportAvailable : Bool
  operatorForbids : Bool
  deriving Repr

@[req "REQ-36300-16.1.3-002" "REQ-36300-16.1.3-003"]
def handoverDecision (margin : Int) (maxLoad : Nat) (i : HoInputs) : Bool :=
  decide (margin ≤ i.ueMeasurement + i.enbMeasurement) && decide (i.targetLoadPercent ≤ maxLoad) &&
    i.transportAvailable && !i.operatorForbids

theorem policy_blocks (m : Int) (l : Nat) (i : HoInputs) (h : i.operatorForbids = true) :
    handoverDecision m l i = false := by
  simp [handoverDecision, h]

/-- Packet scheduling takes QoS, channel quality, buffer and interference into account, and may
keep off resource blocks that interference coordination restricts. -/
@[req "REQ-36300-16.1.4-001"]
def usableBlocks (all restricted : List Nat) (preferredOnly : Bool) (preferred : List Nat) :
    List Nat :=
  let free := all.filter (!restricted.contains ·)
  if preferredOnly then free.filter preferred.contains else free

theorem restricted_blocks_unused (a r p : List Nat) (b : Bool) (x : Nat) (h : x ∈ r) :
    x ∉ usableBlocks a r b p := by
  cases b <;> simp [usableBlocks, List.mem_filter, h]

/-! ## Inter-cell interference coordination (16.1.5) -/

inductive Direction where | uplink | downlink
  deriving DecidableEq, Repr

/-- The preferred coordination method may differ between uplink and downlink. -/
@[req "REQ-36300-16.1.5.0-001"]
structure IcicConfig where
  uplinkMethod : Nat
  downlinkMethod : Nat
  deriving Repr

/-- With TDD the intended UL-DL configuration and frequency domain information per subframe set
may be exchanged over the backhaul. -/
structure TddIcicExchange where
  intendedConfiguration : Option Nat
  perSubframeSet : List (Nat × Nat)
  deriving Repr

@[req "REQ-36300-16.1.5.0-002"]
def tddCoordinate (mine theirs : TddIcicExchange) (set : Nat) : Bool :=
  match mine.perSubframeSet.lookup set, theirs.perSubframeSet.lookup set with
  | some a, some b => a != b
  | _, _ => true

/-- In time domain coordination a UE in the cell range extension stays with the weaker (victim)
cell under interference of the stronger ones; it may mitigate that interference. -/
@[req "REQ-36300-16.1.5.0-003" "REQ-36300-16.1.5.0-004"]
def creServed (servingPower neighbourPower offset : Int) : Bool :=
  decide (neighbourPower ≤ servingPower + offset)

theorem cre_offset_extends (s n : Int) (h : n ≤ s) (o : Int) (ho : 0 ≤ o) :
    creServed s n o = true := by
  simp only [creServed, decide_eq_true_eq]
  omega

/-- SIB1 may be given to a UE in the extended range by dedicated signalling. -/
@[req "REQ-36300-16.1.5.0-005"]
def sib1Delivery (inExtendedRange : Bool) : ConfigSource :=
  if inExtendedRange then .rrcDedicated else .broadcast

/-- The three kinds of measurement resource restriction patterns, and CRS assistance for the
aggressor cells. -/
inductive RestrictionPattern where | primaryCellRlm | neighbourRrm | csi
  deriving DecidableEq, Repr

@[req "REQ-36300-16.1.5.1-001"]
def restrictionPatterns : List RestrictionPattern := [.primaryCellRlm, .neighbourRrm, .csi]

theorem three_patterns : restrictionPatterns.length = 3 := rfl

@[req "REQ-36300-16.1.5.1-002"]
def crsAssistance (aggressors : List (Nat × Nat)) (ueSupports : Bool) : List (Nat × Nat) :=
  if ueSupports then aggressors else []

/-- OAM may set up the association between eNBs that use time domain coordination. -/
@[req "REQ-36300-16.1.5.2.2-001"]
def oamAssociation (pairs : List (Nat × Nat)) (a b : Nat) : Bool :=
  pairs.contains (a, b) || pairs.contains (b, a)

theorem association_symmetric (p : List (Nat × Nat)) (a b : Nat) :
    oamAssociation p a b = oamAssociation p b a := Bool.or_comm _ _

/-! ## Load balancing and inter-RAT resource management (16.1.6 to 16.1.8) -/

/-- Load balancing may move UEs from highly loaded to underused cells by handover or
reselection. -/
@[req "REQ-36300-16.1.6-001"]
def balanceTarget (loads : List (Nat × Nat)) (high low : Nat) (cell : Nat) : Option Nat :=
  match loads.lookup cell with
  | some l => if high ≤ l then (loads.find? fun c => c.2 ≤ low).map Prod.fst else none
  | none => none

theorem unloaded_cell_no_move (l : List (Nat × Nat)) (h lo c x : Nat)
    (hl : l.lookup c = some x) (hx : x < h) : balanceTarget l h lo c = none := by
  have : ¬ h ≤ x := by omega
  simp [balanceTarget, hl, this]

/-- At an inter-RAT handover the decision may weigh the resources of both RATs, UE capabilities
and operator policy; inter-RAT load balancing may act in idle and connected mode, and how
much it matters depends on the deployment. -/
structure InterRatInputs where
  targetRatLoad : Nat
  sourceRatLoad : Nat
  ueSupportsTarget : Bool
  policyAllows : Bool
  deriving Repr

@[req "REQ-36300-16.1.7-001" "REQ-36300-16.1.7-002" "REQ-36300-16.1.7-003"]
def interRatHandoverDecision (deploymentWeight : Nat) (i : InterRatInputs) : Bool :=
  i.ueSupportsTarget && i.policyAllows &&
    decide (i.targetRatLoad * deploymentWeight ≤ i.sourceRatLoad * deploymentWeight)

theorem unsupported_no_handover (w : Nat) (i : InterRatInputs) (h : i.ueSupportsTarget = false) :
    interRatHandoverDecision w i = false := by
  simp [interRatHandoverDecision, h]

/-- The resource management strategy may use user specific information, the SPID; when a target
eNB receives it from both the source eNB and the MME, the MME value wins. -/
@[req "REQ-36300-16.1.8-001" "REQ-36300-16.1.8-002"]
def effectiveArpi (fromSourceEnb fromMme : Option Nat) : Option Nat := fromMme.or fromSourceEnb

theorem mme_prevails (a : Option Nat) (m : Nat) : effectiveArpi a (some m) = some m := by
  simp [effectiveArpi]

/-! ## Inter-eNB CoMP, cell on/off and resource reservation (16.1.9 to 16.1.11) -/

/-- The receiver of CoMP hypotheses and benefit metrics may take them into account, and use
RSRP and CSI reports; the enhanced RNTP exchanges power allocation information. -/
structure CompInfo where
  hypotheses : List (Nat × Int)
  rsrp : List (Nat × Int) := []
  enhancedRntp : List (Nat × Bool) := []
  deriving Repr

@[req "REQ-36300-16.1.9-001" "REQ-36300-16.1.9-002" "REQ-36300-16.1.9-003"]
def CompInfo.benefit (i : CompInfo) (cell : Nat) : Int :=
  (i.hypotheses.lookup cell).getD 0

/-- A cell that turns its downlink off may be configured as a deactivated SCell; while off it
transmits only periodic discovery signals, which UEs can be configured to measure. -/
structure OnOffCell where
  downlinkOn : Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-16.1.10-001" "REQ-36300-16.1.10-002" "REQ-36300-16.1.10-003"]
def OnOffCell.transmits (c : OnOffCell) : List String :=
  if c.downlinkOn then ["discovery", "data"] else ["discovery"]

theorem off_only_discovery : (OnOffCell.mk false).transmits = ["discovery"] := rfl

/-- On/off decisions use traffic load, UE arrivals and departures, or packet arrivals, for
interference coordination, load balancing or energy saving. -/
inductive OnOffTrigger where | trafficLoad | ueArrivalOrDeparture | packetArrivalOrCompletion
  deriving DecidableEq, Repr

@[req "REQ-36300-16.1.10-004"]
def onOffDecision (on_ : Bool) (queued ues : Nat) : OnOffTrigger → Bool
  | .trafficLoad => on_ || decide (0 < queued)
  | .ueArrivalOrDeparture => decide (0 < ues)
  | .packetArrivalOrCompletion => decide (0 < queued)

/-- A UE configured with discovery based measurements finds cells and transmission points from
the discovery signals. -/
@[req "REQ-36300-16.1.10-005"]
def discoverByDrs (configured : Bool) (heard : List Nat) : List Nat := if configured then heard else []

/-- E-UTRAN may reserve uplink and downlink resources of an NB-IoT non-anchor carrier, or for BL
and CE UEs, to avoid overlapping NR. -/
@[req "REQ-36300-16.1.11-001" "REQ-36300-16.1.11-002"]
def availableSubframes (all reservedForNr : List Nat) : List Nat :=
  all.filter (!reservedForNr.contains ·)

/-! ## UE history (16.2.2.1) -/

/-- When the history list is full, the history the UE reports is discarded too. -/
@[req "REQ-36300-16.2.2.1-001"]
def appendHistory (capacity : Nat) (list : List Nat) (fromUe : Option Nat) : List Nat :=
  match fromUe with
  | none => list
  | some u => if list.length < capacity then list ++ [u] else list

theorem history_bounded (c : Nat) (l : List Nat) (u : Option Nat) (h : l.length ≤ c) :
    (appendHistory c l u).length ≤ c := by
  unfold appendHistory
  split
  · exact h
  · split
    · simp
      omega
    · exact h

/-! ## UE assistance information (16.3) -/

/-- What a configured UE may send: its power saving preference, its CE mode bandwidth
preference, an overheating indication, and for NB-IoT and BL UEs, release assistance. -/
structure AssistanceInfo where
  powerPreferenceSaving : Option Bool := none
  ceBandwidthPreference : Option Nat := none
  overheating : Option (Nat × Nat) := none
  releaseAssistance : Option Bool := none
  deriving Repr

/-- The UE is configured to send assistance information, except for NB-IoT. -/
@[req "REQ-36300-16.3-001"]
def mayBeConfigured (nbIot : Bool) : Bool := !nbIot

/-- The indicator says whether the UE wants a power saving configuration; how the UE decides it,
its bandwidth preference and how it detects overheating are its own choice. -/
@[req "REQ-36300-16.3-002" "REQ-36300-16.3-003"]
def powerPreference (implementationWantsSaving : Bool) : AssistanceInfo :=
  { powerPreferenceSaving := some implementationWantsSaving }

@[req "REQ-36300-16.3-004" "REQ-36300-16.3-005"]
def ceBandwidthInfo (ceMode : Bool) (preferredBandwidth : Nat) : AssistanceInfo :=
  { ceBandwidthPreference := if ceMode then some preferredBandwidth else none }

@[req "REQ-36300-16.3-006" "REQ-36300-16.3-010"]
def overheatingInfo (overheating : Option (Nat × Nat)) : AssistanceInfo := { overheating }

/-- The eNB may mitigate overheating by downgrading the configuration, by means of its choice;
if it does not, the UE may mitigate by itself. -/
@[req "REQ-36300-16.3-007" "REQ-36300-16.3-008" "REQ-36300-16.3-009"]
def overheatingMitigation (enbDowngrades ueHandles : Bool) : Bool := enbDowngrades || ueHandles

/-- In 5GS, and in EPS when configured, an NB-IoT or BL UE may send release assistance. -/
@[req "REQ-36300-16.3-011"]
def releaseAssistanceAllowed (core5g epsConfigured nbOrBl : Bool) : Bool :=
  nbOrBl && (core5g || epsConfigured)

/-! ## UE capabilities (18) -/

/-- A UE Radio Capability ID, assigned by the manufacturer or by the serving PLMN, may stand for
its access stratum capabilities in NAS signalling. -/
inductive CapabilityIdAssigner where | manufacturer | servingPlmn
  deriving DecidableEq, Repr

structure CapabilityId where
  assigner : CapabilityIdAssigner
  value : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-18-001" "REQ-36300-18-008" "REQ-36300-18-009"]
def nasCapabilityId (ueAndNetworkSupport : Bool) (id : CapabilityId) : Option CapabilityId :=
  if ueAndNetworkSupport then some id else none

/-- Where the eNB may obtain capabilities. -/
inductive CapabilitySource where
  | ue | mmeInConnectionEstablishmentIndication | mmeAtConnectionRequest
  deriving DecidableEq, Repr

/-- The eNB may get them after a handover completes, on request in a DOWNLINK NAS TRANSPORT,
or when a Connection Establishment Indication lacks them, and then reports them to the MME in
UE CAPABILITY INFO INDICATION. -/
@[req "REQ-36300-18-002" "REQ-36300-18-004" "REQ-36300-18-006"]
def enbRequestsCapability (handoverComplete requested missingInCei : Bool) : Bool :=
  handoverComplete || requested || missingInCei

/-- The paging capability helps the eNB decide how to page. -/
@[req "REQ-36300-18-003"]
def pagingMethodFromCapability (pagingCapability : Option Nat) (default : Nat) : Nat :=
  pagingCapability.getD default

/-- For a control plane CIoT UE the MME may give the capability to the eNB after INITIAL UE
MESSAGE, and for NB-IoT the eNB may retrieve it on the RRC connection request. -/
@[req "REQ-36300-18-005" "REQ-36300-18-007"]
def capabilityFromMme (controlPlaneCiot nbIot configured : Bool) : Option CapabilitySource :=
  if !controlPlaneCiot then none
  else if nbIot && configured then some .mmeAtConnectionRequest
  else some .mmeInConnectionEstablishmentIndication

end FiveGLean.TS36300
