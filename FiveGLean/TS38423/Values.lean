/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.ASN1.PER
import FiveGLean.RanAp.Proc

/-!
# Values, message structure and transfer syntax of XnAP (TS 38.423 clause 9)

The semantic descriptions of clause 9 that say more than the name of an IE (ignored fields,
logical errors, limits, units), the construction rules of clause 9.3.1 checked against the
message tables, the private message rule of 9.3.2 and the transfer syntax of 9.4.
-/

namespace FiveGLean.TS38423.Values

open FiveGLean.RanAp

/-! ## Handover and CHO limits (9.1.1) -/

/-- The conditional reconfigurations of a CHO: the candidate PSCell configurations and, if
provided, the CHO-only configuration, counted as one, within the maximum the source
indicated. -/
@[req "REQ-38423-8.2.1.2-094" "REQ-38423-9.1.1.1-001"]
def reconfigurationsOk (maxReconfigurations pscellConfigs : Nat) (choOnly : Bool) : Bool :=
  decide (pscellConfigs + (if choOnly then 1 else 0) ≤ maxReconfigurations)

/-- The target cell of HANDOVER SUCCESS for LTM: the cell of the Cell Switch Notification or
any prepared candidate. -/
@[req "REQ-38423-9.1.1.12-001"]
def ltmSuccessCellOk (notified : Option Nat) (prepared : List Nat) (cell : Nat) : Bool :=
  notified == some cell || prepared.contains cell

/-- Candidate cells and candidate PSCells cancelled together stay within eight. -/
@[req "REQ-38423-9.1.1.13-001"]
def choCancelListOk (cells pscells : List Nat) : Bool := decide (cells.length + pscells.length ≤ 8)

/-! ## Dual connectivity lists (9.1.2) -/

/-- DRB identities the S-node may use for SN terminated bearers: those given by the M-node,
including the additional ones. -/
@[req "REQ-38423-9.1.2.1-001" "REQ-38423-9.1.2.5-001" "REQ-38423-9.1.2.9-001"]
def drbAllocate (assigned additional : List Nat) (used : List Nat) : Option Nat :=
  (assigned ++ additional).find? fun i => !used.contains i

theorem drbAllocate_assigned (g a u : List Nat) (i : Nat) (h : drbAllocate g a u = some i) :
    i ∈ g ++ a ∧ i ∉ u := by
  unfold drbAllocate at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The candidate or target S-node prepares at most the indicated number of PSCells. -/
@[req "REQ-38423-9.1.2.1-002" "REQ-38423-9.1.2.1-003" "REQ-38423-9.1.2.5-003"
  "REQ-38423-9.1.2.11-003"]
def preparedPScells (maximum : Nat) (candidates : List Nat) : List Nat := candidates.take maximum

@[req "REQ-38423-9.1.2.11-004"]
theorem preparedPScells_le (m : Nat) (c : List Nat) : (preparedPScells m c).length ≤ m := by
  simp [preparedPScells, List.length_take, Nat.min_le_left]

/-- Which S-node may be on the sending end of the optional prepared-candidate information:
the candidate, source or target S-node, as the message tables say. -/
inductive SnRole where
  | source
  | candidate
  | target
  deriving DecidableEq, Repr, Inhabited

/-- S-NODE MODIFICATION REQUEST: the prepared-candidate information goes to the candidate
S-node, the candidate change information to the source S-node of an SN initiated inter-SN
CPC or a candidate of S-CPAC. -/
@[req "REQ-38423-9.1.2.5-002" "REQ-38423-9.1.2.5-004"]
def modificationRequestMayTarget (changeInfo : Bool) : SnRole → Bool
  | .candidate => true
  | .source => changeInfo
  | .target => false

/-- The same in the other direction: the acknowledge from the target S-node, the required
message from the candidate or the source S-node. -/
@[req "REQ-38423-9.1.2.6-001" "REQ-38423-9.1.2.8-001" "REQ-38423-9.1.2.8-002"]
def mayBeSentFrom (message : String) : SnRole → Bool
  | .target => message == "SNodeModificationRequestAcknowledge"
  | .candidate => message == "SNodeModificationRequired"
  | .source => message == "SNodeModificationRequired"

/-- RRC TRANSFER: only the value 2 of the SRB type is supported, other values are ignored. -/
@[req "REQ-38423-9.1.2.20-001"]
def acceptSrbType (v : Nat) : Option Nat := if v == 2 then some v else none

/-- SCG FAILURE TRANSFER goes from the S-node to the M-node. -/
@[req "REQ-38423-9.1.2.30-001"]
def scgFailureSender : SnRole × String := (.source, "M-NG-RAN node")

/-! ## Configuration update and reporting (9.1.3) -/

/-- A cell of a coverage modification that may replace all or part of the modified one. -/
@[req "REQ-38423-9.1.3.4-001"]
def replacedCoverage (modified : Nat) (replacing : List Nat) : List Nat :=
  replacing.filter (· != modified)

/-- Report Characteristics bits beyond the six defined are ignored. -/
@[req "REQ-38423-9.1.3.18-001"]
def knownCharacteristics (bits : List Bool) : List Bool := bits.take 6

theorem knownCharacteristics_length (bits : List Bool) :
    (knownCharacteristics bits).length ≤ 6 := by
  simp [knownCharacteristics, List.length_take, Nat.min_le_left]

/-! ## Serving cell and bandwidth information (9.2.1, 9.2.2) -/

/-- A list of PDU sessions or DRBs, each with an optional cause. -/
@[req "REQ-38423-9.2.1.26-001" "REQ-38423-9.2.1.28-001"]
abbrev ListWithCause := List (Nat × Option String)

/-- The Data Forwarding and Offloading Info field that is defined as ignored. -/
@[req "REQ-38423-9.2.1.17-001"]
def ignoreForwardingField (_value : Option Nat) : Option Nat := none

/-- The PDU Session Aggregate Maximum Bit Rate is present once a non-GBR QoS flow is set
up. -/
@[req "REQ-38423-9.2.1.1-001"]
def sessionAmbrRequired (gbrFlows : List Bool) : Bool := gbrFlows.any (!·)

/-- The configuration information of a served or neighbour NR or E-UTRA cell. -/
@[req "REQ-38423-9.2.2.11-001" "REQ-38423-9.2.2.12-001" "REQ-38423-9.2.2.13-001"
  "REQ-38423-9.2.2.14-001"]
structure CellConfig where
  cgi : Nat
  /-- UL, DL or common Transmission Bandwidth; ignored when the NR Carrier List is given. -/
  bandwidth : Option Nat := none
  carriers : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- The bandwidth used: none from the Transmission Bandwidth IE when the carrier list is
there, for FDD (UL and DL), TDD, SUL and IAB cells alike. -/
@[req "REQ-38423-9.2.2.11-002" "REQ-38423-9.2.2.11-003" "REQ-38423-9.2.2.11-004"
  "REQ-38423-9.2.2.18-001"]
def effectiveBandwidth (c : CellConfig) : Option Nat :=
  if c.carriers.isSome then none else c.bandwidth

@[req "REQ-38423-9.2.2.94-001" "REQ-38423-9.2.2.94-002" "REQ-38423-9.2.2.94-003"]
theorem carrier_list_overrides (c : CellConfig) (l : List Nat) (h : c.carriers = some l) :
    effectiveBandwidth c = none := by
  simp [effectiveBandwidth, h]

/-- A resource pattern: a bit string over contiguous subframes, at most 40 for the
coordination bitmaps. -/
@[req "REQ-38423-9.2.2.29-001" "REQ-38423-9.2.2.31-001" "REQ-38423-9.2.2.32-001"]
def patternBit (pattern : List Bool) (subframe : Nat) : Bool :=
  pattern.getD (subframe % max pattern.length 1) false

/-- The coordination bitmaps span at most 40 subframes. -/
@[req "REQ-38423-9.2.2.34-001" "REQ-38423-9.2.2.34-002" "REQ-38423-9.2.2.35-001"
  "REQ-38423-9.2.2.35-002"]
def coordinationBitmapOk (bitmap : List Bool) : Bool := decide (bitmap.length ≤ 40)

/-- Capacity values are on a linear scale: the capacity available is proportional to the
value, for a cell, an SSB area, a slice direction and the RRC connection capacity. -/
@[req "REQ-38423-9.2.2.54-002" "REQ-38423-9.2.2.54-003" "REQ-38423-9.2.2.55-001"
  "REQ-38423-9.2.2.55-002"]
def capacityOfValue (perUnit value : Nat) : Nat := perUnit * value

@[req "REQ-38423-9.2.2.58-001" "REQ-38423-9.2.2.53-001"]
theorem capacity_linear (u a b : Nat) :
    capacityOfValue u (a + b) = capacityOfValue u a + capacityOfValue u b := by
  simp [capacityOfValue, Nat.mul_add]

/-- The reported capacity leaves the minimum resource usage of the existing services
reserved. -/
@[req "REQ-38423-9.2.2.54-001"]
def reportedCapacity (total reservedForExisting : Nat) : Nat := total - reservedForExisting

/-! ## Common information elements (9.2.3) -/

/-- Handover is made over NG when the source and target are not in the same AMF Set. -/
@[req "REQ-38423-9.2.3.2-001"]
def useNgHandover (sameAmfSet : Bool) : Bool := !sameAmfSet

/-- The levels at which a release for user inactivity may be applied. -/
@[req "REQ-38423-9.2.3.2-002"]
inductive InactivityLevel where
  | ueContext
  | pduSession
  | drb
  | qosFlow
  deriving DecidableEq, Repr, Inhabited

/-- A radio bearer whose 32-bit PDCP COUNT reached the maximum may be released. -/
@[req "REQ-38423-9.2.3.2-003"]
def countExhausted (count : Nat) : Bool := decide (2 ^ 32 ≤ count + 1)

/-- A QoS flow as its parameters describe it. -/
structure Flow where
  gbr : Bool
  gbrInfo : Option Nat := none
  delayCritical : Bool := false
  /-- Alternative QoS Parameters Set List. -/
  alternatives : Option (List Nat) := none
  /-- The GBR related parameters of a 5QI descriptor. -/
  gbrFields : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- GBR information is used for GBR flows and ignored otherwise; the same for the GBR
related fields of the 5QI descriptors. -/
@[req "REQ-38423-9.2.3.5-001" "REQ-38423-9.2.3.8-001" "REQ-38423-9.2.3.8-002"
  "REQ-38423-9.2.3.9-002"]
def effectiveGbrInfo (f : Flow) : Option Nat := if f.gbr then f.gbrInfo else none

/-- Non-GBR only fields are ignored for GBR flows. -/
@[req "REQ-38423-9.2.3.5-002"]
def nonGbrOnly (f : Flow) (v : Option Nat) : Option Nat := if f.gbr then none else v

@[req "REQ-38423-9.2.3.9-003"]
def effectiveGbrFields (f : Flow) : Option Nat := if f.gbr then f.gbrFields else none

/-- The delay critical fields are used for delay critical flows and ignored otherwise. -/
@[req "REQ-38423-9.2.3.9-001" "REQ-38423-9.2.3.102-001"]
def effectiveAlternatives (f : Flow) : Option (List Nat) :=
  if f.delayCritical then f.alternatives else none

/-- A GBR flow with the GBR QoS Flow Information carries its GBR fields. -/
@[req "REQ-38423-9.2.3.9-004"]
def gbrDescriptorOk (f : Flow) : Bool := f.gbrInfo.isNone || f.gbrFields.isSome

theorem non_gbr_ignores (f : Flow) (h : f.gbr = false) :
    effectiveGbrInfo f = none ∧ effectiveGbrFields f = none := by
  simp [effectiveGbrInfo, effectiveGbrFields, h]

/-- The pre-emption capability and vulnerability of the Allocation and Retention
Priority. -/
structure Arp where
  mayTriggerPreemption : Bool
  preemptable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- A flow pre-empts another only if it may trigger pre-emption and the other is
pre-emptable. -/
@[req "REQ-38423-9.2.3.7-001" "REQ-38423-9.2.3.7-002" "REQ-38423-9.2.3.7-003"]
def canPreempt (preemptor victim : Arp) : Bool :=
  preemptor.mayTriggerPreemption && victim.preemptable

theorem no_preempt_without_capability (p v : Arp) (h : p.mayTriggerPreemption = false) :
    canPreempt p v = false := by
  simp [canPreempt, h]

/-- The units of the packet delay budgets: 0.5 ms, and 0.01 ms for the extended one, in
microseconds. -/
@[req "REQ-38423-9.2.3.12-001" "REQ-38423-9.2.3.113-001"]
def delayMicroseconds (extended : Bool) (value : Nat) : Nat :=
  if extended then value * 10 else value * 500

/-- A RAN paging area should hold NG-RAN cells of one RAT type. -/
@[req "REQ-38423-9.2.3.38-001"]
def pagingAreaOk (rats : List Nat) : Bool := rats.all (· == rats.headD 0)

/-- How the location is reported and the areas of interest watched, possibly several. -/
@[req "REQ-38423-9.2.3.47-001" "REQ-38423-9.2.3.48-001" "REQ-38423-9.2.3.48-002"]
structure LocationReporting where
  event : String
  areasOfInterest : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Security indication (9.2.3.52) -/

/-- Whether user plane protection shall apply, should apply or shall not apply. -/
inductive Indication where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr, Inhabited

/-- The protection applied for an indication; `preferred` is up to the node. -/
@[req "REQ-38423-9.2.3.52-001" "REQ-38423-9.2.3.52-002"]
def applies (i : Indication) (nodeChooses : Bool) : Bool :=
  match i with
  | .required => true
  | .preferred => nodeChooses
  | .notNeeded => false

/-- In dual connectivity the S-node may ignore the indication. -/
@[req "REQ-38423-9.2.3.52-003"]
def snMayIgnore (dualConnectivity : Bool) : Bool := dualConnectivity

/-- The Mobility Restriction List received replaces the one received before. -/
@[req "REQ-38423-9.2.3.53-001"]
def overwriteRestrictions {α : Type} (_old : Option α) (new : α) : Option α := some new

/-- The bit values of the Trace Activation interfaces: 1 traced, 0 not traced. -/
@[req "REQ-38423-9.2.3.55-001" "REQ-38423-9.2.3.55-002"]
def traced (bit : Bool) : Bool := bit

/-! ## Lower layer presence status (9.2.3.60) -/

/-- The status of the lower layers. -/
inductive LowerStatus where
  | release
  | reestablish
  | suspend
  | resume
  deriving DecidableEq, Repr, Inhabited

/-- What the S-node keeps. -/
structure ScgState where
  sdapPdcpAndContext : Bool := true
  scgLowerLayers : Bool := true
  suspended : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Release or suspend remove the lower layers but keep SDAP, PDCP, the bearer resources and
the UE context; resume, only after a suspend, restores the SCG. -/
@[req "REQ-38423-9.2.3.60-001" "REQ-38423-9.2.3.60-002" "REQ-38423-9.2.3.60-003"
  "REQ-38423-9.2.3.60-004"]
def lowerStep (s : ScgState) : LowerStatus → ScgState
  | .release => { s with scgLowerLayers := false, suspended := false }
  | .suspend => { s with scgLowerLayers := false, suspended := true }
  | .resume => if s.suspended then { s with scgLowerLayers := true, suspended := false } else s
  | .reestablish => { s with scgLowerLayers := true }

theorem upper_layers_kept (s : ScgState) (l : LowerStatus) :
    (lowerStep s l).sdapPdcpAndContext = s.sdapPdcpAndContext := by
  cases l <;> simp [lowerStep]
  split <;> rfl

theorem suspend_then_resume (s : ScgState) :
    (lowerStep (lowerStep s .suspend) .resume).scgLowerLayers = true := by
  simp [lowerStep]

/-! ## Other values (9.2.3) -/

/-- A Last Visited Cell Information may hold cell specific information. -/
@[req "REQ-38423-9.2.3.65-001"]
structure VisitedCell where
  cell : Nat
  extra : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- UP Transport Parameters: the sender does not set 2 or 3 and the receiver ignores them. -/
@[req "REQ-38423-9.2.3.76-001"]
def cellGroupId (v : Nat) : Option Nat := if v == 2 || v == 3 then none else some v

/-- The level at which activity notification is performed. -/
@[req "REQ-38423-9.2.3.77-001"]
inductive ActivityLevel where
  | pduSession
  | drb
  | qosFlow
  | ue
  deriving DecidableEq, Repr, Inhabited

/-- A sidelink aggregate maximum bit rate of 0 is a logical error. -/
@[req "REQ-38423-9.2.3.107-001" "REQ-38423-9.2.3.108-001"]
def sidelinkAmbr (v : Nat) : Option Nat := if v == 0 then none else some v

/-- A field the M-node is to ignore when received. -/
@[req "REQ-38423-9.2.3.112-001"]
def mnIgnores (_received : Option Nat) : Option Nat := none

/-- The first bit of the MDT reporting trigger is ignored unless M1 or M6 is measured. -/
@[req "REQ-38423-9.2.3.126-001"]
def firstBit (measurements : List Bool) (bit : Bool) : Bool :=
  bit && (measurements.getD 0 false || measurements.getD 5 false)

/-- Whether the UE includes beam level measurements in M1. -/
@[req "REQ-38423-9.2.3.128-001"]
def includeBeamMeasurements (indication : Option Bool) : Bool := indication.getD false

/-- The service type a QoE measurement collection is for. -/
@[req "REQ-38423-9.2.3.157-001"]
structure QoeConfig where
  serviceType : String
  deriving DecidableEq, Repr, Inhabited

/-- The SDT Support Request carries the request and optional assistance information. -/
@[req "REQ-38423-9.2.3.163-001"]
structure SdtRequest where
  assistance : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- Only the values 1 and 2 are supported in the partial context information for SDT. -/
@[req "REQ-38423-9.2.3.164-001"]
def sdtValue (v : Nat) : Option Nat := if v == 1 || v == 2 then some v else none

/-- The CAG list of logged MDT: at most 144 identities in at most 12 PLMNs. -/
@[req "REQ-38423-9.2.3.191-001"]
def cagListOk (entries : List (Nat × Nat)) : Bool :=
  decide (entries.length ≤ 144) && decide ((entries.map (·.1)).eraseDups.length ≤ 12)

/-! ## Message construction (9.3.1) -/

/-- Whether the presence of an IE is required: ASN.1 decides for mandatory and optional IEs,
the tabular condition for conditional ones. -/
@[req "REQ-38423-9.3.1-001"]
def presenceRequired (d : IEDesc) (condition : Bool) : Bool :=
  match d.presence with
  | .mandatory => true
  | .optional => false
  | .conditional => condition

/-- A message is properly constructed when its IE identifiers follow the order of the object
set, each at most once, and every required IE is there. -/
@[req "REQ-38423-9.3.1-002" "REQ-38423-9.3.1-003" "REQ-38423-9.3.1-004"
  "REQ-38423-9.3.1-006"]
def constructedOk (msg : MsgDesc) (conditionHolds : Nat → Bool) (ids : List Nat) : Bool :=
  ids.isSublist (msg.ies.map (·.id)) &&
    msg.ies.all fun d => !presenceRequired d (conditionHolds d.id) || ids.contains d.id

/-- A mandatory IE of a properly constructed message appears exactly once, when the object
set lists each identifier once. -/
@[req "REQ-38423-9.3.1-005"]
theorem mandatory_once (msg : MsgDesc) (cond : Nat → Bool) (ids : List Nat)
    (h : constructedOk msg cond ids = true) (hn : (msg.ies.map (·.id)).Nodup)
    (d : IEDesc) (hd : d ∈ msg.ies) (hp : d.presence = .mandatory) : ids.count d.id = 1 := by
  simp only [constructedOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, ha⟩ := h
  have hsub := List.isSublist_iff_sublist.mp hs
  have hmem : d.id ∈ ids := by
    have := ha d hd
    simpa [presenceRequired, hp] using this
  have hle := List.nodup_iff_count.mp (hsub.nodup hn) d.id
  have hpos := List.count_pos_iff.mpr hmem
  omega

/-- How a receiver takes a message: an improperly constructed one is an Abstract Syntax
Error, handled by clause 10. -/
inductive Reception where
  | normal
  | abstractSyntaxError
  deriving DecidableEq, Repr, Inhabited

@[req "REQ-38423-9.3.1-011"]
def receive (msg : MsgDesc) (conditionHolds : Nat → Bool) (ids : List Nat) : Reception :=
  if constructedOk msg conditionHolds ids then .normal else .abstractSyntaxError

/-- An IE container list: the IE carries a list whose elements are all of the single kind of
the list definition. -/
@[req "REQ-38423-9.3.1-007" "REQ-38423-9.3.1-008" "REQ-38423-9.3.1-009"
  "REQ-38423-9.3.1-010"]
def containerListOk (kind : Nat) (elements : List (Nat × Nat)) : Bool :=
  elements.all fun e => e.1 == kind

/-! ## Private messages (9.3.2) and transfer syntax (9.4) -/

/-- The private message mechanism is for non standard use, such as research on new
features, never for basic functionality, which shall be standardised. -/
@[req "REQ-38423-9.3.2-001" "REQ-38423-9.3.2-002" "REQ-38423-9.3.2-003"
  "REQ-38423-9.3.2-004"]
def mayUsePrivateMessage (basicFunctionality : Bool) : Bool := !basicFunctionality

/-- XnAP messages are encoded with the ALIGNED variant of BASIC-PER. -/
@[req "REQ-38423-9.4-001"]
def encodeXnAp (env : FiveGLean.ASN1.Env) (fuel : Nat) (ty : FiveGLean.ASN1.Ty)
    (v : FiveGLean.ASN1.Val) : Option (List UInt8) :=
  FiveGLean.ASN1.PER.encodeBytes env true fuel ty v

end FiveGLean.TS38423.Values
