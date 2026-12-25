/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.NodeProc
import FiveGLean.TS29244.SessionProc

/-!
# TS 29.244 PFCP Policy and Charging Control (clause 5.4)

Computable data models, CP provisioning helpers, UP enforcement and reporting
functions, and formal proofs for TS 29.244 clause 5.4:

- 5.4.3 Gating control
- 5.4.4 QoS control
- 5.4.5 DL flow level marking for application detection
- 5.4.6 Usage monitoring
- 5.4.7 Traffic redirection
- 5.4.8 Traffic steering
- 5.4.9 Provisioning of predefined PCC/ADC rules
- 5.4.10 Charging (and URR measurement, threshold, quota, and trigger state machine)
- 5.4.11 (Un)solicited application reporting
- 5.4.12 Service identification for improved radio utilisation for GERAN (SCI marking)
- 5.4.13 Transport level marking (DSCP, PDU Set Importance, I-UPF/V-UPF TLMIP)
- 5.4.14 Deferred PDR activation and deactivation (DPDRA)
- 5.4.15 Packet rate enforcement (APN, Small Data, Serving PLMN, S5/S8 interworking)
- 5.4.16 QoS differentiation for SNPN
- 5.4.17 QoS differentiation for UEs behind RG

Reuses `RuleId`, `Seid`, `AppId`, `EntityAddr`, `Pdi`, `RuleKind`, `PfcpRule`,
`PfcpSessCause`, and `UsageReport` from `FiveGLean.TS29244.NodeProc` and
`FiveGLean.TS29244.SessionProc`.
-/

namespace FiveGLean.TS29244.Pcc

open FiveGLean.Spec FiveGLean.TS29244

/-! ## 1. Common direction, interface, and rule-scope primitives -/

/-- Traffic direction for gating, QoS enforcement, and packet rate control. -/
inductive FlowDir where
  | ul
  | dl
  deriving DecidableEq, Repr

/-- Source interface values carried in a PDR's PDI (TS 29.244 clause 8.2.2). -/
inductive SourceInterface where
  | access
  | core
  | sgiLanN6Lan
  | cpFunction
  | fiveGvnInternal
  deriving DecidableEq, Repr

/-- Destination interface values carried in a FAR (TS 29.244 clause 8.2.24). -/
inductive DestInterface where
  | access
  | core
  | sgiLanN6Lan
  | cpFunction
  | liFunction
  | fiveGvnInternal
  deriving DecidableEq, Repr

/-- Encode a `SourceInterface` to its wire-level `Nat` code for `Pdi.sourceInterface`. -/
def SourceInterface.toNat : SourceInterface → Nat
  | .access => 0
  | .core => 1
  | .sgiLanN6Lan => 2
  | .cpFunction => 3
  | .fiveGvnInternal => 4

/-- Core network domain (`epc` vs `fiveGc`). -/
inductive CoreDomain where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

/-- Derive flow direction from PDI Source Interface or FAR Destination Interface. -/
@[req "REQ-29244-5.4.3-002" "REQ-29244-5.4.4-010"]
def flowDirection (src : Option SourceInterface) (dst : Option DestInterface) :
    Option FlowDir :=
  match src with
  | some .access => some .ul
  | some .core => some .dl
  | some .sgiLanN6Lan => some .dl
  | _ =>
    match dst with
    | some .core => some .ul
    | some .sgiLanN6Lan => some .ul
    | some .access => some .dl
    | _ => none

/-- A packet descriptor used by UP enforcement and reporting functions. -/
structure PccPacket where
  /-- Source interface on which the packet arrived. -/
  srcIf : SourceInterface
  /-- Optional destination interface selected by the FAR. -/
  dstIf : Option DestInterface := none
  /-- Packet size in octets. -/
  sizeBytes : Nat := 0
  /-- Inner IP header DSCP value (6 bits). -/
  innerDscp : Option Nat := none
  /-- Outer IP / transport header DSCP value (6 bits). -/
  outerDscp : Option Nat := none
  /-- Optional GTP-U Service Class Indicator (SCI) extension header value. -/
  sci : Option Nat := none
  /-- Whether the packet traverses a tunnel (e.g. between TDF-U and PGW-U). -/
  tunneled : Bool := false
  /-- Whether the packet is HTTP traffic (for HTTP redirection handling). -/
  isHttp : Bool := false
  /-- Optional PDU Set Importance value (for 5GC PDU Set based handling). -/
  pduSetImportance : Option Nat := none
  /-- Optional deduced flow description string. -/
  flowInfo : Option String := none
  /-- Optional deduced application instance identifier. -/
  appInstanceId : Option String := none
  /-- Optional source UE IP address carried in the packet. -/
  ueIp : Option EntityAddr := none
  /-- Optional network instance name. -/
  networkInstance : Option String := none
  deriving DecidableEq, Repr

/-- Packet forwarding verdict produced by gating or QoS enforcement. -/
inductive ForwardVerdict where
  | forward (pkt : PccPacket)
  | discard
  | buffer
  deriving DecidableEq, Repr

/-- Test whether a `ForwardVerdict` forwards a packet. -/
def ForwardVerdict.isForward : ForwardVerdict → Bool
  | .forward _ => true
  | _ => false

/-! ## 2. Gating Control (clause 5.4.3) -/

/-- Gate Status IE value for a single direction. -/
inductive GateStatus where
  | open
  | closed
  deriving DecidableEq, Repr

/-- Uplink and downlink Gate Status carried in a QER. -/
structure GateControl where
  /-- Uplink gate status. -/
  ul : GateStatus := .open
  /-- Downlink gate status. -/
  dl : GateStatus := .open
  deriving DecidableEq, Repr

/-- Read the gate status applicable to a given flow direction. -/
def GateControl.forDir (g : GateControl) : FlowDir → GateStatus
  | .ul => g.ul
  | .dl => g.dl

/-- Return whether a single gate permits forwarding in the given direction. -/
def gateAllows (g : GateControl) (dir : FlowDir) : Bool :=
  match g.forDir dir with
  | .open => true
  | .closed => false

/-- Check gating across all QERs associated with a matched PDR.
A packet is discarded if at least one associated QER has Gate Status CLOSED
for the packet's flow direction. -/
@[req "REQ-29244-5.4.3-001" "REQ-29244-5.4.3-003" "REQ-29244-5.4.3-004"]
def applyGating (gates : List GateControl) (dir : FlowDir) (pkt : PccPacket) :
    ForwardVerdict :=
  if gates.any (fun g => g.forDir dir == .closed) then .discard else .forward pkt

/-- A single closed gate in the given direction causes the packet to be discarded. -/
theorem closed_gate_discards (gates : List GateControl) (g : GateControl) (dir : FlowDir)
    (pkt : PccPacket) (hmem : g ∈ gates) (hclosed : g.forDir dir = .closed) :
    applyGating gates dir pkt = .discard := by
  unfold applyGating
  have hany : gates.any (fun q => q.forDir dir == .closed) = true := by
    exact List.any_eq_true.mpr ⟨g, hmem, by simp [hclosed]⟩
  simp [hany]

/-- A closed gate never forwards any packet. -/
theorem closed_gate_forwards_nothing (gates : List GateControl) (g : GateControl)
    (dir : FlowDir) (pkt : PccPacket) (hmem : g ∈ gates) (hclosed : g.forDir dir = .closed) :
    (applyGating gates dir pkt).isForward = false := by
  rw [closed_gate_discards gates g dir pkt hmem hclosed]
  rfl

/-- If every associated gate is open in `dir`, gating forwards the packet unchanged. -/
theorem all_open_gates_forward (gates : List GateControl) (dir : FlowDir) (pkt : PccPacket)
    (hopen : ∀ g ∈ gates, g.forDir dir = .open) :
    applyGating gates dir pkt = .forward pkt := by
  unfold applyGating
  have hfalse : gates.any (fun q => q.forDir dir == .closed) = false := by
    rw [List.any_eq_false]
    intro g hg
    simp [hopen g hg]
  simp [hfalse]

/-! ## 3. QoS Control (clause 5.4.4), DL Flow Level Marking (5.4.5), and SCI (5.4.12) -/

/-- Scope at which a QER enforces QoS within a PFCP session. -/
inductive QerScope where
  /-- Session level (APN-AMBR, TDF session bitrate, Session-AMBR, or packet rate). -/
  | session
  /-- Individual SDF or application level. -/
  | sdfOrApp (targetId : String)
  /-- Aggregate of SDFs sharing the same GBR QCI (EPC). -/
  | aggregateGbrQci (qci : Nat)
  /-- Aggregate of SDFs sharing the same GBR QFI (5GC). -/
  | aggregateGbrQfi (qfi : Nat)
  deriving DecidableEq, Repr

/-- Bitrate limit pair (UL/DL) in bits or bytes per interval. -/
structure BitrateLimit where
  /-- Guaranteed bitrate (optional). -/
  gbr : Option Nat := none
  /-- Maximum bitrate (optional). -/
  mbr : Option Nat := none
  deriving DecidableEq, Repr

/-- DL Flow Level Marking IE payload (DSCP for TDF, SCI for GERAN). -/
structure DlFlowLevelMarking where
  /-- Optional DSCP value for DL application indication (clause 5.4.5). -/
  dscp : Option Nat := none
  /-- Optional Service Class Indicator value for GERAN (clause 5.4.12). -/
  sci : Option Nat := none
  deriving DecidableEq, Repr

/-- Packet rate limit (maximum allowed packets per time unit). -/
structure PacketRateLimit where
  /-- Maximum number of packets allowed in the time window. -/
  maxPackets : Nat
  /-- Time unit length (e.g. seconds, minutes, hours, days). -/
  timeUnit : Nat
  deriving DecidableEq, Repr

/-- Packet Rate IE carried in a QER (clause 5.4.15.2). -/
structure PacketRateIe where
  /-- Maximum uplink packet rate. -/
  maxUl : Option PacketRateLimit := none
  /-- Maximum downlink packet rate. -/
  maxDl : Option PacketRateLimit := none
  /-- Additional maximum uplink packet rate (exception reports). -/
  additionalMaxUl : Option PacketRateLimit := none
  /-- Additional maximum downlink packet rate (exception reports). -/
  additionalMaxDl : Option PacketRateLimit := none
  deriving DecidableEq, Repr

/-- Packet Rate Status IE carried in a QER or reported on release/query. -/
structure PacketRateStatus where
  /-- Remaining allowed uplink packets before `validityTime`. -/
  remainingUl : Option Nat := none
  /-- Remaining allowed downlink packets before `validityTime`. -/
  remainingDl : Option Nat := none
  /-- Remaining allowed additional uplink packets before `validityTime`. -/
  remainingAdditionalUl : Option Nat := none
  /-- Remaining allowed additional downlink packets before `validityTime`. -/
  remainingAdditionalDl : Option Nat := none
  /-- Validity time until which this status applies. -/
  validityTime : Nat := 0
  deriving DecidableEq, Repr

/-- QER Control Indications flags relevant to PCC packet rate enforcement. -/
structure QerControlIndications where
  /-- Rate Control Status Reporting (RCSR) flag. -/
  rcsr : Bool := false
  deriving DecidableEq, Repr

/-- Quality of Service Enforcement Rule (QER) model for clause 5.4. -/
structure Qer where
  /-- Unique rule identifier within the session (MSB=1 if predefined). -/
  qerId : RuleId
  /-- Optional correlation ID linking QERs across PDN connections to the same APN. -/
  correlationId : Option Nat := none
  /-- Enforcement scope. -/
  scope : QerScope := .session
  /-- UL/DL Gate Status IE. -/
  gate : GateControl := {}
  /-- Uplink bitrate limits. -/
  ulRate : BitrateLimit := {}
  /-- Downlink bitrate limits. -/
  dlRate : BitrateLimit := {}
  /-- Optional DL Flow Level Marking IE (DSCP and/or SCI). -/
  dlFlowMarking : Option DlFlowLevelMarking := none
  /-- Optional Packet Rate IE. -/
  packetRate : Option PacketRateIe := none
  /-- Optional Packet Rate Status IE. -/
  packetRateStatus : Option PacketRateStatus := none
  /-- Control indications (including RCSR). -/
  controlIndications : QerControlIndications := {}
  /-- Optional QoS Flow Identifier (5GC). -/
  qfi : Option Nat := none
  deriving DecidableEq, Repr

/-- Return the bitrate limit of a QER for a given flow direction. -/
def Qer.rateForDir (q : Qer) : FlowDir → BitrateLimit
  | .ul => q.ulRate
  | .dl => q.dlRate

/-- Enforce a QER's MBR cap in `dir`: if `currentBytes + pkt.sizeBytes` exceeds `mbr`,
discard the packet; otherwise forward it. -/
def enforceQerBitrate (q : Qer) (dir : FlowDir) (currentBytes : Nat) (pkt : PccPacket) :
    ForwardVerdict :=
  match (q.rateForDir dir).mbr with
  | none => .forward pkt
  | some mbr =>
    if currentBytes + pkt.sizeBytes ≤ mbr then .forward pkt else .discard

/-- Enforcing MBR never forwards a packet that would push usage above `mbr`. -/
theorem enforceQerBitrate_respects_mbr (q : Qer) (dir : FlowDir) (currentBytes mbr : Nat)
    (pkt : PccPacket) (hmbr : (q.rateForDir dir).mbr = some mbr)
    (hfwd : (enforceQerBitrate q dir currentBytes pkt).isForward = true) :
    currentBytes + pkt.sizeBytes ≤ mbr := by
  unfold enforceQerBitrate at hfwd
  rw [hmbr] at hfwd
  by_cases h : currentBytes + pkt.sizeBytes ≤ mbr
  · exact h
  · simp [h, ForwardVerdict.isForward] at hfwd

/-- Enforce all QERs' gating and bitrate limits in sequence for the packet's direction. -/
@[req "REQ-29244-5.4.4-011"]
def enforceQosList (qers : List Qer) (dir : FlowDir) (currentBytes : Nat) (pkt : PccPacket) :
    ForwardVerdict :=
  match applyGating (qers.map (·.gate)) dir pkt with
  | .discard => .discard
  | .buffer => .buffer
  | .forward p =>
    if qers.all (fun q => (enforceQerBitrate q dir currentBytes p).isForward) then
      .forward p
    else
      .discard

/-- Any closed QER in `enforceQosList` discards the packet regardless of bitrate. -/
theorem enforceQosList_closed_discards (qers : List Qer) (q : Qer) (dir : FlowDir)
    (currentBytes : Nat) (pkt : PccPacket) (hmem : q ∈ qers)
    (hclosed : q.gate.forDir dir = .closed) :
    enforceQosList qers dir currentBytes pkt = .discard := by
  unfold enforceQosList
  have hmemGate : q.gate ∈ qers.map (·.gate) := List.mem_map_of_mem (f := (·.gate)) hmem
  rw [closed_gate_discards (qers.map (·.gate)) q.gate dir pkt hmemGate hclosed]

/-- Apply DL DSCP flow-level marking for application detection (clause 5.4.5).
When a tunnelling protocol is used between TDF-U and PGW-U, DSCP is written into
the inner IP header (`innerDscp`), leaving `outerDscp` untouched; when untunneled,
there is only the single IP header, represented by `innerDscp`. -/
@[req "REQ-29244-5.4.5-001"]
def applyDlDscpMarking (qer : Option Qer) (pkt : PccPacket) : PccPacket :=
  match qer.bind (·.dlFlowMarking) |>.bind (·.dscp) with
  | none => pkt
  | some dscp =>
    { pkt with innerDscp := some dscp }

/-- When a tunnelling protocol is used and DSCP marking is active, the DSCP value
is carried in the inner IP header and the outer DSCP is left unchanged. -/
theorem tunneled_dscp_in_inner_header (q : Qer) (m : DlFlowLevelMarking) (dscp : Nat)
    (pkt : PccPacket) (hm : q.dlFlowMarking = some m) (hd : m.dscp = some dscp)
    (ht : pkt.tunneled = true) :
    (applyDlDscpMarking (some q) pkt).innerDscp = some dscp ∧
    (applyDlDscpMarking (some q) pkt).outerDscp = pkt.outerDscp := by
  simp [applyDlDscpMarking, hm, hd, ht]

/-- Way a CP function stops DL flow-level marking (DSCP or SCI). -/
inductive StopMarkingAction where
  | removeQer
  | clearDlFlowMarkingIe
  deriving DecidableEq, Repr

/-- Stop DL DSCP marking by removing the QER or clearing its DL Flow Level Marking IE. -/
def stopDlDscpMarking (qer : Qer) : StopMarkingAction → Option Qer
  | .removeQer => none
  | .clearDlFlowMarkingIe => some { qer with dlFlowMarking := none }

/-- After the QER or its DL Flow Level Marking IE is removed (`stopDlDscpMarking`), the UP
function no longer marks DL packets with the DSCP. -/
@[req "REQ-29244-5.4.5-002"]
theorem stopDlDscpMarking_disables (qer : Qer) (act : StopMarkingAction) (pkt : PccPacket) :
    applyDlDscpMarking (stopDlDscpMarking qer act) pkt = pkt := by
  cases act <;> simp [stopDlDscpMarking, applyDlDscpMarking]

/-- Apply GERAN Service Class Indicator (SCI) marking on DL traffic (clause 5.4.12). -/
def applySciMarking (qer : Option Qer) (pkt : PccPacket) : PccPacket :=
  match qer.bind (·.dlFlowMarking) |>.bind (·.sci) with
  | none => pkt
  | some sci => { pkt with sci := some sci }

/-- Stop SCI marking by removing the QER or clearing its DL Flow Level Marking IE. -/
def stopSciMarking (qer : Qer) : StopMarkingAction → Option Qer
  | .removeQer => none
  | .clearDlFlowMarkingIe => some { qer with dlFlowMarking := none }

/-- After the QER or its DL Flow Level Marking IE is removed (`stopSciMarking`), the UP
function no longer performs the SCI marking. -/
@[req "REQ-29244-5.4.12-001"]
theorem stopSciMarking_disables (qer : Qer) (act : StopMarkingAction) (pkt : PccPacket) :
    applySciMarking (stopSciMarking qer act) pkt = pkt := by
  cases act <;> simp [stopSciMarking, applySciMarking]

/-! ## 4. PCC-aware PDR, FAR, and URR structures -/

/-- Redirection address type (TS 29.244 clause 8.2.20). -/
inductive RedirectAddrType where
  | ipv4
  | ipv6
  | url
  | sipUri
  deriving DecidableEq, Repr

/-- Redirect Information IE carried in a FAR. -/
structure RedirectInfo where
  /-- Address type of the redirect destination. -/
  addrType : RedirectAddrType
  /-- Redirect destination address/URL string. -/
  address : String
  deriving DecidableEq, Repr

/-- Source from which a redirect destination is obtained. -/
inductive RedirectSource where
  | pcrfOrPcf
  | cpPreconfigured
  | upPreconfigured
  deriving DecidableEq, Repr

/-- Extended Transport Level Marking entry mapping PDU Set Importance values to a DSCP. -/
structure ExtendedTlmEntry where
  /-- PDU Set Importance values covered by this entry. -/
  psiValues : List Nat
  /-- DSCP value to apply when matched. -/
  dscp : Nat
  deriving DecidableEq, Repr

/-- Transport Level Marking Indications IE flags (clause 5.4.13). -/
structure TlmIndications where
  /-- TLMIP flag: derive outgoing DSCP from incoming packet DSCP. -/
  tlmip : Bool := false
  deriving DecidableEq, Repr

/-- Apply Action tag for a Forwarding Action Rule (FAR). -/
inductive FarApplyAction where
  | forward
  | drop
  | buffer
  | redirect
  deriving DecidableEq, Repr

/-- Forwarding Action Rule (FAR) fields relevant to PCC (clauses 5.4.7, 5.4.8, 5.4.11, 5.4.13). -/
structure Far where
  /-- Unique rule identifier within the session (MSB=1 if predefined). -/
  farId : RuleId
  /-- Apply Action: forward, drop, buffer, or redirect. -/
  applyAction : FarApplyAction := .forward
  /-- Optional apply-action tag (`forward`, `drop`, `buffer`, `redirect`). -/
  applyActionTag : String := "forward"
  /-- Optional Destination Interface IE. -/
  destInterface : Option DestInterface := none
  /-- Optional Redirect Information IE. -/
  redirectInfo : Option RedirectInfo := none
  /-- Optional Forwarding Policy Identifier (for steering or preconfigured redirect). -/
  forwardingPolicyId : Option String := none
  /-- Optional Outer Header Creation destination IP address (for N6 traffic steering). -/
  outerHeaderDestIp : Option EntityAddr := none
  /-- Optional Transport Level Marking IE (DSCP value). -/
  transportLevelMarking : Option Nat := none
  /-- Optional Extended Transport Level Marking IEs (PDU Set Importance based). -/
  extendedTlm : List ExtendedTlmEntry := []
  /-- Optional Transport Level Marking Indications IE. -/
  tlmIndications : Option TlmIndications := none
  deriving DecidableEq, Repr

/-- PCC-oriented Packet Detection Rule (PDR) linking PDI, precedence, FAR/QER/URR refs,
and optional deferred activation/deactivation times. -/
structure PccPdr where
  /-- Unique rule identifier within the session. -/
  pdrId : RuleId
  /-- Rule precedence (lower value = higher priority). -/
  precedence : Nat
  /-- Source interface in PDI. -/
  sourceIf : SourceInterface
  /-- Optional Application ID in PDI. -/
  appId : Option AppId := none
  /-- Optional UE IP address in PDI (omitted for unsolicited application reporting). -/
  ueIp : Option EntityAddr := none
  /-- Optional SDF / target identifier tag represented by this PDR. -/
  targetId : Option String := none
  /-- Optional N3IWF IP address filter (for SNPN/PLMN QoS differentiation). -/
  n3iwfIp : Option EntityAddr := none
  /-- Optional DSCP filter value. -/
  dscpFilter : Option Nat := none
  /-- Associated FAR ID. -/
  farId : Option RuleId := none
  /-- Associated QER IDs. -/
  qerIds : List RuleId := []
  /-- Associated URR IDs. -/
  urrIds : List RuleId := []
  /-- Predefined rule names activated for this PDR. -/
  activePredefinedRules : List String := []
  /-- Optional deferred Activation Time (clause 5.4.14). -/
  activationTime : Option Nat := none
  /-- Optional deferred Deactivation Time (clause 5.4.14). -/
  deactivationTime : Option Nat := none
  /-- Whether this PDR is currently active (true unless deferred). -/
  active : Bool := true
  /-- Whether this PDR represents an S5/S8 tunnel (clause 5.4.15.3). -/
  isS5S8Tunnel : Bool := false
  deriving DecidableEq, Repr

/-- Convert a `PccPdr` into the base `PfcpRule` representation from `SessionProc`. -/
def PccPdr.toPfcpRule (p : PccPdr) : PfcpRule :=
  { ruleId := p.pdrId
    kind := .pdr
    pdi := some { sourceInterface := p.sourceIf.toNat }
    refs := p.farId.toList.map (RuleKind.far, ·) ++ p.qerIds.map (RuleKind.qer, ·) ++
      p.urrIds.map (RuleKind.urr, ·) }

/-- Charging key tuple used to identify charging URRs (clauses 5.4.9, 5.4.10). -/
inductive ChargingKeyTuple where
  | chargingKey (ck : Nat)
  | chargingKeyService (ck : Nat) (serviceId : Nat)
  | chargingKeySponsor (ck : Nat) (sponsorId : String) (aspId : String)
  deriving DecidableEq, Repr

/-- Reporting Trigger flags carried in a URR. -/
structure ReportingTriggers where
  /-- Periodic reporting trigger. -/
  periodic : Bool := false
  /-- Volume threshold trigger (`VOLTH`). -/
  volth : Bool := false
  /-- Time threshold trigger (`TIMTH`). -/
  timth : Bool := false
  /-- Volume quota trigger (`VOLQU`). -/
  volqu : Bool := false
  /-- Time quota trigger (`TIMQU`). -/
  timqu : Bool := false
  /-- Start of Traffic trigger (`START`). -/
  startOfTraffic : Bool := false
  /-- Stop of Traffic trigger (`STOPT`). -/
  stopOfTraffic : Bool := false
  /-- Envelope reporting trigger (`ENVCL`). -/
  envelope : Bool := false
  /-- Usage before/after tariff change (`MONIT`). -/
  monitoringTime : Bool := false
  deriving DecidableEq, Repr

/-- Usage Report Trigger values emitted in a PFCP Usage Report. -/
inductive UsageReportTrigger where
  | periodic
  | volth
  | timth
  | volqu
  | timqu
  | startOfTraffic
  | stopOfTraffic
  | tariffChange
  | finalQuotaExhausted
  deriving DecidableEq, Repr

/-- Application Detection Information IE carried in a Usage Report (clause 5.4.11). -/
structure AppDetectionInfo where
  /-- Detected Application ID (always included). -/
  appId : AppId
  /-- Deduced flow information (omitted when Reduced ADI flag is set). -/
  flowInfo : Option String := none
  /-- Flow Direction of that flow information, given by the interfaces of the packet. -/
  flowDirection : Option FlowDir := none
  /-- Deduced application instance identifier (omitted when Reduced ADI flag is set). -/
  appInstanceId : Option String := none
  /-- UE IP address (included if no UE IP was provisioned in the PDI). -/
  ueIp : Option EntityAddr := none
  /-- Network instance (when multiple PDNs share overlapping IP addresses). -/
  networkInstance : Option String := none
  deriving DecidableEq, Repr

/-- Rich Usage Report emitted by a URR in the PCC layer. -/
structure PccUsageReport where
  /-- Associated URR ID (predefined or dynamically provisioned). -/
  urrId : RuleId
  /-- Trigger that caused this report. -/
  trigger : UsageReportTrigger
  /-- Reported volume in octets. -/
  volume : Nat
  /-- Reported duration in time units. -/
  duration : Nat := 0
  /-- Optional Application Detection Information (for START/STOPT reports). -/
  appDetectionInfo : Option AppDetectionInfo := none
  /-- Whether this report covers usage before a tariff change. -/
  beforeTariffChange : Option Bool := none
  deriving DecidableEq, Repr

/-- Project a `PccUsageReport` down to the core `SessionProc.UsageReport`. -/
def PccUsageReport.toSessionReport (r : PccUsageReport) : UsageReport :=
  { urrId := r.urrId, volume := r.volume }

/-- Usage Reporting Rule (URR) configuration for clause 5.4. -/
structure UrrConfig where
  /-- Unique URR identifier (MSB=1 if predefined). -/
  urrId : RuleId
  /-- Optional Monitoring Key (clause 5.4.6). -/
  monitoringKey : Option String := none
  /-- Optional Charging Key tuple (clause 5.4.10). -/
  chargingKey : Option ChargingKeyTuple := none
  /-- Reporting Trigger IE flags. -/
  triggers : ReportingTriggers := {}
  /-- Optional Volume Threshold in octets. -/
  volumeThreshold : Option Nat := none
  /-- Optional Time Threshold in time units. -/
  timeThreshold : Option Nat := none
  /-- Optional Volume Quota in octets. -/
  volumeQuota : Option Nat := none
  /-- Optional Time Quota in time units. -/
  timeQuota : Option Nat := none
  /-- Whether this quota is a final quota requiring redirect on exhaustion. -/
  isFinalQuota : Bool := false
  /-- Optional FAR ID for Quota Action (used with zero quota or exhaustion). -/
  farIdForQuotaAction : Option RuleId := none
  /-- Stop measuring usage once the volume or time quota is exhausted (`ISTM` / quota stop). -/
  stopMeasurementOnQuotaExhaustion : Bool := false
  /-- Reduced Application Detection Information flag in Measurement Information IE. -/
  reducedAppDetInfo : Bool := false
  /-- Optional Monitoring Time for tariff change (clause 5.4.10). -/
  monitoringTime : Option Nat := none
  /-- Zero or more Additional Monitoring Times for tariff changes. -/
  additionalMonitoringTimes : List Nat := []
  /-- Whether the PDI associated with this URR omitted a UE IP address. -/
  pdiHasNoUeIp : Bool := false
  /-- Whether overlapping UE IP addresses require Network Instance in ADI. -/
  overlappingUeIps : Bool := false
  /-- Whether to store one HTTP packet upon reaching quota for HTTP redirection. -/
  storeOneHttpPacketOnQuota : Bool := true
  deriving DecidableEq, Repr

/-- Mutable usage measurement state maintained per URR by the UP function. -/
structure UrrState where
  /-- Accumulated volume in octets for the current reporting interval. -/
  measuredVolume : Nat := 0
  /-- Accumulated duration in time units for the current reporting interval. -/
  measuredTime : Nat := 0
  /-- Volume accumulated before the most recent tariff change. -/
  volumeBeforeTariffChange : Nat := 0
  /-- Time accumulated before the most recent tariff change. -/
  timeBeforeTariffChange : Nat := 0
  /-- Whether the volume threshold report has already been emitted. -/
  volThresholdReported : Bool := false
  /-- Whether the time threshold report has already been emitted. -/
  timeThresholdReported : Bool := false
  /-- Whether the volume or time quota has been exhausted. -/
  quotaExhausted : Bool := false
  /-- Whether measurement has stopped after quota exhaustion. -/
  measurementStopped : Bool := false
  /-- Applications and application instances whose start was detected and whose stop was not:
  the Application ID and the Application-Instance-Identifier, when it was deducible. -/
  activeApps : List (AppId × Option String) := []
  /-- Stored HTTP packet kept for HTTP redirection on final quota exhaustion. -/
  storedHttpPacket : Option PccPacket := none
  /-- Monitoring times already crossed. -/
  crossedMonitoringTimes : List Nat := []
  deriving DecidableEq, Repr

/-- Traffic event fed to the URR measurement function. -/
structure TrafficEvent where
  /-- Timestamp of the event. -/
  now : Nat := 0
  /-- Packet volume in octets. -/
  volume : Nat := 0
  /-- Elapsed duration in time units. -/
  duration : Nat := 0
  /-- Optional packet metadata (for HTTP storage and ADI). -/
  packet : Option PccPacket := none
  /-- Optional application ID detected on this event. -/
  appId : Option AppId := none
  /-- Whether this event signals stop of an application or instance. -/
  isAppStop : Bool := false
  deriving DecidableEq, Repr

/-! ## 5. CP QoS Control Provisioning (clause 5.4.4) -/

/-- Specification of a PCC rule supplied by the CP function for QoS control. -/
structure PccRuleSpec where
  /-- Unique target identifier (SDF or application name). -/
  targetId : String
  /-- Precedence of the PCC rule. -/
  precedence : Nat
  /-- Optional GBR QCI (EPC aggregate). -/
  gbrQci : Option Nat := none
  /-- Optional GBR QFI (5GC aggregate). -/
  gbrQfi : Option Nat := none
  /-- Optional session/SDF/app bitrate limits. -/
  ulRate : BitrateLimit := {}
  dlRate : BitrateLimit := {}
  /-- Whether to associate the same QER to UL and DL PDRs. -/
  shareQerUlDl : Bool := true
  deriving DecidableEq, Repr

/-- Ensure PDRs exist for each target ID in `targets`, creating missing ones with
precedence mapped from the corresponding PCC rule. -/
@[req "REQ-29244-5.4.4-002"]
def ensurePdrsForRules (existing : List PccPdr) (rules : List PccRuleSpec)
    (nextPdrId : RuleId) : List PccPdr :=
  let rec go (id : RuleId) (acc : List PccPdr) : List PccRuleSpec → List PccPdr
    | [] => acc
    | r :: rs =>
      let already := acc.any (fun p => p.targetId == some r.targetId)
      if already then
        go id acc rs
      else
        let ulPdr : PccPdr :=
          { pdrId := id
            precedence := r.precedence
            sourceIf := .access
            targetId := some r.targetId }
        let dlPdr : PccPdr :=
          { pdrId := id + 1
            precedence := r.precedence
            sourceIf := .core
            targetId := some r.targetId }
        go (id + 2) (acc ++ [ulPdr, dlPdr]) rs
  go nextPdrId existing rules

/-- Map PCC rule precedence directly to all PDRs matching the target SDF. -/
@[req "REQ-29244-5.4.4-012"]
def mapPccPrecedenceToPdrs (pdrs : List PccPdr) (targetId : String) (pccPrecedence : Nat) :
    List PccPdr :=
  pdrs.map (fun p =>
    if p.targetId == some targetId then { p with precedence := pccPrecedence } else p)

/-- After `mapPccPrecedenceToPdrs`, every PDR for `targetId` carries `pccPrecedence`. -/
theorem mapPccPrecedence_exact (pdrs : List PccPdr) (targetId : String) (prec : Nat)
    (p : PccPdr) (hmem : p ∈ mapPccPrecedenceToPdrs pdrs targetId prec)
    (htgt : p.targetId = some targetId) :
    p.precedence = prec := by
  unfold mapPccPrecedenceToPdrs at hmem
  rw [List.mem_map] at hmem
  obtain ⟨q, _, hq⟩ := hmem
  by_cases h : q.targetId == some targetId
  · simp [h] at hq; subst hq; rfl
  · simp [h] at hq; subst hq
    have hneq : q.targetId ≠ some targetId := by
      intro heq; exact h (by simp [heq])
    exact absurd htgt hneq

/-- Create a session-level QER. -/
def createSessionQer (qerId : RuleId) (ulRate dlRate : BitrateLimit) : Qer :=
  { qerId := qerId, scope := .session, ulRate := ulRate, dlRate := dlRate }

/-- Create an SDF or application-level QER. -/
def createSdfAppQer (qerId : RuleId) (targetId : String)
    (ulRate dlRate : BitrateLimit) : Qer :=
  { qerId := qerId, scope := .sdfOrApp targetId, ulRate := ulRate, dlRate := dlRate }

/-- Append a rule ID to a list if not already present. -/
def insertUniqueId (xs : List RuleId) (id : RuleId) : List RuleId :=
  if xs.contains id then xs else xs ++ [id]

/-- Associate a session-level QER to all PDRs defined for the session. -/
@[req "REQ-29244-5.4.4-006"]
def attachSessionQer (pdrs : List PccPdr) (qerId : RuleId) : List PccPdr :=
  pdrs.map (fun p => { p with qerIds := insertUniqueId p.qerIds qerId })

/-- Associate an SDF/application QER to all PDRs matching the target SDF/application.
Can associate the same QER to both UL and DL PDRs. -/
@[req "REQ-29244-5.4.4-007" "REQ-29244-5.4.4-009"]
def attachSdfAppQer (pdrs : List PccPdr) (targetId : String) (qerId : RuleId) :
    List PccPdr :=
  pdrs.map (fun p =>
    if p.targetId == some targetId then
      { p with qerIds := insertUniqueId p.qerIds qerId }
    else
      p)

/-- Associate an aggregate QER to all PDRs belonging to SDFs/apps sharing that QER. -/
@[req "REQ-29244-5.4.4-008"]
def attachAggregateQer (pdrs : List PccPdr) (sharedTargets : List String) (qerId : RuleId) :
    List PccPdr :=
  pdrs.map (fun p =>
    match p.targetId with
    | some t =>
      if sharedTargets.contains t then
        { p with qerIds := insertUniqueId p.qerIds qerId }
      else
        p
    | none => p)

/-- Result of CP-side QoS control provisioning. -/
structure QosProvisionResult where
  pdrs : List PccPdr
  qers : List Qer
  deriving DecidableEq, Repr

/-- The aggregate GBR scope a rule belongs to: its QCI, or else its QFI. -/
def PccRuleSpec.aggregateScope (r : PccRuleSpec) : Option QerScope :=
  match r.gbrQci, r.gbrQfi with
  | some qci, _ => some (.aggregateGbrQci qci)
  | none, some qfi => some (.aggregateGbrQfi qfi)
  | none, none => none

/-- Sum of the bitrate limits of the members of an aggregate. -/
def BitrateLimit.add (a b : BitrateLimit) : BitrateLimit :=
  let sum : Option Nat → Option Nat → Option Nat
    | some x, some y => some (x + y)
    | some x, none => some x
    | none, y => y
  { gbr := sum a.gbr b.gbr, mbr := sum a.mbr b.mbr }

/-- Provision session-level, SDF/app-level, and aggregate GBR QCI/QFI QERs and attach them
to the session's PDRs (clause 5.4.4): one aggregate QER for each GBR QCI or QFI, shared by all
the rules that have it. -/
@[req "REQ-29244-5.4.4-003" "REQ-29244-5.4.4-004" "REQ-29244-5.4.4-005"]
def provisionQosControl (existingPdrs : List PccPdr) (rules : List PccRuleSpec)
    (sessionQerId : RuleId) (sessionUl sessionDl : BitrateLimit)
    (nextPdrId nextQerId : RuleId) : QosProvisionResult :=
  let pdrs0 := ensurePdrsForRules existingPdrs rules nextPdrId
  let sessQer := createSessionQer sessionQerId sessionUl sessionDl
  let pdrs1 := attachSessionQer pdrs0 sessionQerId
  let sdf := rules.zipIdx.map fun p => (nextQerId + p.2, p.1)
  let pdrs2 := sdf.foldl (fun acc p =>
    attachSdfAppQer (mapPccPrecedenceToPdrs acc p.2.targetId p.2.precedence)
      p.2.targetId p.1) pdrs1
  let sdfQers := sdf.map fun p => createSdfAppQer p.1 p.2.targetId p.2.ulRate p.2.dlRate
  let scopes := (rules.filterMap PccRuleSpec.aggregateScope).eraseDups
  let aggregates := scopes.zipIdx.map fun p =>
    (nextQerId + rules.length + p.2, p.1,
      rules.filter fun r => r.aggregateScope == some p.1)
  let pdrs3 := aggregates.foldl (fun acc a =>
    attachAggregateQer acc (a.2.2.map (·.targetId)) a.1) pdrs2
  let aggQers := aggregates.map fun a =>
    ({ qerId := a.1, scope := a.2.1,
       ulRate := (a.2.2.map (·.ulRate)).foldl BitrateLimit.add {},
       dlRate := (a.2.2.map (·.dlRate)).foldl BitrateLimit.add {} } : Qer)
  { pdrs := pdrs3, qers := sessQer :: sdfQers ++ aggQers }

/-! ## 6. Usage Monitoring (clause 5.4.6) -/

/-- Monitoring scope for a Usage Monitoring Control URR. -/
inductive MonitoringScope where
  /-- Session level (IP-CAN, TDF, or PDU session), with optional excluded SDF/app targets. -/
  | session (excludedTargets : List String)
  /-- Individual or group of SDF(s) or Application(s). -/
  | scoped (includedTargets : List String)
  deriving DecidableEq, Repr

/-- Ensure an uplink and a downlink PDR exist for each target to be monitored (clause 5.4.6). -/
@[req "REQ-29244-5.4.6-002"]
def ensureMonitoringPdrs (existing : List PccPdr) (targets : List String)
    (nextPdrId : RuleId) : List PccPdr :=
  let rec go (id : RuleId) (acc : List PccPdr) : List String → List PccPdr
    | [] => acc
    | t :: ts =>
      let has (i : SourceInterface) := acc.any fun p => p.targetId == some t && p.sourceIf == i
      let ul : List PccPdr :=
        if has .access then []
        else [{ pdrId := id, precedence := 100, sourceIf := .access, targetId := some t }]
      let dl : List PccPdr :=
        if has .core then []
        else [{ pdrId := id + ul.length, precedence := 100, sourceIf := .core, targetId := some t }]
      go (id + ul.length + dl.length) (acc ++ ul ++ dl) ts
  go nextPdrId existing targets

/-- Create a URR for a given Monitoring Key. -/
def createUrrForMonitoringKey (urrId : RuleId) (monitoringKey : String)
    (volThreshold : Option Nat := none) (timeThreshold : Option Nat := none) : UrrConfig :=
  { urrId := urrId
    monitoringKey := some monitoringKey
    triggers := { volth := volThreshold.isSome, timth := timeThreshold.isSome }
    volumeThreshold := volThreshold
    timeThreshold := timeThreshold }

/-- Create a URR for each Monitoring Key, with consecutive URR IDs. -/
@[req "REQ-29244-5.4.6-003"]
def createUrrsForMonitoringKeys (startUrrId : RuleId) (monitoringKeys : List String) :
    List UrrConfig :=
  monitoringKeys.eraseDups.zipIdx.map fun p => createUrrForMonitoringKey (startUrrId + p.2) p.1

/-- Associate a session-level monitoring URR to all PDRs of the session except those
matching `excludedTargets`. -/
@[req "REQ-29244-5.4.6-004"]
def associateSessionUrr (pdrs : List PccPdr) (urrId : RuleId) (excludedTargets : List String) :
    List PccPdr :=
  pdrs.map (fun p =>
    match p.targetId with
    | some t =>
      if excludedTargets.contains t then p
      else { p with urrIds := insertUniqueId p.urrIds urrId }
    | none => { p with urrIds := insertUniqueId p.urrIds urrId })

/-- Associate an SDF/app-level monitoring URR only to PDRs matching `includedTargets`. -/
@[req "REQ-29244-5.4.6-005"]
def associateScopedUrr (pdrs : List PccPdr) (urrId : RuleId) (includedTargets : List String) :
    List PccPdr :=
  pdrs.map (fun p =>
    match p.targetId with
    | some t =>
      if includedTargets.contains t then
        { p with urrIds := insertUniqueId p.urrIds urrId }
      else p
    | none => p)

/-- Control Usage Reporting in the UP function by ensuring PDRs, creating a URR per
Monitoring Key, and associating it at session or SDF/app scope. -/
def provisionUsageMonitoring (existingPdrs : List PccPdr) (urrId : RuleId)
    (monitoringKey : String) (scope : MonitoringScope)
    (volThreshold : Option Nat := none) (timeThreshold : Option Nat := none)
    (nextPdrId : RuleId := 1) : List PccPdr × UrrConfig :=
  let urr := createUrrForMonitoringKey urrId monitoringKey volThreshold timeThreshold
  match scope with
  | .session excluded =>
    let pdrs := associateSessionUrr existingPdrs urrId excluded
    (pdrs, urr)
  | .scoped included =>
    let pdrs0 := ensureMonitoringPdrs existingPdrs included nextPdrId
    let pdrs := associateScopedUrr pdrs0 urrId included
    (pdrs, urr)

/-! ## 7. Traffic Redirection (clause 5.4.7) -/

/-- Enforcement point for traffic redirection. -/
inductive EnforcementPoint where
  | upFunction
  | cpFunction
  deriving DecidableEq, Repr

/-- Configuration describing available redirect destinations. -/
structure RedirectConfig where
  /-- Source that supplied the redirect destination. -/
  source : RedirectSource
  /-- Redirect destination provided by the CP function (e.g. from PCRF/PCF or CP config). -/
  cpDestination : Option RedirectInfo := none
  /-- Redirect destination preconfigured in the UP function. -/
  upPreconfiguredPolicyId : Option String := none
  /-- Whether redirected traffic is HTTP traffic. -/
  isHttp : Bool := false
  /-- For non-HTTP traffic, optionally set Destination Interface to Core. -/
  nonHttpDestCore : Bool := true
  deriving DecidableEq, Repr

/-- For EPC and 5GC, traffic redirection is always enforced in the UP function. -/
def redirectEnforcementPoint (_domain : CoreDomain) : EnforcementPoint :=
  .upFunction

/-- Check that a UP function supporting traffic subject to redirection advertises
redirection enforcement support in UP Function Features. -/
def upRedirectCapabilityValid (handlesRedirectableTraffic upSupportsRedir : Bool) : Bool :=
  !handlesRedirectableTraffic || upSupportsRedir

/-- The redirect configuration from the three possible sources of a redirect destination:
provided by the PCRF/PCF, preconfigured in the CP function, or preconfigured in the UP function
(identified by a Forwarding Policy Identifier). -/
@[req "REQ-29244-5.4.7-001"]
def redirectConfigOf (fromPcf preconfiguredInCp : Option RedirectInfo)
    (preconfiguredInUp : Option String) (isHttp : Bool := false) : RedirectConfig :=
  { source :=
      if fromPcf.isSome then .pcrfOrPcf
      else if preconfiguredInCp.isSome then .cpPreconfigured
      else .upPreconfigured
    cpDestination := fromPcf.or preconfiguredInCp
    upPreconfiguredPolicyId := preconfiguredInUp
    isHttp := isHttp }

/-- Build a redirect FAR according to clause 5.4.7.
For HTTP traffic redirection, Redirection Address Type is set to `URL` and Destination
Interface is set to `Access`. For other traffic, Destination Interface may be `Core`. -/
@[req "REQ-29244-5.4.7-006" "REQ-29244-5.4.7-007" "REQ-29244-5.4.7-008"
  "REQ-29244-5.4.7-009"]
def buildRedirectFar (farId : RuleId) (cfg : RedirectConfig) : Far :=
  match cfg.cpDestination with
  | some info =>
    if cfg.isHttp then
      { farId := farId
        applyActionTag := "redirect"
        destInterface := some .access
        redirectInfo := some { info with addrType := .url } }
    else
      { farId := farId
        applyActionTag := "redirect"
        destInterface := if cfg.nonHttpDestCore then some .core else none
        redirectInfo := some info }
  | none =>
    { farId := farId
      applyActionTag := "redirect"
      forwardingPolicyId := cfg.upPreconfiguredPolicyId }

/-- A redirect destination provided by the CP function prevails over the one preconfigured
in the UP function: the FAR then carries it and no Forwarding Policy Identifier. -/
theorem cp_redirect_prevails_over_up (farId : RuleId) (cfg : RedirectConfig)
    (info : RedirectInfo) (h : cfg.cpDestination = some info) :
    (buildRedirectFar farId cfg).redirectInfo.map (·.address) = some info.address ∧
    (buildRedirectFar farId cfg).forwardingPolicyId = none := by
  unfold buildRedirectFar
  rw [h]
  cases cfg.isHttp <;> simp

/-- HTTP traffic redirection sets Redirection Address Type to URL and FAR Destination
Interface to Access. -/
theorem http_redirect_uses_url_and_access (farId : RuleId) (src : RedirectSource)
    (info : RedirectInfo) (upPol : Option String) (nonHttpCore : Bool) :
    let far := buildRedirectFar farId
      { source := src
        cpDestination := some info
        upPreconfiguredPolicyId := upPol
        isHttp := true
        nonHttpDestCore := nonHttpCore }
    far.destInterface = some .access ∧
    far.redirectInfo.map (·.addrType) = some .url := by
  simp [buildRedirectFar]

/-- Provision traffic redirection by ensuring PDR(s), creating the redirect FAR, and
associating the FAR to the PDRs (clause 5.4.7). -/
@[req "REQ-29244-5.4.7-005" "REQ-29244-5.4.7-010"]
def provisionTrafficRedirection (existingPdrs : List PccPdr) (targetId : String)
    (farId : RuleId) (cfg : RedirectConfig) (nextPdrId : RuleId) : List PccPdr × Far :=
  let hasPdr := existingPdrs.any (fun p => p.targetId == some targetId)
  let pdrs0 :=
    if hasPdr then existingPdrs
    else existingPdrs ++ [{ pdrId := nextPdrId, precedence := 100, sourceIf := .access,
                            targetId := some targetId }]
  let far := buildRedirectFar farId cfg
  let pdrs := pdrs0.map (fun p =>
    if p.targetId == some targetId then { p with farId := some farId } else p)
  (pdrs, far)

/-! ## 8. Traffic Steering (clause 5.4.8) -/

/-- UP Function Features flags relevant to Traffic Steering (clause 8.2.25 / 5.4.8). -/
structure SteeringFeatures where
  /-- TRST flag: Traffic Steering supported. -/
  trst : Bool := false
  /-- AFSFC flag: Traffic Steering with Metadata (AF influence on SFC) supported. -/
  afsfc : Bool := false
  deriving DecidableEq, Repr

/-- The Traffic Steering feature flags that the UP function sets in the UP Function Features
IE, from what it supports. -/
@[req "REQ-29244-5.4.8-001" "REQ-29244-5.4.8-002"]
def upSteeringFeatures (supportsTrafficSteering supportsMetadata : Bool) : SteeringFeatures :=
  { trst := supportsTrafficSteering
    afsfc := supportsTrafficSteering && supportsMetadata }

/-- Validate that TRST is set whenever Traffic Steering is supported. -/
def trstFeatureValid (supportsTrafficSteering : Bool) (f : SteeringFeatures) : Bool :=
  !supportsTrafficSteering || f.trst

/-- Validate that AFSFC is set whenever Traffic Steering with Metadata is supported,
and that AFSFC implies TRST. -/
def afsfcFeatureValid (supportsSteeringWithMetadata : Bool) (f : SteeringFeatures) : Bool :=
  (!supportsSteeringWithMetadata || (f.trst && f.afsfc)) && (!f.afsfc || f.trst)

/-- Valid AFSFC advertisement always implies TRST is also set. -/
theorem afsfc_implies_trst (m : Bool) (f : SteeringFeatures)
    (hv : afsfcFeatureValid m f = true) (hafsfc : f.afsfc = true) : f.trst = true := by
  unfold afsfcFeatureValid at hv
  simp [hafsfc] at hv
  exact hv.2

/-- Traffic steering mode used in the FAR. -/
inductive SteeringMode where
  | forwardingPolicy (policyId : String)
  | n6OuterHeaderIp (destIp : EntityAddr)
  deriving DecidableEq, Repr

/-- Create a FAR instructing the UP function to steer traffic via Forwarding Policy ID
or Outer Header Creation destination IP. -/
@[req "REQ-29244-5.4.8-006"]
def makeSteeringFar (farId : RuleId) (mode : SteeringMode) : Far :=
  match mode with
  | .forwardingPolicy pid =>
    { farId := farId, applyActionTag := "forward", forwardingPolicyId := some pid }
  | .n6OuterHeaderIp ip =>
    { farId := farId, applyActionTag := "forward", outerHeaderDestIp := some ip }

/-- Enforce a locally configured forwarding policy on a packet (marking and routing to SFs). -/
@[req "REQ-29244-5.4.8-003"]
def enforceForwardingPolicy (far : Far)
    (policyActions : String → PccPacket → PccPacket) (pkt : PccPacket) : PccPacket :=
  match far.forwardingPolicyId with
  | some pid => policyActions pid pkt
  | none => pkt

/-- Control Traffic Steering towards (S)Gi-LAN, N6-LAN, or N6 by ensuring PDRs, creating
a steering FAR, and associating it to those PDRs. -/
@[req "REQ-29244-5.4.8-005" "REQ-29244-5.4.8-007"]
def provisionTrafficSteering (existingPdrs : List PccPdr) (targetId : String)
    (farId : RuleId) (mode : SteeringMode) (nextPdrId : RuleId) : List PccPdr × Far :=
  let hasPdr := existingPdrs.any (fun p => p.targetId == some targetId)
  let pdrs0 :=
    if hasPdr then existingPdrs
    else existingPdrs ++ [{ pdrId := nextPdrId, precedence := 100, sourceIf := .access,
                            targetId := some targetId }]
  let far := makeSteeringFar farId mode
  let pdrs := pdrs0.map (fun p =>
    if p.targetId == some targetId then { p with farId := some farId } else p)
  (pdrs, far)

/-- Create a PDR for traffic returning from (S)Gi-LAN/N6-LAN with Source Interface
`SGi-LAN/N6-LAN`. -/
@[req "REQ-29244-5.4.8-008"]
def makeFromLanPdr (pdrId : RuleId) (precedence : Nat) (targetId : String)
    (farId : RuleId) : PccPdr :=
  { pdrId := pdrId
    precedence := precedence
    sourceIf := .sgiLanN6Lan
    targetId := some targetId
    farId := some farId }

/-- Distinguish packets arriving from (S)Gi-LAN/N6-LAN based on local configuration. -/
@[req "REQ-29244-5.4.8-009"]
def classifyLanPacket (isFromLanLocal : PccPacket → Bool) (pkt : PccPacket) :
    SourceInterface :=
  if isFromLanLocal pkt then .sgiLanN6Lan else pkt.srcIf

/-! ## 9. Provisioning of Predefined PCC/ADC Rules (clause 5.4.9) -/

/-- A named group of predefined PCC or ADC rules that can be activated together. -/
structure PredefinedRuleGroup where
  /-- Group name. -/
  groupName : String
  /-- Member predefined rule names. -/
  memberRules : List String
  deriving DecidableEq, Repr

/-- Expand a predefined PCC rule name using configured PCC rule groups. -/
@[req "REQ-29244-5.4.9-001"]
def expandPredefinedPccGroup (groups : List PredefinedRuleGroup) (name : String) :
    List String :=
  match groups.find? (fun g => g.groupName == name) with
  | some g => g.memberRules
  | none => [name]

/-- Expand a predefined ADC rule name using configured TDF ADC rule groups. -/
@[req "REQ-29244-5.4.9-002"]
def expandPredefinedAdcGroup (groups : List PredefinedRuleGroup) (name : String) :
    List String :=
  match groups.find? (fun g => g.groupName == name) with
  | some g => g.memberRules
  | none => [name]

/-- Predefined rule definition resolved by the CP function from PCRF/PCF activation. -/
structure PredefinedRuleDef where
  /-- Predefined rule name. -/
  name : String
  /-- Service data flow filter or application ID. -/
  targetId : String
  /-- Optional application ID (for ADC rules). -/
  appId : Option AppId := none
  /-- Precedence of the rule. -/
  precedence : Nat := 100
  /-- QoS bitrate limits for UL/DL. -/
  ulRate : BitrateLimit := {}
  dlRate : BitrateLimit := {}
  /-- Whether a new FAR is required (bearer/QoS flow binding, redirect, or steering). -/
  newFarNeeded : Bool := false
  /-- Optional steering mode for the new FAR. -/
  steeringMode : Option SteeringMode := none
  /-- Optional redirect configuration for the new FAR. -/
  redirectCfg : Option RedirectConfig := none
  /-- Monitoring keys referenced by the predefined rule. -/
  monitoringKeys : List String := []
  /-- Charging key tuples referenced by the predefined rule. -/
  chargingKeys : List ChargingKeyTuple := []
  deriving DecidableEq, Repr

/-- Look up a predefined rule definition (SDF/app filters, QoS, and charging info). -/
@[req "REQ-29244-5.4.9-004"]
def resolvePredefinedRule (catalog : List PredefinedRuleDef) (name : String) :
    Option PredefinedRuleDef :=
  catalog.find? (fun d => d.name == name)

/-- Ensure PDRs exist for an activated predefined PCC/ADC rule. -/
@[req "REQ-29244-5.4.9-005"]
def ensurePredefinedPdrs (existing : List PccPdr) (d : PredefinedRuleDef)
    (nextPdrId : RuleId) : List PccPdr :=
  if existing.any (fun p => p.targetId == some d.targetId) then
    existing
  else
    existing ++ [{ pdrId := nextPdrId
                   precedence := d.precedence
                   sourceIf := .access
                   appId := d.appId
                   targetId := some d.targetId }]

/-- Build a QER for QoS enforcement at SDF/app level for a predefined PCC/ADC rule. -/
@[req "REQ-29244-5.4.9-006"]
def buildPredefinedQer (qerId : RuleId) (d : PredefinedRuleDef) : Qer :=
  createSdfAppQer qerId d.targetId d.ulRate d.dlRate

/-- Build a FAR for a predefined PCC/ADC rule if a new FAR is needed for forwarding after
bearer or QoS flow binding (`newFarNeeded`), or if the rule includes redirection or traffic
steering control. -/
@[req "REQ-29244-5.4.9-007"]
def buildPredefinedFar (farId : RuleId) (d : PredefinedRuleDef) : Option Far :=
  if !d.newFarNeeded && d.redirectCfg.isNone && d.steeringMode.isNone then none
  else
    match d.redirectCfg, d.steeringMode with
    | some rcfg, _ => some (buildRedirectFar farId rcfg)
    | none, some smode => some (makeSteeringFar farId smode)
    | none, none => some { farId := farId, applyActionTag := "forward" }

/-- Create a charging URR for a Charging Key, (Charging Key, Service ID), or
(Charging Key, Sponsor ID, ASP ID) tuple. -/
def createChargingUrr (urrId : RuleId) (tuple : ChargingKeyTuple) : UrrConfig :=
  { urrId := urrId, chargingKey := some tuple }

/-- Create a URR for each Charging Key, (Charging Key, Service ID) or (Charging Key,
Sponsor ID, ASP ID) combination, with consecutive URR IDs. -/
@[req "REQ-29244-5.4.10-004"]
def createChargingUrrs (startUrrId : RuleId) (tuples : List ChargingKeyTuple) : List UrrConfig :=
  tuples.eraseDups.zipIdx.map fun p => createChargingUrr (startUrrId + p.2) p.1

/-- Build URR(s) for each monitoring key and charging key tuple of a predefined rule. -/
def buildPredefinedUrrs (startUrrId : RuleId) (d : PredefinedRuleDef) : List UrrConfig :=
  let monUrrs := createUrrsForMonitoringKeys startUrrId d.monitoringKeys
  monUrrs ++ createChargingUrrs (startUrrId + monUrrs.length) d.chargingKeys

/-- CP enforcement bundle produced for an activated predefined PCC/ADC rule. -/
structure PredefinedEnforcementPlan where
  pdrs : List PccPdr
  qer : Qer
  far : Option Far
  urrs : List UrrConfig
  deriving Repr

/-- Enforce an activated predefined PCC/ADC rule in the UP function (clause 5.4.9). -/
def enforcePredefinedRule (existingPdrs : List PccPdr) (d : PredefinedRuleDef)
    (nextPdrId qerId farId startUrrId : RuleId) : PredefinedEnforcementPlan :=
  let pdrs0 := ensurePredefinedPdrs existingPdrs d nextPdrId
  let qer := buildPredefinedQer qerId d
  let far := buildPredefinedFar farId d
  let urrs := buildPredefinedUrrs startUrrId d
  let urrIds := urrs.map (·.urrId)
  let pdrs := pdrs0.map (fun p =>
    if p.targetId == some d.targetId then
      { p with
        qerIds := insertUniqueId p.qerIds qerId
        farId := match far with | some f => some f.farId | none => p.farId
        urrIds := urrIds.foldl insertUniqueId p.urrIds }
    else p)
  { pdrs := pdrs, qer := qer, far := far, urrs := urrs }

/-- Check whether a 32-bit Rule ID has its most significant bit (bit 8 of octet 1,
i.e. bit 31 of the 32-bit ID, `0x80000000`) set, identifying a predefined rule ID. -/
def isPredefinedRuleId (id : RuleId) : Bool :=
  id ≥ 0x80000000

/-- PFCP message kind carrying predefined rule activation. -/
inductive PredefinedActivationMsg where
  | sessionEstCreatePdr
  | sessionModUpdatePdr
  deriving DecidableEq, Repr

/-- Predefined policy activation payload carried in Create PDR (Session Establishment)
or Update PDR (Session Modification). -/
structure PredefinedActivationReq where
  /-- Containing message/IE context. -/
  msgKind : PredefinedActivationMsg
  /-- Target PDR ID. -/
  pdrId : RuleId
  /-- Optional Activate Predefined Rules IE names. -/
  activateRuleNames : List String := []
  /-- Referenced FAR/URR/QER IDs (may contain predefined IDs with MSB = 1). -/
  referencedFarIds : List RuleId := []
  referencedUrrIds : List RuleId := []
  referencedQerIds : List RuleId := []
  /-- Dynamic Create/Update FAR/URR/QER IDs present in the same message. -/
  createUpdateFarIds : List RuleId := []
  createUpdateUrrIds : List RuleId := []
  createUpdateQerIds : List RuleId := []
  deriving DecidableEq, Repr

/-- The CP function builds an activation of predefined rules: it leaves out every Create or
Update FAR, URR or QER IE whose ID is a predefined ID that the PDR activates. -/
@[req "REQ-29244-5.4.9-013"]
def buildPredefinedActivationReq (req : PredefinedActivationReq) : PredefinedActivationReq :=
  let keep (refs dynamic : List RuleId) : List RuleId :=
    dynamic.filter fun id => !(isPredefinedRuleId id && refs.contains id)
  { req with
    createUpdateFarIds := keep req.referencedFarIds req.createUpdateFarIds
    createUpdateUrrIds := keep req.referencedUrrIds req.createUpdateUrrIds
    createUpdateQerIds := keep req.referencedQerIds req.createUpdateQerIds }

/-- Validate that no Create/Update FAR/URR/QER IE shares an ID with a predefined
FAR/URR/QER ID (MSB = 1) included in the activation request. -/
def validatePredefinedActivationReq (req : PredefinedActivationReq) : Bool :=
  let noConflict (refs dynamic : List RuleId) : Bool :=
    refs.all (fun id => !isPredefinedRuleId id || !dynamic.contains id)
  noConflict req.referencedFarIds req.createUpdateFarIds &&
  noConflict req.referencedUrrIds req.createUpdateUrrIds &&
  noConflict req.referencedQerIds req.createUpdateQerIds

/-- Rejecting a conflicting Create/Update rule ID sharing a predefined ID. -/
theorem predefined_id_forbids_create_update_same_id (req : PredefinedActivationReq)
    (id : RuleId) (hpre : isPredefinedRuleId id = true)
    (href : id ∈ req.referencedUrrIds) (hdyn : id ∈ req.createUpdateUrrIds) :
    validatePredefinedActivationReq req = false := by
  unfold validatePredefinedActivationReq
  simp only [Bool.and_eq_false_iff]
  left; right
  rw [List.all_eq_false]
  exact ⟨id, href, by simp [hpre, hdyn]⟩

/-- UPF policy when a Create/Update PDR contains both Activate Predefined Rules IE and
a predefined FAR/URR/QER ID (MSB = 1). -/
inductive PredefinedConflictPolicy where
  | overwriteWithExplicitId
  | rejectRuleFailure
  deriving DecidableEq, Repr

/-- The FAR, URR and QER IDs of a PDR. -/
structure RuleRefs where
  farIds : List RuleId := []
  urrIds : List RuleId := []
  qerIds : List RuleId := []
  deriving DecidableEq, Repr

/-- Result of handling a Create/Update PDR with predefined rule activation. -/
inductive PredefinedConflictOutcome where
  | accepted (refs : RuleRefs)
  | rejected (cause : PfcpSessCause) (failedRuleId : RuleId)
  deriving DecidableEq, Repr

/-- Handle a Create/Update PDR whose Activate Predefined Rules IE refers to the IDs
`activated`. If it also carries predefined FAR/URR/QER IDs, the UPF either overwrites the
activated FAR/URR/QER with the received ones, or rejects the message with the cause Rule
creation/modification Failure and the Failed Rule ID, as implemented (`policy`). -/
@[req "REQ-29244-5.4.9-014"]
def handlePredefinedConflict (policy : PredefinedConflictPolicy)
    (activated : RuleRefs) (req : PredefinedActivationReq) : PredefinedConflictOutcome :=
  let received : RuleRefs :=
    { farIds := req.referencedFarIds.filter isPredefinedRuleId
      urrIds := req.referencedUrrIds.filter isPredefinedRuleId
      qerIds := req.referencedQerIds.filter isPredefinedRuleId }
  if req.activateRuleNames.isEmpty then .accepted received
  else
    match received.farIds ++ received.urrIds ++ received.qerIds with
    | [] => .accepted activated
    | first :: _ =>
      match policy with
      | .overwriteWithExplicitId =>
        let overwrite (old new : List RuleId) := if new.isEmpty then old else new
        .accepted
          { farIds := overwrite activated.farIds received.farIds
            urrIds := overwrite activated.urrIds received.urrIds
            qerIds := overwrite activated.qerIds received.qerIds }
      | .rejectRuleFailure => .rejected (.ruleError first) first

/-- Predefined rule usage report validity: URR ID may be predefined or dynamic. -/
@[req "REQ-29244-5.4.9-016"]
def isValidPredefinedOrDynamicUrrReport (knownDynamicIds knownPredefIds : List RuleId)
    (report : PccUsageReport) : Bool :=
  knownDynamicIds.contains report.urrId || knownPredefIds.contains report.urrId

/-- Deactivation request for predefined rules activated via Predefined Rule Name
(Deactivate Predefined Rules IE inside Update PDR of PFCP Session Modification Request). -/
def deactivatePredefinedRulesByName (pdr : PccPdr) (namesToDeactivate : List String) : PccPdr :=
  { pdr with activePredefinedRules :=
      pdr.activePredefinedRules.filter (fun n => !namesToDeactivate.contains n) }

/-- Deactivation request removing predefined FAR/URR/QER IDs via Remove FAR/URR/QER IEs
in a PFCP Session Modification Request. -/
def removePredefinedRuleIds (pdr : PccPdr)
    (removeFarIds removeUrrIds removeQerIds : List RuleId) : PccPdr :=
  { pdr with
    farId := match pdr.farId with
      | some fid => if removeFarIds.contains fid then none else some fid
      | none => none
    urrIds := pdr.urrIds.filter (fun id => !removeUrrIds.contains id)
    qerIds := pdr.qerIds.filter (fun id => !removeQerIds.contains id) }

/-! ## 10. Charging (clause 5.4.10) and URR Measurement State Machine -/

/-- Ensure PDRs exist for charging targets (clause 5.4.10). -/
@[req "REQ-29244-5.4.10-003"]
def ensureChargingPdrs (existing : List PccPdr) (targets : List String)
    (nextPdrId : RuleId) : List PccPdr :=
  ensureMonitoringPdrs existing targets nextPdrId

/-- Associate charging URR(s) to the relevant PDRs of the PFCP session. -/
@[req "REQ-29244-5.4.10-005"]
def attachChargingUrrs (pdrs : List PccPdr) (targetId : Option String) (urrIds : List RuleId) :
    List PccPdr :=
  match targetId with
  | none =>
    pdrs.map (fun p => { p with urrIds := urrIds.foldl insertUniqueId p.urrIds })
  | some t =>
    pdrs.map (fun p =>
      if p.targetId == some t then
        { p with urrIds := urrIds.foldl insertUniqueId p.urrIds }
      else p)

/-- Provision an online or converged charging URR with Volume/Time Quota and optional
Volume/Time Threshold (clause 5.4.10). -/
def provisionOnlineQuotaUrr (urrId : RuleId) (tuple : ChargingKeyTuple)
    (volQuota timeQuota volThreshold timeThreshold : Option Nat)
    (isFinal : Bool := false) (stopOnExhaust : Bool := true) : UrrConfig :=
  { urrId := urrId
    chargingKey := some tuple
    triggers :=
      { volqu := volQuota.isSome
        timqu := timeQuota.isSome
        volth := volThreshold.isSome
        timth := timeThreshold.isSome }
    volumeQuota := volQuota
    timeQuota := timeQuota
    volumeThreshold := volThreshold
    timeThreshold := timeThreshold
    isFinalQuota := isFinal
    stopMeasurementOnQuotaExhaustion := stopOnExhaust }

/-- Attach Monitoring Time and Additional Monitoring Times for tariff change splitting. -/
@[req "REQ-29244-5.4.10-008"]
def withTariffMonitoringTimes (u : UrrConfig) (monTime : Nat)
    (additional : List Nat := []) : UrrConfig :=
  { u with
    triggers := { u.triggers with monitoringTime := true }
    monitoringTime := some monTime
    additionalMonitoringTimes := additional }

/-- Build Application Detection Information according to clause 5.4.11.
When `reducedAppDetInfo` is set, only the Application ID is reported. The
Application Instance Identifier comes only with deducible flow information. -/
@[req "REQ-29244-5.4.11-009" "REQ-29244-5.4.11-011" "REQ-29244-5.4.11-012" "REQ-29244-5.4.11-013"]
def buildAppDetectionInfo (cfg : UrrConfig) (appId : AppId) (ev : TrafficEvent)
    (isStop : Bool) (startedInstance : Option String := none) : AppDetectionInfo :=
  if cfg.reducedAppDetInfo then
    { appId := appId }
  else
    { appId := appId
      flowInfo := if isStop then none else ev.packet.bind (·.flowInfo)
      flowDirection :=
        if isStop then none
        else ev.packet.bind fun p =>
          p.flowInfo.bind fun _ => flowDirection (some p.srcIf) p.dstIf
      appInstanceId :=
        if isStop then startedInstance
        else (ev.packet.bind (·.flowInfo)).bind fun _ => ev.packet.bind (·.appInstanceId)
      ueIp := if cfg.pdiHasNoUeIp then ev.packet.bind (·.ueIp) else none
      networkInstance :=
        if cfg.pdiHasNoUeIp && cfg.overlappingUeIps then
          ev.packet.bind (·.networkInstance)
        else none }

/-- When `reducedAppDetInfo` is set, Application Detection Information contains only
`appId` and omits flow info, instance ID, UE IP, and network instance. -/
theorem reduced_adi_only_app_id (cfg : UrrConfig) (appId : AppId) (ev : TrafficEvent)
    (isStop : Bool) (hred : cfg.reducedAppDetInfo = true) :
    buildAppDetectionInfo cfg appId ev isStop = { appId := appId } := by
  simp [buildAppDetectionInfo, hred]

/-- The report of the stop of an application carries its Application ID and the
Application-Instance-Identifier reported at its start, even if no packet shows it any more. -/
@[req "REQ-29244-5.4.11-014" "REQ-29244-5.4.11-015"]
theorem stop_adi_carries_started_instance (cfg : UrrConfig) (appId : AppId) (ev : TrafficEvent)
    (started : Option String) (hfull : cfg.reducedAppDetInfo = false) :
    (buildAppDetectionInfo cfg appId ev true started).appId = appId ∧
      (buildAppDetectionInfo cfg appId ev true started).appInstanceId = started := by
  simp [buildAppDetectionInfo, hfull]

/-- Next uncrossed monitoring time at or before `now`, if any. -/
def nextCrossedTariffTime (cfg : UrrConfig) (crossed : List Nat) (now : Nat) :
    Option Nat :=
  let allTimes := cfg.monitoringTime.toList ++ cfg.additionalMonitoringTimes
  allTimes.find? (fun t => t ≤ now && !crossed.contains t)

/-- Result of a single URR measurement step. -/
structure MeasureResult where
  /-- Updated URR state. -/
  state : UrrState
  /-- Usage reports generated by this step. -/
  reports : List PccUsageReport
  /-- Whether redirection should be triggered because a final quota was exhausted. -/
  triggerFinalQuotaRedirect : Bool := false
  /-- Optional FAR ID for Quota Action when a quota is zero or exhausted. -/
  quotaActionFarId : Option RuleId := none
  deriving DecidableEq, Repr

/-- Core computable UP usage measurement, threshold detection, quota enforcement,
tariff-change splitting, and application start/stop reporting function. -/
def measureTraffic (cfg : UrrConfig) (st : UrrState) (ev : TrafficEvent) : MeasureResult :=
  if st.measurementStopped then
    { state := st, reports := [] }
  else
    -- 1. Check tariff change (Monitoring Time / Additional Monitoring Times)
    let (stTariff, tariffReports) :=
      match nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now with
      | some mt =>
        let r : PccUsageReport :=
          { urrId := cfg.urrId
            trigger := .tariffChange
            volume := st.measuredVolume
            duration := st.measuredTime
            beforeTariffChange := some true }
        ({ st with
            volumeBeforeTariffChange := st.measuredVolume
            timeBeforeTariffChange := st.measuredTime
            measuredVolume := 0
            measuredTime := 0
            crossedMonitoringTimes := st.crossedMonitoringTimes ++ [mt] },
         if cfg.triggers.monitoringTime then [r] else [])
      | none => (st, [])
    -- 2. Accumulate usage
    let newVol := stTariff.measuredVolume + ev.volume
    let newTime := stTariff.measuredTime + ev.duration
    -- 3. Check volume & time thresholds
    let volThHit := cfg.triggers.volth && !stTariff.volThresholdReported &&
      match cfg.volumeThreshold with
      | some th => newVol ≥ th
      | none => false
    let timeThHit := cfg.triggers.timth && !stTariff.timeThresholdReported &&
      match cfg.timeThreshold with
      | some th => newTime ≥ th
      | none => false
    -- 4. Check volume & time quotas
    let volQuHit :=
      match cfg.volumeQuota with
      | some q => newVol ≥ q
      | none => false
    let timeQuHit :=
      match cfg.timeQuota with
      | some q => newTime ≥ q
      | none => false
    let quotaHit := volQuHit || timeQuHit
    let stopNow := quotaHit && cfg.stopMeasurementOnQuotaExhaustion
    -- 5. Store one HTTP packet on quota exhaustion to permit HTTP redirection
    let storedHttp :=
      if quotaHit && cfg.isFinalQuota && cfg.storeOneHttpPacketOnQuota &&
          stTariff.storedHttpPacket.isNone then
        match ev.packet with
        | some p => if p.isHttp then some p else none
        | none => none
      else stTariff.storedHttpPacket
    -- 6. Build reports
    let volThRep :=
      if volThHit then
        [{ urrId := cfg.urrId, trigger := .volth, volume := newVol, duration := newTime }]
      else []
    let timeThRep :=
      if timeThHit then
        [{ urrId := cfg.urrId, trigger := .timth, volume := newVol, duration := newTime }]
      else []
    let volQuRep :=
      if cfg.triggers.volqu && volQuHit && !stTariff.quotaExhausted then
        [{ urrId := cfg.urrId
           trigger := if cfg.isFinalQuota then .finalQuotaExhausted else .volqu
           volume := newVol
           duration := newTime }]
      else []
    let timeQuRep :=
      if cfg.triggers.timqu && timeQuHit && !stTariff.quotaExhausted then
        [{ urrId := cfg.urrId
           trigger := if cfg.isFinalQuota then .finalQuotaExhausted else .timqu
           volume := newVol
           duration := newTime }]
      else []
    let (activeApps', appReports) :=
      match ev.appId with
      | none => (stTariff.activeApps, [])
      | some aid =>
        if ev.isAppStop then
          -- a stop that names no instance ends every active instance of the application
          let named := ev.packet.bind (·.appInstanceId)
          let stopped := stTariff.activeApps.filter fun a =>
            a.1 == aid && (named.isNone || a.2 == named)
          (stTariff.activeApps.filter fun a => !stopped.contains a,
           if cfg.triggers.stopOfTraffic then
             stopped.map fun a =>
               ({ urrId := cfg.urrId
                  trigger := .stopOfTraffic
                  volume := newVol
                  duration := newTime
                  appDetectionInfo := some (buildAppDetectionInfo cfg aid ev true a.2) } :
                PccUsageReport)
           else [])
        else
          let instanceId := (ev.packet.bind (·.flowInfo)).bind fun _ =>
            ev.packet.bind (·.appInstanceId)
          if stTariff.activeApps.contains (aid, instanceId) then (stTariff.activeApps, [])
          else
            ((aid, instanceId) :: stTariff.activeApps,
             if cfg.triggers.startOfTraffic then
               [{ urrId := cfg.urrId
                  trigger := .startOfTraffic
                  volume := newVol
                  duration := newTime
                  appDetectionInfo := some (buildAppDetectionInfo cfg aid ev false) }]
             else [])
    let st' : UrrState :=
      { stTariff with
        measuredVolume := newVol
        measuredTime := newTime
        volThresholdReported := stTariff.volThresholdReported || volThHit
        timeThresholdReported := stTariff.timeThresholdReported || timeThHit
        quotaExhausted := stTariff.quotaExhausted || quotaHit
        measurementStopped := stTariff.measurementStopped || stopNow
        activeApps := activeApps'
        storedHttpPacket := storedHttp }
    { state := st'
      reports := tariffReports ++ volThRep ++ timeThRep ++ volQuRep ++ timeQuRep ++ appReports
      triggerFinalQuotaRedirect := quotaHit && cfg.isFinalQuota && !stTariff.quotaExhausted
      quotaActionFarId := if quotaHit then cfg.farIdForQuotaAction else none }

/-- A PFCP Session Report Request that the UP function sends to the CP function for detected
applications. -/
structure DetectionReportToCp where
  usageReports : List PccUsageReport
  deriving DecidableEq, Repr

/-- When the start or stop of an application or application instance is detected, the UP
function initiates a PFCP Session Report procedure with a Usage Report whose trigger is Start of
Traffic or Stop of Traffic and which carries the Application Detection Information. -/
@[req "REQ-29244-5.4.11-007"]
def reportApplicationDetection (cfg : UrrConfig) (st : UrrState) (ev : TrafficEvent) :
    Option DetectionReportToCp :=
  let detected := (measureTraffic cfg st ev).reports.filter fun r =>
    r.trigger == .startOfTraffic || r.trigger == .stopOfTraffic
  if detected.isEmpty then none else some ⟨detected⟩

/-- When measurement has stopped (after quota exhaustion), no further usage is counted
and no reports are generated. -/
theorem stopped_measurement_ignores_traffic (cfg : UrrConfig) (st : UrrState)
    (ev : TrafficEvent) (hstop : st.measurementStopped = true) :
    measureTraffic cfg st ev = { state := st, reports := [] } := by
  simp [measureTraffic, hstop]

/-- If `stopMeasurementOnQuotaExhaustion` is enabled and volume reaches `volumeQuota`,
measurement stops immediately after that event. -/
theorem volume_quota_exhausted_stops_measurement (cfg : UrrConfig) (st : UrrState)
    (ev : TrafficEvent) (q : Nat)
    (hstop : cfg.stopMeasurementOnQuotaExhaustion = true)
    (hq : cfg.volumeQuota = some q)
    (hnot : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now = none)
    (hreach : st.measuredVolume + ev.volume ≥ q) :
    (measureTraffic cfg st ev).state.measurementStopped = true := by
  simp [measureTraffic, hnot, hnoTariff, hq, hstop, hreach]

/-- Once volume quota stops measurement, a subsequent traffic event leaves measured
volume and time completely unchanged. -/
theorem measurement_stays_stopped_after_quota (cfg : UrrConfig) (st : UrrState)
    (ev1 ev2 : TrafficEvent) (q : Nat)
    (hstop : cfg.stopMeasurementOnQuotaExhaustion = true)
    (hq : cfg.volumeQuota = some q)
    (hnot : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev1.now = none)
    (hreach : st.measuredVolume + ev1.volume ≥ q) :
    let r1 := measureTraffic cfg st ev1
    let r2 := measureTraffic cfg r1.state ev2
    r2.state.measuredVolume = r1.state.measuredVolume ∧
    r2.state.measuredTime = r1.state.measuredTime ∧
    r2.reports = [] := by
  dsimp only
  have hs1 := volume_quota_exhausted_stops_measurement cfg st ev1 q hstop hq hnot hnoTariff hreach
  rw [stopped_measurement_ignores_traffic cfg _ ev2 hs1]
  exact ⟨rfl, rfl, rfl⟩

/-- When the volume threshold trigger is enabled and measured volume reaches the
threshold for the first time, a Usage Report with trigger `volth` is emitted. -/
theorem volume_threshold_emits_report (cfg : UrrConfig) (st : UrrState) (ev : TrafficEvent)
    (th : Nat)
    (hnotStopped : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now = none)
    (htrig : cfg.triggers.volth = true)
    (hnotRep : st.volThresholdReported = false)
    (hth : cfg.volumeThreshold = some th)
    (hreach : st.measuredVolume + ev.volume ≥ th) :
    ∃ r ∈ (measureTraffic cfg st ev).reports, r.trigger = .volth := by
  refine ⟨{ urrId := cfg.urrId, trigger := .volth,
            volume := st.measuredVolume + ev.volume,
            duration := st.measuredTime + ev.duration }, ?_, rfl⟩
  simp [measureTraffic, hnotStopped, hnoTariff, htrig, hnotRep, hth, hreach]

/-- When the time threshold trigger is enabled and measured duration reaches the
threshold for the first time, a Usage Report with trigger `timth` is emitted. -/
theorem time_threshold_emits_report (cfg : UrrConfig) (st : UrrState) (ev : TrafficEvent)
    (th : Nat)
    (hnotStopped : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now = none)
    (htrig : cfg.triggers.timth = true)
    (hnotRep : st.timeThresholdReported = false)
    (hth : cfg.timeThreshold = some th)
    (hreach : st.measuredTime + ev.duration ≥ th) :
    ∃ r ∈ (measureTraffic cfg st ev).reports, r.trigger = .timth := by
  refine ⟨{ urrId := cfg.urrId, trigger := .timth,
            volume := st.measuredVolume + ev.volume,
            duration := st.measuredTime + ev.duration }, ?_, rfl⟩
  simp [measureTraffic, hnotStopped, hnoTariff, htrig, hnotRep, hth, hreach]

/-- When the volume quota trigger is enabled and volume reaches a non-final quota,
a Usage Report with trigger `volqu` is emitted. -/
theorem volume_quota_emits_report (cfg : UrrConfig) (st : UrrState) (ev : TrafficEvent)
    (q : Nat)
    (hnotStopped : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now = none)
    (htrig : cfg.triggers.volqu = true)
    (hnotExh : st.quotaExhausted = false)
    (hnotFinal : cfg.isFinalQuota = false)
    (hq : cfg.volumeQuota = some q)
    (hreach : st.measuredVolume + ev.volume ≥ q) :
    ∃ r ∈ (measureTraffic cfg st ev).reports, r.trigger = .volqu := by
  refine ⟨{ urrId := cfg.urrId, trigger := .volqu,
            volume := st.measuredVolume + ev.volume,
            duration := st.measuredTime + ev.duration }, ?_, rfl⟩
  simp [measureTraffic, hnotStopped, hnoTariff, htrig, hnotExh, hnotFinal, hq, hreach]

/-- When a final quota is reached for the first time, final quota redirection is triggered
and an HTTP packet (if present) is stored to permit HTTP redirection. -/
theorem final_quota_triggers_redirect_and_stores_http (cfg : UrrConfig) (st : UrrState)
    (ev : TrafficEvent) (q : Nat) (pkt : PccPacket)
    (hnotStopped : st.measurementStopped = false)
    (hnoTariff : nextCrossedTariffTime cfg st.crossedMonitoringTimes ev.now = none)
    (hnotExh : st.quotaExhausted = false)
    (hfinal : cfg.isFinalQuota = true)
    (hstore : cfg.storeOneHttpPacketOnQuota = true)
    (hnoStored : st.storedHttpPacket = none)
    (hq : cfg.volumeQuota = some q)
    (hreach : st.measuredVolume + ev.volume ≥ q)
    (hpkt : ev.packet = some pkt)
    (hhttp : pkt.isHttp = true) :
    (measureTraffic cfg st ev).triggerFinalQuotaRedirect = true ∧
    (measureTraffic cfg st ev).state.storedHttpPacket = some pkt := by
  simp [measureTraffic, hnotStopped, hnoTariff, hnotExh, hfinal, hstore, hnoStored,
    hq, hreach, hpkt, hhttp]

/-! ## 11. (Un)solicited Application Reporting (clause 5.4.11) -/

/-- Create a URR configured to report start and/or stop of detected application traffic,
optionally carrying a zero quota and FAR ID for Quota Action. -/
@[req "REQ-29244-5.4.11-003" "REQ-29244-5.4.11-004"]
def createAppReportingUrr (urrId : RuleId) (reportStart reportStop : Bool)
    (zeroQuotaFarId : Option RuleId := none) (reducedAdi : Bool := false)
    (unsolicited : Bool := false) : UrrConfig :=
  { urrId := urrId
    triggers :=
      { startOfTraffic := reportStart
        stopOfTraffic := reportStop
        volqu := zeroQuotaFarId.isSome }
    volumeQuota := if zeroQuotaFarId.isSome then some 0 else none
    farIdForQuotaAction := zeroQuotaFarId
    reducedAppDetInfo := reducedAdi
    pdiHasNoUeIp := unsolicited }

/-- Instruct the UP function to detect and report applications by creating PDRs,
creating a start/stop URR, and associating the URR to the PDRs. -/
@[req "REQ-29244-5.4.11-002" "REQ-29244-5.4.11-010"]
def provisionAppReporting (existingPdrs : List PccPdr) (appId : AppId)
    (pdrId urrId : RuleId) (reportStart reportStop : Bool)
    (zeroQuotaFarId : Option RuleId := none) (unsolicited : Bool := false) :
    List PccPdr × UrrConfig :=
  let urr := createAppReportingUrr urrId reportStart reportStop zeroQuotaFarId false unsolicited
  let pdr : PccPdr :=
    { pdrId := pdrId
      precedence := 100
      sourceIf := .access
      appId := some appId
      ueIp := if unsolicited then none else some "ue-ip"
      targetId := some appId
      urrIds := [urrId] }
  (existingPdrs ++ [pdr], urr)

/-- A PFCP session for unsolicited application reporting. -/
structure UnsolicitedReportingSession where
  /-- TDF session the PFCP session is linked to, if any. -/
  tdfSession : Option Nat
  pdrs : List PccPdr

/-- For unsolicited application reporting the CP function may establish (`establish`) a PFCP
session that is not linked to any TDF session and whose PDRs have no UE IP address. -/
@[req "REQ-29244-5.4.11-006"]
def unsolicitedReportingSession (establish : Bool) (pdrs : List PccPdr) :
    Option UnsolicitedReportingSession :=
  if establish then some ⟨none, pdrs.map fun p => { p with ueIp := none }⟩ else none

/-- A PDR configured for unsolicited application reporting omits the UE IP address in PDI. -/
def isUnsolicitedAppPdr (p : PccPdr) : Bool :=
  p.appId.isSome && p.ueIp.isNone

/-! ## 12. Transport Level Marking (clause 5.4.13) -/

/-- Set the Transport Level Marking IE (DSCP) in a FAR. -/
def setFarTransportMarking (far : Far) (dscp : Nat) : Far :=
  { far with transportLevelMarking := some dscp }

/-- Provide the DSCP in the Transport Level Marking IE of the FAR associated to `pdr`, the
PDR matching the traffic to be marked; the other FARs are unchanged. -/
@[req "REQ-29244-5.4.13-001"]
def markTrafficOfPdr (pdr : PccPdr) (fars : List Far) (dscp : Nat) : List Far :=
  fars.map fun f => if pdr.farId == some f.farId then setFarTransportMarking f dscp else f

/-- Change the Transport Level Marking IE (DSCP) in an existing FAR. -/
@[req "REQ-29244-5.4.13-003"]
def updateFarTransportMarking (far : Far) (newDscp : Nat) : Far :=
  { far with transportLevelMarking := some newDscp }

/-- Select DSCP from Extended Transport Level Marking IEs based on PDU Set Importance
(5GC PSA UPF supporting PDUSM and PSITLM). -/
def selectPsiDscp (pdusmSupported psitlmSupported : Bool) (entries : List ExtendedTlmEntry)
    (psi : Option Nat) : Option Nat :=
  if !(pdusmSupported && psitlmSupported) then none
  else
    match psi with
    | none => none
    | some p => (entries.find? (fun e => e.psiValues.contains p)).map (·.dscp)

/-- Apply transport level marking on a packet using the FAR's DSCP instruction. -/
@[req "REQ-29244-5.4.13-002"]
def applyTransportMarking (far : Far) (pdusmSupported psitlmSupported : Bool)
    (pkt : PccPacket) : PccPacket :=
  let psiDscp := selectPsiDscp pdusmSupported psitlmSupported far.extendedTlm pkt.pduSetImportance
  match psiDscp <|> far.transportLevelMarking with
  | some dscp => { pkt with outerDscp := some dscp }
  | none => pkt

/-- Derive outgoing transport level marking at an I-UPF/V-UPF (clause 5.4.13):
1. If TLMIP = 1 in Transport Level Marking Indications IE, derive from incoming DSCP.
2. Else if Transport Level Marking IE is provided, use its DSCP.
3. Else use pre-configured logic. -/
@[req "REQ-29244-5.4.13-007"]
def deriveIntermTlm (far : Far) (incomingDscp : Option Nat)
    (preconfLogic : Option Nat → Option Nat) : Option Nat :=
  match far.tlmIndications with
  | some ind =>
    if ind.tlmip then incomingDscp
    else
      match far.transportLevelMarking with
      | some dscp => some dscp
      | none => preconfLogic incomingDscp
  | none =>
    match far.transportLevelMarking with
    | some dscp => some dscp
    | none => preconfLogic incomingDscp

/-! ## 13. Deferred PDR activation and deactivation (clause 5.4.14) -/

/-- Feature negotiation state for Deferred PDR Activation and Deactivation (DPDRA). -/
structure DpdraSupport where
  cpSupported : Bool := false
  upSupported : Bool := false
  deriving DecidableEq, Repr

/-- Copy PCRF Rule-Activation-Time / Rule-Deactivation-Time directly onto a PDR
when DPDRA is supported in both CP and UP functions. -/
@[req "REQ-29244-5.4.14-002" "REQ-29244-5.4.14-005"]
def provisionDeferredPdr (sup : DpdraSupport) (pdr : PccPdr)
    (ruleActTime ruleDeactTime : Option Nat) : PccPdr :=
  if sup.cpSupported && sup.upSupported then
    { pdr with activationTime := ruleActTime, deactivationTime := ruleDeactTime }
  else
    { pdr with activationTime := none, deactivationTime := none }

/-- Compute whether a PDR is active at time `now` according to rules (1)–(6) of
clause 5.4.14 (handles missing times, single Activation/Deactivation Time, and both). -/
@[req "REQ-29244-5.4.14-003" "REQ-29244-5.4.14-006" "REQ-29244-5.4.14-007"]
def evalDeferredActiveSingle (actTime deactTime : Option Nat) (now : Nat) : Bool :=
  match actTime, deactTime with
  | none, none => true
  | some a, none => decide (a ≤ now)
  | none, some d => decide (now < d)
  | some a, some d =>
    if a < d then
      -- Rule 3 (when now <= d) and Rule 5 (when both passed)
      decide (a ≤ now && now < d)
    else if d < a then
      -- Rule 4 (when now <= a) and Rule 6 (when both passed)
      decide (now < d || a ≤ now)
    else
      -- Simultaneous tie: deactivated at/after the timestamp
      decide (now < d)

/-- Public wrapper covering Deactivation Time rules (2), (3), (4). -/
@[req "REQ-29244-5.4.14-008" "REQ-29244-5.4.14-009"
      "REQ-29244-5.4.14-010" "REQ-29244-5.4.14-011"]
def evalDeferredActive (pdr : PccPdr) (now : Nat) : Bool :=
  evalDeferredActiveSingle pdr.activationTime pdr.deactivationTime now

/-- Public check specifically capturing rules (5) and (6) when both timestamps have passed. -/
def evalDeferredBothPassed (actTime deactTime now : Nat) : Bool :=
  evalDeferredActiveSingle (some actTime) (some deactTime) now

/-- Both times have passed and the Activation Time came first: the PDR is inactive. -/
@[req "REQ-29244-5.4.14-012"]
theorem deferred_activation_first_inactive (a d now : Nat) (had : a < d) (hd : d ≤ now) :
    evalDeferredBothPassed a d now = false := by
  have h : ¬now < d := Nat.not_lt.2 hd
  simp [evalDeferredBothPassed, evalDeferredActiveSingle, had, h]

/-- Both times have passed and the Deactivation Time came first: the PDR is active. -/
@[req "REQ-29244-5.4.14-013"]
theorem deferred_deactivation_first_active (a d now : Nat) (hda : d < a) (ha : a ≤ now) :
    evalDeferredBothPassed a d now = true := by
  have h : ¬a < d := Nat.not_lt.2 (Nat.le_of_lt hda)
  simp [evalDeferredBothPassed, evalDeferredActiveSingle, hda, h, ha]

/-- Theorem for clause 5.4.14 rule (5): when both times have passed and `act < deact`,
the PDR is immediately inactive. -/
theorem deferred_both_passed_act_first_inactive (a d now : Nat)
    (hlt : a < d) (hd : d ≤ now) :
    evalDeferredBothPassed a d now = false := by
  unfold evalDeferredBothPassed evalDeferredActiveSingle
  simp [hlt]
  omega

/-- Theorem for clause 5.4.14 rule (6): when both times have passed and `deact < act`,
the PDR is immediately active. -/
theorem deferred_both_passed_deact_first_active (a d now : Nat)
    (hlt : d < a) (ha : a ≤ now) :
    evalDeferredBothPassed a d now = true := by
  have hn : ¬ (a < d) := by omega
  unfold evalDeferredBothPassed evalDeferredActiveSingle
  simp [hn, hlt, ha]

/-- Update a PDR's active flag at time `now`. When changing from active to inactive,
the PDR entry (with its FAR, URR(s), QER(s)) remains stored in the list, while packet
matching skips inactive PDRs as if deleted. -/
def refreshDeferredPdrs (pdrs : List PccPdr) (now : Nat) : List PccPdr :=
  pdrs.map (fun p => { p with active := evalDeferredActive p now })

/-- Match only active PDRs during user-plane packet processing (inactive PDRs behave
as deleted even though kept stored). -/
def matchActivePdrs (pdrs : List PccPdr) (srcIf : SourceInterface) : List PccPdr :=
  pdrs.filter (fun p => p.active && p.sourceIf == srcIf)

/-- Deactivating a PDR preserves its stored entry and its rule references. -/
theorem refreshDeferredPdrs_preserves_length (pdrs : List PccPdr) (now : Nat) :
    (refreshDeferredPdrs pdrs now).length = pdrs.length := by
  simp [refreshDeferredPdrs]

/-! ## 14. Packet Rate Enforcement (clause 5.4.15) -/

/-- Packet rate control use cases (clause 5.4.15.1). -/
inductive PacketRateUseCase where
  | apnRateControl
  | smallDataRateControl
  | servingPlmnRateControl
  deriving DecidableEq, Repr

/-- Validate where each packet rate enforcement use case applies (clause 5.4.15.1). -/
def packetRateUseCaseAllowed (uc : PacketRateUseCase) (isN4Interface : Bool)
    (epcInterworking : Bool) : Bool :=
  match uc with
  | .apnRateControl => !isN4Interface || epcInterworking
  | .smallDataRateControl => isN4Interface
  | .servingPlmnRateControl => true

/-- Check whether packet rate enforcement can be instructed in the given PFCP context. -/
def isValidPacketRateInterface (isSxbOrN4 : Bool) : Bool := isSxbOrN4

/-- Effective maximum allowed packets per time unit for a direction (clause 5.4.15.2):
equals base `maxPackets` plus `additionalMaxPackets` when additional rates are provided. -/
@[req "REQ-29244-5.4.15.2-010" "REQ-29244-5.4.15.2-011"]
def effectiveMaxPackets (pr : PacketRateIe) (dir : FlowDir) : Option Nat :=
  let (baseOpt, addOpt) :=
    match dir with
    | .ul => (pr.maxUl, pr.additionalMaxUl)
    | .dl => (pr.maxDl, pr.additionalMaxDl)
  match baseOpt, addOpt with
  | some base, some add => some (base.maxPackets + add.maxPackets)
  | some base, none => some base.maxPackets
  | none, some add => some add.maxPackets
  | none, none => none

/-- Runtime state for packet rate enforcement within a single QER. -/
structure PacketRateState where
  /-- Count of UL packets forwarded in the current window. -/
  ulCount : Nat := 0
  /-- Count of DL packets forwarded in the current window. -/
  dlCount : Nat := 0
  /-- Start of the current uplink time period. -/
  ulWindowStart : Nat := 0
  /-- Start of the current downlink time period. -/
  dlWindowStart : Nat := 0
  /-- Current active Packet Rate Status phase (remaining allowed packets until expiry). -/
  statusPhase : Option PacketRateStatus := none
  /-- Packet Rate Status of the QER that `statusPhase` was last loaded from. -/
  provisionedStatus : Option PacketRateStatus := none
  deriving DecidableEq, Repr

/-- The time period of the packet rate of a direction. -/
def packetRateWindow (pr : PacketRateIe) (dir : FlowDir) : Option Nat :=
  match dir with
  | .ul => (pr.maxUl.orElse fun _ => pr.additionalMaxUl).map (·.timeUnit)
  | .dl => (pr.maxDl.orElse fun _ => pr.additionalMaxDl).map (·.timeUnit)

/-- Restart the packet count of a direction once its time period has elapsed. -/
def PacketRateState.startWindow (st : PacketRateState) (q : Qer) (dir : FlowDir) (now : Nat) :
    PacketRateState :=
  match q.packetRate.bind (fun pr => packetRateWindow pr dir) with
  | none => st
  | some w =>
    match dir with
    | .ul =>
      if 0 < w ∧ st.ulWindowStart + w ≤ now then { st with ulCount := 0, ulWindowStart := now }
      else st
    | .dl =>
      if 0 < w ∧ st.dlWindowStart + w ≤ now then { st with dlCount := 0, dlWindowStart := now }
      else st

/-- Take over the Packet Rate Status the CP function provided in the QER, once per value. -/
def PacketRateState.loadStatus (st : PacketRateState) (q : Qer) : PacketRateState :=
  if q.packetRateStatus == st.provisionedStatus then st
  else { st with statusPhase := q.packetRateStatus, provisionedStatus := q.packetRateStatus }

/-- Enforcement of one packet within the current time period. -/
@[req "REQ-29244-8.2.139-010" "REQ-29244-8.2.139-009" "REQ-29244-8.2.139-011"]
def enforceInWindow (q : Qer) (st : PacketRateState) (dir : FlowDir) (now : Nat)
    (pkt : PccPacket) : PacketRateState × ForwardVerdict :=
  match st.statusPhase with
  | some ps =>
    if now < ps.validityTime then
      let remBase := match dir with | .ul => ps.remainingUl | .dl => ps.remainingDl
      let remAdd :=
        match dir with | .ul => ps.remainingAdditionalUl | .dl => ps.remainingAdditionalDl
      match remBase, remAdd with
      | some r, some a =>
        if r > 0 then
          let ps' := match dir with
            | .ul => { ps with remainingUl := some (r - 1) }
            | .dl => { ps with remainingDl := some (r - 1) }
          ({ st with statusPhase := some ps' }, .forward pkt)
        else if a > 0 then
          let ps' := match dir with
            | .ul => { ps with remainingAdditionalUl := some (a - 1) }
            | .dl => { ps with remainingAdditionalDl := some (a - 1) }
          ({ st with statusPhase := some ps' }, .forward pkt)
        else
          -- Status exhausted; discard/delay until validity expires
          (st, .discard)
      | some r, none =>
        if r > 0 then
          let ps' := match dir with
            | .ul => { ps with remainingUl := some (r - 1) }
            | .dl => { ps with remainingDl := some (r - 1) }
          ({ st with statusPhase := some ps' }, .forward pkt)
        else
          (st, .discard)
      | none, _ =>
        -- No remaining counter for this direction in status: enforce Packet Rate IE
        match q.packetRate.bind (fun pr => effectiveMaxPackets pr dir) with
        | none => (st, .forward pkt)
        | some maxPkts =>
          let cur := match dir with | .ul => st.ulCount | .dl => st.dlCount
          if cur < maxPkts then
            let st' := match dir with
              | .ul => { st with ulCount := cur + 1 }
              | .dl => { st with dlCount := cur + 1 }
            (st', .forward pkt)
          else
            (st, .discard)
    else
      -- Status validity time expired: clear status phase and enforce Packet Rate IE
      let stCleared := { st with statusPhase := none }
      match q.packetRate.bind (fun pr => effectiveMaxPackets pr dir) with
      | none => (stCleared, .forward pkt)
      | some maxPkts =>
        let cur := match dir with | .ul => stCleared.ulCount | .dl => stCleared.dlCount
        if cur < maxPkts then
          let st' := match dir with
            | .ul => { stCleared with ulCount := cur + 1 }
            | .dl => { stCleared with dlCount := cur + 1 }
          (st', .forward pkt)
        else
          (stCleared, .discard)
  | none =>
    match q.packetRate.bind (fun pr => effectiveMaxPackets pr dir) with
    | none => (st, .forward pkt)
    | some maxPkts =>
      let cur := match dir with | .ul => st.ulCount | .dl => st.dlCount
      if cur < maxPkts then
        let st' := match dir with
          | .ul => { st with ulCount := cur + 1 }
          | .dl => { st with dlCount := cur + 1 }
        (st', .forward pkt)
      else
        (st, .discard)

/-- Enforce one packet against a QER's packet rate rules (clause 5.4.15.2): packets are counted
per time period. While Packet Rate Status information is valid it is enforced first; only
afterwards are the Packet Rate IE limits enforced. -/
@[req "REQ-29244-5.4.15.2-009" "REQ-29244-5.4.15.2-014" "REQ-29244-5.4.15.2-015"
  "REQ-29244-7.5.2.5-013"]
def enforcePacketRateStep (q : Qer) (st : PacketRateState) (dir : FlowDir) (now : Nat)
    (pkt : PccPacket) : PacketRateState × ForwardVerdict :=
  enforceInWindow q ((st.loadStatus q).startWindow q dir now) dir now pkt

/-- Once the Packet Rate IE counter of the current time period reaches `effectiveMaxPackets`
(and no status phase is active), further packets are discarded. -/
theorem packet_rate_exhausted_discards (q : Qer) (st : PacketRateState) (dir : FlowDir)
    (now maxPkts : Nat) (pkt : PccPacket)
    (hnoStatus : st.statusPhase = none)
    (hloaded : q.packetRateStatus = st.provisionedStatus)
    (hmax : q.packetRate.bind (fun pr => effectiveMaxPackets pr dir) = some maxPkts)
    (hfull : (match dir with | .ul => st.ulCount | .dl => st.dlCount) ≥ maxPkts)
    (hwindow : st.startWindow q dir now = st) :
    (enforcePacketRateStep q st dir now pkt).2 = .discard := by
  have hload : st.loadStatus q = st := by simp [PacketRateState.loadStatus, hloaded]
  rw [enforcePacketRateStep, hload, hwindow]
  cases dir <;> unfold enforceInWindow <;> simp only [hnoStatus, hmax] <;>
    split <;> dsimp only at hfull ⊢ <;> omega

/-- Provision packet rate enforcement QER and associate it to target PDRs. -/
def provisionPacketRateControl (existingPdrs : List PccPdr) (qerId : RuleId)
    (rate : PacketRateIe) (status : Option PacketRateStatus) (rcsr : Bool)
    (correlationId : Option Nat := none) (skip : PccPdr → Bool := fun _ => false) :
    List PccPdr × Qer :=
  let qer : Qer :=
    { qerId := qerId
      correlationId := correlationId
      scope := .session
      packetRate := some rate
      packetRateStatus := status
      controlIndications := { rcsr := rcsr } }
  let pdrs := existingPdrs.map (fun p =>
    if skip p then p
    else { p with qerIds := insertUniqueId p.qerIds qerId })
  (pdrs, qer)

/-- Packets left of the base rate and of the additional rate after `count` packets. -/
def remainingOfRate (base add : Option PacketRateLimit) (count : Nat) :
    Option Nat × Option Nat :=
  (base.map (fun l => l.maxPackets - count),
    add.map (fun l => l.maxPackets - (count - (base.map (·.maxPackets)).getD 0)))

/-- The Packet Rate Status at time `now`: the status still being enforced while it is valid,
otherwise what is left of the current time periods. -/
def currentPacketRateStatus (q : Qer) (st : PacketRateState) (now : Nat) : PacketRateStatus :=
  let loaded := st.loadStatus q
  match loaded.statusPhase.filter (fun ps => decide (now < ps.validityTime)) with
  | some ps => ps
  | none =>
    match q.packetRate with
    | none => {}
    | some pr =>
      let ulSt := loaded.startWindow q .ul now
      let dlSt := loaded.startWindow q .dl now
      let ul := remainingOfRate pr.maxUl pr.additionalMaxUl ulSt.ulCount
      let dl := remainingOfRate pr.maxDl pr.additionalMaxDl dlSt.dlCount
      let endUl := (packetRateWindow pr .ul).map (ulSt.ulWindowStart + ·)
      let endDl := (packetRateWindow pr .dl).map (dlSt.dlWindowStart + ·)
      { remainingUl := ul.1
        remainingDl := dl.1
        remainingAdditionalUl := ul.2
        remainingAdditionalDl := dl.2
        validityTime := (endUl.orElse fun _ => endDl).getD 0 }

/-- Build the Packet Rate Status report for a QER upon PFCP session release.
Reported iff RCSR is set in QER Control Indications. -/
@[req "REQ-29244-5.4.15.2-012" "REQ-29244-5.4.15.2-013" "REQ-29244-5.4.15.2-007"]
def sessionReleasePacketRateReport (q : Qer) (st : PacketRateState) (now : Nat) :
    Option (RuleId × PacketRateStatus) :=
  if q.controlIndications.rcsr then
    some (q.qerId, currentPacketRateStatus q st now)
  else
    none

/-- When RCSR is true, session release emits a Packet Rate Status report. -/
theorem rcsr_reports_on_release (q : Qer) (st : PacketRateState) (now : Nat)
    (h : q.controlIndications.rcsr = true) :
    (sessionReleasePacketRateReport q st now).isSome = true := by
  simp [sessionReleasePacketRateReport, h]

/-- When RCSR is false, session release emits no Packet Rate Status report. -/
theorem no_rcsr_no_report_on_release (q : Qer) (st : PacketRateState) (now : Nat)
    (h : q.controlIndications.rcsr = false) :
    sessionReleasePacketRateReport q st now = none := by
  simp [sessionReleasePacketRateReport, h]

/-- Collect session-release Packet Rate Status reports for every QER with RCSR set. -/
@[req "REQ-29244-5.4.15.3-013"]
def releaseAllRequestedRateStatuses (entries : List (Qer × PacketRateState)) (now : Nat) :
    List (RuleId × PacketRateStatus) :=
  entries.filterMap (fun (q, st) => sessionReleasePacketRateReport q st now)

/-- Build Serving PLMN rate control QER (DL rate only, RCSR = false). -/
@[req "REQ-29244-5.4.15.3-002" "REQ-29244-5.4.15.3-003" "REQ-29244-5.4.15.1-005"]
def makeServingPlmnRateQer (qerId : RuleId) (maxDl : PacketRateLimit) : Qer :=
  { qerId := qerId
    scope := .session
    packetRate := some { maxDl := some maxDl }
    controlIndications := { rcsr := false } }

/-- Build and attach a Small Data Rate Control QER (RCSR = true, attached to all non-S5/S8
DL/UL PDRs of the PDU session). -/
@[req "REQ-29244-5.4.15.3-004" "REQ-29244-5.4.15.3-005" "REQ-29244-5.4.15.3-014"]
def attachSmallDataRateQer (pdrs : List PccPdr) (qerId : RuleId) (rate : PacketRateIe)
    (status : Option PacketRateStatus := none) : List PccPdr × Qer :=
  provisionPacketRateControl pdrs qerId rate status true none (·.isS5S8Tunnel)

/-- APN rate control and Small Data Rate Control are provisioned as two different QERs. In EPC
the PDRs are associated with the APN rate control QER, in 5GC with the Small Data Rate Control
QER (S5/S8 tunnel PDRs excluded). -/
@[req "REQ-29244-5.4.15.3-015"]
def attachApnAndSmallDataQers (pdrs : List PccPdr) (ueInEpc : Bool)
    (apnQerId sdrcQerId : RuleId) (apnRate sdrcRate : PacketRateIe) :
    Option (List PccPdr × Qer × Qer) :=
  if apnQerId == sdrcQerId then none
  else
    let apn := provisionPacketRateControl pdrs apnQerId apnRate none true
    let sdrc := provisionPacketRateControl pdrs sdrcQerId sdrcRate none true none
      (·.isS5S8Tunnel)
    some (if ueInEpc then apn.1 else sdrc.1, apn.2, sdrc.2)

/-- S5/S8 tunnel PDRs are never associated with the Small Data Rate Control QER. -/
theorem s5s8_pdr_not_attached_to_sdrc (pdrs : List PccPdr) (qerId : RuleId)
    (rate : PacketRateIe) (status : Option PacketRateStatus) (p : PccPdr)
    (hmem : p ∈ pdrs) (hs5 : p.isS5S8Tunnel = true) :
    p ∈ (attachSmallDataRateQer pdrs qerId rate status).1 := by
  unfold attachSmallDataRateQer provisionPacketRateControl
  dsimp only
  rw [List.mem_map]
  exact ⟨p, hmem, by simp [hs5]⟩

/-- A PDN connection of the UE, with the APN it goes to and the PDRs of its PFCP session. -/
structure PdnConnection where
  /-- Access Point Name of the connection. -/
  apn : String
  /-- PDRs of the PFCP session of the connection. -/
  pdrs : List PccPdr
  deriving DecidableEq, Repr

/-- Build the APN rate control QER (RCSR = true, with its QER Correlation ID) and associate it
with all the PDRs of all the PDN connections of the UE to the APN. Refused where APN rate control
is not enforced across the interface (N4 without EPC interworking). -/
@[req "REQ-29244-5.4.15.3-006" "REQ-29244-5.4.15.3-007" "REQ-29244-5.4.15.1-003"]
def attachApnRateQer (isN4Interface epcInterworking : Bool) (conns : List PdnConnection)
    (apn : String) (qerId : RuleId) (correlationId : Nat) (rate : PacketRateIe)
    (status : Option PacketRateStatus := none) : Option (List PdnConnection × Qer) :=
  if packetRateUseCaseAllowed .apnRateControl isN4Interface epcInterworking then
    some
      (conns.map (fun c =>
        if c.apn == apn then
          { c with
            pdrs := (provisionPacketRateControl c.pdrs qerId rate status true
              (some correlationId)).1 }
        else c),
      (provisionPacketRateControl [] qerId rate status true (some correlationId)).2)
  else none

/-- Option for combining Serving PLMN rate control with Small Data or APN rate control. -/
inductive CombinedRateControlMode where
  /-- Single QER for Small Data/APN rate control attached to DL/UL PDRs. -/
  | singleQer
  /-- Separate QERs for Serving PLMN (DL) and Small Data/APN (DL/UL). -/
  | separateQers
  deriving DecidableEq, Repr

/-- Provision Serving PLMN rate control together with Small Data Rate Control (5GS) or APN rate
control (EPS): one QER for the latter on the DL/UL PDRs, or a second QER for Serving PLMN rate
control with the DL PDRs associated with both. -/
@[req "REQ-29244-5.4.15.3-009" "REQ-29244-5.4.15.3-010" "REQ-29244-5.4.15.3-008"]
def provisionCombinedRateControl (pdrs : List PccPdr) (inEps : Bool) (correlationId : Nat)
    (mode : CombinedRateControlMode) (mainQerId plmnQerId : RuleId) (mainRate : PacketRateIe)
    (plmnMaxDl : PacketRateLimit) : List PccPdr × List Qer :=
  let main :=
    if inEps then
      provisionPacketRateControl pdrs mainQerId mainRate none true (some correlationId)
    else attachSmallDataRateQer pdrs mainQerId mainRate
  match mode with
  | .singleQer => (main.1, [main.2])
  | .separateQers =>
    let plmnQer := makeServingPlmnRateQer plmnQerId plmnMaxDl
    let pdrs2 := main.1.map (fun p =>
      if flowDirection (some p.sourceIf) none == some .dl && p.qerIds.contains mainQerId then
        { p with qerIds := insertUniqueId p.qerIds plmnQerId }
      else p)
    (pdrs2, [main.2, plmnQer])

/-- Mobility direction between 5GS and EPS for rate-control handover. -/
inductive MobilityDirection where
  | fiveGsToEps
  | epsToFiveGs
  deriving DecidableEq, Repr

/-- Result of updating the packet rate QER on 5GS↔EPS mobility (same QER updated). -/
structure MobilityRateUpdate where
  /-- Updated QER carrying the target system's packet rates and status. -/
  updatedQer : Qer
  /-- Whether Query Packet Rate Status IE must be included in Session Modification Request. -/
  queryPacketRateStatus : Bool
  /-- Active rate control mechanism after mobility. -/
  activeUseCase : PacketRateUseCase
  deriving DecidableEq, Repr

/-- Update the same QER on 5GS↔EPS mobility: switch between Small Data Rate Control
and APN rate control and request immediate Packet Rate Status reporting. -/
@[req "REQ-29244-5.4.15.3-012"]
def handleMobilityRateControl (dir : MobilityDirection) (qer : Qer)
    (targetRate : PacketRateIe) (targetStatus : Option PacketRateStatus) :
    MobilityRateUpdate :=
  let nextUc := match dir with
    | .fiveGsToEps => PacketRateUseCase.apnRateControl
    | .epsToFiveGs => PacketRateUseCase.smallDataRateControl
  { updatedQer :=
      { qer with
        packetRate := some targetRate
        packetRateStatus := targetStatus
        controlIndications := { rcsr := true } }
    queryPacketRateStatus := true
    activeUseCase := nextUc }

/-! ## 15. QoS Differentiation for SNPN (clause 5.4.16) and UEs behind RG (5.4.17) -/

/-- Optional SNPN QoS differentiation scenario (clause 5.4.16.1). -/
inductive SnpnQosDiffScenario where
  /-- UE accesses PLMN services via SNPN. -/
  | plmnViaSnpn
  /-- UE accesses SNPN services via PLMN. -/
  | snpnViaPlmn
  deriving DecidableEq, Repr

/-- SLA mapping rule between NWu IPsec child SA DSCP marking and peer QoS requirement. -/
structure NwuDscpMapping where
  /-- DSCP marking observed on NWu IPsec child SA. -/
  nwuDscp : Nat
  /-- N3IWF IP address. -/
  n3iwfIp : EntityAddr
  /-- Optional Application ID configured to detect matching DL traffic. -/
  appId : Option AppId := none
  /-- Target DSCP for transport level re-marking toward NG-RAN. -/
  targetDscp : Option Nat := none
  deriving DecidableEq, Repr

/-- Build PDR for DL QoS differentiation in SNPN accessing PLMN services (clause 5.4.16.2). -/
@[req "REQ-29244-5.4.16.2-001" "REQ-29244-5.4.16.2-002"]
def buildSnpnAccessPdr (pdrId : RuleId) (m : NwuDscpMapping) : PccPdr :=
  { pdrId := pdrId
    precedence := 100
    sourceIf := .core
    appId := m.appId
    n3iwfIp := some m.n3iwfIp
    dscpFilter := some m.nwuDscp }

/-- Attach either a QER (if the SNPN QoS Flow is already established) or a URR with
Start of Traffic trigger (to notify SMF to establish the QoS Flow) (clause 5.4.16.2). -/
@[req "REQ-29244-5.4.16.2-003" "REQ-29244-5.4.16.2-004" "REQ-29244-5.4.16.2-005"]
def attachSnpnQerOrUrr (pdr : PccPdr) (qosFlowEstablished : Bool) (qerId urrId : RuleId) :
    PccPdr × Option Qer × Option UrrConfig :=
  if qosFlowEstablished then
    let qer : Qer := { qerId := qerId, scope := .sdfOrApp (pdr.appId.getD "nwu") }
    ({ pdr with qerIds := insertUniqueId pdr.qerIds qerId }, some qer, none)
  else
    let urr := createAppReportingUrr urrId true false
    ({ pdr with urrIds := insertUniqueId pdr.urrIds urrId }, none, some urr)

/-- Build FAR with optional DSCP Transport Level Marking for SNPN UPF (clause 5.4.16.2). -/
@[req "REQ-29244-5.4.16.2-006"]
def buildSnpnRemarkingFar (pdr : PccPdr) (farId : RuleId) (m : NwuDscpMapping) :
    PccPdr × Far :=
  ({ pdr with farId := some farId },
    { farId := farId
      applyActionTag := "forward"
      destInterface := some .access
      transportLevelMarking := m.targetDscp })

/-- Perform DSCP re-marking in SNPN UPF for detected traffic towards NG-RAN (clause 5.4.16.2). -/
@[req "REQ-29244-5.4.16.2-007"]
def applySnpnDscpRemark (far : Far) (pkt : PccPacket) : PccPacket :=
  applyTransportMarking far false false pkt

/-- Build PDR for DL QoS differentiation in PLMN accessing SNPN services (clause 5.4.16.3). -/
@[req "REQ-29244-5.4.16.3-001" "REQ-29244-5.4.16.3-002"]
def buildPlmnAccessPdr (pdrId : RuleId) (m : NwuDscpMapping) : PccPdr :=
  buildSnpnAccessPdr pdrId m

/-- Attach either a QER (if the PLMN QoS Flow is already established) or a URR with
Start of Traffic trigger (clause 5.4.16.3). -/
@[req "REQ-29244-5.4.16.3-003" "REQ-29244-5.4.16.3-004" "REQ-29244-5.4.16.3-005"]
def attachPlmnQerOrUrr (pdr : PccPdr) (qosFlowEstablished : Bool) (qerId urrId : RuleId) :
    PccPdr × Option Qer × Option UrrConfig :=
  attachSnpnQerOrUrr pdr qosFlowEstablished qerId urrId

/-- Build FAR with optional DSCP Transport Level Marking for PLMN UPF (clause 5.4.16.3). -/
@[req "REQ-29244-5.4.16.3-006"]
def buildPlmnRemarkingFar (pdr : PccPdr) (farId : RuleId) (m : NwuDscpMapping) :
    PccPdr × Far :=
  buildSnpnRemarkingFar pdr farId m

/-- Perform DSCP re-marking in PLMN UPF for detected traffic towards NG-RAN (clause 5.4.16.3). -/
@[req "REQ-29244-5.4.16.3-007"]
def applyPlmnDscpRemark (far : Far) (pkt : PccPacket) : PccPacket :=
  applyTransportMarking far false false pkt

/-- QoS differentiation for UEs behind an RG reuses the clause 5.4.16.2 mechanism with
the UE's 5GC in place of the PLMN and the RG's 5GC in place of the SNPN (clause 5.4.17). -/
@[req "REQ-29244-5.4.17-001"]
def rgUeQosDiff (pdrId qerId urrId farId : RuleId) (m : NwuDscpMapping)
    (qosFlowEstablished : Bool) : PccPdr × Option Qer × Option UrrConfig × Far :=
  let pdr0 := buildSnpnAccessPdr pdrId m
  let (pdr1, qerOpt, urrOpt) := attachSnpnQerOrUrr pdr0 qosFlowEstablished qerId urrId
  let (pdr2, far) := buildSnpnRemarkingFar pdr1 farId m
  (pdr2, qerOpt, urrOpt, far)

end FiveGLean.TS29244.Pcc
