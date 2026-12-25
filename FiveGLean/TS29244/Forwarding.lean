/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.SessionProc

/-!
# TS 29.244 PFCP packet forwarding model (clauses 5.2.1, 5.2.3, 5.2.4, 5.2.5, 5.2.6)

Computable model and verified properties for the PFCP packet processing pipeline
in a user-plane (UP) function:

* Clause 5.2.1: general packet forwarding model, PDI field matching (omitted,
  exact, masked, outer and inner headers), PDR provisioning invariants, highest-
  precedence PDR selection, catch-all wildcard PDRs, carry-on / multicast / MBS
  inter-session overlap, multi-CP rule ID scoping, session deletion, and MA-PDU
  MPTCP address translation ordering.
* Clause 5.2.3: Forwarding Action Rule (FAR) flags (`DROP`, `FORW`, `FSSM`,
  `MBSU`, `BUFF`, `NOCP`, `DDPN`, `BDPN`, `DUPL`, `IPMA`, `IPMD`, `DFRT`, `EDRT`),
  Downlink Data Report notifications, UL header enrichment, payload header
  handling control rules, and linked Traffic Endpoint IDs.
* Clause 5.2.4: Buffering Action Rule (BAR) provisioning, modification, extended
  DL buffering duration and notification policy (`EDBNC`), packet retention until
  release, automatic clearing of extended buffering parameters, and CP-side
  extended buffering expiry with `DROBU`.
* Clause 5.2.5: QoS Enforcement Rule (QER) provisioning, gating, QoS control
  (MBR/GBR/packet rate), DL flow level marking, SCI marking, cross-session
  correlation IDs (APN-AMBR), and 5GC Reflective QoS (`RQI` and UL QFI binding
  verification).
* Clause 5.2.6: combined Sxa/Sxb SGW-U/PGW-U interface and session support.

Reuses `Header`, `msgTypeSessionReportReq`, `msgTypeSessionModReq`, `Seid`,
`RuleId`, `FSeid`, `NodeId`, `EntityAddr`, `PfcpInterface`, `Pdi`, `RuleKind`,
`assocLookup`, `assocSet`, and `assocErase` from `FiveGLean.TS29244.Header`,
`NodeProc`, and `SessionProc`.
-/

namespace FiveGLean.TS29244.Forwarding

open FiveGLean.Spec
open FiveGLean.TS29244

/-! ## Common types and packets -/

/-- Traffic direction of a user-plane packet. -/
inductive Direction where
  /-- Uplink packet (UE toward core network). -/
  | uplink
  /-- Downlink packet (core network toward UE). -/
  | downlink
  deriving DecidableEq, Repr

/-- Core network family governing PFCP session semantics. -/
inductive RatKind where
  /-- Evolved Packet Core (Sxa/Sxb/Sxc). -/
  | epc
  /-- 5G Core (N4/N4mb). -/
  | fiveGc
  deriving DecidableEq, Repr

/-- Kind of service context represented by a PFCP session. -/
inductive SessionKind where
  /-- EPC individual PDN connection. -/
  | pdnConnection
  /-- EPC Traffic Detection Function session. -/
  | tdfSession
  /-- EPC standalone session (e.g. RADIUS, Diameter, DHCP signalling). -/
  | epcStandalone
  /-- 5GC individual PDU session. -/
  | pduSession
  /-- 5GC standalone session not tied to a PDU session. -/
  | fiveGcStandalone
  /-- 5GC MBS session. -/
  | mbsSession
  deriving DecidableEq, Repr

/-- Numeric representation of an IP address used for masked matching. -/
abbrev IpVal := Nat

/-- A single optional packet header match field with an optional bit mask. -/
structure FieldMatch where
  /-- Expected value to compare against the packet header field. -/
  value : Nat
  /-- Optional bit mask; when present, only bits set in `mask` are compared. -/
  mask : Option Nat := none
  deriving DecidableEq, Repr

/-- Match one optional PDI field against an actual packet header field value. -/
@[req "REQ-29244-5.2.1-038" "REQ-29244-5.2.1-039" "REQ-29244-5.2.1-040"]
def matchField (spec : Option FieldMatch) (actual : Nat) : Bool :=
  match spec with
  | none => true
  | some fm =>
    match fm.mask with
    | none => actual == fm.value
    | some m => (actual &&& m) == (fm.value &&& m)

/-- An omitted match field matches every possible header value. -/
theorem matchField_none_matches_all (actual : Nat) :
    matchField none actual = true := rfl

/-- A present match field without mask matches iff the values are equal. -/
theorem matchField_unmasked_iff (v actual : Nat) :
    matchField (some { value := v, mask := none }) actual = true ↔ actual = v := by
  simp [matchField]

/-- A present match field with mask matches iff the masked bits agree. -/
theorem matchField_masked_iff (v m actual : Nat) :
    matchField (some { value := v, mask := some m }) actual = true ↔
      (actual &&& m) = (v &&& m) := by
  simp [matchField]

/-- Outer and inner header fields extracted from a user-plane packet. -/
structure PacketHeader where
  /-- Source interface tag (e.g. Access = 0, Core = 1). -/
  sourceInterface : Nat
  /-- Outer local GTP-U F-TEID (tunnel endpoint identifier). -/
  outerLocalFTeid : Nat := 0
  /-- Outer source/destination IP address. -/
  outerIp : IpVal := 0
  /-- Inner IP address on the UE side: the source of an uplink packet, the destination of a
  downlink one. -/
  innerUeIp : IpVal := 0
  /-- Inner SDF filter identifier/tag. -/
  innerSdfTag : Nat := 0
  /-- Inner destination IP address (used for Framed-Route / multicast matching). -/
  innerDstIp : IpVal := 0
  /-- Traffic Endpoint ID when resolved via PDI optimization. -/
  trafficEndpointId : Option Nat := none
  /-- MBS Session Identifier for multicast MBS traffic. -/
  mbsSessionId : Option Nat := none
  /-- QoS Flow Identifier (QFI) in 5GC packets. -/
  qfi : Nat := 0
  /-- Whether this packet is a UE request to join an IP multicast group. -/
  isIpMulticastJoin : Bool := false
  /-- Whether this packet is an MBS session data packet. -/
  isMbsData : Bool := false
  deriving DecidableEq, Repr

/-- A user-plane packet flowing through the UP function. -/
structure UserPacket where
  /-- Unique packet identifier for traceability and buffering proofs. -/
  packetId : Nat
  /-- Packet direction (UL or DL). -/
  dir : Direction
  /-- Outer and inner header fields used for PDI lookup. -/
  hdr : PacketHeader
  /-- Payload size in bytes (used for MT-EDT / MT-SDT reporting). -/
  sizeBytes : Nat := 0
  /-- Optional HTTP/payload header tag enriched or manipulated by FAR. -/
  headerTag : Option String := none
  /-- Optional DSCP / flow-level marking applied by QER. -/
  flowMark : Option Nat := none
  /-- Optional GERAN Service Class Indicator marking applied by QER. -/
  sciMark : Option Nat := none
  /-- Reflective QoS Indication emitted on downlink encapsulation. -/
  rqiMarked : Bool := false
  /-- Optional MPTCP translated outer/inner destination IP (for MA-PDU). -/
  mptcpTranslatedIp : Option IpVal := none
  /-- True if this packet was previously processed and released from a buffer. -/
  alreadyProcessed : Bool := false
  /-- Opaque payload bytes. -/
  payload : List UInt8 := []
  deriving DecidableEq, Repr

/-- MPTCP IP address translation function for MA-PDU sessions (Annex E.3). -/
structure MptcpTranslation where
  /-- Target IP address substituted for matching MPTCP traffic. -/
  translatedDstIp : IpVal
  /-- True when translation applies to this packet. -/
  enabled : Bool := true
  deriving DecidableEq, Repr

/-- Apply MPTCP IP address translation to a packet without changing QER/BAR fields. -/
def applyMptcpTranslation (tr : MptcpTranslation) (pkt : UserPacket) : UserPacket :=
  if tr.enabled then
    { pkt with
      hdr := { pkt.hdr with innerDstIp := tr.translatedDstIp }
      mptcpTranslatedIp := some tr.translatedDstIp }
  else pkt

/-! ## UP function forwarding feature flags (clause 8.2.25) -/

/-- Feature flags advertised by a UP function affecting forwarding rules. -/
structure UpForwardingFeatures where
  /-- Header Enrichment of UL traffic (`HEEU`). -/
  heeu : Bool := false
  /-- Handling of Payload Headers (`USHPH`). -/
  ushph : Bool := false
  /-- PDI optimization (`PDIOPT`). -/
  pdiOpt : Bool := false
  /-- Downlink Data Delivery Status (`DDDS`) for `DDPN` and `BDPN`. -/
  ddds : Bool := false
  /-- DL Buffering Duration in Session Report Response (`DLBD`). -/
  dlbd : Bool := false
  /-- DL Buffering Duration / Suggested Packet Count in Session Modification Request (`DBDM`). -/
  dbdm : Bool := false
  /-- UL/DL Buffering Control (`UDBC`). -/
  udbc : Bool := false
  /-- Mobile Terminated Early Data Transmission (`MT-EDT`, SGW-U). -/
  mtEdt : Bool := false
  /-- Mobile Terminated Small Data Transmission (`MT-SDT`, UPF). -/
  mtSdt : Bool := false
  /-- Extended DL Buffering Notification Control (`EDBNC`). -/
  edbnc : Bool := false
  /-- Downlink Data Notification Delay support. -/
  ddnDelay : Bool := false
  /-- Extended DL data buffering support (for CP-side option in 5.2.4.3). -/
  extendedDlBuffering : Bool := false
  deriving DecidableEq, Repr

/-! ## PDI and PDR structures (clause 5.2.1) -/

/-- Lowest numeric priority value in PFCP (maximum 32-bit unsigned precedence).
In TS 29.244 clause 8.2.11, smaller numeric values indicate higher precedence. -/
def lowestPrecedence : Nat := 4294967295

/-- Structured Packet Detection Information (PDI) carrying outer and inner
match fields and inter-session overlap indicators. -/
structure MatchPdi where
  /-- Optional source interface match. -/
  sourceInterface : Option FieldMatch := none
  /-- Optional Traffic Endpoint Identifier (PDI Optimization). -/
  trafficEndpointId : Option Nat := none
  /-- Optional outer local GTP-U F-TEID match. -/
  outerLocalFTeid : Option FieldMatch := none
  /-- Optional outer IP address match. -/
  outerIp : Option FieldMatch := none
  /-- Optional inner UE IP address match. -/
  innerUeIp : Option FieldMatch := none
  /-- Optional inner SDF filter tag match. -/
  innerSdfTag : Option FieldMatch := none
  /-- Optional Framed-Route / inner destination IP match. -/
  framedRoute : Option FieldMatch := none
  /-- Optional IP multicast destination address match (IPTV, clause 5.25). -/
  ipMulticastAddr : Option FieldMatch := none
  /-- Optional MBS Session Identifier (clause 5.34). -/
  mbsSessionId : Option Nat := none
  /-- Detection Carry-On Indication in Packet Replication and Detection Carry-On IE. -/
  detectionCarryOn : Bool := false
  deriving DecidableEq, Repr

/-- Summarize a structured `MatchPdi` into the compact `SessionProc.Pdi` type. -/
def MatchPdi.toSummaryPdi (pdi : MatchPdi) : Pdi :=
  { sourceInterface := (pdi.sourceInterface.map (·.value)).getD 0
    matchBytes := [] }

/-- True when every match field in the PDI is omitted (wildcarded). -/
def MatchPdi.isAllWildcard (pdi : MatchPdi) : Bool :=
  pdi.sourceInterface.isNone &&
  pdi.trafficEndpointId.isNone &&
  pdi.outerLocalFTeid.isNone &&
  pdi.outerIp.isNone &&
  pdi.innerUeIp.isNone &&
  pdi.innerSdfTag.isNone &&
  pdi.framedRoute.isNone &&
  pdi.ipMulticastAddr.isNone &&
  pdi.mbsSessionId.isNone

/-- True when the PDI contains at least one session-identifying IE: a Traffic Endpoint ID, if
the PDI optimisation feature is supported, or a UE IP address, Local F-TEID or Framed-Route. -/
def MatchPdi.identifiesSession (pdiOpt : Bool) (pdi : MatchPdi) : Bool :=
  (pdiOpt && pdi.trafficEndpointId.isSome) ||
  pdi.innerUeIp.isSome ||
  pdi.outerLocalFTeid.isSome ||
  pdi.framedRoute.isSome

/-- Exact equality of two optional `FieldMatch` specifications (ignoring carry-on flag). -/
def MatchPdi.sameMatchFields (a b : MatchPdi) : Bool :=
  a.sourceInterface == b.sourceInterface &&
  a.trafficEndpointId == b.trafficEndpointId &&
  a.outerLocalFTeid == b.outerLocalFTeid &&
  a.outerIp == b.outerIp &&
  a.innerUeIp == b.innerUeIp &&
  a.innerSdfTag == b.innerSdfTag &&
  a.framedRoute == b.framedRoute &&
  a.ipMulticastAddr == b.ipMulticastAddr &&
  a.mbsSessionId == b.mbsSessionId

/-- Check whether two optional `FieldMatch` values could both match some common value. -/
def fieldMatchesOverlap (a b : Option FieldMatch) : Bool :=
  match a, b with
  | none, _ => true
  | _, none => true
  | some fa, some fb =>
    match fa.mask, fb.mask with
    | none, none => fa.value == fb.value
    | some m, none => (fb.value &&& m) == (fa.value &&& m)
    | none, some m => (fa.value &&& m) == (fb.value &&& m)
    | some ma, some mb =>
      let common := ma &&& mb
      (fa.value &&& common) == (fb.value &&& common)

/-- Check whether two optional exact `Nat` fields could both match some value. -/
def optNatOverlap (a b : Option Nat) : Bool :=
  match a, b with
  | none, _ => true
  | _, none => true
  | some xa, some xb => xa == xb

/-- True when two PDIs can match a common packet (no separating non-wildcarded field). -/
def MatchPdi.overlaps (a b : MatchPdi) : Bool :=
  fieldMatchesOverlap a.sourceInterface b.sourceInterface &&
  optNatOverlap a.trafficEndpointId b.trafficEndpointId &&
  fieldMatchesOverlap a.outerLocalFTeid b.outerLocalFTeid &&
  fieldMatchesOverlap a.outerIp b.outerIp &&
  fieldMatchesOverlap a.innerUeIp b.innerUeIp &&
  fieldMatchesOverlap a.innerSdfTag b.innerSdfTag &&
  fieldMatchesOverlap a.framedRoute b.framedRoute &&
  fieldMatchesOverlap a.ipMulticastAddr b.ipMulticastAddr &&
  optNatOverlap a.mbsSessionId b.mbsSessionId

/-- Framed-Route matching: a provisioned route (an address or a prefix) is compared with the
source address of an uplink packet and with the destination address of a downlink one. -/
@[req "REQ-29244-5.16-004" "REQ-29244-5.16-005"]
def matchFramedRoute (route : Option FieldMatch) (pkt : UserPacket) : Bool :=
  matchField route (match pkt.dir with
    | .uplink => pkt.hdr.innerUeIp
    | .downlink => pkt.hdr.innerDstIp)

/-- Check whether a packet matches all outer and inner match fields of a PDI. -/
@[req "REQ-29244-5.2.1-041" "REQ-29244-7.5.2.2-032" "REQ-29244-7.5.2.2-034"
  "REQ-29244-7.5.2.2-054"]
def MatchPdi.matchesPacket (pdi : MatchPdi) (pkt : UserPacket) : Bool :=
  matchField pdi.sourceInterface pkt.hdr.sourceInterface &&
  (match pdi.trafficEndpointId, pkt.hdr.trafficEndpointId with
   | none, _ => true
   | some tid, some ptid => tid == ptid
   | some _, none => false) &&
  matchField pdi.outerLocalFTeid pkt.hdr.outerLocalFTeid &&
  matchField pdi.outerIp pkt.hdr.outerIp &&
  matchField pdi.innerUeIp pkt.hdr.innerUeIp &&
  matchField pdi.innerSdfTag pkt.hdr.innerSdfTag &&
  matchFramedRoute pdi.framedRoute pkt &&
  matchField pdi.ipMulticastAddr pkt.hdr.innerDstIp &&
  (match pdi.mbsSessionId, pkt.hdr.mbsSessionId with
   | none, _ => true
   | some sid, some psid => sid == psid
   | some _, none => false)

/-- Packet Detection Rule (PDR) associating a PDI and precedence with rule IDs. -/
structure Pdr where
  /-- PDR identifier unique within a PFCP session. -/
  pdrId : RuleId
  /-- Configured precedence (smaller numeric value means higher precedence). -/
  precedence : Nat
  /-- Traffic direction this PDR applies to. -/
  dir : Direction
  /-- Packet Detection Information defining packet matching. -/
  pdi : MatchPdi
  /-- Associated Forwarding Action Rule ID (mandatory in valid provisioned PDRs). -/
  farId : Option RuleId := none
  /-- Associated QoS Enforcement Rule IDs (zero, one, or more). -/
  qerIds : List RuleId := []
  /-- Associated Usage Reporting Rule IDs (zero, one, or more). -/
  urrIds : List RuleId := []
  /-- Optional associated Multi-Access Rule ID (at most one, for MA-PDU). -/
  marId : Option RuleId := none
  /-- True if this PDR is preconfigured (retained across session deletion). -/
  preconfigured : Bool := false
  /-- True if this PDR is a catch-all wildcard PDR in a separate session. -/
  isCatchAll : Bool := false
  /-- True if uplink QoS flow binding verification is enabled (Reflective QoS). -/
  ulQosFlowBindingCheck : Bool := false
  /-- Operator-configurable timeout ticks for UL QoS flow binding verification. -/
  ulQosBindingTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Effective precedence used by the UP function during lookup.
A catch-all wildcard PDR is always assigned the lowest precedence. -/
@[req "REQ-29244-5.2.1-024"]
def Pdr.effectivePrecedence (p : Pdr) : Nat :=
  if p.isCatchAll || p.pdi.isAllWildcard then lowestPrecedence else p.precedence

/-- Check whether a packet matches a PDR (direction and PDI match fields). -/
def Pdr.matchesPacket (p : Pdr) (pkt : UserPacket) : Bool :=
  p.dir == pkt.dir && p.pdi.matchesPacket pkt

/-! ## FAR and Apply Action (clause 5.2.3) -/

/-- Apply Action flags from TS 29.244 clause 8.2.26. -/
structure ApplyAction where
  /-- Drop packets (`DROP`). -/
  drop : Bool := false
  /-- Forward packets (`FORW`). -/
  forw : Bool := false
  /-- Buffer packets (`BUFF`). -/
  buff : Bool := false
  /-- Notify CP about first DL packet being buffered (`NOCP`). -/
  nocp : Bool := false
  /-- Duplicate packets (`DUPL`). -/
  dupl : Bool := false
  /-- Accept UE request to join an IP multicast group (`IPMA`). -/
  ipma : Bool := false
  /-- Deny UE request to join an IP multicast group (`IPMD`). -/
  ipmd : Bool := false
  /-- Duplicate packets for redundant transmission (`DFRT`). -/
  dfrt : Bool := false
  /-- Eliminate duplicate packets for redundant transmission (`EDRT`). -/
  edrt : Bool := false
  /-- Notify CP about first discarded DL packet per SDF (`DDPN`, requires DDDS). -/
  ddpn : Bool := false
  /-- Notify CP about first buffered DL packet per SDF (`BDPN`, requires DDDS). -/
  bdpn : Bool := false
  /-- Forward MBS data via multicast LL SSM address (`FSSM`). -/
  fssm : Bool := false
  /-- Forward and replicate MBS data via unicast GTP-U tunnels (`MBSU`). -/
  mbsu : Bool := false
  deriving DecidableEq, Repr

/-- Valid combinations allowing `DUPL` together with `DROP`, `FORW`, or `BUFF`. -/
@[req "REQ-29244-5.2.3.1-015"]
def ApplyAction.validDuplCombination (a : ApplyAction) : Bool :=
  !a.dupl || (a.drop || a.forw || a.buff)

/-- Valid combination allowing `FORW` together with `DFRT` (redundant TX). -/
@[req "REQ-29244-5.2.3.1-016"]
def ApplyAction.validRedundantTx (a : ApplyAction) : Bool :=
  !a.dfrt || a.forw

/-- Valid combination allowing `FORW` together with `EDRT` (redundant RX dedup). -/
@[req "REQ-29244-5.2.3.1-017"]
def ApplyAction.validRedundantRx (a : ApplyAction) : Bool :=
  !a.edrt || a.forw

/-- Forwarding Parameters IE attached to a FAR. -/
structure ForwardingParams where
  /-- Destination interface tag (e.g. Access, Core, CP function). -/
  destinationInterface : Nat
  /-- True when forwarding targets the CP function. -/
  toCpFunction : Bool := false
  /-- Optional outer header creation tag/TEID. -/
  outerHeaderTeid : Option Nat := none
  /-- Optional Linked Traffic Endpoint ID (requires PDI optimization feature). -/
  linkedTrafficEndpointId : Option Nat := none
  deriving DecidableEq, Repr

/-- Duplicating Parameters IE attached to a FAR when `DUPL` is set. -/
structure DuplicatingParams where
  /-- Destination interface for duplicated copy. -/
  destinationInterface : Nat
  /-- Optional outer header TEID for duplicated copy. -/
  outerHeaderTeid : Option Nat := none
  deriving DecidableEq, Repr

/-- MBS Multicast Parameters IE for `FSSM` forwarding to an LL SSM address. -/
structure MbsMulticastParams where
  /-- Low Layer Source Specific Multicast address. -/
  llSsmAddress : IpVal
  deriving DecidableEq, Repr

/-- MBS Unicast Parameters IE entry for `MBSU` replication to a GTP-U peer. -/
structure MbsUnicastParams where
  /-- Remote GTP-U peer IP address (PSA UPF or NG-RAN). -/
  peerIp : IpVal
  /-- Remote GTP-U tunnel endpoint identifier. -/
  teid : Nat
  deriving DecidableEq, Repr

/-- Redundant Transmission Forwarding Parameters IE (`DFRT`). -/
structure RedundantTxForwardingParams where
  /-- Secondary tunnel peer IP address. -/
  secondaryPeerIp : IpVal
  /-- Secondary tunnel TEID. -/
  secondaryTeid : Nat
  deriving DecidableEq, Repr

/-- Redundant Transmission Detection Parameters IE (`EDRT`). -/
structure RedundantTxDetectionParams where
  /-- Sequence window size for duplicate packet elimination. -/
  windowSize : Nat
  deriving DecidableEq, Repr

/-- Header Enrichment IE for uplink traffic (requires `HEEU`). -/
structure HeaderEnrichment where
  /-- Header field name (e.g. `MSISDN`, `IMSI`). -/
  fieldName : String
  /-- Header field value inserted into UL traffic. -/
  fieldValue : String
  deriving DecidableEq, Repr

/-- Header Handling Control Rule IE (requires `USHPH`). -/
structure HeaderHandlingRule where
  /-- Rule name or protocol identifier. -/
  protocolTag : String
  /-- Opaque control rule specification. -/
  actionTag : String
  deriving DecidableEq, Repr

/-- Forwarding Action Rule (FAR) configuring packet handling instructions. -/
structure Far where
  /-- FAR identifier unique within a PFCP session. -/
  farId : RuleId
  /-- Active action flags governing how matching packets are processed. -/
  applyAction : ApplyAction
  /-- Optional forwarding parameters (retained across idle/connected transitions). -/
  forwardingParams : Option ForwardingParams := none
  /-- Optional duplicating parameters (`DUPL`). -/
  duplicatingParams : Option DuplicatingParams := none
  /-- Optional MBS multicast parameters (`FSSM`). -/
  mbsMulticastParams : Option MbsMulticastParams := none
  /-- MBS unicast replication parameters (`MBSU`). -/
  mbsUnicastParams : List MbsUnicastParams := []
  /-- Optional reference to session-level BAR supplying buffering parameters. -/
  barId : Option RuleId := none
  /-- Optional redundant transmission forwarding parameters (`DFRT`). -/
  redundantTxForwardingParams : Option RedundantTxForwardingParams := none
  /-- Optional redundant transmission detection parameters (`EDRT`). -/
  redundantTxDetectionParams : Option RedundantTxDetectionParams := none
  /-- Optional uplink header enrichment IEs (`HEEU`). -/
  headerEnrichment : List HeaderEnrichment := []
  /-- Optional payload header handling control rules (`USHPH`). -/
  headerHandlingRules : List HeaderHandlingRule := []
  /-- True if this FAR is preconfigured (retained across session deletion). -/
  preconfigured : Bool := false
  deriving DecidableEq, Repr

/-- Update only the `ApplyAction` of a FAR while keeping forwarding, buffering,
and duplicating parameters intact (e.g. during idle/connected transitions). -/
@[req "REQ-29244-5.2.1-009"]
def setFarApplyAction (f : Far) (action : ApplyAction) : Far :=
  { f with applyAction := action }

/-- Updating `ApplyAction` preserves `forwardingParams`, `barId`, and `duplicatingParams`. -/
theorem setFarApplyAction_preserves_params (f : Far) (action : ApplyAction) :
    (setFarApplyAction f action).forwardingParams = f.forwardingParams ∧
    (setFarApplyAction f action).barId = f.barId ∧
    (setFarApplyAction f action).duplicatingParams = f.duplicatingParams := by
  exact ⟨rfl, rfl, rfl⟩

/-- Feature guard for attaching Header Enrichment IEs to a FAR. -/
@[req "REQ-29244-5.2.3.1-021"]
def canAttachHeaderEnrichment (caps : UpForwardingFeatures) (f : Far) : Bool :=
  f.headerEnrichment.isEmpty || caps.heeu

/-- Enrich an uplink packet's header tag when header enrichment IEs are present. -/
@[req "REQ-29244-5.2.3.1-022"]
def applyUlHeaderEnrichment (caps : UpForwardingFeatures) (f : Far) (pkt : UserPacket) :
    UserPacket :=
  if pkt.dir == .uplink && caps.heeu then
    match f.headerEnrichment with
    | [] => pkt
    | hes =>
      let tags := hes.map fun he => he.fieldName ++ "=" ++ he.fieldValue
      { pkt with headerTag := some (";".intercalate tags) }
  else pkt

/-- DL packets are never modified by UL header enrichment. -/
theorem applyUlHeaderEnrichment_noop_on_dl (caps : UpForwardingFeatures) (f : Far)
    (pkt : UserPacket) (h : pkt.dir = .downlink) :
    applyUlHeaderEnrichment caps f pkt = pkt := by
  simp [applyUlHeaderEnrichment, h]

/-- Feature guard for attaching Header Handling Control Rule IEs to a FAR. -/
@[req "REQ-29244-5.2.3.1-023"]
def canAttachHeaderHandling (caps : UpForwardingFeatures) (f : Far) : Bool :=
  f.headerHandlingRules.isEmpty || caps.ushph

/-- With PDI optimisation the CP function may include the Linked Traffic Endpoint ID: the
Traffic Endpoint allocated for this session, if there is one, to receive the traffic of the
reverse direction. `allocated` gives the direction and ID of each Traffic Endpoint of the
session, `dir` the direction of the traffic of the FAR. -/
@[req "REQ-29244-5.2.3.1-024"]
def linkedTrafficEndpoint (caps : UpForwardingFeatures) (requested : Bool)
    (allocated : List (Direction × Nat)) (dir : Direction) : Option Nat :=
  if caps.pdiOpt && requested then (allocated.find? fun e => e.1 != dir).map (·.2) else none

/-- Feature guard for setting a Linked Traffic Endpoint ID in forwarding parameters. -/
def canSetLinkedTeid (caps : UpForwardingFeatures) (fp : ForwardingParams) : Bool :=
  fp.linkedTrafficEndpointId.isNone || caps.pdiOpt

/-- Downlink Data Report payload generated in a PFCP Session Report Request. -/
structure DlDataReport where
  /-- PDR identifiers for which downlink data arrived. -/
  pdrIds : List RuleId
  /-- Optional sum of DL packet sizes in bytes (MT-EDT or MT-SDT). -/
  dlPacketSizeSum : Option Nat := none
  /-- Optional QFI for per-QoS-flow reporting in 5GC or MT-SDT. -/
  qfi : Option Nat := none
  /-- PFCP message header targeting the CP function. -/
  header : Header
  deriving DecidableEq, Repr

/-- Build a PFCP Session Report Request carrying a Downlink Data Report. -/
def buildDlDataReport (cpSeid : Seid) (seq : Nat) (pdrIds : List RuleId)
    (qfi : Option Nat := none) (dlPacketSizeSum : Option Nat := none) : DlDataReport :=
  { pdrIds := pdrIds
    dlPacketSizeSum := dlPacketSizeSum
    qfi := qfi
    header := { messageType := msgTypeSessionReportReq, seid := some cpSeid, sequence := seq } }

/-- Kind of CP notification emitted during FAR evaluation. -/
inductive CpNotifyKind where
  /-- First DL packet being buffered (`NOCP`). -/
  | firstDlBuffered
  /-- First discarded DL packet per SDF (`DDPN`). -/
  | firstDlDiscardedSdf
  /-- First buffered DL packet per SDF (`BDPN`). -/
  | firstDlBufferedSdf
  deriving DecidableEq, Repr

/-- Output descriptor of applying a FAR to a single packet. -/
structure FarActionOutput where
  /-- Packets forwarded via `FORW`. -/
  forwarded : List (ForwardingParams × UserPacket) := []
  /-- Packets duplicated via `DUPL`. -/
  duplicated : List (DuplicatingParams × UserPacket) := []
  /-- Packets sent to an MBS LL SSM multicast address via `FSSM`. -/
  mbsMulticast : List (MbsMulticastParams × UserPacket) := []
  /-- Packets replicated to MBS unicast GTP-U peers via `MBSU`. -/
  mbsUnicast : List (MbsUnicastParams × UserPacket) := []
  /-- Packets duplicated for redundant transmission via `DFRT`. -/
  redundantForwarded : List (RedundantTxForwardingParams × UserPacket) := []
  /-- Packets buffered locally via `BUFF`. -/
  buffered : List UserPacket := []
  /-- True if the packet was dropped via `DROP` (or duplicate elimination `EDRT`). -/
  dropped : Bool := false
  /-- Outcome of an IP multicast group join request (`some true` = accept, `some false` = deny). -/
  ipMulticastDecision : Option Bool := none
  /-- Notifications triggered toward the CP function. -/
  notifications : List CpNotifyKind := []
  deriving DecidableEq, Repr

/-- Total number of outgoing packet copies emitted by a `FarActionOutput`. -/
def FarActionOutput.forwardedCount (o : FarActionOutput) : Nat :=
  o.forwarded.length + o.duplicated.length + o.mbsMulticast.length +
    o.mbsUnicast.length + o.redundantForwarded.length

/-- Apply `DDPN` notification rule when a DL packet is discarded (buffer full or direct drop). -/
def ddpnTriggered (caps : UpForwardingFeatures) (a : ApplyAction) (dir : Direction)
    (alreadyNotifiedSdf : Bool) (discarded : Bool) : Bool :=
  caps.ddds && a.ddpn && (dir == .downlink) && discarded && !alreadyNotifiedSdf

/-- Apply `BDPN` notification rule when the first DL packet for an SDF is buffered. -/
def bdpnTriggered (caps : UpForwardingFeatures) (a : ApplyAction) (dir : Direction)
    (alreadyNotifiedSdf : Bool) (bufferedNow : Bool) : Bool :=
  caps.ddds && a.bdpn && (dir == .downlink) && bufferedNow && !alreadyNotifiedSdf

/-- Apply `NOCP` notification rule for first DL packet buffered per FAR (EPC)
or per QoS flow for a given FAR (5GC). -/
@[req "REQ-29244-5.2.3.1-008"]
def nocpTriggered (rat : RatKind) (a : ApplyAction) (dir : Direction)
    (notifiedFar : Bool) (notifiedQfis : List Nat) (qfi : Nat) : Bool :=
  a.buff && a.nocp && (dir == .downlink) &&
    match rat with
    | .epc => !notifiedFar
    | .fiveGc => !(notifiedQfis.contains qfi)

/-- Check if the `FORW` branch forwards a packet. -/
@[req "REQ-29244-5.2.3.1-004"]
def evalForwardBranch (f : Far) (pkt : UserPacket) : List (ForwardingParams × UserPacket) :=
  if f.applyAction.forw then
    match f.forwardingParams with
    | some fp => [(fp, pkt)]
    | none => []
  else []

/-- Check if the `DUPL` branch duplicates a packet. -/
@[req "REQ-29244-5.2.3.1-011"]
def evalDuplicateBranch (f : Far) (pkt : UserPacket) : List (DuplicatingParams × UserPacket) :=
  if f.applyAction.dupl then
    match f.duplicatingParams with
    | some dp => [(dp, pkt)]
    | none => []
  else []

/-- Check if the `FSSM` or `MBSU` branches forward MBS session data. -/
@[req "REQ-29244-5.2.1-007" "REQ-29244-5.2.3.1-005" "REQ-29244-5.2.3.1-006"]
def evalMbsBranches (f : Far) (pkt : UserPacket) :
    List (MbsMulticastParams × UserPacket) × List (MbsUnicastParams × UserPacket) :=
  let mc :=
    if f.applyAction.fssm then
      match f.mbsMulticastParams with
      | some mp => [(mp, pkt)]
      | none => []
    else []
  let uc :=
    if f.applyAction.mbsu then
      f.mbsUnicastParams.map (fun up => (up, pkt))
    else []
  (mc, uc)

/-- Check if the `DFRT` branch emits a redundant transmission copy. -/
@[req "REQ-29244-5.2.3.1-013"]
def evalRedundantTxBranch (f : Far) (pkt : UserPacket) :
    List (RedundantTxForwardingParams × UserPacket) :=
  if f.applyAction.dfrt then
    match f.redundantTxForwardingParams with
    | some rp => [(rp, pkt)]
    | none => []
  else []

/-- Check if `EDRT` eliminates a duplicate redundant packet. -/
@[req "REQ-29244-5.2.3.1-014"]
def evalRedundantEliminate (f : Far) (seenIds : List Nat) (pkt : UserPacket) : Bool :=
  f.applyAction.edrt && f.redundantTxDetectionParams.isSome && seenIds.contains pkt.packetId

/-- Evaluate IP multicast join accept (`IPMA`) or deny (`IPMD`) flags. -/
@[req "REQ-29244-5.2.1-005" "REQ-29244-5.2.3.1-012"]
def evalIpMulticastJoin (a : ApplyAction) (pkt : UserPacket) : Option Bool :=
  if pkt.hdr.isIpMulticastJoin then
    if a.ipma then some true
    else if a.ipmd then some false
    else none
  else none

/-- Apply a FAR to a user-plane packet, producing forwarded/duplicated/buffered
outputs, drop status, multicast decision, and CP notification triggers. -/
@[req "REQ-29244-5.2.1-004" "REQ-29244-5.2.1-006" "REQ-29244-5.2.3.1-003"]
def applyFarAction (caps : UpForwardingFeatures) (rat : RatKind) (f : Far)
    (pkt : UserPacket) (seenRedundantIds : List Nat := [])
    (bufferExceeded : Bool := false) (notifiedFar : Bool := false)
    (notifiedQfis : List Nat := []) (notifiedSdfDiscarded : Bool := false)
    (notifiedSdfBuffered : Bool := false) : FarActionOutput :=
  let pkt' := applyUlHeaderEnrichment caps f pkt
  let a := f.applyAction
  let elim := evalRedundantEliminate f seenRedundantIds pkt'
  let droppedNow := a.drop || elim
  let fwd := if elim then [] else evalForwardBranch f pkt'
  let dupl := evalDuplicateBranch f pkt'
  let (mbsMc, mbsUc) := evalMbsBranches f pkt'
  let rtx := evalRedundantTxBranch f pkt'
  let buf := if a.buff && !bufferExceeded && !droppedNow then [pkt'] else []
  let discardedByBuf := a.buff && bufferExceeded && !droppedNow
  let notifs :=
    (if nocpTriggered rat a pkt'.dir notifiedFar notifiedQfis pkt'.hdr.qfi then
      [CpNotifyKind.firstDlBuffered] else []) ++
    (if ddpnTriggered caps a pkt'.dir notifiedSdfDiscarded (droppedNow || discardedByBuf) then
      [CpNotifyKind.firstDlDiscardedSdf] else []) ++
    (if bdpnTriggered caps a pkt'.dir notifiedSdfBuffered (!buf.isEmpty) then
      [CpNotifyKind.firstDlBufferedSdf] else [])
  { forwarded := fwd
    duplicated := dupl
    mbsMulticast := mbsMc
    mbsUnicast := mbsUc
    redundantForwarded := rtx
    buffered := buf
    dropped := droppedNow || discardedByBuf
    ipMulticastDecision := evalIpMulticastJoin a pkt'
    notifications := notifs }

/-- `BUFF` holds the packet in the buffer while there is room and the packet is not dropped. -/
@[req "REQ-29244-8.2.26-004"]
theorem applyFarAction_buff_holds (caps : UpForwardingFeatures) (rat : RatKind)
    (f : Far) (pkt : UserPacket) (seen : List Nat) (nf : Bool) (nq : List Nat) (nd nb : Bool)
    (hBuff : f.applyAction.buff = true) (hDrop : f.applyAction.drop = false)
    (hEdrt : f.applyAction.edrt = false) :
    (applyFarAction caps rat f pkt seen false nf nq nd nb).buffered =
      [applyUlHeaderEnrichment caps f pkt] := by
  simp [applyFarAction, evalRedundantEliminate, hBuff, hDrop, hEdrt]

/-- `MBSU` sends one unicast copy of the packet to each remote peer. -/
@[req "REQ-29244-8.2.26-016"]
theorem evalMbsBranches_mbsu_replicates (f : Far) (pkt : UserPacket)
    (h : f.applyAction.mbsu = true) :
    (evalMbsBranches f pkt).2.map Prod.fst = f.mbsUnicastParams ∧
      ∀ c ∈ (evalMbsBranches f pkt).2, c.2 = pkt := by
  constructor
  · simp [evalMbsBranches, h, Function.comp_def]
  · intro c hc
    simp only [evalMbsBranches, h, ite_true, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    rfl

/-- A pure drop FAR (`DROP` set and all forwarding/duplicating/MBS/DFRT flags clear)
forwards nothing. -/
@[req "REQ-29244-5.2.3.1-003"]
theorem applyFarAction_drop_forwards_nothing (caps : UpForwardingFeatures) (rat : RatKind)
    (f : Far) (pkt : UserPacket) (seen : List Nat) (bufEx nf : Bool) (nq : List Nat)
    (nd nb : Bool)
    (hDrop : f.applyAction.drop = true)
    (hForw : f.applyAction.forw = false)
    (hDupl : f.applyAction.dupl = false)
    (hFssm : f.applyAction.fssm = false)
    (hMbsu : f.applyAction.mbsu = false)
    (hDfrt : f.applyAction.dfrt = false) :
    (applyFarAction caps rat f pkt seen bufEx nf nq nd nb).dropped = true ∧
    (applyFarAction caps rat f pkt seen bufEx nf nq nd nb).forwardedCount = 0 ∧
    (applyFarAction caps rat f pkt seen bufEx nf nq nd nb).buffered = [] := by
  simp [applyFarAction, FarActionOutput.forwardedCount, evalForwardBranch,
    evalDuplicateBranch, evalMbsBranches, evalRedundantTxBranch,
    hDrop, hForw, hDupl, hFssm, hMbsu, hDfrt]

/-! ## BAR and buffering semantics (clause 5.2.4) -/

/-- Extended DL Buffering Notification Policy IE (clause 5.2.4.1 / 5.2.4.2). -/
structure EdbnPolicy where
  /-- EDBN bit: when `true`, notify CP of first buffered DL packet per QoS flow
  for a given FAR during the DL Buffering Duration. -/
  edbn : Bool
  deriving DecidableEq, Repr

/-- MT-EDT Control Information IE (SGW-U). -/
structure MtEdtControl where
  /-- Report sum of DL data packet sizes in bytes in Downlink Data Report. -/
  reportDlSizeSum : Bool := true
  deriving DecidableEq, Repr

/-- MT-SDT Control Information IE (UPF). -/
structure MtSdtControl where
  /-- Report sum of DL data packet sizes in bytes per QoS flow in Downlink Data Report. -/
  reportDlSizeSumPerQfi : Bool := true
  deriving DecidableEq, Repr

/-- Source PFCP message carrying a BAR creation or modification. -/
inductive BarMsgKind where
  | sessionEstReq
  | sessionModReq
  | sessionReportResp
  deriving DecidableEq, Repr

/-- Buffering Action Rule (BAR) providing session-level buffering parameters. -/
structure Bar where
  /-- BAR identifier unique within a PFCP session. -/
  barId : RuleId
  /-- Optional Downlink Data Notification Delay (EPC). -/
  ddnDelay : Option Nat := none
  /-- Optional extended DL Buffering Duration. -/
  dlBufferingDuration : Option Nat := none
  /-- Optional DL Buffering Suggested Packet Count (extended DL buffering). -/
  dlBufferingSuggestedPacketCount : Option Nat := none
  /-- Optional Suggested Buffering Packet Count (UDBC, UL or DL). -/
  suggestedBufferingPacketCount : Option Nat := none
  /-- Optional Extended DL Buffering Notification Policy (EDBNC). -/
  edbnPolicy : Option EdbnPolicy := none
  /-- Optional MT-EDT Control Information (SGW-U). -/
  mtEdtControl : Option MtEdtControl := none
  /-- Optional MT-SDT Control Information (UPF). -/
  mtSdtControl : Option MtSdtControl := none
  deriving DecidableEq, Repr

/-- Feature guard for provisioning `dlBufferingDuration`. -/
def canProvisionDlBufferingDuration (caps : UpForwardingFeatures) (msg : BarMsgKind) : Bool :=
  match msg with
  | .sessionReportResp => caps.dlbd
  | .sessionModReq => caps.dbdm
  | .sessionEstReq => caps.dlbd || caps.dbdm

/-- Feature guard for provisioning `dlBufferingSuggestedPacketCount` in Report Response. -/
def canProvisionDlBufferingSuggestedCountInReportResp (caps : UpForwardingFeatures) : Bool :=
  caps.dlbd

/-- Feature guard for provisioning `dlBufferingSuggestedPacketCount` in Modification Request. -/
@[req "REQ-29244-5.2.4.2-004"]
def canProvisionDlBufferingSuggestedCountInModReq (caps : UpForwardingFeatures) : Bool :=
  caps.dbdm

/-- Feature guard for provisioning `suggestedBufferingPacketCount` (UDBC). -/
def canProvisionSuggestedBufferingPacketCount (caps : UpForwardingFeatures) : Bool :=
  caps.udbc

/-- Feature guard for setting `EDBNC` feature advertisement. -/
@[req "REQ-29244-5.2.4.1-010"]
def canSetEdbnPolicy (caps : UpForwardingFeatures) (b : Bar) : Bool :=
  b.edbnPolicy.isNone || (caps.edbnc && b.dlBufferingDuration.isSome)

/-- Feature guard for `MT-EDT` Control Information on SGW-U. -/
def canSetMtEdt (caps : UpForwardingFeatures) (b : Bar) : Bool :=
  b.mtEdtControl.isNone || caps.mtEdt

/-- Feature guard for `MT-SDT` Control Information on UPF. -/
def canSetMtSdt (caps : UpForwardingFeatures) (b : Bar) : Bool :=
  b.mtSdtControl.isNone || caps.mtSdt

/-- Sum of the sizes, in bytes, of the downlink packets among `held`. -/
def dlDataBytes (held : List UserPacket) : Nat :=
  ((held.filter (·.dir == .downlink)).map (·.sizeBytes)).sum

/-- Downlink Data Report of an SGW-U. With MT-EDT supported and MT-EDT Control Information in
the BAR, the report carries the sum of the sizes of the buffered DL data packets. -/
@[req "REQ-29244-5.2.4.1-007"]
def mtEdtDataReport (caps : UpForwardingFeatures) (b : Bar) (cpSeid : Seid) (seq : Nat)
    (pdrIds : List RuleId) (held : List UserPacket) : DlDataReport :=
  buildDlDataReport cpSeid seq pdrIds none
    (if caps.mtEdt && b.mtEdtControl.any (·.reportDlSizeSum) then some (dlDataBytes held)
     else none)

/-- Downlink Data Reports of a UPF. With MT-SDT supported and MT-SDT Control Information in the
BAR, there is one report per QoS flow with buffered DL data, carrying the sum of the sizes of
the DL data packets of that flow. -/
@[req "REQ-29244-5.2.4.1-008"]
def mtSdtDataReports (caps : UpForwardingFeatures) (b : Bar) (cpSeid : Seid) (seq : Nat)
    (pdrIds : List RuleId) (held : List UserPacket) : List DlDataReport :=
  if caps.mtSdt && b.mtSdtControl.any (·.reportDlSizeSumPerQfi) then
    (((held.filter (·.dir == .downlink)).map (·.hdr.qfi)).eraseDups).map fun q =>
      buildDlDataReport cpSeid seq pdrIds (some q)
        (some (dlDataBytes (held.filter (·.hdr.qfi == q))))
  else [buildDlDataReport cpSeid seq pdrIds]

/-- Determine whether a notification is sent during extended DL buffering
when `EDBN` is set to 1. -/
@[req "REQ-29244-5.2.4.1-011" "REQ-29244-5.2.4.2-006"]
def shouldNotifyDuringExtendedBuffering (caps : UpForwardingFeatures) (b : Bar)
    (durationOver : Bool) (alreadyNotified : List (RuleId × Nat)) (farId : RuleId)
    (qfi : Nat) : Bool :=
  caps.edbnc &&
  b.dlBufferingDuration.isSome && !durationOver &&
  (b.edbnPolicy.map (·.edbn) == some true) &&
  !(alreadyNotified.contains (farId, qfi))

/-- While the DL Buffering Duration of the BAR runs, the arrival of DL data is not notified,
except where the Extended DL Buffering Notification Policy asks for it. -/
def dlNotificationQuiet (caps : UpForwardingFeatures) (b : Bar) (durationOver : Bool)
    (alreadyNotified : List (RuleId × Nat)) (farId : RuleId) (qfi : Nat) : Bool :=
  !durationOver && b.dlBufferingDuration.isSome &&
  !shouldNotifyDuringExtendedBuffering caps b durationOver alreadyNotified farId qfi

/-- Modify the Downlink Data Notification Delay in a BAR (EPC Session Mod Request). -/
@[req "REQ-29244-5.2.4.1-003"]
def modifyBarDdnDelay (caps : UpForwardingFeatures) (rat : RatKind) (msg : BarMsgKind)
    (b : Bar) (delay : Option Nat) : Option Bar :=
  if msg == .sessionModReq && rat == .epc && caps.ddnDelay then
    some { b with ddnDelay := delay }
  else none

/-- Modify DDN delay (EPC only), DL Buffering Duration (with optional EDBN policy), and/or
DL Buffering Suggested Packet Count in Session Report Response or Modification Request.
A parameter that is not provided keeps its value. -/
@[req "REQ-29244-5.2.4.1-004"]
def modifyBarExtendedParams (caps : UpForwardingFeatures) (rat : RatKind) (msg : BarMsgKind)
    (b : Bar) (ddnDelay : Option Nat) (duration : Option Nat)
    (edbn : Option EdbnPolicy) (count : Option Nat) : Option Bar :=
  let msgOk := msg == .sessionReportResp || msg == .sessionModReq
  let durOk := duration.isNone || canProvisionDlBufferingDuration caps msg
  let cntOk := count.isNone ||
    (match msg with
     | .sessionReportResp => canProvisionDlBufferingSuggestedCountInReportResp caps
     | .sessionModReq => canProvisionDlBufferingSuggestedCountInModReq caps
     | .sessionEstReq => false)
  let edbnOk := edbn.isNone || (caps.edbnc && duration.isSome)
  let ddnOk := ddnDelay.isNone || (rat == .epc && caps.ddnDelay)
  if msgOk && ddnOk && durOk && cntOk && edbnOk then
    some { b with
      ddnDelay := ddnDelay.orElse (fun _ => b.ddnDelay)
      dlBufferingDuration := duration.orElse (fun _ => b.dlBufferingDuration)
      dlBufferingSuggestedPacketCount :=
        count.orElse (fun _ => b.dlBufferingSuggestedPacketCount)
      edbnPolicy := if duration.isSome then edbn else b.edbnPolicy }
  else none

/-- A DL Buffering Duration can be provided only to a UP function that supports it in that
message, and the UP function then buffers the DL data without further notification. -/
@[req "REQ-29244-5.2.4.2-002"]
theorem provided_duration_buffers_quietly (caps : UpForwardingFeatures) (rat : RatKind)
    (msg : BarMsgKind) (b b' : Bar) (d : Nat) (notified : List (RuleId × Nat))
    (farId : RuleId) (qfi : Nat)
    (h : modifyBarExtendedParams caps rat msg b none (some d) none none = some b') :
    canProvisionDlBufferingDuration caps msg = true ∧
      dlNotificationQuiet caps b' false notified farId qfi = true := by
  unfold modifyBarExtendedParams at h
  simp only [Option.isNone_none, Option.isNone_some, Bool.true_or, Bool.false_or,
    Bool.and_true] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    refine ⟨hc.2, ?_⟩
    simp [dlNotificationQuiet, shouldNotifyDuringExtendedBuffering]
  · cases h

/-- Provide the UDBC Suggested Buffering Packet Count IE in a BAR being created (`creating`,
in a Session Establishment or Modification Request) or modify it afterwards (in a Session
Modification Request or a Session Report Response). -/
@[req "REQ-29244-5.2.4.1-005"]
def modifyBarSuggestedPacketCount (caps : UpForwardingFeatures) (msg : BarMsgKind)
    (creating : Bool) (b : Bar) (count : Option Nat) : Option Bar :=
  let msgOk :=
    if creating then msg == .sessionEstReq || msg == .sessionModReq
    else msg == .sessionModReq || msg == .sessionReportResp
  if caps.udbc && msgOk then
    some { b with suggestedBufferingPacketCount := count }
  else none

/-- End extended DL buffering: clear `dlBufferingDuration` and
`dlBufferingSuggestedPacketCount` from the BAR without waiting for CP deletion. -/
def endExtendedBuffering (b : Bar) : Bar :=
  { b with
    dlBufferingDuration := none
    dlBufferingSuggestedPacketCount := none }

/-- Extended buffering ending for the BAR `barId` removes its parameters. -/
def endExtendedBufferingOf (barId : Option RuleId) (b : Bar) : Bar :=
  if barId == some b.barId then endExtendedBuffering b else b

/-- Ending extended buffering removes both duration and suggested packet count. -/
theorem endExtendedBuffering_clears_params (b : Bar) :
    (endExtendedBuffering b).dlBufferingDuration = none ∧
    (endExtendedBuffering b).dlBufferingSuggestedPacketCount = none :=
  ⟨rfl, rfl⟩

/-- Entry stored in a UP function packet buffer. -/
structure BufferEntry where
  /-- Buffered packet (preserved until release). -/
  packet : UserPacket
  /-- Associated FAR ID that requested buffering. -/
  farId : RuleId
  deriving DecidableEq, Repr

/-- Session-level packet buffer state managed under a BAR. -/
structure BufferState where
  /-- Currently buffered packets in FIFO order. -/
  entries : List BufferEntry := []
  /-- True while buffering is active; cleared when new CP instruction releases the buffer. -/
  active : Bool := true
  /-- FAR IDs for which a DL packet notification was already sent (EPC). -/
  notifiedFarIds : List RuleId := []
  /-- `(farId, qfi)` pairs for which a DL packet notification was already sent (5GC). -/
  notifiedFarQfis : List (RuleId × Nat) := []
  /-- PDRs whose first buffered DL packet was notified (`BDPN`). -/
  notifiedBufferedPdrs : List RuleId := []
  /-- PDRs whose first discarded DL packet was notified (`DDPN`). -/
  notifiedDiscardedPdrs : List RuleId := []
  deriving DecidableEq, Repr

/-- Buffer a packet while buffering is active, up to the Suggested Buffering Packet Count of the
BAR if it has one, whatever the direction of the packet. A new instruction of the CP function
ends the buffering (`active`). -/
@[req "REQ-29244-5.32.2-002"]
def enqueueBufferedPacket (st : BufferState) (bar : Option Bar) (farId : RuleId)
    (pkt : UserPacket) : BufferState × Bool :=
  if !st.active then (st, false)
  else
    let limit :=
      match bar with
      | some b => b.dlBufferingSuggestedPacketCount.orElse
          (fun _ => b.suggestedBufferingPacketCount)
      | none => none
    match limit with
    | some maxPkts =>
      if st.entries.length < maxPkts then
        ({ st with entries := st.entries ++ [{ packet := pkt, farId := farId }] }, true)
      else (st, false)
    | none =>
      ({ st with entries := st.entries ++ [{ packet := pkt, farId := farId }] }, true)

/-- The UDBC Suggested Buffering Packet Count can be provided only to a UP function with UDBC,
and the UP function then holds packets of either direction up to that number while it has no
new instruction from the CP function. -/
@[req "REQ-29244-5.2.4.2-005"]
theorem suggested_count_bounds_buffer (caps : UpForwardingFeatures) (msg : BarMsgKind)
    (creating : Bool) (b b' : Bar) (n : Nat) (st : BufferState) (farId : RuleId)
    (pkt : UserPacket)
    (h : modifyBarSuggestedPacketCount caps msg creating b (some n) = some b')
    (hd : b.dlBufferingSuggestedPacketCount = none) (ha : st.active = true) :
    caps.udbc = true ∧
      ((enqueueBufferedPacket st (some b') farId pkt).2 = true ↔ st.entries.length < n) := by
  unfold modifyBarSuggestedPacketCount at h
  simp only at h
  split at h <;> split at h
  all_goals first
    | (cases h; done)
    | (rename_i hc
       simp only [Bool.and_eq_true] at hc
       cases h
       refine ⟨hc.1, ?_⟩
       by_cases hl : st.entries.length < n <;>
         simp [enqueueBufferedPacket, ha, hd, hl])

/-- Instruction received from the CP function to release buffered packets. -/
inductive BufferReleaseAction where
  /-- Drop all buffered packets (e.g. `DROBU = 1`). -/
  | dropAll
  /-- Forward buffered packets using the forwarding model (`alreadyProcessed = true`). -/
  | forwardAll
  deriving DecidableEq, Repr

/-- Result of releasing a buffer upon a new CP instruction. -/
structure BufferReleaseResult where
  /-- Updated (empty) buffer state. -/
  nextState : BufferState
  /-- Buffered packets marked as `alreadyProcessed = true` to forward (empty if dropped). -/
  toForward : List UserPacket
  /-- Buffered packets dropped. -/
  dropped : List UserPacket
  deriving DecidableEq, Repr

/-- Stop applying buffering on a new CP instruction and flush all buffered packets
by either dropping or forwarding them with `alreadyProcessed = true`. -/
@[req "REQ-29244-5.2.4.2-008"]
def releaseBufferOnNewInstruction (st : BufferState) (action : BufferReleaseAction) :
    BufferReleaseResult :=
  let processed := st.entries.map (fun e => { e.packet with alreadyProcessed := true })
  match action with
  | .dropAll =>
    { nextState := { entries := [], active := false, notifiedFarIds := [], notifiedFarQfis := [] }
      toForward := []
      dropped := processed }
  | .forwardAll =>
    { nextState := { entries := [], active := false, notifiedFarIds := [], notifiedFarQfis := [] }
      toForward := processed
      dropped := [] }

/-- What a new Apply Action of the FAR does to the packets held in the buffer: with `BUFF` the
UP function buffers (again); without it, buffering stops and the held packets are dropped with
`DROP` and forwarded with `FORW`. -/
def applyBufferingInstruction (st : BufferState) (a : ApplyAction) : BufferReleaseResult :=
  if a.buff then
    { nextState := { st with active := true }, toForward := [], dropped := [] }
  else if a.drop then releaseBufferOnNewInstruction st .dropAll
  else if a.forw then releaseBufferOnNewInstruction st .forwardAll
  else { nextState := st, toForward := [], dropped := [] }

/-- After a release, a FAR that asks for buffering again makes the UP function hold packets
again. -/
theorem buffering_resumes (st : BufferState) (x : BufferReleaseAction) (a : ApplyAction)
    (ha : a.buff = true) (farId : RuleId) (pkt : UserPacket) :
    (enqueueBufferedPacket
      (applyBufferingInstruction (releaseBufferOnNewInstruction st x).nextState a).nextState
      none farId pkt).2 = true := by
  simp [applyBufferingInstruction, ha, enqueueBufferedPacket]

/-- Enqueuing a packet under capacity keeps it in the buffer until release. -/
theorem enqueue_keeps_packet_in_buffer (st : BufferState) (farId : RuleId) (pkt : UserPacket)
    (hAct : st.active = true) :
    let res := enqueueBufferedPacket st none farId pkt
    res.2 = true ∧
    res.1.entries = st.entries ++ [{ packet := pkt, farId := farId }] := by
  simp [enqueueBufferedPacket, hAct]

/-- Releasing a buffer empties it and marks every released packet as already processed. -/
@[req "REQ-29244-5.2.4.2-008"]
theorem releaseBuffer_empties_and_marks_processed (st : BufferState)
    (action : BufferReleaseAction) :
    (releaseBufferOnNewInstruction st action).nextState.entries = [] ∧
    (releaseBufferOnNewInstruction st action).nextState.active = false ∧
    ((releaseBufferOnNewInstruction st action).toForward ++
     (releaseBufferOnNewInstruction st action).dropped).all (·.alreadyProcessed) = true := by
  cases action <;> simp [releaseBufferOnNewInstruction, List.all_map]

/-- Once the FAR of a buffered packet no longer asks for buffering, the packet is dropped, or
forwarded by applying that FAR as in the forwarding model, without the QoS enforcement and
usage measurement already done before it was buffered. `none` is a dropped packet. -/
@[req "REQ-29244-5.2.4.2-009"]
def releaseBuffered (caps : UpForwardingFeatures) (rat : RatKind) (fars : List Far)
    (st : BufferState) : List (Option FarActionOutput) :=
  st.entries.map fun e =>
    match fars.find? (fun f => f.farId == e.farId) with
    | some f =>
      if f.applyAction.forw && !f.applyAction.drop then
        some (applyFarAction caps rat f { e.packet with alreadyProcessed := true })
      else none
    | none => none

/-- CP-side state for optional extended DL buffering (clause 5.2.4.3). -/
structure CpExtendedBufferingState where
  /-- Local Extended Buffering time (5GS) or DL Data Buffer Expiration Time (EPS),
  kept at CP without provisioning to UP. -/
  localExpirationTime : Option Nat := none
  /-- Whether `NOCP` remains set to `true` to receive further DL notifications. -/
  keepNocp : Bool := true
  /-- True once user-plane connection is established. -/
  userPlaneEstablished : Bool := false
  /-- True when CP requested `DROBU = 1` in Session Modification Request. -/
  sentDrobu : Bool := false
  deriving DecidableEq, Repr

/-- CP-side extended buffering option. `requested` is the time derived from the Estimated
Maximum Wait time of the AMF or the DL Buffering Duration of the MME/SGSN, if they requested
extended buffering. A CP function that wishes to receive further DL data reports may keep that
time locally, without provisioning it to the UP function, with `NOCP = 1`. -/
@[req "REQ-29244-5.2.4.3-002"]
def cpKeepExtendedBufferingLocal (caps : UpForwardingFeatures) (requested : Option Nat)
    (wantsFurtherReports keepLocal : Bool) : Option CpExtendedBufferingState :=
  if caps.extendedDlBuffering && wantsFurtherReports && keepLocal then
    requested.map fun t =>
      { localExpirationTime := some t, keepNocp := true,
        userPlaneEstablished := false, sentDrobu := false }
  else none

/-- PFCP Session Modification Request asking the UP function to drop the buffered packets. -/
structure DrobuRequest where
  header : Header
  drobu : Bool := true
  deriving DecidableEq, Repr

/-- Handle expiry of the CP-side extended buffering timer: if the user plane
connection is still not established, the CP function may send `DROBU = 1` in a Session
Modification Request (`requestDrop`). -/
def cpHandleExtBufferExpiry (cpSeid : Seid) (seq : Nat) (requestDrop : Bool)
    (st : CpExtendedBufferingState) (now : Nat) :
    CpExtendedBufferingState × Option DrobuRequest :=
  match st.localExpirationTime with
  | some t =>
    if now ≥ t && !st.userPlaneEstablished && requestDrop then
      ({ st with sentDrobu := true, localExpirationTime := none },
       some { header :=
         { messageType := msgTypeSessionModReq, seid := some cpSeid, sequence := seq } })
    else (st, none)
  | none => (st, none)

/-- On `DROBU = 1` the UP function drops the buffered packets, forgets which arrivals it has
reported, and goes on buffering. -/
def dropBufferedOnDrobu (st : BufferState) : BufferState :=
  { (releaseBufferOnNewInstruction st .dropAll).nextState with active := true }

/-- On expiry with no user plane connection the CP function can request `DROBU = 1`; the UP
function then buffers further DL data again and has no arrival marked as reported, so the next
first DL data packet is reported anew. -/
@[req "REQ-29244-5.2.4.3-004"]
theorem expiry_drobu_restarts_buffering (cpSeid : Seid) (seq : Nat)
    (st : CpExtendedBufferingState) (now t : Nat) (up : BufferState) (farId : RuleId)
    (pkt : UserPacket) (hs : st.localExpirationTime = some t) (ht : t ≤ now)
    (hu : st.userPlaneEstablished = false) :
    (cpHandleExtBufferExpiry cpSeid seq true st now).2.map (·.drobu) = some true ∧
      (enqueueBufferedPacket (dropBufferedOnDrobu up) none farId pkt).2 = true ∧
      (dropBufferedOnDrobu up).notifiedFarQfis = [] ∧
      (dropBufferedOnDrobu up).notifiedFarIds = [] := by
  simp [cpHandleExtBufferExpiry, hs, ht, hu, dropBufferedOnDrobu,
    releaseBufferOnNewInstruction, enqueueBufferedPacket]

/-! ## QER, QoS enforcement, correlation, and Reflective QoS (clause 5.2.5) -/

/-- QoS Enforcement Rule Correlation ID used across PFCP sessions (e.g. APN-AMBR). -/
abbrev QerCorrelationId := Nat

/-- Gate status per direction for QER gating control. -/
inductive GateStatus where
  /-- Traffic allowed. -/
  | open
  /-- Traffic blocked (dropped). -/
  | closed
  deriving DecidableEq, Repr

/-- QoS rate control parameters (MBR, GBR, or Packet Rate enforcement). -/
structure QosControlParams where
  /-- Maximum Bit Rate limit in kbps (optional). -/
  mbrKbps : Option Nat := none
  /-- Guaranteed Bit Rate in kbps (optional). -/
  gbrKbps : Option Nat := none
  /-- Maximum Packet Rate limit in packets per interval (optional). -/
  packetRateLimit : Option Nat := none
  deriving DecidableEq, Repr

/-- QoS Enforcement Rule (QER) providing QoS actions for matching traffic. -/
structure Qer where
  /-- QER identifier unique within a PFCP session. -/
  qerId : RuleId
  /-- Optional Correlation ID linking QERs across sessions (APN-AMBR in EPC). -/
  correlationId : Option QerCorrelationId := none
  /-- Uplink gate status (gating control). -/
  ulGate : GateStatus := .open
  /-- Downlink gate status (gating control). -/
  dlGate : GateStatus := .open
  /-- Optional rate/packet control parameters. -/
  qosControl : Option QosControlParams := none
  /-- Optional DL flow level marking tag (application detection). -/
  dlFlowMark : Option Nat := none
  /-- Optional Service Class Indicator (SCI) marking for GERAN. -/
  sciMark : Option Nat := none
  /-- Reflective QoS Indication (`RQI`) bit for 5GC DL traffic. -/
  rqi : Bool := false
  /-- True if this QER is preconfigured (retained across session deletion). -/
  preconfigured : Bool := false
  deriving DecidableEq, Repr

/-- Equality of QER enforcement contents (excluding per-session `qerId` and `preconfigured`). -/
def Qer.sameContents (a b : Qer) : Bool :=
  a.correlationId == b.correlationId &&
  a.ulGate == b.ulGate &&
  a.dlGate == b.dlGate &&
  a.qosControl == b.qosControl &&
  a.dlFlowMark == b.dlFlowMark &&
  a.sciMark == b.sciMark &&
  a.rqi == b.rqi

/-- What is done with a QoS Enforcement Rule Correlation ID in one session. -/
structure CorrelationUse where
  /-- The ID sent to the UP function, if any. -/
  provided : Option QerCorrelationId
  /-- True when the UP function uses it to enforce the APN-AMBR. -/
  enforcesApnAmbr : Bool
  deriving DecidableEq, Repr

/-- The Correlation ID enforces the APN-AMBR only in EPC. For a PDU session that may move to
EPC later, the CP function may already provide it (`provideEarly`). -/
@[req "REQ-29244-5.2.1-015"]
def useCorrelationId (rat : RatKind) (mayMoveToEpc provideEarly : Bool)
    (cid : QerCorrelationId) : CorrelationUse :=
  let provided :=
    if rat == .epc || (mayMoveToEpc && provideEarly) then some cid else none
  { provided := provided, enforcesApnAmbr := rat == .epc && provided.isSome }

/-- Outcome of applying a QER to a packet. -/
inductive QerOutcome where
  /-- Packet permitted (possibly marked with flow mark, SCI, or RQI). -/
  | pass (pkt : UserPacket)
  /-- Packet dropped by gating control or QoS rate enforcement. -/
  | drop
  deriving DecidableEq, Repr

/-- Apply QER gating control for the packet direction. -/
@[req "REQ-29244-5.2.5.2-002" "REQ-29244-7.5.2.5-004" "REQ-29244-7.5.4.5-005"]
def applyQerGating (q : Qer) (pkt : UserPacket) : Bool :=
  match pkt.dir with
  | .uplink => q.ulGate == .open
  | .downlink => q.dlGate == .open

/-- Apply QER QoS control (MBR, GBR, or Packet Rate enforcement). -/
def applyQerQosControl (q : Qer) (pkt : UserPacket) (currentRateKbps : Nat)
    (currentPktRate : Nat) : Bool :=
  let _ := pkt
  match q.qosControl with
  | none => true
  | some qc =>
    let mbrOk := match qc.mbrKbps with | none => true | some m => currentRateKbps ≤ m
    let prOk := match qc.packetRateLimit with | none => true | some p => currentPktRate ≤ p
    mbrOk && prOk

/-- Apply DL flow level marking for application detection. -/
@[req "REQ-29244-5.2.5.2-004"]
def applyQerDlFlowMarking (q : Qer) (pkt : UserPacket) : UserPacket :=
  if pkt.dir == .downlink then
    match q.dlFlowMark with
    | some m => { pkt with flowMark := some m }
    | none => pkt
  else pkt

/-- Apply SCI marking for GERAN radio utilization, on DL traffic. -/
@[req "REQ-29244-5.2.5.2-005"]
def applyQerSciMarking (q : Qer) (pkt : UserPacket) : UserPacket :=
  if pkt.dir == .downlink then
    match q.sciMark with
    | some s => { pkt with sciMark := some s }
    | none => pkt
  else pkt

/-- Apply a single QER (gating, QoS rate control, flow marking, SCI, and RQI). -/
def applyQer (q : Qer) (pkt : UserPacket) (currentRateKbps : Nat := 0)
    (currentPktRate : Nat := 0) : QerOutcome :=
  if !applyQerGating q pkt then .drop
  else if !applyQerQosControl q pkt currentRateKbps currentPktRate then .drop
  else
    let p1 := applyQerDlFlowMarking q pkt
    let p2 := applyQerSciMarking q p1
    let p3 := if p2.dir == .downlink && q.rqi then { p2 with rqiMarked := true } else p2
    .pass p3

/-- Apply a list of QERs sequentially to a packet. -/
def applyQers : List Qer → UserPacket → Nat → Nat → QerOutcome
  | [], pkt, _, _ => .pass pkt
  | q :: qs, pkt, rate, prate =>
    match applyQer q pkt rate prate with
    | .drop => .drop
    | .pass pkt' => applyQers qs pkt' rate prate

/-- Enable Reflective QoS (`RQI = 1`) on a QER associated with a DL PDR. -/
def enableReflectiveQos (q : Qer) : Qer :=
  { q with rqi := true }

/-- Disable Reflective QoS by clearing `RQI = 0` on the DL PDR's QER. -/
def disableReflectiveQos (q : Qer) : Qer :=
  { q with rqi := false }

/-- Disabling Reflective QoS sets the RQI bit to `false`. -/
theorem disableReflectiveQos_clears_rqi (q : Qer) :
    (disableReflectiveQos q).rqi = false := rfl

/-- Enable uplink QoS flow binding verification on an UL PDR with a configurable timer. -/
def enableUlQosFlowBindingCheck (p : Pdr) (timeoutTicks : Nat) : Pdr :=
  if p.dir == .uplink then
    { p with ulQosFlowBindingCheck := true, ulQosBindingTimer := some timeoutTicks }
  else p

/-- Disable uplink QoS flow binding verification once the operator-configurable
time has elapsed. -/
def expireUlQosFlowBindingCheck (p : Pdr) (elapsedTicks : Nat) : Pdr :=
  match p.ulQosBindingTimer with
  | some t =>
    if elapsedTicks ≥ t then
      { p with ulQosFlowBindingCheck := false, ulQosBindingTimer := none }
    else p
  | none => p

/-! ## URR, MAR, PFCP forwarding session, and combined Sxa/Sxb (clause 5.2.6) -/

/-- Minimal Usage Reporting Rule (URR) descriptor referenced by PDRs. -/
structure Urr where
  /-- URR identifier unique within a PFCP session. -/
  urrId : RuleId
  /-- True if this URR is preconfigured (retained across session deletion). -/
  preconfigured : Bool := false
  deriving DecidableEq, Repr

/-- Minimal Multi-Access Rule (MAR) descriptor for MA-PDU sessions. -/
structure Mar where
  /-- MAR identifier unique within a PFCP session. -/
  marId : RuleId
  /-- FAR ID for 3GPP access. -/
  far3gpp : RuleId
  /-- FAR ID for non-3GPP access. -/
  farNon3gpp : RuleId
  /-- True if this MAR is preconfigured (retained across session deletion). -/
  preconfigured : Bool := false
  deriving DecidableEq, Repr

/-- Complete forwarding state of a single PFCP session context. -/
structure ForwardingSession where
  /-- Local Session Endpoint Identifier. -/
  seid : Seid
  /-- Service kind represented by this session. -/
  kind : SessionKind
  /-- Core family governing PFCP semantics. -/
  rat : RatKind
  /-- PFCP interface this session operates on (`sxa`, `sxb`, `sxc`, or `combinedSxaSxb`). -/
  interface : PfcpInterface
  /-- True if this session supports SGW-U functionalities (combined or Sxa). -/
  supportsSgwU : Bool := false
  /-- True if this session supports PGW-U functionalities (combined or Sxb). -/
  supportsPgwU : Bool := false
  /-- True if this session is an MA-PDU session supporting MPTCP translation. -/
  isMaPdu : Bool := false
  /-- Optional MPTCP address translation rule (Annex E.3). -/
  mptcpTranslation : Option MptcpTranslation := none
  /-- Provisioned PDRs. -/
  pdrs : List Pdr := []
  /-- Provisioned FARs. -/
  fars : List Far := []
  /-- Provisioned QERs. -/
  qers : List Qer := []
  /-- Provisioned URRs. -/
  urrs : List Urr := []
  /-- Provisioned BARs (at most one per PFCP session in this release). -/
  bars : List Bar := []
  /-- Provisioned MARs. -/
  mars : List Mar := []
  /-- Local packet buffer state. -/
  buffer : BufferState := {}
  /-- Previously seen packet IDs for redundant transmission elimination (`EDRT`). -/
  seenRedundantIds : List Nat := []
  /-- Flag indicating that this session holds a catch-all wildcard PDR. -/
  isCatchAllSession : Bool := false
  deriving DecidableEq, Repr

/-- Provision (add or replace) one or more QERs in a PFCP session. -/
@[req "REQ-29244-5.2.5.1-001"]
def provisionQers (s : ForwardingSession) (newQers : List Qer) : ForwardingSession :=
  let kept := s.qers.filter (fun q => !(newQers.any (fun nq => nq.qerId == q.qerId)))
  { s with qers := kept ++ newQers }

/-- Create a session-level BAR and attach its ID to the specified FARs
(enforcing at most one BAR per session). -/
@[req "REQ-29244-5.2.4.1-001" "REQ-29244-5.2.4.1-012" "REQ-29244-5.2.4.1-006" "REQ-29244-5.2.1-010"]
def createAndAttachBar (s : ForwardingSession) (b : Bar) (targetFarIds : List RuleId) :
    Option ForwardingSession :=
  if s.bars.isEmpty || (s.bars.length == 1 && s.bars.any (·.barId == b.barId)) then
    let updatedFars := s.fars.map (fun f =>
      if targetFarIds.contains f.farId then { f with barId := some b.barId } else f)
    some { s with bars := [b], fars := updatedFars }
  else none

/-- Resolve the BAR referenced by a FAR within the same PFCP session. -/
def resolveBar (s : ForwardingSession) (f : Far) : Option Bar :=
  match f.barId with
  | none => none
  | some bid => s.bars.find? (fun b => b.barId == bid)

/-- Check that every FAR in the session references the single shared session BAR. -/
def sharedBarForSession (s : ForwardingSession) (barId : RuleId) : Bool :=
  (s.bars.any (·.barId == barId)) && s.fars.all (fun f => f.barId == some barId)

/-- Check that at most one BAR exists in the session. -/
def atMostOneBarPerSession (s : ForwardingSession) : Bool :=
  s.bars.length ≤ 1

/-- Check combined Sxa/Sxb interface capability support. -/
def combinedSupportsBoth (iface : PfcpInterface) (hasSxa hasSxb : Bool) : Bool :=
  match iface with
  | .combinedSxaSxb => hasSxa && hasSxb
  | .sxa => hasSxa
  | .sxb => hasSxb
  | .sxc => true

/-- Check whether a single PFCP session supports both SGW-U and PGW-U functionalities. -/
def isCombinedSession (s : ForwardingSession) : Bool :=
  s.interface == .combinedSxaSxb && s.supportsSgwU && s.supportsPgwU

/-- Check whether a combined session concurrently carries PDRs, QERs, URRs, FARs
(possibly with buffering), and a BAR. -/
def combinedSessionProvisioning (s : ForwardingSession) : Bool :=
  isCombinedSession s &&
  !s.pdrs.isEmpty && !s.fars.isEmpty && !s.qers.isEmpty &&
  !s.urrs.isEmpty && !s.bars.isEmpty

/-- Check that Sxa and Sxb parameters may be provisioned concurrently in a single
combined message or session. -/
def combinedConcurrentParams (iface : PfcpInterface) (sxaParams sxbParams : Bool) : Bool :=
  !(sxaParams && sxbParams) || iface == .combinedSxaSxb

/-- Control-plane operations that manage a UP function's PFCP sessions and rules. -/
inductive CpSessionOp where
  | establish (s : ForwardingSession)
  | addPdr (seid : Seid) (p : Pdr)
  | addFar (seid : Seid) (f : Far)
  | addQer (seid : Seid) (q : Qer)
  | addUrr (seid : Seid) (u : Urr)
  | addMar (seid : Seid) (m : Mar)
  | setBar (seid : Seid) (b : Bar) (targetFarIds : List RuleId)
  | delete (seid : Seid)
  deriving DecidableEq, Repr

/-- UP function state holding forwarding feature flags and active PFCP sessions. -/
structure UpForwardingState where
  /-- Supported forwarding-related UP features. -/
  features : UpForwardingFeatures := {}
  /-- Active PFCP session contexts keyed by local SEID. -/
  sessions : List (Seid × ForwardingSession) := []
  deriving DecidableEq, Repr

/-- Delete a PFCP session context, removing all non-preconfigured rules while
retaining any preconfigured rules if preserved in a separate archive. -/
@[req "REQ-29244-5.2.1-043"]
def deleteSession (st : UpForwardingState) (seid : Seid) :
    UpForwardingState × Option ForwardingSession :=
  match assocLookup st.sessions seid with
  | none => (st, none)
  | some s =>
    let keptPreconfigured : ForwardingSession :=
      { s with
        pdrs := s.pdrs.filter (·.preconfigured)
        fars := s.fars.filter (·.preconfigured)
        qers := s.qers.filter (·.preconfigured)
        urrs := s.urrs.filter (·.preconfigured)
        mars := s.mars.filter (·.preconfigured)
        bars := []
        buffer := { entries := [], active := false } }
    ({ st with sessions := st.sessions.filter (fun e => e.1 != seid) }, some keptPreconfigured)

/-- Deleting a session removes its context from `UpForwardingState.sessions`
and strips every non-preconfigured rule from the returned residue. -/
theorem deleteSession_removes_context (st : UpForwardingState) (seid : Seid)
    (s : ForwardingSession) (h : assocLookup st.sessions seid = some s) :
    let res := deleteSession st seid
    assocLookup res.1.sessions seid = none ∧
    ∃ kept, res.2 = some kept ∧
      kept.pdrs.all (·.preconfigured) = true ∧
      kept.fars.all (·.preconfigured) = true ∧
      kept.qers.all (·.preconfigured) = true ∧
      kept.urrs.all (·.preconfigured) = true ∧
      kept.mars.all (·.preconfigured) = true := by
  simp only [deleteSession, h]
  refine ⟨?_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · induction st.sessions with
    | nil => simp [assocLookup]
    | cons hd tl ih =>
      by_cases heq : hd.1 = seid
      · simp [heq, ih]
      · have hne : (hd.1 != seid) = true := by simp [heq]
        have hne' : (seid == hd.1) = false := by
          cases h' : (seid == hd.1)
          · rfl
          · exfalso; exact heq (Eq.symm (eq_of_beq h'))
        simp [hne, assocLookup, hne', ih]
  · simp [List.all_filter]
  · simp [List.all_filter]
  · simp [List.all_filter]
  · simp [List.all_filter]
  · simp [List.all_filter]

/-- Apply a CP-initiated session/rule management operation to the UP state. -/
def applyCpSessionOp (st : UpForwardingState) (op : CpSessionOp) : UpForwardingState :=
  match op with
  | .establish s =>
    { st with sessions := assocSet st.sessions s.seid s }
  | .addPdr seid p =>
    match assocLookup st.sessions seid with
    | none => st
    | some s => { st with sessions := assocSet st.sessions seid { s with pdrs := p :: s.pdrs } }
  | .addFar seid f =>
    match assocLookup st.sessions seid with
    | none => st
    | some s => { st with sessions := assocSet st.sessions seid { s with fars := f :: s.fars } }
  | .addQer seid q =>
    match assocLookup st.sessions seid with
    | none => st
    | some s => { st with sessions := assocSet st.sessions seid (provisionQers s [q]) }
  | .addUrr seid u =>
    match assocLookup st.sessions seid with
    | none => st
    | some s => { st with sessions := assocSet st.sessions seid { s with urrs := u :: s.urrs } }
  | .addMar seid m =>
    match assocLookup st.sessions seid with
    | none => st
    | some s => { st with sessions := assocSet st.sessions seid { s with mars := m :: s.mars } }
  | .setBar seid b fids =>
    match assocLookup st.sessions seid with
    | none => st
    | some s =>
      match createAndAttachBar s b fids with
      | none => st
      | some s' => { st with sessions := assocSet st.sessions seid s' }
  | .delete seid => (deleteSession st seid).1

/-- Multi-CP UP state handling Rule IDs independently per controlling CP function. -/
structure MultiCpUpState where
  /-- Per-CP session and rule states keyed by CP `NodeId`. -/
  byCp : List (NodeId × UpForwardingState) := []
  deriving DecidableEq, Repr

/-- Look up a FAR by `(cpNodeId, seid, farId)` independently across CP functions. -/
def lookupFarByCp (st : MultiCpUpState) (cp : NodeId) (seid : Seid) (farId : RuleId) :
    Option Far :=
  match assocLookup st.byCp cp with
  | none => none
  | some cpSt =>
    match assocLookup cpSt.sessions seid with
    | none => none
    | some s => s.fars.find? (fun f => f.farId == farId)

/-! ## Provisioning invariants (clauses 5.2.1 and 5.2.3.1) -/

/-- Collect all QERs across sessions sharing a given Correlation ID (e.g. APN-AMBR). -/
def apnAmbrQerGroup (sessions : List ForwardingSession) (corrId : QerCorrelationId) :
    List Qer :=
  sessions.flatMap (fun s => s.qers.filter (fun q => q.correlationId == some corrId))

/-- The PFCP session of one PDN connection, as seen by the APN-AMBR provisioning. -/
structure PdnConnectionRules where
  /-- UE owning the PDN connection. -/
  ue : Nat
  /-- APN of the PDN connection. -/
  apn : String
  /-- PFCP session of the PDN connection. -/
  session : ForwardingSession
  /-- PDRs of the non-GBR bearers. -/
  nonGbrPdrIds : List RuleId
  /-- QER enforcing the APN-AMBR in this session. -/
  apnAmbrQerId : RuleId

/-- APN-AMBR provisioning in the PGW-U: the QER of every PDN connection of the UE to the APN
gets the same QER Correlation ID and is associated with all the PDRs of the non-GBR bearers. -/
@[req "REQ-29244-5.2.1-013"]
def correlateApnAmbr (conns : List PdnConnectionRules) (ue : Nat) (apn : String)
    (corrId : QerCorrelationId) : List PdnConnectionRules :=
  conns.map fun c =>
    if c.ue == ue && c.apn == apn then
      { c with session := { c.session with
          qers := c.session.qers.map fun q =>
            if q.qerId == c.apnAmbrQerId then { q with correlationId := some corrId } else q
          pdrs := c.session.pdrs.map fun p =>
            if c.nonGbrPdrIds.contains p.pdrId && !p.qerIds.contains c.apnAmbrQerId then
              { p with qerIds := p.qerIds ++ [c.apnAmbrQerId] }
            else p } }
    else c

/-- Verify that all QERs sharing a Correlation ID across sessions have identical contents. -/
def correlatedQersConsistent (sessions : List ForwardingSession) (corrId : QerCorrelationId) :
    Bool :=
  match apnAmbrQerGroup sessions corrId with
  | [] => true
  | q0 :: rest => rest.all (fun q => Qer.sameContents q0 q)

/-- The CP function provisions the QER contents of a QER Correlation ID: in every PFCP session,
each QER that has the ID gets these contents and keeps its own QER ID. -/
@[req "REQ-29244-5.2.1-014"]
def provisionCorrelatedQer (sessions : List ForwardingSession) (corrId : QerCorrelationId)
    (contents : Qer) : List ForwardingSession :=
  sessions.map fun s =>
    { s with qers := s.qers.map fun q =>
        if q.correlationId == some corrId then
          { contents with
            qerId := q.qerId, correlationId := some corrId, preconfigured := q.preconfigured }
        else q }

/-- After the provisioning, the QERs of a Correlation ID have the same contents in all the
sessions. -/
theorem provisionCorrelatedQer_consistent (sessions : List ForwardingSession)
    (corrId : QerCorrelationId) (contents : Qer) :
    correlatedQersConsistent (provisionCorrelatedQer sessions corrId contents) corrId = true := by
  have hform : ∀ q ∈ apnAmbrQerGroup (provisionCorrelatedQer sessions corrId contents) corrId,
      ∃ i p, q =
        { contents with qerId := i, correlationId := some corrId, preconfigured := p } := by
    intro q hq
    simp only [apnAmbrQerGroup, provisionCorrelatedQer, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hq
    obtain ⟨s', ⟨s, _, rfl⟩, hmem, hid⟩ := hq
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hmem
    split at hid
    · next h => exact ⟨old.qerId, old.preconfigured, by simp [h]⟩
    · next h => exact absurd hid h
  unfold correlatedQersConsistent
  split
  · rfl
  · next q0 rest heq =>
    rw [heq] at hform
    rw [List.all_eq_true]
    intro q hq
    obtain ⟨i, p, h0⟩ := hform q0 (List.mem_cons_self ..)
    obtain ⟨j, r, h1⟩ := hform q (List.mem_cons_of_mem _ hq)
    subst h0 h1
    simp [Qer.sameContents]

/-- Every FAR, QER, URR, and MAR referenced by a PDR exists inside the same PFCP session. -/
def rulesScopedToSession (s : ForwardingSession) : Bool :=
  s.pdrs.all (fun p =>
    (match p.farId with
     | none => true
     | some fid => s.fars.any (fun f => f.farId == fid)) &&
    p.qerIds.all (fun qid => s.qers.any (fun q => q.qerId == qid)) &&
    p.urrIds.all (fun uid => s.urrs.any (fun u => u.urrId == uid)) &&
    (match p.marId with
     | none => true
     | some mid => s.mars.any (fun m => m.marId == mid)))

/-- Every PDR in a session has one and only one FAR provisioned for it. -/
def pdrHasUniqueFar (s : ForwardingSession) : Bool :=
  s.pdrs.all (fun p =>
    match p.farId with
    | none => false
    | some fid => (s.fars.filter (fun f => f.farId == fid)).length == 1)

/-- Session contains at least one FAR. -/
def sessionHasFars (s : ForwardingSession) : Bool :=
  !s.fars.isEmpty

/-- Two FARs in the same session may carry different `ApplyAction` flags. -/
def hasDistinctFarActions (s : ForwardingSession) : Bool :=
  s.fars.any (fun f1 => s.fars.any (fun f2 => f1.farId != f2.farId && f1.applyAction != f2.applyAction))

/-- No two distinct PDRs in a list share identical PDI match fields. -/
def noDuplicatePdrMatchFields : List Pdr → Bool
  | [] => true
  | p :: ps =>
    ps.all (fun q => !MatchPdi.sameMatchFields p.pdi q.pdi) &&
    noDuplicatePdrMatchFields ps

/-- Two PDRs of one session that agree on some match fields but not on all of them are
accepted. -/
@[req "REQ-29244-5.2.1-019"]
theorem partlyEqual_pdrs_accepted (s : ForwardingSession) (p q : Pdr) (hs : s.pdrs = [p, q])
    (hdiff : MatchPdi.sameMatchFields p.pdi q.pdi = false) :
    noDuplicatePdrMatchFields s.pdrs = true := by
  simp [hs, noDuplicatePdrMatchFields, hdiff]

/-- Two PDRs of one session may overlap: one sets a match field (here the inner UE IP address)
that the other leaves out, so that it matches any value; a packet can match both and the
session is accepted. -/
@[req "REQ-29244-5.2.1-020"]
theorem omittedField_overlap_accepted (s : ForwardingSession) (p q : Pdr) (f : FieldMatch)
    (hs : s.pdrs = [p, q]) (hq : q.pdi.innerUeIp = none)
    (hp : p.pdi = { q.pdi with innerUeIp := some f }) :
    MatchPdi.overlaps p.pdi q.pdi = true ∧ noDuplicatePdrMatchFields s.pdrs = true := by
  have same : ∀ a : Option FieldMatch, fieldMatchesOverlap a a = true := by
    intro a
    rcases a with _ | ⟨v, m⟩
    · rfl
    · cases m <;> simp [fieldMatchesOverlap]
  have sameNat : ∀ a : Option Nat, optNatOverlap a a = true := by
    intro a
    cases a <;> simp [optNatOverlap]
  have hdiff : MatchPdi.sameMatchFields p.pdi q.pdi = false := by
    simp [MatchPdi.sameMatchFields, hp, hq]
  refine ⟨?_, partlyEqual_pdrs_accepted s p q hs hdiff⟩
  simp only [MatchPdi.overlaps, hp, hq, same, sameNat, Bool.and_true, Bool.true_and]
  cases f.mask <;> simp [fieldMatchesOverlap]

/-- Check whether two PDRs from different PFCP sessions are permitted to overlap:
allowed when carry-on is set, when both are DL with IP multicast address, or
when both are DL with the same MBS Session Identifier. -/
def canOverlapInterSession (a b : Pdr) : Bool :=
  a.pdi.detectionCarryOn || b.pdi.detectionCarryOn ||
  (a.dir == .downlink && b.dir == .downlink &&
    a.pdi.ipMulticastAddr.isSome && b.pdi.ipMulticastAddr.isSome) ||
  (a.dir == .downlink && b.dir == .downlink &&
    a.pdi.mbsSessionId.isSome && a.pdi.mbsSessionId == b.pdi.mbsSessionId)

/-- What the UP function does with the packets that no PDR of another session matches. -/
inductive UnmatchedHandling where
  | sendToCpFunction
  | dropPackets
  deriving DecidableEq, Repr

/-- The separate PFCP session with a wildcard PDR (no match field in its PDI) that the CP
function may provision for the packets unmatched by any PDR of the other sessions.
`base` is the new session without rules; `handling = none` provisions nothing. -/
@[req "REQ-29244-5.2.1-022" "REQ-29244-5.2.1-023"]
def provisionUnmatched (others : List ForwardingSession) (base : ForwardingSession)
    (dir : Direction) (pdrId farId : RuleId) (handling : Option UnmatchedHandling) :
    Option ForwardingSession :=
  handling.bind fun h =>
    if others.any (·.seid == base.seid) then none
    else
      let far : Far :=
        match h with
        | .sendToCpFunction =>
          { farId := farId, applyAction := { forw := true }
            forwardingParams := some { destinationInterface := 3, toCpFunction := true } }
        | .dropPackets => { farId := farId, applyAction := { drop := true } }
      some { base with
        pdrs := [{ pdrId := pdrId, precedence := lowestPrecedence, dir := dir, pdi := {}
                   farId := some farId, isCatchAll := true }]
        fars := [far]
        isCatchAllSession := true }

/-- A catch-all session holds only wildcard PDRs that drop or forward to the CP function. -/
def catchAllSessionValid (s : ForwardingSession) : Bool :=
  if s.isCatchAllSession then
    s.pdrs.all (fun p =>
      p.isCatchAll && p.pdi.isAllWildcard &&
      match p.farId.bind (fun fid => s.fars.find? (fun f => f.farId == fid)) with
      | some f => f.applyAction.drop ||
          (f.applyAction.forw &&
            (f.forwardingParams.map (·.toCpFunction) == some true))
      | none => false)
  else true

/-- Non-catch-all PDRs across different PFCP sessions must not overlap unless an
explicit inter-session overlap exception applies. -/
def interSessionNonOverlap (s1 s2 : ForwardingSession) : Bool :=
  s1.seid == s2.seid || s1.isCatchAllSession || s2.isCatchAllSession ||
  s1.pdrs.all (fun p1 => s2.pdrs.all (fun p2 =>
    !MatchPdi.overlaps p1.pdi p2.pdi || canOverlapInterSession p1 p2))

/-- For two overlapping PDRs of two different sessions, the sessions are accepted exactly
when an exception to the non-overlap rule applies. -/
theorem overlapping_sessions_accepted_iff (s1 s2 : ForwardingSession) (p1 p2 : Pdr)
    (hseid : s1.seid ≠ s2.seid) (hc1 : s1.isCatchAllSession = false)
    (hc2 : s2.isCatchAllSession = false) (h1 : s1.pdrs = [p1]) (h2 : s2.pdrs = [p2])
    (hov : MatchPdi.overlaps p1.pdi p2.pdi = true) :
    interSessionNonOverlap s1 s2 = canOverlapInterSession p1 p2 := by
  simp [interSessionNonOverlap, h1, h2, hov, hc1, hc2, hseid]

/-- PDRs of different sessions that include the Detection Carry-On Indication may overlap. -/
@[req "REQ-29244-5.2.1-025"]
theorem carryOn_sessions_may_overlap (s1 s2 : ForwardingSession) (p1 p2 : Pdr)
    (hseid : s1.seid ≠ s2.seid) (hc1 : s1.isCatchAllSession = false)
    (hc2 : s2.isCatchAllSession = false) (h1 : s1.pdrs = [p1]) (h2 : s2.pdrs = [p2])
    (hov : MatchPdi.overlaps p1.pdi p2.pdi = true)
    (hp1 : p1.pdi.detectionCarryOn = true) (_hp2 : p2.pdi.detectionCarryOn = true) :
    interSessionNonOverlap s1 s2 = true := by
  rw [overlapping_sessions_accepted_iff s1 s2 p1 p2 hseid hc1 hc2 h1 h2 hov]
  simp [canOverlapInterSession, hp1]

/-- Downlink PDRs of different sessions that include an IP multicast address may overlap. -/
@[req "REQ-29244-5.2.1-028"]
theorem multicast_sessions_may_overlap (s1 s2 : ForwardingSession) (p1 p2 : Pdr)
    (hseid : s1.seid ≠ s2.seid) (hc1 : s1.isCatchAllSession = false)
    (hc2 : s2.isCatchAllSession = false) (h1 : s1.pdrs = [p1]) (h2 : s2.pdrs = [p2])
    (hov : MatchPdi.overlaps p1.pdi p2.pdi = true)
    (hd1 : p1.dir = .downlink) (hd2 : p2.dir = .downlink)
    (ha1 : p1.pdi.ipMulticastAddr.isSome = true) (ha2 : p2.pdi.ipMulticastAddr.isSome = true) :
    interSessionNonOverlap s1 s2 = true := by
  rw [overlapping_sessions_accepted_iff s1 s2 p1 p2 hseid hc1 hc2 h1 h2 hov]
  simp [canOverlapInterSession, hd1, hd2, ha1, ha2]

/-- Downlink PDRs of different sessions that include the MBS Session Identifier may overlap. -/
@[req "REQ-29244-5.2.1-031"]
theorem mbs_sessions_may_overlap (s1 s2 : ForwardingSession) (p1 p2 : Pdr) (mbs : Nat)
    (hseid : s1.seid ≠ s2.seid) (hc1 : s1.isCatchAllSession = false)
    (hc2 : s2.isCatchAllSession = false) (h1 : s1.pdrs = [p1]) (h2 : s2.pdrs = [p2])
    (hov : MatchPdi.overlaps p1.pdi p2.pdi = true)
    (hd1 : p1.dir = .downlink) (hd2 : p2.dir = .downlink)
    (ha1 : p1.pdi.mbsSessionId = some mbs) (ha2 : p2.pdi.mbsSessionId = some mbs) :
    interSessionNonOverlap s1 s2 = true := by
  rw [overlapping_sessions_accepted_iff s1 s2 p1 p2 hseid hc1 hc2 h1 h2 hov]
  simp [canOverlapInterSession, hd1, hd2, ha1, ha2]

/-- A Multi-Access Rule is associated only with a downlink PDR of a Multi-Access PDU session,
and a PDR carries at most one. -/
def marAssociationValid (s : ForwardingSession) : Bool :=
  s.pdrs.all (fun p => p.marId.isNone || (s.isMaPdu && p.dir == .downlink))

/-- Combined PDR provisioning validity check for a single PFCP session. -/
def pdrProvisioningValid (pdiOpt : Bool) (s : ForwardingSession) : Bool :=
  s.pdrs.all (fun p => p.isCatchAll || p.pdi.identifiesSession pdiOpt) &&
  noDuplicatePdrMatchFields s.pdrs &&
  rulesScopedToSession s &&
  pdrHasUniqueFar s &&
  atMostOneBarPerSession s &&
  catchAllSessionValid s &&
  marAssociationValid s

/-- The CP function provisions one PDR with its FAR in a session, beside the sessions
`others`. It provisions nothing when the PDR does not allow to identify the session (catch-all
PDRs apart), when a MAR would be associated outside a downlink PDR of a Multi-Access PDU
session, or when the PDR would not have exactly one FAR, would repeat the
match fields of a PDR of the session, or would overlap a PDR of another session outside the
exceptions of `interSessionNonOverlap`. -/
@[req "REQ-29244-5.2.3.1-001" "REQ-29244-5.2.1-018" "REQ-29244-5.2.1-021"]
def provisionPdr (pdiOpt : Bool) (others : List ForwardingSession) (s : ForwardingSession)
    (p : Pdr) (f : Far) : Option ForwardingSession :=
  let s' := { s with
    pdrs := s.pdrs ++ [{ p with farId := some f.farId }]
    fars := if s.fars.contains f then s.fars else s.fars ++ [f] }
  if (p.isCatchAll || p.pdi.identifiesSession pdiOpt) && marAssociationValid s' &&
      pdrHasUniqueFar s' && noDuplicatePdrMatchFields s'.pdrs &&
      others.all (interSessionNonOverlap s') then some s'
  else none

/-- A provisioned PDR identifies its session, MARs stay on downlink PDRs of Multi-Access
sessions, and the session keeps one FAR per PDR, no repeated match fields and no overlap with
the other sessions. -/
theorem provisionPdr_sound (pdiOpt : Bool) (others : List ForwardingSession)
    (s s' : ForwardingSession) (p : Pdr) (f : Far)
    (h : provisionPdr pdiOpt others s p f = some s') :
    (p.isCatchAll || p.pdi.identifiesSession pdiOpt) = true ∧ marAssociationValid s' = true ∧
      pdrHasUniqueFar s' = true ∧ noDuplicatePdrMatchFields s'.pdrs = true ∧
      ∀ o ∈ others, interSessionNonOverlap s' o = true := by
  unfold provisionPdr at h
  dsimp only at h
  split at h <;> split at h
  all_goals first
    | contradiction
    | next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

/-- Every PDR the CP function provisions, a catch-all one apart, carries in its PDI a Traffic
Endpoint ID (with PDI optimisation), a UE IP address, a Local F-TEID or a Framed-Route that
identifies the PFCP session. -/
@[req "REQ-29244-5.2.1-017"]
theorem provisionPdr_identifies_session (pdiOpt : Bool) (others : List ForwardingSession)
    (s s' : ForwardingSession) (p : Pdr) (f : Far)
    (h : provisionPdr pdiOpt others s p f = some s') (hp : p.isCatchAll = false) :
    p.pdi.identifiesSession pdiOpt = true := by
  have := (provisionPdr_sound pdiOpt others s s' p f h).1
  simpa [hp] using this

/-- In a session the CP function has provisioned a PDR in, a PDR with a MAR is a downlink PDR
of a Multi-Access PDU session. -/
@[req "REQ-29244-5.2.1-048"]
theorem provisionPdr_mar_downlink_ma (pdiOpt : Bool) (others : List ForwardingSession)
    (s s' : ForwardingSession) (p q : Pdr) (f : Far)
    (h : provisionPdr pdiOpt others s p f = some s') (hq : q ∈ s'.pdrs)
    (hm : q.marId.isSome = true) : s'.isMaPdu = true ∧ q.dir = .downlink := by
  have hv := (provisionPdr_sound pdiOpt others s s' p f h).2.1
  have := List.all_eq_true.mp hv q hq
  cases hmar : q.marId with
  | none => simp [hmar] at hm
  | some _ => simpa [hmar] using this

/-! ## PDR lookup and packet processing pipeline (clause 5.2.1) -/

/-- Insert a PDR into a list sorted by ascending numeric `effectivePrecedence`
(so highest precedence comes first). -/
def insertByPrecedence (p : Pdr) : List Pdr → List Pdr
  | [] => [p]
  | q :: qs =>
    if p.effectivePrecedence ≤ q.effectivePrecedence then p :: q :: qs
    else q :: insertByPrecedence p qs

/-- Sort PDRs in decreasing order of precedence (ascending numeric value). -/
def sortByPrecedence : List Pdr → List Pdr
  | [] => []
  | p :: ps => insertByPrecedence p (sortByPrecedence ps)

/-- Find the first matching PDR in an already-sorted list. -/
def findFirstMatch (pkt : UserPacket) : List Pdr → Option Pdr
  | [] => none
  | p :: ps => if p.matchesPacket pkt then some p else findFirstMatch pkt ps

/-- Select the matching PDR of highest precedence (lowest numeric
`effectivePrecedence`), stopping once a match is found. -/
@[req "REQ-29244-5.2.1-036" "REQ-29244-5.2.1-037" "REQ-29244-7.5.2.2-003"]
def selectHighestPrecedencePdr (pdrs : List Pdr) (pkt : UserPacket) : Option Pdr :=
  findFirstMatch pkt (sortByPrecedence pdrs)

/-- Step 1 of UP lookup: identify the PFCP session to which a packet corresponds
(checking non-catch-all sessions first, then falling back to a catch-all session). -/
def identifySessionForPacket (sessions : List ForwardingSession) (pkt : UserPacket) :
    Option ForwardingSession :=
  let primary := sessions.find? (fun s =>
    !s.isCatchAllSession && s.pdrs.any (fun p => p.matchesPacket pkt))
  match primary with
  | some s => some s
  | none => sessions.find? (fun s =>
      s.isCatchAllSession && s.pdrs.any (fun p => p.matchesPacket pkt))

/-- Full single-session lookup on receipt of a user-plane packet: identify the
session first, then pick its single highest-precedence matching PDR. -/
def lookupPdrInUp (sessions : List ForwardingSession) (pkt : UserPacket) :
    Option (ForwardingSession × Pdr) :=
  match identifySessionForPacket sessions pkt with
  | none => none
  | some s => (selectHighestPrecedencePdr s.pdrs pkt).map (fun p => (s, p))

/-- Multi-session lookup when Detection Carry-On, DL IP multicast, or DL MBS
Session Identifier allows overlapping matches across sessions. -/
@[req "REQ-29244-5.2.1-026" "REQ-29244-5.2.1-029" "REQ-29244-5.2.1-032"]
def lookupAcrossSessions (sessions : List ForwardingSession) (pkt : UserPacket) :
    List (ForwardingSession × Pdr) :=
  let matching := fun (catchAll : Bool) =>
    (sessions.filter (fun s => s.isCatchAllSession == catchAll)).filterMap (fun s =>
      (selectHighestPrecedencePdr s.pdrs pkt).map (fun p => (s, p)))
  match matching false with
  | [] => (matching true).take 1
  | first :: rest =>
    let carry :=
      first.2.pdi.detectionCarryOn ||
      (first.2.dir == .downlink && first.2.pdi.ipMulticastAddr.isSome) ||
      (first.2.dir == .downlink && first.2.pdi.mbsSessionId.isSome)
    let mbsOnly :=
      !first.2.pdi.detectionCarryOn && !first.2.pdi.ipMulticastAddr.isSome &&
      (first.2.dir == .downlink && first.2.pdi.mbsSessionId.isSome)
    if mbsOnly then
      first :: rest.filter (fun x => x.2.pdi.mbsSessionId == first.2.pdi.mbsSessionId)
    else if carry then first :: rest else [first]

/-- Outcome of handling a user-plane packet in the UP function. -/
structure PacketHandlingResult where
  /-- Matched session ID, if any. -/
  matchedSession : Option Seid := none
  /-- Matched PDR ID, if any. -/
  matchedPdr : Option RuleId := none
  /-- True if packet was dropped (no matching PDR, QER drop, or FAR drop). -/
  dropped : Bool := false
  /-- Output of the FAR stage, if executed. -/
  farOutput : Option FarActionOutput := none
  /-- Updated session state (e.g. buffer / notification updates), if a session matched. -/
  updatedSession : Option ForwardingSession := none
  deriving DecidableEq, Repr

/-- Extended buffering of DL data for the BAR `barId` ends in the UP function: it stops applying
the DL Buffering Duration and Suggested Packet Count and deletes them from the BAR itself. -/
@[req "REQ-29244-5.2.4.2-007"]
def onExtendedBufferingEnd (s : ForwardingSession) (barId : RuleId) : ForwardingSession :=
  { s with bars := s.bars.map (endExtendedBufferingOf (some barId)) }

/-- The rules that give the instructions for the packets matching a PDR. -/
structure PdrInstructions where
  far : Option Far := none
  qers : List Qer := []
  urrs : List Urr := []
  mar : Option Mar := none
  deriving DecidableEq, Repr

/-- The instructions that a PDR gives for a packet: none unless its PDI has one or more match
fields (only the catch-all PDR has none) and the packet matches them. The FAR, QERs, URRs and
MAR that the PDR is associated with give the instructions. -/
@[req "REQ-29244-5.2.1-002"]
def instructionsFor (s : ForwardingSession) (p : Pdr) (pkt : UserPacket) :
    Option PdrInstructions :=
  if (!p.pdi.isAllWildcard || p.isCatchAll) && p.matchesPacket pkt then
    some
      { far := p.farId.bind (fun fid => s.fars.find? (fun f => f.farId == fid))
        qers := s.qers.filter (fun q => p.qerIds.contains q.qerId)
        urrs := s.urrs.filter (fun u => p.urrIds.contains u.urrId)
        mar := p.marId.bind (fun mid => s.mars.find? (fun m => m.marId == mid)) }
  else none

/-- Handle a user-plane packet inside an identified session by running PDR lookup,
QER enforcement, optional MPTCP translation (before FAR), and FAR + BAR execution.
`bufferDurationExpired` says that the DL Buffering Duration is over. The first discarded
downlink packet of each PDR is notified with `DDPN`, whether it was to be buffered but the
buffering duration or packet count is exceeded, or to be dropped. The first buffered downlink
packet of each PDR is notified with `BDPN`. -/
@[req "REQ-29244-5.2.1-045" "REQ-29244-5.2.3.1-009" "REQ-29244-5.2.3.1-007"
  "REQ-29244-5.2.3.1-010"]
def handlePacketInSession (caps : UpForwardingFeatures) (s : ForwardingSession)
    (pkt : UserPacket) (currentRateKbps : Nat := 0) (currentPktRate : Nat := 0)
    (bufferDurationExpired : Bool := false) : PacketHandlingResult :=
  match selectHighestPrecedencePdr s.pdrs pkt with
  | none => { dropped := true, updatedSession := some s }
  | some pdr =>
    match instructionsFor s pdr pkt with
    | none => { dropped := true, updatedSession := some s }
    | some ins =>
    match applyQers ins.qers pkt currentRateKbps currentPktRate with
    | .drop =>
      { matchedSession := some s.seid
        matchedPdr := some pdr.pdrId
        dropped := true
        updatedSession := some s }
    | .pass qPkt =>
      let farPkt :=
        if s.isMaPdu then
          match s.mptcpTranslation with
          | some tr => applyMptcpTranslation tr qPkt
          | none => qPkt
        else qPkt
      match ins.far with
      | none =>
        { matchedSession := some s.seid
          matchedPdr := some pdr.pdrId
          dropped := true
          updatedSession := some s }
      | some far =>
        let bar := resolveBar s far
        let notifiedFar := s.buffer.notifiedFarIds.contains far.farId
        let notifiedQfis := s.buffer.notifiedFarQfis.filterMap (fun (fid, q) =>
          if fid == far.farId then some q else none)
        let quiet := bar.any (fun b => dlNotificationQuiet caps b bufferDurationExpired
          s.buffer.notifiedFarQfis far.farId farPkt.hdr.qfi)
        let (bufAfter, stored) :=
          if far.applyAction.buff && !far.applyAction.drop && !bufferDurationExpired then
            enqueueBufferedPacket s.buffer bar far.farId farPkt
          else (s.buffer, false)
        let bufExceeded := far.applyAction.buff && !far.applyAction.drop && !stored
        let out := applyFarAction caps s.rat far farPkt s.seenRedundantIds
          bufExceeded (notifiedFar || quiet)
          (if quiet then farPkt.hdr.qfi :: notifiedQfis else notifiedQfis)
          (s.buffer.notifiedDiscardedPdrs.contains pdr.pdrId)
          (s.buffer.notifiedBufferedPdrs.contains pdr.pdrId)
        let bufNocp :=
          if out.notifications.contains .firstDlBuffered then
            { bufAfter with
              notifiedFarIds := far.farId :: bufAfter.notifiedFarIds
              notifiedFarQfis := (far.farId, farPkt.hdr.qfi) :: bufAfter.notifiedFarQfis }
          else bufAfter
        let bufBdpn :=
          if out.notifications.contains .firstDlBufferedSdf then
            { bufNocp with
              notifiedBufferedPdrs := pdr.pdrId :: bufNocp.notifiedBufferedPdrs }
          else bufNocp
        let bufFinal :=
          if out.notifications.contains .firstDlDiscardedSdf then
            { bufBdpn with
              notifiedDiscardedPdrs := pdr.pdrId :: bufBdpn.notifiedDiscardedPdrs }
          else bufBdpn
        let seenFinal :=
          if far.applyAction.edrt && !s.seenRedundantIds.contains farPkt.packetId then
            farPkt.packetId :: s.seenRedundantIds
          else s.seenRedundantIds
        { matchedSession := some s.seid
          matchedPdr := some pdr.pdrId
          dropped := out.dropped
          farOutput := some out
          updatedSession := some { s with buffer := bufFinal, seenRedundantIds := seenFinal } }

/-- With the EDRT and FORW flags, the UP function forwards one copy of an uplink packet and
drops its duplicates: a packet whose identifier has not been seen is forwarded and remembered,
and a packet whose identifier has been seen is dropped. -/
@[req "REQ-29244-5.24.2.4-002"]
theorem edrt_forwards_one_copy (caps : UpForwardingFeatures) (s : ForwardingSession)
    (pkt qPkt : UserPacket) (pdr : Pdr) (ins : PdrInstructions) (far : Far)
    (fp : ForwardingParams)
    (hsel : selectHighestPrecedencePdr s.pdrs pkt = some pdr)
    (hins : instructionsFor s pdr pkt = some ins)
    (hqer : applyQers ins.qers pkt 0 0 = .pass qPkt)
    (hfar : ins.far = some far) (hma : s.isMaPdu = false)
    (hedrt : far.applyAction.edrt = true) (hforw : far.applyAction.forw = true)
    (hdrop : far.applyAction.drop = false) (hbuff : far.applyAction.buff = false)
    (hparams : far.redundantTxDetectionParams.isSome = true)
    (hfp : far.forwardingParams = some fp) :
    let r := handlePacketInSession caps s pkt
    (s.seenRedundantIds.contains qPkt.packetId = false →
      r.dropped = false ∧ r.farOutput.map (·.forwarded.length) = some 1 ∧
        r.updatedSession.map (·.seenRedundantIds.contains qPkt.packetId) = some true) ∧
    (s.seenRedundantIds.contains qPkt.packetId = true →
      r.dropped = true ∧ r.farOutput.map (·.forwarded) = some []) := by
  have hid : (applyUlHeaderEnrichment caps far qPkt).packetId = qPkt.packetId := by
    unfold applyUlHeaderEnrichment
    repeat' split
    all_goals rfl
  refine ⟨fun hseen => ?_, fun hseen => ?_⟩ <;>
    simp only [List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hseen <;>
    simp [handlePacketInSession, hsel, hins, hqer, hfar, hma, applyFarAction,
      evalRedundantEliminate, evalForwardBranch, hid, hedrt, hforw, hdrop, hbuff, hparams, hfp,
      hseen]

/-- Handle an incoming user-plane packet across all sessions in a UP function: one result per
session that processes it (several when the overlapping PDRs allow the look-up to carry on).
Packets matching no PDR are dropped. -/
@[req "REQ-29244-5.2.1-034" "REQ-29244-5.2.1-035" "REQ-29244-5.2.1-042"]
def handlePacket (st : UpForwardingState) (pkt : UserPacket)
    (currentRateKbps : Nat := 0) (currentPktRate : Nat := 0) : List PacketHandlingResult :=
  match identifySessionForPacket (st.sessions.map (·.2)) pkt with
  | none => [{ dropped := true }]
  | some _ =>
    (lookupAcrossSessions (st.sessions.map (·.2)) pkt).map (fun m =>
      handlePacketInSession st.features m.1 pkt currentRateKbps currentPktRate)

/-- For an MA-PDU session, explicitly run MPTCP IP translation independently of
QER/BAR evaluation and strictly before applying the FAR. -/
def processMaPduPacket (caps : UpForwardingFeatures) (s : ForwardingSession)
    (tr : MptcpTranslation) (pkt : UserPacket) : PacketHandlingResult :=
  let sMa := { s with isMaPdu := true, mptcpTranslation := some tr }
  handlePacketInSession caps sMa pkt

/-! ## Formal properties and proofs -/

private theorem mem_insertByPrecedence {p x : Pdr} {xs : List Pdr} :
    x ∈ insertByPrecedence p xs ↔ x = p ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByPrecedence]
  | cons q qs ih =>
    unfold insertByPrecedence
    split
    · simp
    · simp [ih, or_left_comm]

private theorem mem_sortByPrecedence {x : Pdr} {xs : List Pdr} :
    x ∈ sortByPrecedence xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortByPrecedence]
  | cons p ps ih =>
    simp [sortByPrecedence, mem_insertByPrecedence, ih]

private def precSorted : List Pdr → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.effectivePrecedence ≤ b.effectivePrecedence ∧ precSorted (b :: rest)

private theorem precSorted_tail {a : Pdr} {xs : List Pdr} (h : precSorted (a :: xs)) :
    precSorted xs := by
  cases xs with
  | nil => trivial
  | cons b bs => exact h.2

private theorem precSorted_head_le_all {a x : Pdr} {xs : List Pdr}
    (hs : precSorted (a :: xs)) (hx : x ∈ xs) :
    a.effectivePrecedence ≤ x.effectivePrecedence := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hs.1
    · exact Nat.le_trans hs.1 (ih hs.2 hmem)

private theorem precSorted_insertByPrecedence {p : Pdr} {xs : List Pdr}
    (hs : precSorted xs) : precSorted (insertByPrecedence p xs) := by
  induction xs with
  | nil => simp [insertByPrecedence, precSorted]
  | cons q qs ih =>
    unfold insertByPrecedence
    split
    · rename_i hle
      exact ⟨hle, hs⟩
    · rename_i hgt
      have hle' : q.effectivePrecedence ≤ p.effectivePrecedence := by omega
      have ihs := ih (precSorted_tail hs)
      cases qs with
      | nil =>
        simp [insertByPrecedence, precSorted, hle']
      | cons r rs =>
        unfold insertByPrecedence at ihs ⊢
        by_cases hpr : p.effectivePrecedence ≤ r.effectivePrecedence
        · simp only [hpr, ↓reduceIte] at ihs ⊢
          exact ⟨hle', ihs⟩
        · simp only [hpr, ↓reduceIte] at ihs ⊢
          exact ⟨hs.1, ihs⟩

private theorem precSorted_sortByPrecedence (xs : List Pdr) :
    precSorted (sortByPrecedence xs) := by
  induction xs with
  | nil => simp [sortByPrecedence, precSorted]
  | cons p ps ih => exact precSorted_insertByPrecedence ih

private theorem findFirstMatch_mem {pkt : UserPacket} {xs : List Pdr} {p : Pdr}
    (h : findFirstMatch pkt xs = some p) : p ∈ xs := by
  induction xs with
  | nil => simp [findFirstMatch] at h
  | cons q qs ih =>
    unfold findFirstMatch at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem q (ih h)

private theorem findFirstMatch_matches {pkt : UserPacket} {xs : List Pdr} {p : Pdr}
    (h : findFirstMatch pkt xs = some p) : p.matchesPacket pkt = true := by
  induction xs with
  | nil => simp [findFirstMatch] at h
  | cons q qs ih =>
    unfold findFirstMatch at h
    split at h
    · rename_i hm; cases h; exact hm
    · exact ih h

private theorem findFirstMatch_none_iff {pkt : UserPacket} {xs : List Pdr} :
    findFirstMatch pkt xs = none ↔ ∀ q ∈ xs, q.matchesPacket pkt = false := by
  induction xs with
  | nil => simp [findFirstMatch]
  | cons q qs ih =>
    unfold findFirstMatch
    split
    · rename_i hm
      simp [hm]
    · rename_i hnm
      have hfalse : q.matchesPacket pkt = false := by
        cases hq : q.matchesPacket pkt <;> simp_all
      simp [ih, hfalse]

private theorem findFirstMatch_le_all_matching {pkt : UserPacket} {xs : List Pdr} {p q : Pdr}
    (hs : precSorted xs) (hf : findFirstMatch pkt xs = some p)
    (hq : q ∈ xs) (hm : q.matchesPacket pkt = true) :
    p.effectivePrecedence ≤ q.effectivePrecedence := by
  induction xs with
  | nil => simp [findFirstMatch] at hf
  | cons r rs ih =>
    unfold findFirstMatch at hf
    split at hf
    · cases hf
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact Nat.le_refl _
      · exact precSorted_head_le_all hs hmem
    · rename_i hnm
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact absurd hm hnm
      · exact ih (precSorted_tail hs) hf hmem

/-- The selected PDR belongs to the provisioned list and matches the packet. -/
theorem selectHighestPrecedencePdr_mem_and_matches {pdrs : List Pdr} {pkt : UserPacket} {p : Pdr}
    (h : selectHighestPrecedencePdr pdrs pkt = some p) :
    p ∈ pdrs ∧ p.matchesPacket pkt = true :=
  ⟨mem_sortByPrecedence.mp (findFirstMatch_mem h), findFirstMatch_matches h⟩

/-- The selected PDR has the highest precedence (smallest numeric
`effectivePrecedence`) among all matching PDRs in the session. -/
theorem selectHighestPrecedencePdr_is_highest {pdrs : List Pdr} {pkt : UserPacket} {p q : Pdr}
    (h : selectHighestPrecedencePdr pdrs pkt = some p)
    (hq : q ∈ pdrs) (hm : q.matchesPacket pkt = true) :
    p.effectivePrecedence ≤ q.effectivePrecedence :=
  findFirstMatch_le_all_matching (precSorted_sortByPrecedence pdrs) h
    (mem_sortByPrecedence.mpr hq) hm

/-- `selectHighestPrecedencePdr` returns `none` if and only if no PDR matches the packet. -/
theorem selectHighestPrecedencePdr_none_iff {pdrs : List Pdr} {pkt : UserPacket} :
    selectHighestPrecedencePdr pdrs pkt = none ↔ ∀ q ∈ pdrs, q.matchesPacket pkt = false := by
  unfold selectHighestPrecedencePdr
  rw [findFirstMatch_none_iff]
  constructor
  · intro h q hq; exact h q (mem_sortByPrecedence.mpr hq)
  · intro h q hq; exact h q (mem_sortByPrecedence.mp hq)

/-- If a packet matches no PDR in any session, `handlePacket` drops it and forwards nothing. -/
theorem handlePacket_unmatched_drops (st : UpForwardingState) (pkt : UserPacket)
    (rate prate : Nat)
    (hNone : identifySessionForPacket (st.sessions.map (·.2)) pkt = none) :
    handlePacket st pkt rate prate = [{ dropped := true }] := by
  simp [handlePacket, hNone]

/-- A catch-all wildcard PDR is granted `lowestPrecedence`, so any matching
non-catch-all PDR with precedence strictly below `lowestPrecedence` beats it. -/
@[req "REQ-29244-5.2.1-024"]
theorem catchAll_beaten_by_specific_pdr {pdrs : List Pdr} {pkt : UserPacket}
    {sel spec : Pdr}
    (hSel : selectHighestPrecedencePdr pdrs pkt = some sel)
    (hSpecMem : spec ∈ pdrs) (hSpecMatch : spec.matchesPacket pkt = true)
    (hNotCatch : spec.isCatchAll = false) (hNotWild : spec.pdi.isAllWildcard = false)
    (hLt : spec.precedence < lowestPrecedence) :
    sel.isCatchAll = false ∧ sel.pdi.isAllWildcard = false := by
  have hle := selectHighestPrecedencePdr_is_highest hSel hSpecMem hSpecMatch
  have hSpecPrec : spec.effectivePrecedence = spec.precedence := by
    simp [Pdr.effectivePrecedence, hNotCatch, hNotWild]
  rw [hSpecPrec] at hle
  constructor
  · cases hc : sel.isCatchAll with
    | false => rfl
    | true =>
      have : sel.effectivePrecedence = lowestPrecedence := by
        simp [Pdr.effectivePrecedence, hc]
      omega
  · cases hw : sel.pdi.isAllWildcard with
    | false => rfl
    | true =>
      have : sel.effectivePrecedence = lowestPrecedence := by
        simp [Pdr.effectivePrecedence, hw]
      omega

/-- In `processMaPduPacket`, MPTCP translation leaves QER/BAR fields untouched
and applies the translated destination IP before the FAR runs. -/
theorem applyMptcpTranslation_preserves_qos_and_packet_id (tr : MptcpTranslation)
    (pkt : UserPacket) :
    (applyMptcpTranslation tr pkt).packetId = pkt.packetId ∧
    (applyMptcpTranslation tr pkt).flowMark = pkt.flowMark ∧
    (applyMptcpTranslation tr pkt).sciMark = pkt.sciMark ∧
    (applyMptcpTranslation tr pkt).rqiMarked = pkt.rqiMarked := by
  unfold applyMptcpTranslation
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A packet that matches a PDI matches its local F-TEID, UE IP address and SDF filter. -/
theorem matchesPacket_fields (pdi : MatchPdi) (pkt : UserPacket)
    (h : pdi.matchesPacket pkt = true) :
    matchField pdi.outerLocalFTeid pkt.hdr.outerLocalFTeid = true ∧
      matchField pdi.innerUeIp pkt.hdr.innerUeIp = true ∧
      matchField pdi.innerSdfTag pkt.hdr.innerSdfTag = true := by
  simp only [MatchPdi.matchesPacket, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2⟩

/-! ## Match fields of a Traffic Endpoint (clause 7.5.2.7) -/

/-- Match fields that a Create Traffic Endpoint IE gives to the PDRs referring to it. -/
structure TrafficEndpointMatch where
  /-- Local F-TEID, if present. -/
  localFTeid : Option Nat := none
  /-- UE IP address, if present. -/
  ueIp : Option IpVal := none
  /-- Whether the UE IP address is the destination, rather than the source, address. -/
  ueIpIsDestination : Bool := false
  deriving DecidableEq, Repr

/-- An incoming packet (local TEID, source and destination addresses) matches the endpoint
when it matches every field present, the UE IP address being compared with the source or
the destination address. -/
def TrafficEndpointMatch.matchesIncoming (te : TrafficEndpointMatch) (teid : Nat)
    (srcIp dstIp : IpVal) : Bool :=
  te.localFTeid.all (· == teid) &&
  te.ueIp.all (· == if te.ueIpIsDestination then dstIp else srcIp)

/-- The packet is given the identifier of the Traffic Endpoint that its fields match, which is
what the PDRs referring to the endpoint match on. -/
def resolveTrafficEndpoint (te : TrafficEndpointMatch) (id : Nat) (pkt : UserPacket) :
    UserPacket :=
  if te.matchesIncoming pkt.hdr.outerLocalFTeid pkt.hdr.innerUeIp pkt.hdr.innerDstIp then
    { pkt with hdr := { pkt.hdr with trafficEndpointId := some id } }
  else pkt

/-- A PDR referring to a Traffic Endpoint matches an incoming packet only if the packet has the
local F-TEID and the UE IP address of the endpoint, when the endpoint gives them. -/
@[req "REQ-29244-7.5.2.7-003" "REQ-29244-7.5.2.7-008"]
theorem trafficEndpoint_fields_must_match (te : TrafficEndpointMatch) (id : Nat) (pdi : MatchPdi)
    (pkt : UserPacket) (refers : pdi.trafficEndpointId = some id)
    (fresh : pkt.hdr.trafficEndpointId = none)
    (matched : pdi.matchesPacket (resolveTrafficEndpoint te id pkt) = true) :
    te.matchesIncoming pkt.hdr.outerLocalFTeid pkt.hdr.innerUeIp pkt.hdr.innerDstIp = true := by
  cases h : te.matchesIncoming pkt.hdr.outerLocalFTeid pkt.hdr.innerUeIp pkt.hdr.innerDstIp
  · simp [resolveTrafficEndpoint, h, MatchPdi.matchesPacket, refers, fresh] at matched
  · rfl

end FiveGLean.TS29244.Forwarding
