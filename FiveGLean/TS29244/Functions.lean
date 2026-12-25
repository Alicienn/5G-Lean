/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header
import FiveGLean.TS29244.NodeProc
import FiveGLean.TS29244.SessionProc

/-!
# TS 29.244 PFCP general functions (clauses 5.3, 5.5, 5.6, 5.8, 5.10, 5.11, 5.12)

Computable data models, transition functions, and formal proofs for the core
PFCP general functions:

- **Clause 5.3**: Data forwarding between CP and UP functions (scenarios 1–5,
  GTP-U encapsulation/decapsulation, End Marker handling, buffering in CP,
  per-UP/PDN PFCP-u tunnels, and Control Plane CIoT 5GS Optimisation).
- **Clause 5.5**: F-TEID allocation in the UP function and release (including
  CHOOSE / CHOOSE ID, Traffic Endpoints, restoration exception, and redundant
  GTP-U transmission).
- **Clause 5.6**: PFCP session handling (F-SEID consistency and release, delta
  session modification, null-length IE removal, and URR/QER clearing).
- **Clause 5.8**: PFCP association rules (unique association per CP/UP pair,
  Node ID stability, peer lookup across multiple IPs, behaviour with and
  without an established association).
- **Clause 5.10**: GTP-U Error Indication reporting and EPC/5GC CP actions.
- **Clause 5.11**: User plane inactivity detection and reporting per session
  (`UPIR`) and per PDR via URR (`USAR` / `UPINT`).
- **Clause 5.12**: Suspend and Resume notification handling via FAR Apply
  Action (`DROP`/`FORW`) or QER Gate Status (`CLOSED`/`OPEN`).

Reuses `Header` from `FiveGLean.TS29244.Header`, node/table helpers from
`FiveGLean.TS29244.NodeProc`, and session/association types from
`FiveGLean.TS29244.SessionProc`.
-/

namespace FiveGLean.TS29244.Functions

open FiveGLean.Spec FiveGLean.TS29244

/-! ## Common roles, features, and identifiers -/

/-- Network architecture context for PFCP behaviour. -/
inductive DeploymentKind where
  /-- Evolved Packet Core (Sx). -/
  | epc
  /-- 5G Core (N4). -/
  | gc5
  deriving DecidableEq, Repr

/-- Role of a PFCP entity. -/
inductive NodeRole where
  /-- Control Plane function (SGW-C, PGW-C, TDF-C, or SMF). -/
  | cp
  /-- User Plane function (SGW-U, PGW-U, TDF-U, or UPF). -/
  | up
  deriving DecidableEq, Repr

/-- Extended UP Function Features flags used across clause 5 (TS 29.244 clause 8.2.25). -/
structure FuncUpFeatures where
  /-- End Marker Packet construction in UP (`EMPU`). -/
  empu : Bool := true
  /-- F-TEID allocation in UP (`FTUP`). -/
  ftup : Bool := true
  /-- PDI optimization via Traffic Endpoints (`PDIO`). -/
  pdiOpt : Bool := false
  /-- User Plane Inactivity Detection per PDR (`UPIDP`). -/
  upidp : Bool := false
  /-- Load Control support. -/
  loadControl : Bool := false
  /-- Overload Control support. -/
  overloadControl : Bool := false
  /-- UE IP Address Usage Reporting support. -/
  ueIpUsageReport : Bool := false
  deriving DecidableEq, Repr

/-- Extended CP Function Features flags used across clause 5 (TS 29.244 clause 8.2.58). -/
structure FuncCpFeatures where
  /-- User Plane Inactivity Detection per PDR (`UPIDP`). -/
  upidp : Bool := false
  /-- Load Control support. -/
  loadControl : Bool := false
  /-- Overload Control support. -/
  overloadControl : Bool := false
  /-- UE IP Address Usage Reporting support. -/
  ueIpUsageReport : Bool := false
  deriving DecidableEq, Repr

/-- Structured Node ID value (clause 5.8.1 and clause 8.2.38). -/
inductive NodeIdVal where
  /-- Fully qualified domain name (may represent multiple IP addresses). -/
  | fqdn (name : String)
  /-- Single IPv4 address. -/
  | ipv4 (addr : EntityAddr)
  /-- Single IPv6 address. -/
  | ipv6 (addr : EntityAddr)
  deriving DecidableEq, Repr

/-- Canonical string key for a structured Node ID. -/
def NodeIdVal.key : NodeIdVal → NodeId
  | .fqdn s => "fqdn:" ++ s
  | .ipv4 a => "v4:" ++ a
  | .ipv6 a => "v6:" ++ a

/-- Source used to discover peer IP addresses prior to association setup. -/
inductive PeerLookupSource where
  /-- DNS lookup (TS 29.303). -/
  | dns
  /-- NRF discovery (TS 29.510). -/
  | nrf
  /-- Local static configuration. -/
  | localConfig
  deriving DecidableEq, Repr

/-- Result of looking up a peer function prior to PFCP association setup. -/
structure PeerLookupResult where
  /-- Discovered peer Node ID. -/
  peerNodeId : NodeIdVal
  /-- Discovery source. -/
  source : PeerLookupSource
  /-- Candidate IP addresses exposed by the peer. -/
  addresses : List EntityAddr
  deriving DecidableEq, Repr

/-- Select a destination IP address from peer lookup results for sending the
PFCP Association Setup Request. -/
@[req "REQ-29244-5.8.1-013"]
def selectSetupDestIp (info : PeerLookupResult) (index : Nat) : Option EntityAddr :=
  match info.addresses with
  | [] => none
  | a :: rest => some ((a :: rest).getD (index % (a :: rest).length) a)

/-- Check whether an IP address belongs to the peer's looked-up address set and
may therefore be used for subsequent node-related or session-establishment
messages under an established association. -/
def canUsePeerAddress (info : PeerLookupResult) (addr : EntityAddr) : Bool :=
  info.addresses.contains addr

/-- Cause codes specific to clause 5 general functions. -/
inductive FuncCause where
  /-- Request accepted. -/
  | requestAccepted
  /-- Invalid F-TEID allocation option (clause 5.5.1). -/
  | invalidFteidAllocationOption
  /-- No established PFCP association with peer entity (clause 5.8.3). -/
  | noEstablishedPfcpAssociation
  /-- Session context not found or F-SEID mismatch (clause 5.6.2). -/
  | sessionContextNotFound
  /-- Peer Node ID mismatch for an established association (clause 5.8.1). -/
  | nodeIdMismatch
  /-- UP function is undergoing graceful shutdown (clause 5.8.2). -/
  | gracefulShutdownInProgress
  /-- Feature not supported by peer (e.g. UPIDP). -/
  | featureNotSupported
  /-- Generic rejection reason. -/
  | rejected (reason : String)
  deriving DecidableEq, Repr

/-- Convert a `FuncCause` into a `PfcpSessCause` for interoperability with `SessionProc`. -/
def FuncCause.toSessCause : FuncCause → PfcpSessCause
  | .requestAccepted => .requestAccepted
  | .invalidFteidAllocationOption => .requestRejected 71
  | .noEstablishedPfcpAssociation => noAssociationCause
  | .sessionContextNotFound => .sessionContextNotFound
  | .nodeIdMismatch => .unknownNodeId
  | .gracefulShutdownInProgress => .requestRejected 64
  | .featureNotSupported => .requestRejected 76
  | .rejected _ => .requestRejected 64

/-! ## Clause 5.3: Data Forwarding between CP and UP Functions -/

/-- Data forwarding scenarios listed in TS 29.244 Table 5.3.1-1. -/
inductive ForwardingScenario where
  /-- Scenario 1: user-plane packets between UE and CP function. -/
  | ueToFromCp
  /-- Scenario 2: packets between CP function and external PDN (SGi) / DN (N6). -/
  | cpToFromExternal
  /-- Scenario 3: packets subject to buffering in the CP function. -/
  | cpBuffering
  /-- Scenario 4: End Marker packets constructed by CP function. -/
  | cpEndMarker
  /-- Scenario 5: user data using Control Plane CIoT 5GS Optimisation. -/
  | cpCiot5gs
  deriving DecidableEq, Repr

/-- Granularity of Sx-u / N4-u tunnels established by the CP function. -/
inductive TunnelGranularity where
  /-- EPC: one Sx-u tunnel per bearer of a PDN connection. -/
  | perBearer
  /-- 5GC: one N4-u tunnel per PDU session. -/
  | perPduSession
  /-- One tunnel per UP function. -/
  | perUpFunction
  /-- One tunnel per PDN (EPC) or DN (5GC). -/
  | perPdnOrDn
  deriving DecidableEq, Repr

/-- Tunnels the CP function may establish for EPC: per bearer of a PDN connection, per UP
function or PDN. The data forwarding scenarios named with each are examples. -/
@[req "REQ-29244-5.3.1-010" "REQ-29244-5.3.1-011"]
def epcTunnelGranularityAllowed (g : TunnelGranularity) : Bool :=
  g == .perBearer || g == .perUpFunction || g == .perPdnOrDn

/-- Tunnels the CP function may establish for 5GC: per PDU session, per UP function or DN. The
data forwarding scenarios named with each are examples. -/
@[req "REQ-29244-5.3.1-013" "REQ-29244-5.3.1-014"]
def gc5TunnelGranularityAllowed (g : TunnelGranularity) : Bool :=
  g == .perPduSession || g == .perUpFunction || g == .perPdnOrDn

/-- Check the mandatory tunnel granularity for Scenario 3 (buffering in CP). -/
def isValidScenario3Tunnel (s : ForwardingScenario) (dep : DeploymentKind)
    (g : TunnelGranularity) : Bool :=
  s != .cpBuffering ||
    match dep, g with
    | .epc, .perBearer => true
    | .gc5, .perPduSession => true
    | _, _ => false

/-- Check the mandatory tunnel granularity for Scenarios 1 & 2 with one PFCP-u
tunnel per UP function or PDN/DN (clause 5.3.4.1). -/
def isValidScenario12SharedTunnel (s : ForwardingScenario) (g : TunnelGranularity) : Bool :=
  (s == .ueToFromCp || s == .cpToFromExternal) &&
    (g == .perUpFunction || g == .perPdnOrDn)

/-- Check the mandatory tunnel granularity for Scenario 5 (Control Plane CIoT 5GS). -/
def isValidScenario5Tunnel (s : ForwardingScenario) (dep : DeploymentKind)
    (g : TunnelGranularity) : Bool :=
  s != .cpCiot5gs || (dep == .gc5 && g == .perPduSession)

/-- Scope of a PFCP session context for EPC or 5GC (clause 5.3.1). -/
inductive SessionContextKind where
  /-- EPC PDN connection. -/
  | pdnConnection (bearerId : Option Nat := none)
  /-- EPC TDF session. -/
  | tdfSession
  /-- 5GC PDU session. -/
  | pduSession
  /-- Standalone session not tied to any PDN/TDF/PDU session (e.g. RADIUS/Diameter/DHCP or End Marker). -/
  | standalone (purpose : String)
  deriving DecidableEq, Repr

/-- Whether a session context kind is valid for the deployment architecture. -/
@[req "REQ-29244-5.3.1-007" "REQ-29244-5.3.1-008"]
def SessionContextKind.validFor : DeploymentKind → SessionContextKind → Bool
  | .epc, .pdnConnection _ => true
  | .epc, .tdfSession => true
  | .epc, .standalone _ => true
  | .gc5, .pduSession => true
  | .gc5, .standalone _ => true
  | _, _ => false

/-- Logical interface side referenced by PDI Source Interface or FAR Destination Interface. -/
inductive InterfaceSide where
  /-- Control Plane function side (Sx-u / N4-u). -/
  | cpFunctionSide
  /-- Access / RAN side (S1-U, Iu-U, N3). -/
  | access
  /-- Core side (S5/S8, N9). -/
  | core
  /-- External PDN / DN side (SGi, N6). -/
  | externalPdnDn
  deriving DecidableEq, Repr

/-- Outer Header Removal / Creation description values for GTP-U/UDP/IPv4 (`0`)
and GTP-U/UDP/IPv6 (`1`). -/
inductive OuterHeaderDesc where
  /-- GTP-U/UDP/IPv4 (`0`). -/
  | gtpuUdpIpv4
  /-- GTP-U/UDP/IPv6 (`1`). -/
  | gtpuUdpIpv6
  deriving DecidableEq, Repr

/-- Numeric wire code for `OuterHeaderDesc`. -/
def OuterHeaderDesc.code : OuterHeaderDesc → Nat
  | .gtpuUdpIpv4 => 0
  | .gtpuUdpIpv6 => 1

/-- Fully Qualified TEID (F-TEID) with allocation provenance and CHOOSE metadata. -/
structure FTeid where
  /-- Role that allocated this F-TEID. -/
  owner : NodeRole
  /-- Node ID of the allocating entity. -/
  ownerNode : NodeId
  /-- Transport IP address of the tunnel endpoint. -/
  ip : EntityAddr
  /-- 32-bit GTP-U TEID value. -/
  teid : Nat
  /-- Whether this F-TEID is for a redundant GTP-U transmission (N3/N9). -/
  redundant : Bool := false
  deriving DecidableEq, Repr

/-- Local F-TEID request IE carried inside a PDR or Traffic Endpoint. -/
structure LocalFteidReq where
  /-- CHOOSE flag requesting the UP function to allocate an F-TEID. -/
  choose : Bool := true
  /-- Optional CHOOSE ID to share one allocated F-TEID across PDRs in one request. -/
  chooseId : Option Nat := none
  /-- Explicit F-TEID provided by the CP function (rejected unless restoration). -/
  explicitFteid : Option FTeid := none
  /-- True when carried in `Local F-TEID for Redundant Transmission` IE. -/
  redundant : Bool := false
  deriving DecidableEq, Repr

/-- GTP-U extension header placeholder preserving opaque type and value. -/
structure GtpUExtHeader where
  /-- Extension header type byte (TS 29.281). -/
  headerType : Nat
  /-- Extension header contents. -/
  contents : List UInt8 := []
  deriving DecidableEq, Repr

/-- Simplified GTP-U header carried on Sx-u / N4-u / N9 / S5-S8 / RAN tunnels. -/
structure GtpUHeader where
  /-- Source IP address of the encapsulating UDP/IP packet. -/
  srcIp : EntityAddr
  /-- Destination IP address of the encapsulating UDP/IP packet. -/
  dstIp : EntityAddr
  /-- Destination TEID. -/
  teid : Nat
  /-- True if this GTP-U message is an End Marker packet (message type 254). -/
  isEndMarker : Bool := false
  /-- Attached GTP-U extension headers. -/
  extHeaders : List GtpUExtHeader := []
  deriving DecidableEq, Repr

/-- User plane packet payload exchanged between CP and UP functions. -/
inductive UserPlanePacket where
  /-- Raw T-PDU (user data packet without GTP-U header). -/
  | tPdu (payload : List UInt8)
  /-- Complete G-PDU (outer GTP-U header encapsulating an inner packet). -/
  | gPdu (header : GtpUHeader) (inner : List UInt8) (innerGtpU : Option GtpUHeader := none)
  deriving DecidableEq, Repr

/-- Check whether a packet is encapsulated using GTP-U (TS 29.281). -/
def isGtpUEncapsulated : UserPlanePacket → Bool
  | .gPdu _ _ _ => true
  | .tPdu _ => false

/-- Encapsulate any user plane packet into a GTP-U G-PDU carrying the given header. -/
def encapsulateGtpU (hdr : GtpUHeader) (pkt : UserPlanePacket) : UserPlanePacket :=
  match pkt with
  | .tPdu bs => .gPdu hdr bs none
  | .gPdu innerHdr bs _ => .gPdu hdr bs (some innerHdr)

/-- A user plane packet between the CP and UP functions is sent in a G-PDU to the F-TEID of the
receiving function. -/
@[req "REQ-29244-5.3.1-002"]
def forwardBetweenCpAndUp (peer : FTeid) (self : EntityAddr) (pkt : UserPlanePacket) :
    UserPlanePacket :=
  encapsulateGtpU { srcIp := self, dstIp := peer.ip, teid := peer.teid } pkt

/-- Decapsulate one outer GTP-U layer from a G-PDU. -/
def decapsulateGtpU : UserPlanePacket → Option (GtpUHeader × UserPlanePacket)
  | .tPdu _ => none
  | .gPdu hdr bs (some innerHdr) => some (hdr, .gPdu innerHdr bs none)
  | .gPdu hdr bs none => some (hdr, .tPdu bs)

/-- Apply Action flags of a Forwarding Action Rule (FAR). -/
structure ApplyAction where
  /-- Forward packets (`FORW`). -/
  forw : Bool := false
  /-- Drop packets (`DROP`). -/
  drop : Bool := false
  /-- Buffer packets (`BUFF`). -/
  buff : Bool := false
  /-- Notify CP (`NOCP`). -/
  nocp : Bool := false
  /-- Duplicate packets (`DUPL`). -/
  dupl : Bool := false
  /-- Send End Marker packets (`SNDEM`). -/
  sndem : Bool := false
  deriving DecidableEq, Repr

/-- Gate status values for a QoS Enforcement Rule (QER). -/
inductive GateStatus where
  /-- Gate is open (packets pass). -/
  | open
  /-- Gate is closed (packets discarded). -/
  | closed
  deriving DecidableEq, Repr

/-- Forwarding Action Rule parameters relevant to clause 5. -/
structure FarSpec where
  /-- FAR identifier. -/
  farId : RuleId
  /-- Destination interface. -/
  dstInterface : InterfaceSide
  /-- Apply Action flags. -/
  applyAction : ApplyAction := { forw := true }
  /-- Outer Header Creation description and target F-TEID (when encapsulating). -/
  outerHeaderCreation : Option (OuterHeaderDesc × FTeid) := none
  deriving DecidableEq, Repr

/-- QoS Enforcement Rule parameters relevant to clauses 5.3 and 5.12. -/
structure QerSpec where
  /-- QER identifier. -/
  qerId : RuleId
  /-- Uplink gate status. -/
  gateUl : GateStatus := .open
  /-- Downlink gate status. -/
  gateDl : GateStatus := .open
  /-- GTP-U extension headers generated by this QER (e.g. QFI). -/
  extHeadersToCreate : List GtpUExtHeader := []
  deriving DecidableEq, Repr

/-- Usage Reporting Rule parameters relevant to clauses 5.3, 5.6, and 5.11. -/
structure UrrSpec where
  /-- URR identifier. -/
  urrId : RuleId
  /-- Optional per-PDR User Plane Inactivity Timer (clause 5.11.3). -/
  inactivityTimer : Option Nat := none
  /-- Accumulated inactive duration while monitoring. -/
  inactiveElapsed : Nat := 0
  /-- Additional opaque IE attributes (type -> values) for delta updates (clause 5.6.3). -/
  extraIes : List (Nat × List (List UInt8)) := []
  deriving DecidableEq, Repr

/-- Packet Detection Rule parameters relevant to clauses 5.3, 5.5, and 5.6. -/
structure PdrSpec where
  /-- PDR identifier. -/
  pdrId : RuleId
  /-- Source interface to match. -/
  srcInterface : InterfaceSide
  /-- Local F-TEID allocation request/binding. -/
  localFteidReq : Option LocalFteidReq := none
  /-- Currently allocated local F-TEID. -/
  allocatedFteid : Option FTeid := none
  /-- Currently allocated redundant local F-TEID (N3/N9 redundant transmission). -/
  allocatedRedundantFteid : Option FTeid := none
  /-- Optional Traffic Endpoint ID (for PDI optimization). -/
  trafficEndpointId : Option Nat := none
  /-- Optional Outer Header Removal instruction. -/
  outerHeaderRemoval : Option OuterHeaderDesc := none
  /-- Referenced FAR ID. -/
  farId : RuleId
  /-- Optional referenced URR IDs. -/
  urrIds : List RuleId := []
  /-- Optional referenced QER IDs. -/
  qerIds : List RuleId := []
  /-- Optional bearer ID (EPC) or session identifier hint. -/
  bearerId : Option Nat := none
  deriving DecidableEq, Repr

/-- Mapping entry at the CP function to resolve incoming forwarded G-PDUs by
their CP-assigned F-TEID back to a PFCP session / PDN connection / bearer. -/
structure CpFteidEntry where
  /-- CP-assigned F-TEID. -/
  fteid : FTeid
  /-- Associated PFCP session SEID. -/
  seid : Seid
  /-- Associated PDR ID. -/
  pdrId : RuleId
  /-- Associated PDN/PDU session identifier. -/
  pdnOrPduSessionId : Nat
  /-- Associated EPS bearer ID (if EPC). -/
  bearerId : Option Nat := none
  deriving DecidableEq, Repr

/-- Provision a PDR/FAR pair for forwarding user plane traffic from UP to CP
(clause 5.3.1), optionally attaching URRs and QERs. -/
def makeUpToCpForwardingRules (pdrId farId : RuleId) (src : InterfaceSide)
    (cpFteid : FTeid) (desc : OuterHeaderDesc) (ohr : Option OuterHeaderDesc)
    (urrIds : List RuleId := []) (qerIds : List RuleId := []) : PdrSpec × FarSpec :=
  let pdr : PdrSpec :=
    { pdrId := pdrId
      srcInterface := src
      outerHeaderRemoval := ohr
      farId := farId
      urrIds := urrIds
      qerIds := qerIds }
  let far : FarSpec :=
    { farId := farId
      dstInterface := .cpFunctionSide
      applyAction := { forw := true }
      outerHeaderCreation := some (desc, cpFteid) }
  (pdr, far)

/-- Identify the PDN connection and bearer at the CP function from the F-TEID
in the outer GTP-U header of an incoming forwarded G-PDU (clause 5.3.1). -/
@[req "REQ-29244-5.3.1-004"]
def identifyPdnBearerByFteid (table : List CpFteidEntry) (pkt : UserPlanePacket) :
    Option (Nat × Option Nat) :=
  match pkt with
  | .tPdu _ => none
  | .gPdu hdr _ _ =>
    match table.find? (fun e => e.fteid.ip == hdr.dstIp && e.fteid.teid == hdr.teid) with
    | some e => some (e.pdnOrPduSessionId, e.bearerId)
    | none => none

/-- Provision a PDR/FAR pair for forwarding user plane traffic from CP to UP
(clause 5.3.1), with Source Interface = CP function side, Outer Header Removal
for GTP-U decapsulation, and forwarding towards the intended destination. -/
@[req "REQ-29244-5.3.1-006"]
def makeCpToUpForwardingRules (pdrId farId : RuleId) (upFteid : FTeid)
    (ohr : OuterHeaderDesc) (dst : InterfaceSide)
    (urrIds : List RuleId := []) (qerIds : List RuleId := []) : PdrSpec × FarSpec :=
  let pdr : PdrSpec :=
    { pdrId := pdrId
      srcInterface := .cpFunctionSide
      allocatedFteid := some upFteid
      outerHeaderRemoval := some ohr
      farId := farId
      urrIds := urrIds
      qerIds := qerIds }
  let far : FarSpec :=
    { farId := farId
      dstInterface := dst
      applyAction := { forw := true }
      outerHeaderCreation := none }
  (pdr, far)

/-! ### Clause 5.3.2: End Marker Packets -/

/-- Configuration mode for constructing End Marker packets. -/
inductive EndMarkerMode where
  /-- Constructed in the CP function. -/
  | cpConstructed
  /-- Constructed in the UP function (recommended in this release). -/
  | upConstructed
  deriving DecidableEq, Repr

/-- Select the preferred End Marker construction mode based on UP capabilities
and network configuration (clause 5.3.2). -/
@[req "REQ-29244-5.3.2-001"]
def selectEndMarkerMode (upFeats : FuncUpFeatures) (preferUp : Bool := true) : EndMarkerMode :=
  if upFeats.empu && preferUp then .upConstructed else .cpConstructed

/-- Build a Session Modification Request instruction asking a UP function to
switch a FAR's downstream F-TEID and send End Marker packets (`SNDEM = 1`). -/
def makeUpEndMarkerFarUpdate (far : FarSpec) (desc : OuterHeaderDesc)
    (newDownstreamFteid : FTeid) : FarSpec :=
  { far with
    applyAction := { far.applyAction with forw := true, sndem := true }
    outerHeaderCreation := some (desc, newDownstreamFteid) }

/-- The Session Modification Request by which the CP function asks the UP function to switch
downstream F-TEIDs and to construct and send the End Marker packets. -/
structure EndMarkerModificationReq where
  /-- SEID of the PFCP session whose FARs are switched. -/
  seid : Nat
  /-- FARs carrying the new downstream F-TEID and the `SNDEM` flag. -/
  updateFars : List FarSpec
  deriving DecidableEq, Repr

/-- The CP function requests the End Marker construction in the UP function whenever the UP
function supports it (and unless configured otherwise); the request includes every switched FAR
with its new downstream F-TEID and `SNDEM` set. -/
@[req "REQ-29244-5.3.2-003" "REQ-29244-5.3.2-004"]
def requestUpEndMarkers (upFeats : FuncUpFeatures) (seid : Nat)
    (switches : List (FarSpec × OuterHeaderDesc × FTeid)) (preferUp : Bool := true) :
    Option EndMarkerModificationReq :=
  match selectEndMarkerMode upFeats preferUp with
  | .upConstructed =>
    some { seid, updateFars := switches.map fun s => makeUpEndMarkerFarUpdate s.1 s.2.1 s.2.2 }
  | .cpConstructed => none

/-- Construct the standalone PFCP session rules used once per UP function for
forwarding CP-constructed End Marker packets (decapsulate once and forward
without further change towards the inner destination IP). -/
def makeStandaloneEndMarkerSessionRules (pdrId farId : RuleId)
    (upFteid : FTeid) (ohr : OuterHeaderDesc) : SessionContextKind × PdrSpec × FarSpec :=
  let (pdr, far) := makeCpToUpForwardingRules pdrId farId upFteid ohr .access
  (.standalone "end-marker", pdr, far)

/-- Construct a GTP-U End Marker packet at the CP function using the old
downstream F-TEID as destination IP/TEID and the UP function's F-TEID IP as
source IP. -/
@[req "REQ-29244-5.3.2-007"]
def constructCpEndMarker (upSrcFteid oldDownstreamFteid : FTeid) : GtpUHeader :=
  { srcIp := upSrcFteid.ip
    dstIp := oldDownstreamFteid.ip
    teid := oldDownstreamFteid.teid
    isEndMarker := true
    extHeaders := [] }

/-- Encapsulate a CP-constructed End Marker packet for transmission over the
standalone PFCP-u tunnel, only after a Session Modification Response whose cause accepts the
F-TEID switch (`modResp` is `none` while no response has been received). -/
@[req "REQ-29244-5.3.2-008"]
def sendCpEndMarkerIfSwitched (modResp : Option FuncCause) (cpSrcIp : EntityAddr)
    (standaloneUpFteid upSrcFteid oldDownstreamFteid : FTeid) : Option UserPlanePacket :=
  if modResp != some .requestAccepted then none
  else
    let inner := constructCpEndMarker upSrcFteid oldDownstreamFteid
    let outer : GtpUHeader :=
      { srcIp := cpSrcIp
        dstIp := standaloneUpFteid.ip
        teid := standaloneUpFteid.teid
        isEndMarker := false
        extHeaders := [] }
    some (.gPdu outer [] (some inner))

/-- Result of UP handling a FAR Outer Header Creation F-TEID modification:
the UP switches to the new F-TEID before emitting the Session Modification Response. -/
structure FarSwitchResult where
  /-- Updated FAR after switching to the new F-TEID. -/
  updatedFar : FarSpec
  /-- True iff the FAR's active F-TEID already equals the requested new F-TEID when the response is sent. -/
  switchedBeforeResponse : Bool
  /-- Response cause. -/
  cause : FuncCause
  deriving DecidableEq, Repr

/-- UP handler for modifying the F-TEID in a FAR's Outer Header Creation IE
(clause 5.3.2): commits the switch to `newFteid` before returning the response. -/
def upModifyFarFteid (far : FarSpec) (desc : OuterHeaderDesc) (newFteid : FTeid) :
    FarSwitchResult :=
  let updated := { far with outerHeaderCreation := some (desc, newFteid) }
  { updatedFar := updated
    switchedBeforeResponse := updated.outerHeaderCreation == some (desc, newFteid)
    cause := .requestAccepted }

/-! ### Clause 5.3.3: Forwarding of Packets Subject to Buffering in CP (Scenario 3) -/

/-- Forward a downlink packet from the UP function to the CP function for
buffering (Scenario 3), attaching any extension headers stored during Outer
Header Removal and any created by the QER rule. -/
@[req "REQ-29244-5.3.3.2-001" "REQ-29244-5.3.3.2-002"
  "REQ-29244-5.3.3.2-005" "REQ-29244-5.3.3.2-008"]
def scenario3ForwardUpToCp (upIp : EntityAddr) (cpFteid : FTeid)
    (qerExtHeaders : List GtpUExtHeader) (pkt : UserPlanePacket) : UserPlanePacket :=
  match pkt with
  | .tPdu bs =>
    let hdr : GtpUHeader :=
      { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid,
        extHeaders := qerExtHeaders }
    .gPdu hdr bs none
  | .gPdu inHdr bs _ =>
    let hdr : GtpUHeader :=
      { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid,
        extHeaders := inHdr.extHeaders ++ qerExtHeaders }
    .gPdu hdr bs none

/-- Verify that a FAR for Scenario 3 forwards to the CP function with the Outer Header
Creation Description set to IPv4 (`0`) or IPv6 (`1`). -/
def validScenario3UpToCpFar (far : FarSpec) : Bool :=
  far.applyAction.forw &&
  match far.dstInterface, far.outerHeaderCreation with
  | .cpFunctionSide, some (desc, _) => desc.code == 0 || desc.code == 1
  | _, _ => false

/-- Extract extension headers preserved from S5/S8 (EPC) during Outer Header
Removal together with QER-created headers. -/
def epcCollectS5S8AndQerExtHeaders (removed : Option GtpUHeader)
    (qer : Option QerSpec) : List GtpUExtHeader :=
  (removed.map (·.extHeaders)).getD [] ++ (qer.map (·.extHeadersToCreate)).getD []

/-- Extract extension headers preserved from N9 (5GC) during Outer Header
Removal together with QER-created headers. -/
def gc5CollectN9AndQerExtHeaders (removed : Option GtpUHeader)
    (qer : Option QerSpec) : List GtpUExtHeader :=
  (removed.map (·.extHeaders)).getD [] ++ (qer.map (·.extHeadersToCreate)).getD []

/-- The G-PDU that an EPC UP function sends to the CP function over the Sx-u tunnel: it
includes the extension headers stored during the Outer Header Removal of a packet received
over S5/S8 and those created by the QER rule. -/
@[req "REQ-29244-5.3.3.2-006" "REQ-29244-5.3.3.2-007"]
def epcGPduToCp (upIp : EntityAddr) (cpFteid : FTeid) (removed : Option GtpUHeader)
    (qer : Option QerSpec) (payload : List UInt8) : UserPlanePacket :=
  .gPdu { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid
          extHeaders := epcCollectS5S8AndQerExtHeaders removed qer } payload none

/-- The G-PDU that a 5GC UP function sends to the CP function over the N4-u tunnel: it
includes the extension headers stored during the Outer Header Removal of a packet received
over N9 and those created by the QER rule. -/
@[req "REQ-29244-5.3.3.2-009" "REQ-29244-5.3.3.2-010"]
def gc5GPduToCp (upIp : EntityAddr) (cpFteid : FTeid) (removed : Option GtpUHeader)
    (qer : Option QerSpec) (payload : List UInt8) : UserPlanePacket :=
  .gPdu { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid
          extHeaders := gc5CollectN9AndQerExtHeaders removed qer } payload none

/-- Forward a buffered downlink G-PDU from CP back to UP over Sx-u/N4-u,
preserving all GTP-U extension headers of the G-PDU received earlier from the UP function. -/
@[req "REQ-29244-5.3.3.3-002"]
def scenario3ForwardCpToUp (cpIp : EntityAddr) (upFteid : FTeid)
    (buffered : UserPlanePacket) : Option UserPlanePacket :=
  match buffered with
  | .tPdu _ => none
  | .gPdu fromUp payload _ =>
    let hdr : GtpUHeader :=
      { srcIp := cpIp, dstIp := upFteid.ip, teid := upFteid.teid,
        extHeaders := fromUp.extHeaders }
    some (.gPdu hdr payload none)

/-- Forward a downlink packet received from the CP function from the UP function
towards the RAN, preserving all GTP-U extension headers received from the CP. -/
@[req "REQ-29244-5.3.3.3-004"]
def scenario3ForwardUpToRan (upIp : EntityAddr) (ranFteid : FTeid)
    (pktFromCp : UserPlanePacket) : Option UserPlanePacket :=
  match pktFromCp with
  | .tPdu _ => none
  | .gPdu cpHdr payload _ =>
    let ranHdr : GtpUHeader :=
      { srcIp := upIp, dstIp := ranFteid.ip, teid := ranFteid.teid,
        extHeaders := cpHdr.extHeaders }
    some (.gPdu ranHdr payload none)

/-! ### Clause 5.3.4: One PFCP-u Tunnel per UP Function or PDN (Scenarios 1 & 2) -/

/-- Check whether the PDR Outer Header Removal setting complies with clause 5.3.4.2:
absent when the complete G-PDU must be forwarded, otherwise IPv4 (`0`) or IPv6 (`1`)
according to the IP version (`ipv6`). -/
def validScenario12Ohr (forwardCompleteGpdu ipv6 : Bool) (pdr : PdrSpec) : Bool :=
  if forwardCompleteGpdu then pdr.outerHeaderRemoval.isNone
  else pdr.outerHeaderRemoval.map (·.code) == some (if ipv6 then 1 else 0)

/-- Check whether the FAR for Scenario 1 & 2 forwards to the CP function with Outer Header
Creation Description 0 for IPv4 or 1 for IPv6, targeting the CP F-TEID. -/
def validScenario12UpToCpFar (ipv6 : Bool) (cpFteid : FTeid) (far : FarSpec) : Bool :=
  far.applyAction.forw &&
  match far.dstInterface, far.outerHeaderCreation with
  | .cpFunctionSide, some (desc, f) =>
    desc.code == (if ipv6 then 1 else 0) && f.ip == cpFteid.ip && f.teid == cpFteid.teid
  | _, _ => false

/-- Forward uplink/downlink traffic from UP to CP over a shared PFCP-u tunnel
(clause 5.3.4.2). When `pdr.outerHeaderRemoval` is `none`, the complete inner
G-PDU header is retained. -/
@[req "REQ-29244-5.3.4.2-001"]
def scenario12ForwardUpToCp (upIp : EntityAddr) (cpFteid : FTeid)
    (pdr : PdrSpec) (pkt : UserPlanePacket) : UserPlanePacket :=
  let outer : GtpUHeader :=
    { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid }
  match pkt, pdr.outerHeaderRemoval with
  | .tPdu bs, _ => .gPdu outer bs none
  | .gPdu innerHdr bs _, none => .gPdu outer bs (some innerHdr)
  | .gPdu innerHdr bs _, some _ =>
    .gPdu { outer with extHeaders := innerHdr.extHeaders } bs none

/-- Forward packets from CP to UP over a shared PFCP-u tunnel (clause 5.3.4.3):
either a T-PDU towards SGi/N6, or a nested G-PDU carrying the downstream peer's
inner F-TEID. -/
@[req "REQ-29244-5.3.4.3-002" "REQ-29244-5.3.4.3-003"]
def scenario12ForwardCpToUp (cpIp : EntityAddr) (upTunnelFteid : FTeid)
    (downstreamFteid : Option FTeid) (payload : List UInt8) : UserPlanePacket :=
  let outer : GtpUHeader :=
    { srcIp := cpIp, dstIp := upTunnelFteid.ip, teid := upTunnelFteid.teid }
  match downstreamFteid with
  | none => .gPdu outer payload none
  | some ds =>
    let inner : GtpUHeader :=
      { srcIp := cpIp, dstIp := ds.ip, teid := ds.teid }
    .gPdu outer payload (some inner)

/-! ### Clause 5.3.5: Control Plane CIoT 5GS Optimisation (Scenario 5) -/

/-- Validate the rules of a PDU session for Scenario 5 downlink forwarding from the UPF to the
SMF: one PDR matching the downlink packets (from N9 or N6), with Outer Header Removal 0 for IPv4
or 1 for IPv6 on N9 traffic, and a FAR forwarding to the CP function with Outer Header Creation
for GTP-U/UDP/IPv4 or IPv6. -/
def validScenario5UpToCpRules (fromN9 ipv6 : Bool) (sessionPdrs : List PdrSpec)
    (far : FarSpec) : Bool :=
  let pdrOk := match sessionPdrs with
    | [pdr] =>
      pdr.srcInterface == (if fromN9 then .core else .externalPdnDn) &&
        (!fromN9 || pdr.outerHeaderRemoval.map (·.code) == some (if ipv6 then 1 else 0))
    | _ => false
  let farOk := far.applyAction.forw && match far.dstInterface, far.outerHeaderCreation with
    | .cpFunctionSide, some (d, _) => d.code == 0 || d.code == 1
    | _, _ => false
  pdrOk && farOk

/-! ### What the CP function provisions for data forwarding -/

/-- The tunnel granularity the CP function uses: the mandatory one for buffering in the CP
function and for Control Plane CIoT, otherwise the one it prefers. -/
def cpForwardingTunnel (s : ForwardingScenario) (dep : DeploymentKind)
    (preferred : TunnelGranularity) : TunnelGranularity :=
  match s with
  | .cpBuffering => match dep with
    | .epc => .perBearer
    | .gc5 => .perPduSession
  | .cpCiot5gs => .perPduSession
  | _ => preferred

/-- For buffering in the CP function there is one Sx-u tunnel per bearer in EPC and one N4-u
tunnel per PDU session in 5GC. -/
@[req "REQ-29244-5.3.3.1-002"]
theorem cpForwardingTunnel_buffering (s : ForwardingScenario) (dep : DeploymentKind)
    (preferred : TunnelGranularity) :
    isValidScenario3Tunnel s dep (cpForwardingTunnel s dep preferred) = true := by
  cases s <;> cases dep <;> simp [isValidScenario3Tunnel, cpForwardingTunnel]

/-- For Control Plane CIoT 5GS Optimisation there is one N4-u tunnel per PDU session. -/
@[req "REQ-29244-5.3.5.1-002"]
theorem cpForwardingTunnel_ciot (s : ForwardingScenario) (preferred : TunnelGranularity) :
    isValidScenario5Tunnel s .gc5 (cpForwardingTunnel s .gc5 preferred) = true := by
  cases s <;> simp [isValidScenario5Tunnel, cpForwardingTunnel]

/-- The GTP-U/UDP/IP description for the IP version of the tunnel. -/
def OuterHeaderDesc.forIp (ipv6 : Bool) : OuterHeaderDesc :=
  if ipv6 then .gtpuUdpIpv6 else .gtpuUdpIpv4

/-- The FAR by which the CP function has the UP function forward downlink data to it: GTP-U
encapsulation towards the F-TEID assigned in the CP function. -/
def cpUpToCpFar (ipv6 : Bool) (cpFteid : FTeid) (base : FarSpec) : FarSpec :=
  { base with
    dstInterface := .cpFunctionSide
    applyAction := { base.applyAction with forw := true }
    outerHeaderCreation := some (OuterHeaderDesc.forIp ipv6, cpFteid) }

/-- The FAR provisioned for buffering in the CP function has Outer Header Creation
Description `0` or `1`. -/
@[req "REQ-29244-5.3.3.2-004"]
theorem cpUpToCpFar_scenario3 (ipv6 : Bool) (cpFteid : FTeid) (base : FarSpec) :
    validScenario3UpToCpFar (cpUpToCpFar ipv6 cpFteid base) = true := by
  cases ipv6 <;>
    simp [validScenario3UpToCpFar, cpUpToCpFar, OuterHeaderDesc.forIp, OuterHeaderDesc.code]

/-- The FAR provisioned on a shared tunnel has the Outer Header Creation Description of the IP
version and the IP address and TEID assigned in the CP function. -/
@[req "REQ-29244-5.3.4.2-004"]
theorem cpUpToCpFar_scenario12 (ipv6 : Bool) (cpFteid : FTeid) (base : FarSpec) :
    validScenario12UpToCpFar ipv6 cpFteid (cpUpToCpFar ipv6 cpFteid base) = true := by
  cases ipv6 <;>
    simp [validScenario12UpToCpFar, cpUpToCpFar, OuterHeaderDesc.forIp, OuterHeaderDesc.code]

/-- The additional PDR for data forwarding scenario 1: Outer Header Removal is absent when the
complete G-PDU is forwarded, and follows the IP version otherwise. -/
def cpForwardingPdr (completeGpdu ipv6 : Bool) (pdr : PdrSpec) : PdrSpec :=
  { pdr with
    outerHeaderRemoval := if completeGpdu then none else some (OuterHeaderDesc.forIp ipv6) }

@[req "REQ-29244-5.3.4.2-003"]
theorem cpForwardingPdr_ohr (completeGpdu ipv6 : Bool) (pdr : PdrSpec) :
    validScenario12Ohr completeGpdu ipv6 (cpForwardingPdr completeGpdu ipv6 pdr) = true := by
  cases completeGpdu <;> cases ipv6 <;>
    simp [validScenario12Ohr, cpForwardingPdr, OuterHeaderDesc.forIp, OuterHeaderDesc.code]

/-- The PDR for Control Plane CIoT downlink data: it matches the downlink packets from N9 or
N6, and removes the outer header of packets from N9. -/
def cpCiotPdr (fromN9 ipv6 : Bool) (pdr : PdrSpec) : PdrSpec :=
  { pdr with
    srcInterface := if fromN9 then .core else .externalPdnDn
    outerHeaderRemoval :=
      if fromN9 then some (OuterHeaderDesc.forIp ipv6) else pdr.outerHeaderRemoval }

/-- The CP function provisions, per PDU session, one PDR for the downlink packets and one FAR
forwarding them to it over GTP-U/UDP/IPv4 or IPv6. -/
@[req "REQ-29244-5.3.5.2-003" "REQ-29244-5.3.5.2-004"]
theorem cpCiotRules_valid (fromN9 ipv6 : Bool) (cpFteid : FTeid) (pdr : PdrSpec)
    (base : FarSpec) :
    validScenario5UpToCpRules fromN9 ipv6 [cpCiotPdr fromN9 ipv6 pdr]
      (cpUpToCpFar ipv6 cpFteid base) = true := by
  cases fromN9 <;> cases ipv6 <;>
    simp [validScenario5UpToCpRules, cpCiotPdr, cpUpToCpFar, OuterHeaderDesc.forIp,
      OuterHeaderDesc.code]

/-- Forward downlink packets from UPF to SMF for Scenario 5, preserving any
extension headers received on N9 during OHR and created by a QER rule. -/
@[req "REQ-29244-5.3.5.2-001" "REQ-29244-5.3.5.2-005"
  "REQ-29244-5.3.5.2-006" "REQ-29244-5.3.5.2-007"]
def scenario5ForwardUpToCp (upIp : EntityAddr) (cpFteid : FTeid)
    (qer : Option QerSpec) (pkt : UserPlanePacket) : UserPlanePacket :=
  let qerExts := (qer.map (·.extHeadersToCreate)).getD []
  match pkt with
  | .tPdu bs =>
    let hdr : GtpUHeader :=
      { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid, extHeaders := qerExts }
    .gPdu hdr bs none
  | .gPdu inHdr bs _ =>
    let hdr : GtpUHeader :=
      { srcIp := upIp, dstIp := cpFteid.ip, teid := cpFteid.teid,
        extHeaders := inHdr.extHeaders ++ qerExts }
    .gPdu hdr bs none

/-- Forward uplink traffic from SMF to UPF for Scenario 5 over the PDU session's
N4-u tunnel. -/
@[req "REQ-29244-5.3.5.3-001"]
def scenario5ForwardCpToUp (cpIp : EntityAddr) (upFteid : FTeid)
    (payload : List UInt8) : UserPlanePacket :=
  let hdr : GtpUHeader :=
    { srcIp := cpIp, dstIp := upFteid.ip, teid := upFteid.teid }
  .gPdu hdr payload none

/-! ## Clause 5.5: F-TEID Allocation and Release -/

/-- Allocation record tracking an in-use F-TEID and the PDRs/Traffic Endpoints
currently referencing it. -/
structure FteidBinding where
  /-- Allocated F-TEID. -/
  fteid : FTeid
  /-- Owning PFCP session SEID. -/
  seid : Seid
  /-- PDR IDs referencing this F-TEID. -/
  pdrIds : List RuleId := []
  /-- Traffic Endpoint IDs referencing this F-TEID. -/
  trafficEndpointIds : List Nat := []
  deriving DecidableEq, Repr

/-- UP function F-TEID allocator state. -/
structure FteidPool where
  /-- UP function Node ID (sole allocator of F-TEIDs). -/
  upNodeId : NodeId
  /-- UP function transport IP address. -/
  upIp : EntityAddr
  /-- Monotonic next candidate TEID counter. -/
  nextTeid : Nat := 1
  /-- Currently active (in-use) F-TEID bindings. -/
  bindings : List FteidBinding := []
  deriving DecidableEq, Repr

/-- Well-formedness invariant: all active TEIDs are strictly below `nextTeid`
and distinct from one another. -/
def FteidPool.wf (pool : FteidPool) : Prop :=
  (∀ b ∈ pool.bindings, b.fteid.teid < pool.nextTeid) ∧
  (∀ b ∈ pool.bindings, b.fteid.owner = .up ∧ b.fteid.ownerNode = pool.upNodeId) ∧
  (pool.bindings.map (fun b => b.fteid.teid)).Nodup

/-- Request item for creating a PDR with Local F-TEID allocation options. -/
structure PdrAllocReq where
  /-- PDR ID to create. -/
  pdrId : RuleId
  /-- Optional Traffic Endpoint ID (for PDI optimization). -/
  trafficEndpointId : Option Nat := none
  /-- Local F-TEID allocation request IE. -/
  localFteidReq : LocalFteidReq
  /-- True if part of a session restoration procedure (exception in clause 5.5.1). -/
  isRestoration : Bool := false
  deriving DecidableEq, Repr

/-- Result of attempting to allocate F-TEIDs for a batch of PDRs in one request. -/
structure FteidAllocResult where
  /-- Updated pool state. -/
  pool : FteidPool
  /-- Cause code (`requestAccepted` or `invalidFteidAllocationOption`). -/
  cause : FuncCause
  /-- F-TEIDs assigned and returned to the CP function per PDR ID. -/
  assigned : List (RuleId × FTeid) := []
  deriving DecidableEq, Repr

/-- Allocate a single fresh UP-owned F-TEID for `(seid, pdrId)` from the pool. -/
def allocateFreshFteid (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (teId : Option Nat := none) (redundant : Bool := false) : FteidPool × FTeid :=
  let f : FTeid :=
    { owner := .up
      ownerNode := pool.upNodeId
      ip := pool.upIp
      teid := pool.nextTeid
      redundant := redundant }
  let binding : FteidBinding :=
    { fteid := f
      seid := seid
      pdrIds := [pdrId]
      trafficEndpointIds := match teId with | some t => [t] | none => [] }
  ({ pool with nextTeid := pool.nextTeid + 1, bindings := binding :: pool.bindings }, f)

/-- Attach an additional PDR ID to an existing F-TEID binding (used when
sharing an F-TEID via `CHOOSE ID` or Traffic Endpoint ID). -/
def shareBindingWithPdr (pool : FteidPool) (teid : Nat) (pdrId : RuleId) : FteidPool :=
  let bindings' := pool.bindings.map fun b =>
    if b.fteid.teid == teid then
      { b with pdrIds := if b.pdrIds.contains pdrId then b.pdrIds else pdrId :: b.pdrIds }
    else b
  { pool with bindings := bindings' }

/-- Check whether a Local F-TEID request is accepted under clause 5.5.1:
CHOOSE = true is required, except during session restoration where an explicit
existing F-TEID is accepted. -/
@[req "REQ-29244-5.5.1-004"]
def isFteidReqAllowed (req : PdrAllocReq) : Bool :=
  req.localFteidReq.choose || (req.isRestoration && req.localFteidReq.explicitFteid.isSome)

/-- Process a batch of PDR F-TEID allocations within one PFCP Session
Establishment or Modification Request (clauses 5.5.1 and 5.5.3). Supports
`CHOOSE`, `CHOOSE ID` sharing, redundant transmission F-TEIDs, and restoration
re-establishment. -/
@[req "REQ-29244-5.5.1-003" "REQ-29244-5.5.1-001"]
def allocateFteidsForRequest (pool : FteidPool) (seid : Seid)
    (reqs : List PdrAllocReq) : FteidAllocResult :=
  let rec go (p : FteidPool) (chooseMap : List (Nat × FTeid))
      (acc : List (RuleId × FTeid)) : List PdrAllocReq → FteidAllocResult
    | [] => { pool := p, cause := .requestAccepted, assigned := acc.reverse }
    | r :: rest =>
      if !isFteidReqAllowed r then
        { pool := pool, cause := .invalidFteidAllocationOption, assigned := [] }
      else if !r.localFteidReq.choose then
        -- Restoration exception: reuse the explicit existing F-TEID
        match r.localFteidReq.explicitFteid with
        | none => { pool := pool, cause := .invalidFteidAllocationOption, assigned := [] }
        | some f =>
          let upF : FTeid := { f with owner := .up, ownerNode := p.upNodeId, redundant := r.localFteidReq.redundant }
          let existing := p.bindings.any (fun b => b.fteid.teid == upF.teid)
          let p' := if existing then shareBindingWithPdr p upF.teid r.pdrId
                    else { p with
                           nextTeid := max p.nextTeid (upF.teid + 1),
                           bindings := { fteid := upF, seid := seid, pdrIds := [r.pdrId],
                                         trafficEndpointIds := match r.trafficEndpointId with
                                           | some t => [t] | none => [] } :: p.bindings }
          go p' chooseMap ((r.pdrId, upF) :: acc) rest
      else
        match r.localFteidReq.chooseId with
        | some cid =>
          match assocLookup chooseMap cid with
          | some shared =>
            let p' := shareBindingWithPdr p shared.teid r.pdrId
            go p' chooseMap ((r.pdrId, shared) :: acc) rest
          | none =>
            let (p', f) := allocateFreshFteid p seid r.pdrId r.trafficEndpointId r.localFteidReq.redundant
            go p' (assocSet chooseMap cid f) ((r.pdrId, f) :: acc) rest
        | none =>
          -- PDRs that refer to one Traffic Endpoint use its F-TEID
          match r.trafficEndpointId.bind fun t => p.bindings.find? fun b =>
              b.seid == seid && b.trafficEndpointIds.contains t &&
                b.fteid.redundant == r.localFteidReq.redundant with
          | some b =>
            let p' := shareBindingWithPdr p b.fteid.teid r.pdrId
            go p' chooseMap ((r.pdrId, b.fteid) :: acc) rest
          | none =>
            let (p', f) := allocateFreshFteid p seid r.pdrId r.trafficEndpointId r.localFteidReq.redundant
            go p' chooseMap ((r.pdrId, f) :: acc) rest
  go pool [] [] reqs

/-- What the Session Establishment or Modification Response returns about F-TEIDs. -/
structure FteidResponse where
  /-- Cause of the response. -/
  cause : FuncCause
  /-- F-TEIDs assigned to PDRs, returned per created PDR. -/
  createdPdrs : List (RuleId × FTeid)
  /-- F-TEIDs assigned to Traffic Endpoints, returned per created Traffic Endpoint. -/
  createdTrafficEndpoints : List (Nat × FTeid)
  deriving DecidableEq, Repr

/-- The UP function returns, in the response, the F-TEIDs that it assigned to the PDRs or to
the Traffic Endpoints of the request. -/
@[req "REQ-29244-5.5.3-005"]
def fteidResponse (pool : FteidPool) (seid : Seid) (reqs : List PdrAllocReq) : FteidResponse :=
  let res := allocateFteidsForRequest pool seid reqs
  { cause := res.cause
    createdPdrs := res.assigned.filter fun a =>
      reqs.any fun r => r.pdrId == a.1 && r.trafficEndpointId.isNone
    createdTrafficEndpoints := (reqs.filterMap fun r =>
      r.trafficEndpointId.bind fun t =>
        (res.assigned.find? (·.1 == r.pdrId)).map fun a => (t, a.2)).eraseDups }

/-- Remove a PDR reference from all F-TEID bindings and free any binding that
no longer has any referencing PDR or Traffic Endpoint (clause 5.5.3). -/
def releasePdrFteid (pool : FteidPool) (seid : Seid) (pdrId : RuleId) : FteidPool :=
  let updated := pool.bindings.filterMap fun b =>
    if b.seid == seid then
      let remainingPdrs := b.pdrIds.filter (· != pdrId)
      if remainingPdrs.isEmpty && b.trafficEndpointIds.isEmpty then none
      else some { b with pdrIds := remainingPdrs }
    else some b
  { pool with bindings := updated }

/-- Remove a Traffic Endpoint and free its F-TEID. The PDRs that referred to the Traffic
Endpoint are deleted with it (clause 5.2.1A.2), so they no longer hold the F-TEID. -/
def releaseTrafficEndpointFteid (pool : FteidPool) (seid : Seid) (teId : Nat) : FteidPool :=
  let updated := pool.bindings.filterMap fun b =>
    if b.seid == seid && b.trafficEndpointIds.contains teId then
      let remainingTes := b.trafficEndpointIds.filter (· != teId)
      if remainingTes.isEmpty then none
      else some { b with trafficEndpointIds := remainingTes }
    else some b
  { pool with bindings := updated }

/-- Delete a PFCP session and free all F-TEIDs assigned to it (clause 5.5.3). -/
def releaseSessionFteids (pool : FteidPool) (seid : Seid) : FteidPool :=
  { pool with bindings := pool.bindings.filter (fun b => b.seid != seid) }

/-- What a request removes from a session. -/
inductive FteidRemoval where
  | pdr (id : RuleId)
  | trafficEndpoint (id : Nat)
  | session
  deriving DecidableEq, Repr

/-- On a request to remove a PDR or a Traffic Endpoint, or to delete a PFCP session, the UP
function frees the F-TEIDs that no PDR, Traffic Endpoint or session still uses. -/
@[req "REQ-29244-5.5.3-006"]
def releaseFteids (pool : FteidPool) (seid : Seid) : FteidRemoval → FteidPool
  | .pdr id => releasePdrFteid pool seid id
  | .trafficEndpoint id => releaseTrafficEndpointFteid pool seid id
  | .session => releaseSessionFteids pool seid

/-- The CP function asks the UP function to allocate the F-TEID by setting the CHOOSE flag in
the Local F-TEID IE of the PDR, or, with `redundant`, in the Local F-TEID for Redundant
Transmission IE. -/
@[req "REQ-29244-5.5.3-001" "REQ-29244-5.5.3-007"]
def cpRequestFteid (pdrId : RuleId) (redundant : Bool := false) : PdrAllocReq :=
  { pdrId := pdrId, localFteidReq := { choose := true, redundant := redundant } }

/-- To have one F-TEID for several PDRs of one request, the CP function sets CHOOSE in each
of them with the same CHOOSE ID. -/
@[req "REQ-29244-5.5.3-002" "REQ-29244-5.5.3-003" "REQ-29244-5.5.3-004"]
def cpRequestSharedFteid (pdrIds : List RuleId) (chooseId : Nat) : List PdrAllocReq :=
  pdrIds.map fun id =>
    { pdrId := id, localFteidReq := { choose := true, chooseId := some chooseId } }

/-! ## Clause 5.6: PFCP Session Handling -/

/-- A single rule's bag of typed optional/multi-occurrence IEs for modelling
clause 5.6.3 delta updates and null-length removal. -/
structure RuleIeSet where
  /-- IE entries keyed by IE type code, each holding a list of occurrences. -/
  ies : List (Nat × List (List UInt8)) := []
  deriving DecidableEq, Repr

/-- An IE update operation inside an Update Rule IE: `nullLength = true`
removes all occurrences of `ieType` (clause 5.6.3). -/
structure IeDeltaOp where
  /-- IE type identifier. -/
  ieType : Nat
  /-- If true, represents a zero-length IE requesting removal of all occurrences of `ieType`. -/
  nullLength : Bool := false
  /-- Replacement occurrences when `nullLength = false`. -/
  values : List (List UInt8) := []
  deriving DecidableEq, Repr

/-- Apply a single IE delta operation to a `RuleIeSet` (clause 5.6.3):
a null-length occurrence removes all IEs with the same IE type, while untouched
IE types remain unchanged. -/
@[req "REQ-29244-5.6.3-008" "REQ-29244-5.6.3-009"]
def applyIeDeltaOp (s : RuleIeSet) (op : IeDeltaOp) : RuleIeSet :=
  if op.nullLength then
    { ies := assocErase s.ies op.ieType }
  else
    { ies := assocSet s.ies op.ieType op.values }

/-- Apply a sequence of IE delta operations to a `RuleIeSet`. -/
def applyIeDeltaOps (s : RuleIeSet) (ops : List IeDeltaOp) : RuleIeSet :=
  ops.foldl applyIeDeltaOp s

/-- Delta update payload for a single PDR inside a Session Modification Request. -/
structure PdrDeltaUpdate where
  /-- Target PDR ID. -/
  pdrId : RuleId
  /-- Optional replacement FAR ID. -/
  newFarId : Option RuleId := none
  /-- If true, represents a length-0 URR ID clearing all URRs on this PDR. -/
  clearUrrIds : Bool := false
  /-- Optional replacement URR IDs (ignored if `clearUrrIds = true`). -/
  newUrrIds : Option (List RuleId) := none
  /-- If true, represents a length-0 QER ID clearing all QERs on this PDR. -/
  clearQerIds : Bool := false
  /-- Optional replacement QER IDs (ignored if `clearQerIds = true`). -/
  newQerIds : Option (List RuleId) := none
  deriving DecidableEq, Repr

/-- Apply a PDR delta update (clause 5.6.3): length-0 URR/QER IDs stop applying
the URRs/QERs for that PDR, while omitted fields remain unchanged. -/
def applyPdrDelta (pdr : PdrSpec) (u : PdrDeltaUpdate) : PdrSpec :=
  if pdr.pdrId != u.pdrId then pdr
  else
    let farId' := u.newFarId.getD pdr.farId
    let urrIds' :=
      if u.clearUrrIds then []
      else u.newUrrIds.getD pdr.urrIds
    let qerIds' :=
      if u.clearQerIds then []
      else u.newQerIds.getD pdr.qerIds
    { pdr with farId := farId', urrIds := urrIds', qerIds := qerIds' }

/-- Content of an Update FAR IE: a parameter that is absent stays as provisioned. -/
structure FarDeltaUpdate where
  /-- Target FAR ID. -/
  farId : RuleId
  /-- Replacement destination interface. -/
  newDstInterface : Option InterfaceSide := none
  /-- Replacement Apply Action flags. -/
  newApplyAction : Option ApplyAction := none
  /-- Replacement Outer Header Creation. -/
  newOuterHeaderCreation : Option (OuterHeaderDesc × FTeid) := none
  deriving DecidableEq, Repr

/-- Apply an Update FAR to the FAR it names. -/
def applyFarDelta (far : FarSpec) (u : FarDeltaUpdate) : FarSpec :=
  if far.farId != u.farId then far
  else
    { far with
      dstInterface := u.newDstInterface.getD far.dstInterface
      applyAction := u.newApplyAction.getD far.applyAction
      outerHeaderCreation := u.newOuterHeaderCreation.orElse fun _ => far.outerHeaderCreation }

/-- Content of an Update QER IE: a parameter that is absent stays as provisioned. -/
structure QerDeltaUpdate where
  /-- Target QER ID. -/
  qerId : RuleId
  /-- Replacement uplink gate status. -/
  newGateUl : Option GateStatus := none
  /-- Replacement downlink gate status. -/
  newGateDl : Option GateStatus := none
  /-- Replacement list of GTP-U extension headers to create. -/
  newExtHeadersToCreate : Option (List GtpUExtHeader) := none
  deriving DecidableEq, Repr

/-- Apply an Update QER to the QER it names. -/
def applyQerDelta (qer : QerSpec) (u : QerDeltaUpdate) : QerSpec :=
  if qer.qerId != u.qerId then qer
  else
    { qer with
      gateUl := u.newGateUl.getD qer.gateUl
      gateDl := u.newGateDl.getD qer.gateDl
      extHeadersToCreate := u.newExtHeadersToCreate.getD qer.extHeadersToCreate }

/-- Content of an Update URR IE: a parameter that is absent stays as provisioned. -/
structure UrrDeltaUpdate where
  /-- Target URR ID. -/
  urrId : RuleId
  /-- Replacement User Plane Inactivity Timer. -/
  newInactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Apply an Update URR to the URR it names. -/
def applyUrrDelta (urr : UrrSpec) (u : UrrDeltaUpdate) : UrrSpec :=
  if urr.urrId != u.urrId then urr
  else { urr with inactivityTimer := u.newInactivityTimer.orElse fun _ => urr.inactivityTimer }

/-- Session rule store held by a UP function for one PFCP session. -/
structure FuncSessionRules where
  /-- Provisioned PDRs. -/
  pdrs : List PdrSpec := []
  /-- Provisioned FARs. -/
  fars : List FarSpec := []
  /-- Provisioned URRs. -/
  urrs : List UrrSpec := []
  /-- Provisioned QERs. -/
  qers : List QerSpec := []
  /-- Generic IE sets per rule ID (for null-length IE removal modelling). -/
  ruleIes : List (RuleId × RuleIeSet) := []
  deriving DecidableEq, Repr

/-- Delta modification request carried in a PFCP Session Modification Request
(clause 5.6.3): only newly provisioned, modified, or removed entries are listed. -/
structure SessionModDelta where
  /-- PDRs to create. -/
  createPdrs : List PdrSpec := []
  /-- PDRs to update. -/
  updatePdrs : List PdrDeltaUpdate := []
  /-- PDR IDs to remove. -/
  removePdrIds : List RuleId := []
  /-- FARs to create (an existing FAR with the same ID is replaced). -/
  upsertFars : List FarSpec := []
  /-- FARs to update. -/
  updateFars : List FarDeltaUpdate := []
  /-- FAR IDs to remove. -/
  removeFarIds : List RuleId := []
  /-- URRs to create (an existing URR with the same ID is replaced). -/
  upsertUrrs : List UrrSpec := []
  /-- URRs to update. -/
  updateUrrs : List UrrDeltaUpdate := []
  /-- URR IDs to remove. -/
  removeUrrIds : List RuleId := []
  /-- QERs to create (an existing QER with the same ID is replaced). -/
  upsertQers : List QerSpec := []
  /-- QERs to update. -/
  updateQers : List QerDeltaUpdate := []
  /-- QER IDs to remove. -/
  removeQerIds : List RuleId := []
  /-- Per-rule IE delta operations (including null-length IE removal). -/
  ieDeltas : List (RuleId × List IeDeltaOp) := []
  deriving DecidableEq, Repr

/-- Upsert a rule into a list by matching its ID extractor. -/
def upsertById {α : Type} (getId : α → RuleId) (xs : List α) (x : α) : List α :=
  match xs with
  | [] => [x]
  | h :: t => if getId h == getId x then x :: t else h :: upsertById getId t x

/-- Apply a `SessionModDelta` to `FuncSessionRules` (clause 5.6.3): adds,
updates, or removes only the specified entries and keeps all other parameters
unchanged. -/
@[req "REQ-29244-5.6.3-011"]
def applySessionModDelta (st : FuncSessionRules) (d : SessionModDelta) : FuncSessionRules :=
  let pdrs1 := st.pdrs.filter (fun p => !d.removePdrIds.contains p.pdrId)
  let pdrs2 := d.createPdrs.foldl (upsertById (·.pdrId)) pdrs1
  let pdrs3 := pdrs2.map (fun p => d.updatePdrs.foldl applyPdrDelta p)
  let fars1 := st.fars.filter (fun f => !d.removeFarIds.contains f.farId)
  let fars2 := (d.upsertFars.foldl (upsertById (·.farId)) fars1).map
    (fun f => d.updateFars.foldl applyFarDelta f)
  let urrs1 := st.urrs.filter (fun u => !d.removeUrrIds.contains u.urrId)
  let urrs2 := (d.upsertUrrs.foldl (upsertById (·.urrId)) urrs1).map
    (fun u => d.updateUrrs.foldl applyUrrDelta u)
  let qers1 := st.qers.filter (fun q => !d.removeQerIds.contains q.qerId)
  let qers2 := (d.upsertQers.foldl (upsertById (·.qerId)) qers1).map
    (fun q => d.updateQers.foldl applyQerDelta q)
  let ruleIes1 := d.ieDeltas.foldl (fun acc (rid, ops) =>
    let cur := (assocLookup acc rid).getD {}
    assocSet acc rid (applyIeDeltaOps cur ops)) st.ruleIes
  { pdrs := pdrs3, fars := fars2, urrs := urrs2, qers := qers2, ruleIes := ruleIes1 }

/-- Helper capturing full removal and preservation semantics of `applySessionModDelta`. -/
def removeRulePreservingOthers (st : FuncSessionRules) (urrId : RuleId) : FuncSessionRules :=
  applySessionModDelta st { removeUrrIds := [urrId] }

/-! ## Clause 5.11: User Plane Inactivity Detection and Reporting -/

/-- Type of inactivity report emitted by the UP function. -/
inductive InactivityReportKind where
  /-- Per-session User Plane Inactivity Report (`UPIR`, clause 5.11.2). -/
  | upir
  /-- Per-PDR Usage Report (`USAR`) with trigger `UPINT` (clause 5.11.3). -/
  | usarUpint (urrId : RuleId)
  deriving DecidableEq, Repr

/-- Per-session inactivity monitor state (clause 5.11.2). -/
structure SessionInactivityState where
  /-- Active User Plane Inactivity Timer threshold (`none` means not monitoring). -/
  timer : Option Nat := none
  /-- Time elapsed since the last user plane packet was received. -/
  elapsed : Nat := 0
  /-- Optional slice-specific inactivity timer configured at SMF. -/
  sliceTimer : Option Nat := none
  /-- True while the UP continues forwarding user plane packets according to provisioned rules. -/
  packetProcessingActive : Bool := true
  deriving DecidableEq, Repr

/-- Provision or configure the User Plane Inactivity Timer for a session:
a non-zero value enables monitoring; zero disables it (clause 5.11.2). -/
@[req "REQ-29244-5.11.2-002"]
def provisionSessionInactivityTimer (st : SessionInactivityState) (timerVal : Nat) :
    SessionInactivityState :=
  if timerVal == 0 then { st with timer := none, elapsed := 0 }
  else { st with timer := some timerVal, elapsed := 0 }

/-- Update an already provisioned User Plane Inactivity Timer (e.g. from SMF
slice-specific timer update, clause 5.11.2). Immediately sends `UPIR` and stops
monitoring if the elapsed inactivity already meets or exceeds the new timer. -/
@[req "REQ-29244-5.11.2-003" "REQ-29244-5.11.2-005" "REQ-29244-5.11.2-006" "REQ-29244-5.11.2-007"]
def updateSessionInactivityTimer (st : SessionInactivityState) (newTimer : Nat) :
    SessionInactivityState × Option InactivityReportKind :=
  if newTimer == 0 then
    ({ st with timer := none, sliceTimer := some 0 }, none)
  else if st.elapsed ≥ newTimer then
    ({ st with timer := none, sliceTimer := some newTimer, packetProcessingActive := true },
     some .upir)
  else
    ({ st with timer := some newTimer, sliceTimer := some newTimer }, none)

/-- Update timer branch check: keeps monitoring with the updated timer when
inactivity has not yet exceeded `newTimer`. -/
def usesUpdatedInactivityTimer (st : SessionInactivityState) (newTimer : Nat) : Bool :=
  newTimer > 0 && st.elapsed < newTimer &&
    (updateSessionInactivityTimer st newTimer).1.timer == some newTimer

/-- Record reception of a user plane packet, resetting elapsed inactivity. -/
def recordSessionPacket (st : SessionInactivityState) : SessionInactivityState :=
  { st with elapsed := 0 }

/-- Advance session inactivity clock by `dt`. If a non-zero timer is active and
the new elapsed duration reaches or exceeds it, emits `UPIR`, stops monitoring
(`timer := none`), and leaves packet processing active (clause 5.11.2). -/
@[req "REQ-29244-5.11.2-004" "REQ-29244-5.11.2-008" "REQ-29244-7.5.2.1-023"]
def tickSessionInactivity (st : SessionInactivityState) (dt : Nat) :
    SessionInactivityState × Option InactivityReportKind :=
  let elapsed' := st.elapsed + dt
  match st.timer with
  | none => ({ st with elapsed := elapsed' }, none)
  | some t =>
    if t == 0 then ({ st with timer := none, elapsed := elapsed' }, none)
    else if elapsed' ≥ t then
      ({ st with timer := none, elapsed := elapsed', packetProcessingActive := true }, some .upir)
    else
      ({ st with elapsed := elapsed' }, none)

/-- Check whether per-PDR inactivity detection via URR (`UPIDP`) can be used
between the given CP and UP functions (clause 5.11.3). -/
def canUseUpidp (cpFeats : FuncCpFeatures) (upFeats : FuncUpFeatures) : Bool :=
  cpFeats.upidp && upFeats.upidp

/-- Advance a URR's per-PDR inactivity monitor by `dt` when `UPIDP` is mutually
supported. When no traffic arrives for any associated PDR for the configured
timer duration, emits `USAR` with trigger `UPINT` (clause 5.11.3). -/
def tickUrrInactivity (cpFeats : FuncCpFeatures) (upFeats : FuncUpFeatures)
    (urr : UrrSpec) (dt : Nat) : UrrSpec × Option InactivityReportKind :=
  if !canUseUpidp cpFeats upFeats then (urr, none)
  else
    let elapsed' := urr.inactiveElapsed + dt
    match urr.inactivityTimer with
    | none => ({ urr with inactiveElapsed := elapsed' }, none)
    | some t =>
      if t == 0 then ({ urr with inactivityTimer := none, inactiveElapsed := elapsed' }, none)
      else if elapsed' ≥ t then
        ({ urr with inactivityTimer := none, inactiveElapsed := elapsed' }, some (.usarUpint urr.urrId))
      else
        ({ urr with inactiveElapsed := elapsed' }, none)

/-! ## Clause 5.12: Suspend and Resume Notification Procedures -/

/-- Mechanism used by PGW-C to suspend or resume a PDN connection on PGW-U. -/
inductive SuspendResumeMode where
  /-- Toggle `DROP` / `FORW` flags in FAR Apply Action IEs. -/
  | farApplyAction
  /-- Toggle `CLOSED` / `OPEN` gate fields in QER Gate Status IEs. -/
  | qerGateStatus
  deriving DecidableEq, Repr

/-- Apply Suspend Notification to a FAR by setting `DROP = true` and `FORW = false`. -/
def suspendFar (far : FarSpec) : FarSpec :=
  { far with applyAction := { far.applyAction with drop := true, forw := false } }

/-- Apply Resume Notification to a FAR by setting `FORW = true` and `DROP = false`
(unless blocked by another policy condition). -/
def resumeFar (far : FarSpec) (blockedByOtherReason : Bool := false) : FarSpec :=
  if blockedByOtherReason then far
  else { far with applyAction := { far.applyAction with forw := true, drop := false } }

/-- Apply Suspend Notification to a QER by setting UL and DL gates to `CLOSED`. -/
def suspendQer (qer : QerSpec) : QerSpec :=
  { qer with gateUl := .closed, gateDl := .closed }

/-- Apply Resume Notification to a QER by setting UL and DL gates to `OPEN`
(unless blocked by another policy condition). -/
def resumeQer (qer : QerSpec) (blockedByOtherReason : Bool := false) : QerSpec :=
  if blockedByOtherReason then qer
  else { qer with gateUl := .open, gateDl := .open }

/-- Suspend all FARs or all QERs of a session's rule set. -/
@[req "REQ-29244-5.12-001" "REQ-29244-5.12-002" "REQ-29244-5.12-003"]
def suspendSessionRules (mode : SuspendResumeMode) (rules : FuncSessionRules) : FuncSessionRules :=
  match mode with
  | .farApplyAction => { rules with fars := rules.fars.map suspendFar }
  | .qerGateStatus => { rules with qers := rules.qers.map suspendQer }

/-- Resume all FARs or all QERs of a session's rule set. -/
@[req "REQ-29244-5.12-004" "REQ-29244-5.12-005" "REQ-29244-5.12-006"]
def resumeSessionRules (mode : SuspendResumeMode) (rules : FuncSessionRules)
    (blockedByOtherReason : Bool := false) : FuncSessionRules :=
  match mode with
  | .farApplyAction => { rules with fars := rules.fars.map (fun f => resumeFar f blockedByOtherReason) }
  | .qerGateStatus => { rules with qers := rules.qers.map (fun q => resumeQer q blockedByOtherReason) }

/-- Predicate checking whether a FAR permits forwarding packets. -/
def farCanForward (far : FarSpec) : Bool :=
  far.applyAction.forw && !far.applyAction.drop

/-- Predicate checking whether a QER permits forwarding packets in both directions. -/
def qerCanForward (qer : QerSpec) : Bool :=
  qer.gateUl == .open && qer.gateDl == .open

/-! ## Clause 5.10: Error Indication Handling -/

/-- GTP-U Error Indication message fields (TS 29.281 clause 7.3.1). -/
structure GtpUErrorIndication where
  /-- GTP-U Peer Address IE signalling the remote peer IP. -/
  peerAddress : EntityAddr
  /-- Tunnel Endpoint Identifier Data I IE signalling the remote TEID. -/
  teidDataI : Nat
  deriving DecidableEq, Repr

/-- Error Indication Report sent by the UP function via PFCP Session Report. -/
structure ErrorIndicationReport where
  /-- Affected PFCP session SEID. -/
  seid : Seid
  /-- Remote F-TEID constructed from the GTP-U Error Indication. -/
  remoteFteid : FTeid
  deriving DecidableEq, Repr

/-- Mapping between a remote downstream F-TEID and the local PFCP session /
PDR / FAR / bearer using it. -/
structure RemoteFteidEntry where
  /-- Remote F-TEID signalled towards the peer. -/
  remoteFteid : FTeid
  /-- Owning PFCP session SEID. -/
  seid : Seid
  /-- Associated PDR ID. -/
  pdrId : RuleId
  /-- Associated FAR ID. -/
  farId : RuleId
  /-- Associated EPS bearer ID (EPC). -/
  bearerId : Option Nat := none
  deriving DecidableEq, Repr

/-- UP function handler for an incoming GTP-U Error Indication (clause 5.10):
identifies the related PFCP session from the remote F-TEID and produces an
Error Indication Report for the PFCP Session Report procedure. -/
@[req "REQ-29244-5.10-001" "REQ-29244-5.10-002"]
def handleGtpUErrorIndication (entries : List RemoteFteidEntry)
    (err : GtpUErrorIndication) : Option ErrorIndicationReport :=
  match entries.find? (fun e =>
    e.remoteFteid.ip == err.peerAddress && e.remoteFteid.teid == err.teidDataI) with
  | none => none
  | some e =>
    some { seid := e.seid, remoteFteid := e.remoteFteid }

/-- Action taken by an EPC CP function upon receiving an Error Indication Report
(clause 5.10, referencing TS 23.007 clauses 21.7 and 21.8). -/
inductive EpcErrorIndAction where
  /-- Modify the PFCP session to buffer downlink packets. -/
  | bufferDownlink (seid : Seid) (farId : RuleId)
  /-- Modify the PFCP session to delete the bearer's PDR and FAR. -/
  | deleteBearer (seid : Seid) (pdrId farId : RuleId)
  /-- Delete the entire PFCP session (delete PDN connection). -/
  | deletePdnConnection (seid : Seid)
  deriving DecidableEq, Repr

/-- Requested policy outcome for EPC error indication handling. -/
inductive EpcErrorIndPolicy where
  | bufferDl
  | removeBearer
  | removePdn
  deriving DecidableEq, Repr

/-- Result of CP handling an Error Indication Report for either EPC or 5GC. -/
inductive CpErrorIndOutcome where
  /-- EPC action applied to the identified bearer / session. -/
  | epcAction (action : EpcErrorIndAction)
  /-- 5GC SMF restoration handling delegated to TS 23.527 clause 5.3. -/
  | gc5RestorationProcedure (seid : Seid) (remoteFteid : FTeid)
  /-- Remote F-TEID could not be matched to any active bearer/session. -/
  | unknownBearer
  deriving DecidableEq, Repr

/-- CP function handler for an incoming Error Indication Report (clause 5.10). -/
@[req "REQ-29244-5.10-003"]
def handleEpcErrorIndicationReport (entries : List RemoteFteidEntry)
    (policy : EpcErrorIndPolicy) (report : ErrorIndicationReport) : CpErrorIndOutcome :=
  match entries.find? (fun e =>
    e.seid == report.seid &&
    e.remoteFteid.ip == report.remoteFteid.ip &&
    e.remoteFteid.teid == report.remoteFteid.teid) with
  | none => .unknownBearer
  | some e =>
    match policy with
    | .bufferDl => .epcAction (.bufferDownlink e.seid e.farId)
    | .removeBearer => .epcAction (.deleteBearer e.seid e.pdrId e.farId)
    | .removePdn => .epcAction (.deletePdnConnection e.seid)

/-- 5GC SMF handler for an incoming Error Indication Report (clause 5.10,
delegating restoration handling to TS 23.527 clause 5.3). -/
def handleGc5ErrorIndicationReport (report : ErrorIndicationReport) : CpErrorIndOutcome :=
  .gc5RestorationProcedure report.seid report.remoteFteid

/-! ## Clause 5.8 & Clause 5.6.2: PFCP Association and Session Lifecycle System -/

/-- Record of a PFCP association between a CP Node ID (or SMF set Node ID)
and a UP Node ID. -/
structure AssocEntry where
  /-- CP Node ID (or SMF set FQDN when a single association covers an SMF set). -/
  cpNodeId : NodeIdVal
  /-- UP Node ID. -/
  upNodeId : NodeIdVal
  /-- All known CP IP addresses (from lookup). -/
  cpAddresses : List EntityAddr := []
  /-- All known UP IP addresses (from lookup). -/
  upAddresses : List EntityAddr := []
  /-- True once the PFCP Association Setup procedure completed successfully. -/
  established : Bool := true
  /-- True if UP has indicated graceful shutdown (no new sessions should be established). -/
  upGracefulShutdown : Bool := false
  /-- True if UP has indicated it failed / went out of service. -/
  upOutOfService : Bool := false
  /-- Whether CP has provisioned node-related parameters (e.g. PFDs). -/
  nodeParamsProvisioned : Bool := false
  /-- CP features provisioned to UP. -/
  cpFeatures : FuncCpFeatures := {}
  /-- UP features advertised to CP. -/
  upFeatures : FuncUpFeatures := {}
  /-- Latest load control information reported by UP (if mutually supported). -/
  loadInfo : Option Nat := none
  /-- Latest overload control information reported by UP (if mutually supported). -/
  overloadInfo : Option Nat := none
  /-- Latest UE IP address usage report emitted by UP. -/
  ueIpUsageReported : Bool := false
  deriving DecidableEq, Repr

/-- Check whether CP/UP pair matches an association entry by Node IDs
(regardless of which IP addresses are used). -/
def AssocEntry.matchesPair (a : AssocEntry) (cp up : NodeIdVal) : Bool :=
  a.cpNodeId == cp && a.upNodeId == up

/-- Protocol support flags for mandatory CP-initiated and optional UP-initiated
PFCP Association Setup (clause 5.8.1). -/
structure AssocSetupSupport where
  /-- Mandatory support for CP-initiated Association Setup (clause 6.2.6.2). -/
  cpInitiated : Bool := true
  /-- Optional support for UP-initiated Association Setup (clause 6.2.6.3). -/
  upInitiated : Bool := false
  deriving DecidableEq, Repr

/-- Active PFCP session state linking a session to its owning association and F-SEIDs. -/
structure FuncSession where
  /-- Local CP F-SEID assigned for this session. -/
  cpFseid : FSeid
  /-- Local UP F-SEID assigned for this session. -/
  upFseid : FSeid
  /-- Owning CP Node ID. -/
  cpNodeId : NodeIdVal
  /-- Owning UP Node ID. -/
  upNodeId : NodeIdVal
  /-- Kind of session context (PDN, TDF, PDU, or standalone). -/
  kind : SessionContextKind := .pduSession
  /-- Provisioned rules. -/
  rules : FuncSessionRules := {}
  /-- Per-session inactivity monitor. -/
  inactivity : SessionInactivityState := {}
  deriving DecidableEq, Repr

/-- Combined CP/UP system state capturing PFCP associations, sessions, and
the UP F-TEID pool. -/
structure SystemState where
  /-- Active PFCP associations. -/
  associations : List AssocEntry := []
  /-- Active PFCP sessions. -/
  sessions : List FuncSession := []
  /-- Next local SEID counter. -/
  nextSeid : Seid := 1
  /-- UP F-TEID allocation pool. -/
  fteidPool : FteidPool := { upNodeId := "upf.default", upIp := "10.0.0.1" }
  /-- Whether heartbeat responsiveness checks have been performed on active peers. -/
  heartbeatCheckedPairs : List (NodeId × NodeId) := []
  deriving DecidableEq, Repr

/-- Lookup an association by `(cpNodeId, upNodeId)`. -/
def findAssociation (st : SystemState) (cp up : NodeIdVal) : Option AssocEntry :=
  st.associations.find? (fun a => a.matchesPair cp up)

/-- Predicate asserting an established PFCP association exists between `cp` and `up`. -/
def hasEstablishedAssociation (st : SystemState) (cp up : NodeIdVal) : Bool :=
  match findAssociation st cp up with
  | some a => a.established
  | none => false

/-- System invariant: every active PFCP session belongs to an established PFCP
association (clause 5.8.1). -/
def SystemState.sessionsHaveEstablishedAssoc (st : SystemState) : Prop :=
  ∀ s ∈ st.sessions, hasEstablishedAssociation st s.cpNodeId s.upNodeId = true

/-- System invariant: at most one association entry exists for each `(cp, up)` pair
even if multiple IP addresses are exposed (clause 5.8.1). -/
def SystemState.uniqueAssociations (st : SystemState) : Prop :=
  (st.associations.map (fun a => (a.cpNodeId, a.upNodeId))).Nodup

/-- Establish a PFCP association between `cp` and `up`. Enforces uniqueness per
`(cpNodeId, upNodeId)` pair even if multiple IP addresses are present (clause 5.8.1). -/
def establishAssociation (st : SystemState) (cp up : NodeIdVal)
    (cpAddrs upAddrs : List EntityAddr) (cpFeats : FuncCpFeatures)
    (upFeats : FuncUpFeatures) : SystemState × FuncCause :=
  if (findAssociation st cp up).isSome then
    (st, .rejected "association already exists for CP/UP pair")
  else
    let entry : AssocEntry :=
      { cpNodeId := cp
        upNodeId := up
        cpAddresses := cpAddrs
        upAddresses := upAddrs
        established := true
        cpFeatures := cpFeats
        upFeatures := upFeats }
    ({ st with associations := entry :: st.associations }, .requestAccepted)

/-- Check that a subsequent non-Heartbeat PFCP node-related message uses the
exact same Node ID established during Association Setup (clause 5.8.1). -/
def validateNodeMsgNodeId (assoc : AssocEntry) (isHeartbeat : Bool)
    (senderRole : NodeRole) (signaledNodeId : NodeIdVal) : FuncCause :=
  if isHeartbeat then .requestAccepted
  else
    let expected := match senderRole with
      | .cp => assoc.cpNodeId
      | .up => assoc.upNodeId
    if signaledNodeId == expected then .requestAccepted else .nodeIdMismatch

/-- PFCP entities always accept any new IP address allocated inside an F-SEID
even if it differs from the IP address communicated in the Node ID (clause 5.8.1). -/
def acceptSessionFseidIp (_assoc : AssocEntry) (_fseid : FSeid) : Bool := true

/-- CP provisions node-related parameters and supported CP features, and records
a heartbeat check once an association is established (clause 5.8.2). -/
def cpPostAssocSetup (st : SystemState) (cp up : NodeIdVal)
    (cpFeats : FuncCpFeatures) (provisionNodeParams : Bool := true) : SystemState :=
  let assocs' := st.associations.map fun a =>
    if a.matchesPair cp up && a.established then
      { a with
        nodeParamsProvisioned := a.nodeParamsProvisioned || provisionNodeParams
        cpFeatures := cpFeats }
    else a
  let hb' := if hasEstablishedAssociation st cp up then (cp.key, up.key) :: st.heartbeatCheckedPairs
             else st.heartbeatCheckedPairs
  { st with associations := assocs', heartbeatCheckedPairs := hb' }

/-- UP updates its advertised features, load/overload control information (only
if mutually supported), heartbeat check, graceful shutdown/out-of-service status,
and optional UE IP usage reporting (clause 5.8.2). -/
def upUpdateAssocState (st : SystemState) (cp up : NodeIdVal)
    (upFeats : FuncUpFeatures) (loadMetric overloadMetric : Option Nat)
    (gracefulShutdown outOfService : Bool) : SystemState :=
  let assocs' := st.associations.map fun a =>
    if a.matchesPair cp up && a.established then
      let lcOk := a.cpFeatures.loadControl && upFeats.loadControl
      let ocOk := a.cpFeatures.overloadControl && upFeats.overloadControl
      { a with
        upFeatures := upFeats
        loadInfo := if lcOk then loadMetric else a.loadInfo
        overloadInfo := if ocOk then overloadMetric else a.overloadInfo
        upGracefulShutdown := gracefulShutdown
        upOutOfService := outOfService }
    else a
  let hb' := if hasEstablishedAssociation st cp up then (up.key, cp.key) :: st.heartbeatCheckedPairs
             else st.heartbeatCheckedPairs
  { st with associations := assocs', heartbeatCheckedPairs := hb' }

/-- Report UE IP address usage information from UP to CP when supported by CP
(clause 5.8.2). -/
def upReportUeIpUsage (st : SystemState) (cp up : NodeIdVal) : SystemState :=
  let assocs' := st.associations.map fun a =>
    if a.matchesPair cp up && a.established && a.cpFeatures.ueIpUsageReport && a.upFeatures.ueIpUsageReport then
      { a with ueIpUsageReported := true }
    else a
  { st with associations := assocs' }

/-- Check incoming PFCP session-related message at the CP function when no
established PFCP association exists with the UP peer (clause 5.8.3). -/
def cpReceiveSessionMsg (st : SystemState) (cp up : NodeIdVal) : FuncCause :=
  if hasEstablishedAssociation st cp up then .requestAccepted
  else .noEstablishedPfcpAssociation

/-- Check incoming PFCP session-related message at the UP function when no
established PFCP association exists with the CP peer (clauses 5.8.2 and 5.8.3). -/
def upReceiveSessionMsg (st : SystemState) (cp up : NodeIdVal)
    (preventedByOtherReason : Bool := false) : FuncCause :=
  if !hasEstablishedAssociation st cp up then .noEstablishedPfcpAssociation
  else if preventedByOtherReason then .rejected "prevented by other reason (e.g. overload)"
  else .requestAccepted

/-- Establish a new PFCP session between `cp` and `up` (clauses 5.8.1, 5.8.2, 5.6.2).
Fails unless an established association exists and the UP has not indicated graceful
shutdown. -/
def establishSession (st : SystemState) (cp up : NodeIdVal)
    (cpIp upIp : EntityAddr) (kind : SessionContextKind := .pduSession) :
    SystemState × FuncCause × Option FuncSession :=
  match findAssociation st cp up with
  | none => (st, .noEstablishedPfcpAssociation, none)
  | some a =>
    if !a.established then (st, .noEstablishedPfcpAssociation, none)
    else if a.upGracefulShutdown then (st, .gracefulShutdownInProgress, none)
    else
      let seid := st.nextSeid
      let sess : FuncSession :=
        { cpFseid := { entityIp := cpIp, seid := seid }
          upFseid := { entityIp := upIp, seid := seid }
          cpNodeId := cp
          upNodeId := up
          kind := kind }
      ({ st with nextSeid := seid + 1, sessions := sess :: st.sessions }, .requestAccepted, some sess)

/-- Validate that a PFCP session-related message shares the exact F-SEID
assigned for the target session (clause 5.6.2). -/
def validateSessionFseid (st : SystemState) (role : NodeRole) (fseid : FSeid) : Bool :=
  st.sessions.any fun s =>
    match role with
    | .cp => s.cpFseid == fseid
    | .up => s.upFseid == fseid

/-- Delete a PFCP session, releasing both its F-SEID and all F-TEIDs assigned
to it in the UP pool (clauses 5.6.2 and 5.5.3). -/
def deleteSession (st : SystemState) (seid : Seid) : SystemState :=
  { st with
    sessions := st.sessions.filter (fun s => s.upFseid.seid != seid)
    fteidPool := releaseSessionFteids st.fteidPool seid }

/-- Carry out on the PFCP session the action decided for an Error Indication Report: modify it so
that downlink packets are buffered, modify it to delete the PDR and FAR of the bearer, or delete
it with the PDN connection. -/
@[req "REQ-29244-5.10-004" "REQ-29244-5.10-005" "REQ-29244-5.10-006"]
def applyEpcErrorIndAction (st : SystemState) (rules : FuncSessionRules) :
    EpcErrorIndAction → SystemState × FuncSessionRules
  | .bufferDownlink _ farId =>
    (st, applySessionModDelta rules
      { updateFars := [{ farId := farId, newApplyAction := some { buff := true } }] })
  | .deleteBearer _ pdrId farId =>
    (st, applySessionModDelta rules { removePdrIds := [pdrId], removeFarIds := [farId] })
  | .deletePdnConnection seid => (deleteSession st seid, {})

/-! ## Formal Properties and Proofs -/

/-- Freshly allocated F-TEID is always owned by the UP function node. -/
theorem allocateFreshFteid_owner (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (teId : Option Nat) (redundant : Bool) :
    let (_, f) := allocateFreshFteid pool seid pdrId teId redundant
    f.owner = .up ∧ f.ownerNode = pool.upNodeId := by
  simp [allocateFreshFteid]

/-- Freshly allocated F-TEID has a TEID strictly distinct from every F-TEID
currently in use when the pool satisfies `FteidPool.wf`. -/
theorem allocateFreshFteid_fresh (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (teId : Option Nat) (redundant : Bool) (hwf : pool.wf) :
    let (_, f) := allocateFreshFteid pool seid pdrId teId redundant
    ∀ b ∈ pool.bindings, b.fteid.teid ≠ f.teid := by
  simp only [allocateFreshFteid]
  intro b hb heq
  have hlt := hwf.1 b hb
  omega

/-- Allocating a fresh F-TEID preserves the pool well-formedness invariant
(uniqueness of all in-use TEIDs, UP ownership, and `nextTeid` upper bound). -/
theorem allocateFreshFteid_preserves_wf (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (teId : Option Nat) (redundant : Bool) (hwf : pool.wf) :
    (allocateFreshFteid pool seid pdrId teId redundant).1.wf := by
  rcases hwf with ⟨hlt, hown, hnd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp only [allocateFreshFteid, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · simp [allocateFreshFteid]
    · have := hlt b hb'
      simp only [allocateFreshFteid]
      omega
  · intro b hb
    simp only [allocateFreshFteid, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · simp [allocateFreshFteid]
    · exact hown b hb'
  · simp only [allocateFreshFteid, List.map_cons, List.nodup_cons]
    refine ⟨?_, hnd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
    have := hlt b hb
    omega

/-- Deleting a session releases all of its F-TEIDs from the pool. -/
theorem deleteSession_frees_session_fteids (st : SystemState) (seid : Seid) :
    ∀ b ∈ (deleteSession st seid).fteidPool.bindings, b.seid ≠ seid := by
  intro b hb
  simp only [deleteSession, releaseSessionFteids, List.mem_filter, bne_iff_ne] at hb
  exact hb.2

/-- Deleting a session releases its F-SEID from the active session table. -/
theorem deleteSession_releases_fseid (st : SystemState) (seid : Seid) :
    ∀ s ∈ (deleteSession st seid).sessions, s.upFseid.seid ≠ seid := by
  intro s hs
  simp only [deleteSession, List.mem_filter, bne_iff_ne] at hs
  exact hs.2

/-- A CP-requested F-TEID allocation (with `choose = false`) is rejected with
`invalidFteidAllocationOption` unless it is a session restoration request. -/
theorem reject_cp_fteid_allocation (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (f : FTeid) :
    (allocateFteidsForRequest pool seid
      [{ pdrId := pdrId,
         localFteidReq := { choose := false, explicitFteid := some f },
         isRestoration := false }]).cause = .invalidFteidAllocationOption := by
  simp [allocateFteidsForRequest, allocateFteidsForRequest.go, isFteidReqAllowed]

/-- Removing the sole PDR referencing an F-TEID (with no Traffic Endpoint) frees it. -/
theorem releasePdrFteid_frees_sole_pdr (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (f : FTeid) (h : pool.bindings = [{ fteid := f, seid := seid, pdrIds := [pdrId], trafficEndpointIds := [] }]) :
    (releasePdrFteid pool seid pdrId).bindings = [] := by
  simp [releasePdrFteid, h]

/-- Removing one PDR while another PDR still shares the same F-TEID keeps the
F-TEID bound to the remaining PDR. -/
theorem releasePdrFteid_keeps_shared_fteid (pool : FteidPool) (seid : Seid)
    (pdr1 pdr2 : RuleId) (f : FTeid) (hne : pdr1 ≠ pdr2)
    (h : pool.bindings = [{ fteid := f, seid := seid, pdrIds := [pdr1, pdr2], trafficEndpointIds := [] }]) :
    (releasePdrFteid pool seid pdr1).bindings =
      [{ fteid := f, seid := seid, pdrIds := [pdr2], trafficEndpointIds := [] }] := by
  have hne' : pdr2 ≠ pdr1 := hne.symm
  simp [releasePdrFteid, h, hne']

/-- Establishing a session fails with `noEstablishedPfcpAssociation` when no
established association exists between `cp` and `up`. -/
theorem establishSession_requires_established_assoc (st : SystemState) (cp up : NodeIdVal)
    (cpIp upIp : EntityAddr) (kind : SessionContextKind)
    (hno : hasEstablishedAssociation st cp up = false) :
    (establishSession st cp up cpIp upIp kind).2.1 = .noEstablishedPfcpAssociation := by
  unfold hasEstablishedAssociation at hno
  unfold establishSession
  cases hf : findAssociation st cp up with
  | none => rfl
  | some a =>
    rw [hf] at hno
    simp [hno]

/-- Establishing a session fails with `gracefulShutdownInProgress` if the UP
function has indicated graceful shutdown. -/
theorem establishSession_blocked_on_graceful_shutdown (st : SystemState) (cp up : NodeIdVal)
    (cpIp upIp : EntityAddr) (kind : SessionContextKind) (a : AssocEntry)
    (hf : findAssociation st cp up = some a) (hest : a.established = true)
    (hgs : a.upGracefulShutdown = true) :
    (establishSession st cp up cpIp upIp kind).2.1 = .gracefulShutdownInProgress := by
  simp [establishSession, hf, hest, hgs]

/-- Establishing a session preserves the invariant that every active session
belongs to an established PFCP association. -/
theorem establishSession_preserves_assoc_invariant (st : SystemState) (cp up : NodeIdVal)
    (cpIp upIp : EntityAddr) (kind : SessionContextKind)
    (hinv : st.sessionsHaveEstablishedAssoc) :
    (establishSession st cp up cpIp upIp kind).1.sessionsHaveEstablishedAssoc := by
  unfold establishSession
  cases hf : findAssociation st cp up with
  | none => exact hinv
  | some a =>
    by_cases hest : a.established = true
    · by_cases hgs : a.upGracefulShutdown = true
      · simp [hest, hgs]; exact hinv
      · simp only [hest, Bool.not_true, ↓reduceIte, hgs, Bool.false_eq_true]
        intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs'
        · unfold findAssociation at hf
          simp only [hasEstablishedAssociation, findAssociation, hf, hest]
        · have := hinv s hs'
          simpa [hasEstablishedAssociation, findAssociation] using this
    · simp [hest]; exact hinv

/-- Establishing a new association preserves uniqueness of `(cpNodeId, upNodeId)` pairs. -/
theorem establishAssociation_preserves_unique (st : SystemState) (cp up : NodeIdVal)
    (cpAddrs upAddrs : List EntityAddr) (cpFeats : FuncCpFeatures)
    (upFeats : FuncUpFeatures) (huniq : st.uniqueAssociations) :
    (establishAssociation st cp up cpAddrs upAddrs cpFeats upFeats).1.uniqueAssociations := by
  unfold establishAssociation
  by_cases hfound : (findAssociation st cp up).isSome
  · simp [hfound]; exact huniq
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte, SystemState.uniqueAssociations,
      List.map_cons, List.nodup_cons]
    refine ⟨?_, huniq⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
    have hm : a.matchesPair cp up = true := by
      simp only [Prod.mk.injEq] at heq
      simp [AssocEntry.matchesPair, heq.1, heq.2]
    have his : (findAssociation st cp up).isSome = true := by
      unfold findAssociation
      exact List.find?_isSome.mpr ⟨a, ha, hm⟩
    exact hfound his

/-- Without an established association, both CP and UP reject incoming session
messages with `noEstablishedPfcpAssociation` (clause 5.8.3). -/
theorem reject_session_msg_without_assoc (st : SystemState) (cp up : NodeIdVal)
    (hno : hasEstablishedAssociation st cp up = false) :
    cpReceiveSessionMsg st cp up = .noEstablishedPfcpAssociation ∧
    upReceiveSessionMsg st cp up = .noEstablishedPfcpAssociation := by
  simp [cpReceiveSessionMsg, upReceiveSessionMsg, hno]

/-- Null-length IE removal eliminates every occurrence of that IE type (clause 5.6.3). -/
theorem nullLength_removes_all_occurrences (s : RuleIeSet) (ieType : Nat)
    (hnd : (s.ies.map Prod.fst).Nodup) :
    assocLookup (applyIeDeltaOp s { ieType := ieType, nullLength := true }).ies ieType = none := by
  simp only [applyIeDeltaOp, ↓reduceIte]
  exact assocLookup_erase_self_nodup s.ies ieType hnd

/-- Setting a length-0 URR ID clears all URR references on the matching PDR (clause 5.6.3). -/
theorem clearPdrUrrRefs_empties_urrs (pdr : PdrSpec) :
    (applyPdrDelta pdr { pdrId := pdr.pdrId, clearUrrIds := true }).urrIds = [] := by
  simp [applyPdrDelta]

/-- Setting a length-0 QER ID clears all QER references on the matching PDR (clause 5.6.3). -/
theorem clearPdrQerRefs_empties_qers (pdr : PdrSpec) :
    (applyPdrDelta pdr { pdrId := pdr.pdrId, clearQerIds := true }).qerIds = [] := by
  simp [applyPdrDelta]

/-- When a session inactivity timer expires, `tickSessionInactivity` emits a
`UPIR` report, stops monitoring (`timer = none`), and keeps packet processing
active (clause 5.11.2). -/
theorem tickSessionInactivity_expires_yields_upir (st : SessionInactivityState)
    (t dt : Nat) (ht : st.timer = some t) (hpos : t > 0) (hexp : st.elapsed + dt ≥ t) :
    let (st', rpt) := tickSessionInactivity st dt
    rpt = some .upir ∧ st'.timer = none ∧ st'.packetProcessingActive = true := by
  have hne : (t == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [tickSessionInactivity, ht, hne, hexp]

/-- Before the inactivity timer expires, no report is emitted and the timer
stays armed (clause 5.11.2). -/
theorem tickSessionInactivity_before_expiry (st : SessionInactivityState)
    (t dt : Nat) (ht : st.timer = some t) (hpos : t > 0) (hnot : st.elapsed + dt < t) :
    let (st', rpt) := tickSessionInactivity st dt
    rpt = none ∧ st'.timer = some t := by
  have hne : (t == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnge : ¬ (st.elapsed + dt ≥ t) := by omega
  simp [tickSessionInactivity, ht, hne, hnge]

/-- Updating the session inactivity timer to a non-zero value already exceeded
by current inactivity immediately emits `UPIR` and stops monitoring. -/
theorem updateSessionInactivityTimer_immediate_report (st : SessionInactivityState)
    (newTimer : Nat) (hpos : newTimer > 0) (hexp : st.elapsed ≥ newTimer) :
    let (st', rpt) := updateSessionInactivityTimer st newTimer
    rpt = some .upir ∧ st'.timer = none := by
  have hne : (newTimer == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [updateSessionInactivityTimer, hne, hexp]

/-- Per-PDR URR inactivity timer expiry under mutual `UPIDP` support yields a
`USAR` report with trigger `UPINT` (clause 5.11.3). -/
theorem tickUrrInactivity_expires_yields_usar_upint (cpFeats : FuncCpFeatures)
    (upFeats : FuncUpFeatures) (urr : UrrSpec) (t dt : Nat)
    (hcp : cpFeats.upidp = true) (hup : upFeats.upidp = true)
    (ht : urr.inactivityTimer = some t) (hpos : t > 0)
    (hexp : urr.inactiveElapsed + dt ≥ t) :
    let (urr', rpt) := tickUrrInactivity cpFeats upFeats urr dt
    rpt = some (.usarUpint urr.urrId) ∧ urr'.inactivityTimer = none := by
  have hne : (t == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp [tickUrrInactivity, canUseUpidp, hcp, hup, ht, hne, hexp]

/-- Suspending then resuming a FAR restores forwarding (`forw = true`, `drop = false`). -/
theorem suspend_then_resume_far_restores_forw (far : FarSpec) :
    farCanForward (resumeFar (suspendFar far) false) = true := by
  simp [suspendFar, resumeFar, farCanForward]

/-- Suspending then resuming a FAR that was originally forwarding with
`drop = false` restores its exact original `ApplyAction`. -/
theorem suspend_then_resume_far_exact (far : FarSpec)
    (hf : far.applyAction.forw = true) (hd : far.applyAction.drop = false) :
    resumeFar (suspendFar far) false = far := by
  cases far with
  | mk farId dst aa ohc =>
    cases aa
    simp at hf hd
    simp [suspendFar, resumeFar, hf, hd]

/-- Suspending then resuming a QER restores both UL and DL gates to `OPEN`. -/
theorem suspend_then_resume_qer_restores_open (qer : QerSpec) :
    qerCanForward (resumeQer (suspendQer qer) false) = true := by
  simp [suspendQer, resumeQer, qerCanForward]

/-- Suspending then resuming a session in either FAR or QER mode restores
forwarding on every rule of that mode (clause 5.12). -/
theorem suspend_then_resume_session_restores_forwarding (mode : SuspendResumeMode)
    (rules : FuncSessionRules) :
    match mode with
    | .farApplyAction =>
      ∀ f ∈ (resumeSessionRules .farApplyAction (suspendSessionRules .farApplyAction rules) false).fars,
        farCanForward f = true
    | .qerGateStatus =>
      ∀ q ∈ (resumeSessionRules .qerGateStatus (suspendSessionRules .qerGateStatus rules) false).qers,
        qerCanForward q = true := by
  cases mode with
  | farApplyAction =>
    intro f hf
    simp only [resumeSessionRules, suspendSessionRules, List.map_map, List.mem_map] at hf
    rcases hf with ⟨orig, _, rfl⟩
    exact suspend_then_resume_far_restores_forw orig
  | qerGateStatus =>
    intro q hq
    simp only [resumeSessionRules, suspendSessionRules, List.map_map, List.mem_map] at hq
    rcases hq with ⟨orig, _, rfl⟩
    exact suspend_then_resume_qer_restores_open orig

/-- In `upModifyFarFteid`, the UP always commits the switch to the new F-TEID
before issuing the Session Modification Response (clause 5.3.2). -/
theorem upModifyFarFteid_switches_before_response (far : FarSpec)
    (desc : OuterHeaderDesc) (newFteid : FTeid) :
    let res := upModifyFarFteid far desc newFteid
    res.switchedBeforeResponse = true ∧
      res.updatedFar.outerHeaderCreation = some (desc, newFteid) := by
  simp [upModifyFarFteid]

/-- Scenario 3 UP -> CP -> UP -> RAN forwarding preserves every GTP-U extension
header received from S5/S8/N9 plus QER-created extension headers. -/
theorem scenario3_roundtrip_preserves_extHeaders (upIp cpIp : EntityAddr)
    (cpFteid upFteid ranFteid : FTeid) (inHdr : GtpUHeader)
    (qerExts : List GtpUExtHeader) (payload : List UInt8) :
    let toCp := scenario3ForwardUpToCp upIp cpFteid qerExts (.gPdu inHdr payload none)
    match toCp with
    | .gPdu _ _ _ =>
      match (scenario3ForwardCpToUp cpIp upFteid toCp).bind
          (scenario3ForwardUpToRan upIp ranFteid) with
      | some (.gPdu ranHdr _ _) => ranHdr.extHeaders = inHdr.extHeaders ++ qerExts
      | _ => False
    | .tPdu _ => False := by
  simp [scenario3ForwardUpToCp, scenario3ForwardCpToUp, scenario3ForwardUpToRan]

/-- Scenario 1 UP -> CP forwarding over a shared PFCP-u tunnel retains the
complete inner G-PDU header when `Outer Header Removal` is absent (clause 5.3.4.2). -/
theorem scenario1_forwardUpToCp_preserves_gpdu_no_ohr (upIp : EntityAddr)
    (cpFteid : FTeid) (pdr : PdrSpec) (inHdr : GtpUHeader) (payload : List UInt8)
    (hnoOhr : pdr.outerHeaderRemoval = none) :
    match scenario12ForwardUpToCp upIp cpFteid pdr (.gPdu inHdr payload none) with
    | .gPdu _ bs (some inner) => bs = payload ∧ inner = inHdr
    | _ => False := by
  simp [scenario12ForwardUpToCp, hnoOhr]

end FiveGLean.TS29244.Functions
