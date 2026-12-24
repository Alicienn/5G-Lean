/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelCore

/-!
# TS 24.501 clauses 6.4.2.1 and 6.4.2.2: initiation and request of the UE-requested PDU
# session modification procedure

* `Purpose`: the purposes a) to k) of clause 6.4.2.1; `InitFacts` and `initDecision`: whether the
  UE starts the procedure, starts the release procedure instead, or waits (clauses 6.4.2.1 and
  6.4.2.2, first paragraphs).
* `ModFacts` and `buildContent`: the contents of the PDU SESSION MODIFICATION REQUEST as a
  function of the UE's situation (clause 6.4.2.2), `Transport` (what is handed to the NAS
  transport procedure), and the well-formedness predicate `Wf` of the QoS and MBS contents.

All "may" and "should" choices of the UE are fields of `ModFacts` (the UE decides whether to
include the item), so the builder is a function of the facts.
-/

namespace FiveGLean.TS24501.SM.ModRel

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-! ## Purposes and initiation (clause 6.4.2.1, first paragraphs of 6.4.2.2) -/

/-- The purposes of the UE-requested PDU session modification procedure (clause 6.4.2.1, items
a) to k); `generic` is item a), the modification the UE requests with no more specific
purpose). -/
inductive Purpose where
  | generic
  | psDataOff
  | revokeRqos
  | qosHandling
  | s1Capabilities
  | deleteMappedEps
  | portMgmt
  | headerCompression
  | mbs
  | urspReport
  | non3gppDevice
  deriving DecidableEq, Repr

/-- NOTE 1 of clause 6.4.2.1: the cases c), d), e), f) and g) do not apply to a PDU session
associated with the control plane only indication. -/
def Purpose.appliesToCpOnly : Purpose → Bool
  | .revokeRqos | .qosHandling | .s1Capabilities | .deleteMappedEps | .portMgmt => false
  | _ => true

/-- The modification requests that the back-off timers do not block ("with exception of those
identified in clause 6.4.2.1"): the indication of a change of 3GPP PS data off UE status. -/
def Purpose.exemptFromBackoff : Purpose → Bool
  | .psDataOff => true
  | _ => false

/-- The facts that decide whether the UE starts the procedure. -/
structure InitFacts where
  purpose : Purpose
  /-- The PDU session is an emergency PDU session. -/
  emergency : Bool := false
  /-- The procedure is for the error cases of clauses 6.4.1.3 and 6.3.2.3 (it carries a 5GSM
  cause). -/
  errorCase : Bool := false
  ladn : Bool := false
  outsideLadnArea : Bool := false
  cpOnly : Bool := false
  /-- T3396, T3584, T3585 or the back-off timer is running or deactivated for the session. -/
  blocked : Bool := false
  /-- The UE is in 5GMM-REGISTERED.NON-ALLOWED-SERVICE and has not performed the procedure. -/
  nonAllowedService : Bool := false
  deriving DecidableEq, Repr

/-- What the UE does when the procedure is triggered. -/
inductive InitDecision where
  /-- Start the procedure now: create the request, allocate a PTI, send, start T3581. -/
  | start
  /-- Do not modify; start the UE-requested PDU session release procedure instead. -/
  | initiateRelease
  /-- Start after the expiry of T3396, T3584, T3585 or the back-off timer. -/
  | deferUntilTimersExpire
  /-- Start after entering 5GMM-REGISTERED.NORMAL-SERVICE. -/
  | deferUntilNormalService
  /-- The UE does not perform the procedure. -/
  | refused
  deriving DecidableEq, Repr

/-- Whether the UE starts the procedure (clauses 6.4.2.1 and 6.4.2.2). The checks, in order:
the control plane only restriction (NOTE 1); emergency PDU sessions (only item e) and the error
cases); the revocation of reflective QoS while a timer blocks (release instead, also outside the
LADN service area); LADN service area (only the PS data off indication); the items that the timers
block. -/
@[req "REQ-24501-6.4.2.1-001" "REQ-24501-6.4.2.1-002" "REQ-24501-6.4.2.1-003"
  "REQ-24501-6.4.2.1-004" "REQ-24501-6.4.2.2-003" "REQ-24501-6.4.2.2-004"]
def initDecision (f : InitFacts) : InitDecision :=
  if f.cpOnly && !f.purpose.appliesToCpOnly then .refused
  else if f.emergency && !(f.purpose == .s1Capabilities || f.errorCase) then .refused
  else if f.purpose == .revokeRqos && f.blocked then .initiateRelease
  else if f.ladn && f.outsideLadnArea && f.purpose != .psDataOff then .refused
  else if f.purpose == .s1Capabilities && f.blocked then .deferUntilTimersExpire
  else if f.purpose == .s1Capabilities && f.nonAllowedService then .deferUntilNormalService
  else if f.blocked && !f.purpose.exemptFromBackoff then .refused
  else .start

/-! ## Contents of the request (clause 6.4.2.2) -/

/-- PDU session types (clause 9.11.4.11). -/
inductive PduType where
  | ipv4 | ipv6 | ipv4v6 | unstructured | ethernet
  deriving DecidableEq, Repr

def PduType.hasIpv4 : PduType → Bool
  | .ipv4 | .ipv4v6 => true
  | _ => false

def PduType.hasIpv6 : PduType → Bool
  | .ipv6 | .ipv4v6 => true
  | _ => false

/-- The PDU session types for which reflective QoS and the packet filter number apply. -/
def PduType.rqosCapable : PduType → Bool
  | .unstructured => false
  | _ => true

/-- A QoS rule operation requested by the UE. -/
inductive RuleOp where
  | create | modify | delete
  deriving DecidableEq, Repr

/-- What the UE wants for a QoS rule (input). -/
structure RuleIntent where
  op : RuleOp
  /-- The QRI of the existing rule (for `modify` and `delete`). -/
  existingQri : Nat := 0
  /-- The UE requests the network to bind the service data flows to a dedicated QoS flow. -/
  bindDedicated : Bool := false
  /-- The packet filters concerned were created by the UE. -/
  ueCreated : Bool := true
  deriving DecidableEq, Repr

/-- What the UE wants for a QoS flow description (input): `none` for a new one. -/
structure FlowIntent where
  existingQfi : Option Nat := none
  deriving DecidableEq, Repr

/-- A requested QoS rule in the Requested QoS rules IE. `qri = 0` is "no QoS rule identifier
assigned". -/
structure QosRuleReq where
  op : RuleOp
  qri : Nat
  segregation : Bool
  deriving DecidableEq, Repr

/-- A requested QoS flow description. `qfi = 0` is "no QoS flow identifier assigned". -/
structure QosFlowReq where
  qfi : Nat
  deriving DecidableEq, Repr

/-- The MBS operation of the Requested MBS container IE. -/
inductive MbsOp where
  | join | leave
  deriving DecidableEq, Repr

/-- A multicast MBS session ID as the UE has it. -/
inductive MbsId where
  | tmgi (v : Nat)
  | ssmIpv4 (src dst : Nat)
  | ssmIpv6 (src dst : Nat)
  deriving DecidableEq, Repr

/-- A multicast MBS session of a request, with the MBS service area facts. -/
structure MbsEntry where
  id : MbsId
  /-- Local MBS service, the UE has valid service area information, and neither the current
  TAI nor the CGI is part of it. -/
  outsideKnownArea : Bool := false
  deriving DecidableEq, Repr

/-- The type of multicast MBS session ID in the container. -/
inductive MbsIdType where
  | tmgi | ssmIpv4 | ssmIpv6
  deriving DecidableEq, Repr

/-- The multicast MBS session information in the container. -/
structure MbsInfo where
  idType : MbsIdType
  tmgi : Option Nat := none
  src : Option Nat := none
  dst : Option Nat := none
  deriving DecidableEq, Repr

structure MbsContainer where
  op : MbsOp
  infos : List MbsInfo
  deriving DecidableEq, Repr

/-- One entry of the Non-3GPP device information IE: `connInfo = false` for a suspension
(the entry has no connection information field). -/
structure DevEntry where
  id : Nat
  connInfo : Bool
  deriving DecidableEq, Repr

/-- The bits of the 5GSM capability IE that clause 6.4.2.2 sets. -/
structure Cap5gsm where
  rqos : Option Bool := none
  mh6 : Option Bool := none
  tpmic : Bool := false
  rtpmmii : Bool := false
  apmqf : Bool := false
  /-- The ATSSS-ST bits and the ATSSS-LL, MPTCP, MPQUIC-UDP, MPQUIC-IP, MPQUIC-E bits. -/
  atsssBits : Bool := false
  deriving DecidableEq, Repr

/-- The items of the Extended protocol configuration options IE that clause 6.4.2.2 asks
for. -/
structure Epco where
  psDataOff : Option Bool := none
  dnsV4 : Bool := false
  dnsV6 : Bool := false
  easRediscovery : Bool := false
  edc : Bool := false
  deriving DecidableEq, Repr

/-- The IE is needed in the message. -/
def Epco.present (e : Epco) : Bool :=
  e.psDataOff.isSome || e.dnsV4 || e.dnsV6 || e.easRediscovery || e.edc

/-- The Service-level-AA container IE of a C2 communication: the service-level device ID (the
CAA-level UAV ID) and the payload when available (type "C2 authorization payload"). -/
structure SlaaContainer where
  deviceId : Bool := true
  c2Payload : Bool
  deriving DecidableEq, Repr

/-- The contents of a PDU SESSION MODIFICATION REQUEST, as far as clause 6.4.2.2 constrains
them. -/
structure ReqContent where
  pti : Pti
  cause : Option Nat := none
  cap : Cap5gsm := {}
  maxFilters : Bool := false
  integrityRate : Bool := false
  alwaysOn : Bool := false
  qosRules : List QosRuleReq := []
  qosFlows : List QosFlowReq := []
  mbs : Option MbsContainer := none
  portMgmt : Bool := false
  ipHc : Bool := false
  ethHc : Bool := false
  slaa : Option SlaaContainer := none
  delayBudget : Bool := false
  ursp : Bool := false
  non3gppDev : List DevEntry := []
  maUpgradeAllowed : Bool := false
  epco : Epco := {}
  deriving DecidableEq, Repr

/-- The request type carried in the UL NAS TRANSPORT message. -/
inductive ReqType where
  | modificationRequest
  deriving DecidableEq, Repr

/-- What the UE hands to the NAS transport procedure (clause 5.4.5): the message, the PDU
session ID and the request type (absent for a PS data off indication). -/
structure Transport where
  psi : Nat
  msg : ReqContent
  requestType : Option ReqType
  deriving DecidableEq, Repr

/-- The multi-access request of a PDN connection established in S1 mode. -/
inductive MaIntent where
  | requestMa
  | allowUpgrade
  deriving DecidableEq, Repr

/-- The facts that the request contents depend on. `s1Ctx` is the common condition of many
items: a PDN connection established in S1 mode, after an inter-system change from S1 mode to N1
mode, a UE operating in single-registration mode in a network supporting the N26 interface.
The `Option`s and flags named `indicate...` say that the UE has to indicate the item and has
not previously successfully performed the modification to do so. -/
structure ModFacts where
  init : InitFacts
  psi : Nat
  pduType : PduType
  s1Ctx : Bool := false
  indicateRqos : Option Bool := none
  indicateMh6 : Option Bool := none
  /-- Supports more than 16 packet filters and has not yet indicated it. -/
  indicateMoreFilters : Bool := false
  indicateIntegrityRate : Bool := false
  indicateAlwaysOn : Bool := false
  /-- The 3GPP PS data off UE status to indicate. -/
  psDataOffStatus : Option Bool := none
  cause : Option Nat := none
  qosRules : List RuleIntent := []
  qosFlows : List FlowIntent := []
  mbsOp : Option MbsOp := none
  mbsEntries : List MbsEntry := []
  tpmicSupported : Bool := false
  /-- The UE chooses not to indicate the support of port management information containers or of
  (S)RTP multiplexed media identification in this request (both indications are permissions). -/
  tpmicOmitted : Bool := false
  rtpmmiiOmitted : Bool := false
  portContainerPending : Bool := false
  /-- The network indicated control plane CIoT 5GS optimization and IP (resp. Ethernet)
  header compression for it, and the UE did so too (clause 6.4.2.2, items 6 and 8). -/
  ipHcNegotiable : Bool := false
  ethHcNegotiable : Bool := false
  ipHcRequested : Bool := false
  ethHcRequested : Bool := false
  c2 : Option Bool := none
  delayBudget : Bool := false
  /-- Supports receiving DNS server addresses in protocol configuration options and has not yet
  successfully indicated it. -/
  dnsSupport : Bool := false
  easRediscovery : Bool := false
  edc : Bool := false
  urspSupported : Bool := false
  urspReportRequired : Bool := false
  rtpmmiiSupported : Bool := false
  maIntent : Option MaIntent := none
  apmqfSupported : Bool := false
  devices : List DevEntry := []
  deriving Repr

/-- The reflective QoS bit (clause 6.4.2.2): indication of support or non-support in the S1
mode context for the types that allow it, and the revocation (never indicated again for the
remaining lifetime of the PDU session). -/
@[req "REQ-24501-6.4.2.2-018" "REQ-24501-6.4.2.2-019" "REQ-24501-6.4.2.2-020"]
def rqosBit (f : ModFacts) : Option Bool :=
  if f.init.cpOnly then none
  else if f.init.purpose == .revokeRqos then some false
  else if f.s1Ctx && f.pduType.rqosCapable then f.indicateRqos
  else none

/-- Once reflective QoS support is revoked it is never indicated again: after a revocation the
PDU session lifetime flag is set and no later request sets the bit to "supported". -/
@[req "REQ-24501-6.4.2.2-021"]
def rqosAllowed (revoked : Bool) (b : Option Bool) : Option Bool :=
  if revoked && b == some true then some false else b

/-- The multi-homed IPv6 bit (clause 6.4.2.2). -/
@[req "REQ-24501-6.4.2.2-022" "REQ-24501-6.4.2.2-023"]
def mh6Bit (f : ModFacts) : Option Bool :=
  if f.s1Ctx && !f.init.cpOnly && f.pduType.hasIpv6 then f.indicateMh6 else none

/-- Requested QoS rules (clause 6.4.2.2): the rule operation "Create new QoS rule" with the
segregation bit when the UE asks for a dedicated QoS flow and no QRI (0) for a new rule; the
QRI of the existing rule otherwise; only packet filters created by the UE are modified or
deleted. -/
@[req "REQ-24501-6.4.2.2-006" "REQ-24501-6.4.2.2-008"]
def buildRules (is : List RuleIntent) : List QosRuleReq :=
  (is.filter fun i => i.op == .create || i.ueCreated).map fun i =>
    match i.op with
    | .create => ⟨.create, 0, i.bindDedicated⟩
    | op => ⟨op, i.existingQri, false⟩

/-- Requested QoS flow descriptions (clause 6.4.2.2): no QFI (0) for a new one, the existing
QFI otherwise; at most one QoS flow is created in a procedure (the first new one is kept). -/
@[req "REQ-24501-6.4.2.2-009" "REQ-24501-6.4.2.2-010"]
def buildFlows (is : List FlowIntent) : List QosFlowReq :=
  let old := is.filterMap fun i => i.existingQfi
  let new := (is.filter fun i => i.existingQfi.isNone).take 1
  old.map (fun q => ⟨q⟩) ++ new.map (fun _ => ⟨0⟩)

/-- The multicast MBS session information: the type of ID depends on the ID the UE has, and the
remaining values (TMGI, or source and destination IP address information) are set to the
corresponding values. -/
@[req "REQ-24501-6.4.2.2-015" "REQ-24501-6.4.2.2-016"]
def mbsInfo : MbsId → MbsInfo
  | .tmgi v => ⟨.tmgi, some v, none, none⟩
  | .ssmIpv4 s d => ⟨.ssmIpv4, none, some s, some d⟩
  | .ssmIpv6 s d => ⟨.ssmIpv6, none, some s, some d⟩

/-- The Requested MBS container: the MBS operation "Join" or "Leave" and the information of
each session. The UE does not request to join a session for local MBS service when it knows it
is outside its service area. -/
@[req "REQ-24501-6.4.2.2-013" "REQ-24501-6.4.2.2-017"]
def buildMbs (op : MbsOp) (es : List MbsEntry) : MbsContainer :=
  let es' := if op == .join then es.filter (fun e => !e.outsideKnownArea) else es
  ⟨op, es'.map (fun e => mbsInfo e.id)⟩

/-- The Extended protocol configuration options of the request: the PS data off UE status, the
DNS server address requests, the EAS rediscovery support and the EDC support. -/
@[req "REQ-24501-6.4.2.2-027" "REQ-24501-6.4.2.2-040" "REQ-24501-6.4.2.2-041"]
def buildEpco (f : ModFacts) : Epco where
  psDataOff := f.psDataOffStatus
  dnsV4 := f.s1Ctx && f.dnsSupport && f.pduType.hasIpv4
  dnsV6 := f.s1Ctx && f.dnsSupport && f.pduType.hasIpv6
  easRediscovery := f.s1Ctx && f.easRediscovery
  edc := f.s1Ctx && f.edc

/-- The Service-level-AA container for C2 communication (device ID, and the payload if
available). -/
@[req "REQ-24501-6.4.2.2-034"]
def buildSlaa (c2 : Option Bool) : Option SlaaContainer :=
  c2.map fun avail => ⟨true, avail⟩

/-- The MA PDU session request or upgrade permission of a PDN connection established in S1
mode (and not associated with the control plane only indication): the UE may request the
modification into an MA PDU session or allow the network to upgrade the PDU session; in the
second case the MA PDU session information IE says "MA PDU session network upgrade is
allowed" and the request type is "modification request". -/
def maUpgradeAllowedIn (f : ModFacts) : Bool := f.maIntent == some .allowUpgrade && !f.init.cpOnly

/-- The request says "MA PDU session network upgrade is allowed" when the UE allows the upgrade;
for a PDN connection established in S1 mode, only without the control plane only indication. -/
@[req "REQ-24501-6.4.2.2-053"]
def maUpgradeIe (f : ModFacts) : Bool :=
  if f.s1Ctx then maUpgradeAllowedIn f else f.maIntent == some .allowUpgrade

/-- The contents of the PDU SESSION MODIFICATION REQUEST (clause 6.4.2.2) for the PTI `pti`.
When the UE requests QoS differentiation for non-3GPP devices, the message contains the
Non-3GPP device information IE and no other parameter (the UE "should not" include others). -/
@[req "REQ-24501-6.4.2.2-001" "REQ-24501-6.4.2.2-005" "REQ-24501-6.4.2.2-012"
  "REQ-24501-6.4.2.2-024" "REQ-24501-6.4.2.2-025" "REQ-24501-6.4.2.2-028" "REQ-24501-6.4.2.2-029"
  "REQ-24501-6.4.2.2-030" "REQ-24501-6.4.2.2-044" "REQ-24501-6.4.2.2-045" "REQ-24501-6.4.2.2-058"
  "REQ-24501-6.4.2.2-059"]
def buildContent (f : ModFacts) (pti : Pti) : ReqContent :=
  if f.init.purpose == .non3gppDevice then { pti := pti, non3gppDev := f.devices }
  else
    let nonCp := !f.init.cpOnly
    let qosOn := nonCp && f.init.purpose == .qosHandling
    { pti := pti
      cause := f.cause
      cap := { rqos := rqosBit f, mh6 := mh6Bit f
               tpmic := f.tpmicSupported && !f.tpmicOmitted
               rtpmmii := f.rtpmmiiSupported && !f.rtpmmiiOmitted
               apmqf := f.apmqfSupported, atsssBits := f.maIntent.isSome }
      maxFilters := f.s1Ctx && nonCp && f.pduType.rqosCapable && f.indicateMoreFilters
      integrityRate := f.s1Ctx && nonCp && f.indicateIntegrityRate
      alwaysOn := f.s1Ctx && nonCp && f.indicateAlwaysOn
      qosRules := if qosOn then buildRules f.qosRules else []
      qosFlows := if qosOn then buildFlows f.qosFlows else []
      mbs := f.mbsOp.map fun op => buildMbs op f.mbsEntries
      portMgmt := f.portContainerPending
      ipHc := f.ipHcRequested
      ethHc := f.ethHcRequested
      slaa := buildSlaa f.c2
      delayBudget := f.delayBudget
      ursp := f.urspSupported && f.urspReportRequired
      maUpgradeAllowed := maUpgradeIe f
      epco := buildEpco f }

/-- The UE shall initiate the procedure to negotiate the IP header compression configuration
(resp. the Ethernet one) after an inter-system change from S1 mode to N1 mode when both UE and
network indicated the support for control plane CIoT 5GS optimization and the header
compression, for a PDU session of an IP type (resp. Ethernet). -/
def headerCompressionMustStart (f : ModFacts) : Bool :=
  f.s1Ctx && ((f.ipHcNegotiable && (f.pduType == .ipv4 || f.pduType == .ipv6 || f.pduType == .ipv4v6))
    || (f.ethHcNegotiable && f.pduType == .ethernet))

/-- The transport of the request: the message, the PDU session ID and, unless the procedure
indicates a change of the 3GPP PS data off UE status, the request type "modification
request". The UE then starts T3581. -/
@[req "REQ-24501-6.4.2.2-047" "REQ-24501-6.4.2.2-048" "REQ-24501-6.4.2.2-049"
  "REQ-24501-6.4.2.2-050"]
def transportOf (f : ModFacts) (c : ReqContent) : Transport :=
  { psi := f.psi, msg := c
    requestType := if f.init.purpose == .psDataOff then none else some .modificationRequest }

/-! ## Well-formedness of the QoS and MBS contents -/

/-- The QoS contents obey clause 6.4.2.2: a new rule has no QRI and an existing one is not
requested with the segregation bit; at most one new flow description (no QFI) is requested. -/
def QosWf (rules : List QosRuleReq) (flows : List QosFlowReq) : Prop :=
  (∀ r ∈ rules, (r.op = .create → r.qri = 0) ∧ (r.op ≠ .create → r.segregation = false)) ∧
  (flows.filter fun q => q.qfi == 0).length ≤ 1

end FiveGLean.TS24501.SM.ModRel
