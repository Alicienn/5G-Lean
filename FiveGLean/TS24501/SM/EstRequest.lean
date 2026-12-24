/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EstCore
import FiveGLean.TS24501.SM.GenIp
import FiveGLean.TS24501.MM.TransportCore

/-!
# TS 24.501 clause 6.4.1.2: contents of the PDU SESSION ESTABLISHMENT REQUEST

`buildRequest` creates the PDU SESSION ESTABLISHMENT REQUEST of a UE-requested PDU session
establishment together with the information that goes along in the UL NAS TRANSPORT message
(`Request.info`: PDU session ID, old PDU session ID, S-NSSAI, DNN, request type, alternative
S-NSSAI, MA PDU session information), from

* `Env` and `Intent` (start conditions of `EstCore`),
* `Params`: the capabilities and options of the UE and the choices that the clause leaves to
  the UE ("may", "should", implementation dependent, URSP and local configuration).

The IEs are the typed IEs of `IE/Sm*.lean`; IEs whose contents are defined in other
specifications are Booleans (present or not) or octets. The functions `requestType`, `sscMode`,
`chooseDnn`, `capability` and `epco` give each rule of the clause separately.
-/

namespace FiveGLean.TS24501.SM.Est

open FiveGLean.Core FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.IE.Mm2
  FiveGLean.TS24501.IE.Common2
open FiveGLean.TS24501.MM.Transport (PduSessionInfo)

/-- The indicators and requests of the Extended protocol configuration options IE of the request
(clause 6.4.1.2). -/
inductive EpcoItem where
  | psDataOffStatus (activated : Bool)
  | rdsRequest
  | dnsSecurityInfoIndicator (protocolSupport : Bool)
  | atsssRequest
  | qosRules2Octets
  | qosFlowDescriptions2Octets
  | urspProvisioningInEps
  | localAddressInTft
  | ecsConfigSupport
  | dnsIpv4Request
  | dnsIpv6Request
  | easRediscovery
  | pvsInformationRequest
  | edcSupport
  | pcscfRequest
  | macAddressRangeSupport
  deriving DecidableEq, Repr

/-- Choices and capabilities of the UE for the request. The default is a UE without optional
features. -/
structure Params where
  /-- The stored PDU session ID of the existing PDU session or PDN connection (handover, transfers,
  user-plane resources of an MA PDU session); for the N5CW device in a handover it is 15. -/
  storedId : Option Nat := none
  storedSnssai : Option SNssai := none
  storedDnn : Option Dnn := none
  /-- The old PDU session ID (PDU SESSION MODIFICATION COMMAND with 5GSM cause #39). -/
  oldPduId : Option Nat := none
  /-- The alternative S-NSSAI of the S-NSSAI to be replaced, if it exists. -/
  alternativeSnssai : Option SNssai := none
  /-- The UE is registered for onboarding services in SNPN. -/
  onboarding : Bool := false
  /-- S-NSSAI and DNN chosen from URSP, local configuration or ProSe parameters. -/
  chosenSnssai : Option SNssai := none
  chosenDnn : Option Dnn := none
  /-- The PDU session type chosen from URSP or local configuration (non-emergency). -/
  chosenType : PduSessionType := .ipv4v6
  /-- The IP version capability (clause 6.2.4.2), used for an emergency PDU session. -/
  ipCapability : Gen.IpCapability := .both
  /-- The UE configuration or received policy for the IP version of an emergency PDU session, used
  by a UE capable of both versions. -/
  emergencyIpPolicy : PduSessionType := .ipv4v6
  sscRequest : Option SscMode := none
  dnContainer : Option SmPduDnRequestContainer := none
  integrity : IntegrityProtectionMaxDataRate := ⟨.kbps64, .kbps64⟩
  alwaysOn : Bool := false
  -- 5GSM capability
  supportsRqos : Bool := false
  /-- NOTE 5: not requesting reflective QoS is implementation dependent. -/
  requestRqos : Bool := true
  maxPacketFilters : Nat := 16
  e8pcpdei : Bool := false
  mh6 : Bool := false
  eptS1 : Bool := false
  tpmic : Bool := false
  apmqf : Bool := false
  sdnaepc : Bool := false
  rtpmmii : Bool := false
  atsssSt : Fin 16 := 0
  atsssLl : Fin 4 := 0
  mptcp : Bool := false
  mpquicUdp : Bool := false
  mpquicIp : Bool := false
  mpquicE : Bool := false
  /-- The UE is operating in single-registration mode. -/
  singleReg : Bool := false
  supportsS1 : Bool := false
  -- optional contents
  psDataOffSupported : Bool := false
  psDataOffActivated : Bool := false
  rds : Bool := false
  dnsTls : Bool := false
  dnsTlsProtocols : Bool := false
  supportsPdnAsMaUp : Bool := false
  qos2Octets : Bool := false
  flowDesc2Octets : Bool := false
  urspInEps : Bool := false
  localAddrTft : Bool := false
  ecsConfig : Bool := false
  dnsAddresses : Bool := false
  easRediscovery : Bool := false
  needsPvs : Bool := false
  edc : Bool := false
  pcscf : Bool := false
  macRange : Bool := false
  /-- Control plane CIoT 5GS optimization with IP / Ethernet header compression, indicated by the
  UE and by the network (conditions b and c of clause 6.4.1.2). -/
  ipHcAgreed : Bool := false
  ehcAgreed : Bool := false
  dsTtMac : Option DsTtMacAddress := none
  residence : Option ResidenceTime := none
  portMgmt : Option PortManagementContainer := none
  suggestedIid : Option Bytes := none
  /-- The service-level-AA container (UAS services). -/
  slaa : Option Bytes := none
  mbs : Option RequestedMbsContainer := none
  /-- The multicast MBS session is for a local MBS service and the UE is outside its MBS service
  area (the UE has valid information of the area). -/
  mbsOutsideArea : MbsRequest → Bool := fun _ => false
  pairId : Option PduSessionPairId := none
  rsn : Option Rsn := none
  /-- The UE supports URSP rule enforcement reporting and the matching URSP rule requires the
  report. -/
  urspReport : Bool := false

/-- The PDU SESSION ESTABLISHMENT REQUEST with the UL NAS TRANSPORT parameters. -/
structure Request where
  pti : Nat
  integrity : IntegrityProtectionMaxDataRate
  sessionType : Option PduSessionType
  sscMode : Option SscMode
  capability : Option Capability5GSM
  maxPf : Option MaxPacketFilters
  alwaysOn : Option AlwaysOnRequested
  dnContainer : Option SmPduDnRequestContainer
  epco : List EpcoItem
  ipHc : Bool
  ehc : Bool
  dsTtMac : Option DsTtMacAddress
  residence : Option ResidenceTime
  portMgmt : Option PortManagementContainer
  suggestedIid : Option Bytes
  slaa : Option Bytes
  mbs : Option RequestedMbsContainer
  pairId : Option PduSessionPairId
  rsn : Option Rsn
  urspReport : Bool
  /-- PDU session ID of the message and the UL NAS TRANSPORT parameters. -/
  info : PduSessionInfo
  deriving DecidableEq

def Request.pduId (r : Request) : Option Nat := r.info.psi.map (·.value.toNat)

/-! ## The request type -/

/-- The request type of the UL NAS TRANSPORT message (clause 6.4.1.2, bullet e). -/
@[req "REQ-24501-6.4.1.2-053" "REQ-24501-6.4.1.2-058"]
def requestType (i : Intent) : RequestType :=
  match i.kind, i.emergency with
  | .new, false | .maUpgrade, _ => .initialRequest
  | .new, true => .initialEmergencyRequest
  | .handover, false | .epsTransfer, false | .untrustedTransfer, false => .existingPduSession
  | .handover, true | .epsTransfer, true | .untrustedTransfer, true => .existingEmergencyPduSession
  | .maNew, _ | .maOtherAccess, _ | .maEpsTransfer, _ => .maPduRequest

theorem requestType_emergency_new (a : Access) : requestType ⟨.new, true, a⟩ = .initialEmergencyRequest := rfl

theorem requestType_ma {i : Intent} (h : i.kind = .maNew ∨ i.kind = .maOtherAccess ∨ i.kind = .maEpsTransfer) :
    requestType i = .maPduRequest := by
  obtain ⟨k, e, a⟩ := i
  rcases h with h | h | h <;> simp at h <;> subst h <;> rfl

theorem requestType_upgrade (i : Intent) (h : i.kind = .maUpgrade) : requestType i = .initialRequest := by
  obtain ⟨k, e, a⟩ := i
  simp at h; subst h; rfl

/-! ## PDU session type and SSC mode -/

/-- The PDU session type IE: present for every new PDU session (emergency: the IP version
capability; non-emergency: chosen from URSP or local configuration). -/
@[req "REQ-24501-6.4.1.2-009" "REQ-24501-8.3.1.2-001"]
def sessionType (i : Intent) (p : Params) : Option PduSessionType :=
  if i.kind.isExisting then none
  else if i.emergency then some (Gen.requestType p.ipCapability p.emergencyIpPolicy)
  else some p.chosenType

/-- The SSC mode IE (clause 6.4.1.2): "SSC mode 1" for an emergency PDU session and for the
transfer of a PDN connection; otherwise the requested SSC mode, if allowed by the PDU session type
(IP types: 1 to 3; Ethernet and Unstructured: 1 or 2), otherwise omitted. -/
@[req "REQ-24501-6.4.1.2-011" "REQ-24501-6.4.1.2-012" "REQ-24501-6.4.1.2-013"
  "REQ-24501-6.4.1.2-014" "REQ-24501-6.4.1.2-015"]
def sscMode (i : Intent) (p : Params) : Option SscMode :=
  if i.emergency then some .mode1
  else if i.kind == .epsTransfer || i.kind == .untrustedTransfer || i.kind == .maEpsTransfer then
    some .mode1
  else if i.kind.isExisting then none
  else match p.sscRequest, p.chosenType with
    | some .mode3, .ethernet | some .mode3, .unstructured => none
    | m, _ => m

theorem sscMode_emergency (i : Intent) (p : Params) (h : i.emergency = true) :
    sscMode i p = some .mode1 := by simp [sscMode, h]

theorem sscMode_no_mode3 {i : Intent} {p : Params} (h : i.emergency = false)
    (ht : p.chosenType = .ethernet ∨ p.chosenType = .unstructured) :
    sscMode i p ≠ some .mode3 := by
  unfold sscMode
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split
    · simp
    · rcases ht with ht | ht <;> rw [ht] <;> rcases p.sscRequest with _ | _ | _ | _ <;> simp

/-- Clause 6.4.1.2: a UE supporting PDU connectivity service supports SSC mode 1 (a requested SSC
mode is one of the three modes; mode 1 is always available). -/
@[req "REQ-24501-6.4.1.2-016"]
def sscSupported (supports2 supports3 : Bool) : SscMode → Bool
  | .mode1 => true
  | .mode2 => supports2
  | .mode3 => supports3

theorem sscSupported_mode1 (a b : Bool) : sscSupported a b .mode1 = true := rfl

/-! ## S-NSSAI, DNN and the other UL NAS TRANSPORT parameters -/

/-- The DNN to provide (bullet d of clause 6.4.1.2): the DNN of the matching URSP rule, or for a
UE without matching non-default URSP rule the DNN of the local configuration (PAP/CHAP case), the
DNN provided by the application, or the DNN of the default URSP rule; for an existing PDU session
the DNN of that PDU session. -/
structure DnnCtx where
  /-- A matching non-default URSP rule exists: `some d`, with `d` its DNN (`none`: no DNN). -/
  matchingNonDefault : Option (Option Dnn) := none
  needsPapChap : Bool := false
  /-- The default DNN of the S-NSSAI in the UE local configuration. -/
  configuredDnn : Option Dnn := none
  appDnn : Option Dnn := none
  defaultUrspDnn : Option Dnn := none

@[req "REQ-24501-6.4.1.2-110" "REQ-24501-6.4.1.2-111" "REQ-24501-6.4.1.2-112" "REQ-24501-6.4.1.2-113"
  "REQ-24501-6.4.1.2-114" "REQ-24501-6.4.1.2-115"]
def chooseDnn (c : DnnCtx) : Option Dnn :=
  match c.matchingNonDefault with
  | some d => d
  | none => (c.configuredDnn <|> c.appDnn) <|> c.defaultUrspDnn

theorem chooseDnn_matching (c : DnnCtx) (d : Option Dnn) (h : c.matchingNonDefault = some d) :
    chooseDnn c = d := by simp [chooseDnn, h]

theorem chooseDnn_none (c : DnnCtx) (h : c.matchingNonDefault = none) (h1 : c.configuredDnn = none)
    (h2 : c.appDnn = none) (h3 : c.defaultUrspDnn = none) : chooseDnn c = none := by
  simp [chooseDnn, h, h1, h2, h3]

/-- The S-NSSAI and DNN of the UL NAS TRANSPORT message: none for an emergency PDU session or when
registered for onboarding services; the stored ones for an existing PDU session. -/
@[req "REQ-24501-6.4.1.2-106" "REQ-24501-6.4.1.2-044" "REQ-24501-6.4.1.2-045"
  "REQ-24501-6.4.1.2-059" "REQ-24501-6.4.1.2-060" "REQ-24501-6.4.1.2-050"]
def info (e : Env) (i : Intent) (p : Params) : Option PduSessionInfo :=
  let idOpt : Option Nat := if i.kind.isExisting then p.storedId else allocId e
  idOpt.map fun n =>
    let noSlice := i.emergency || p.onboarding
    { psi := some ⟨n.toUInt8⟩
      oldPsi := p.oldPduId.map (fun o => ⟨o.toUInt8⟩)
      snssai := if noSlice then none
        else if i.kind.isExisting then p.storedSnssai else p.chosenSnssai
      dnn := if noSlice then none
        else if i.kind.isExisting then p.storedDnn else p.chosenDnn
      requestType := some (requestType i)
      alternativeSnssai := if noSlice then none else p.alternativeSnssai
      maInfo := if i.kind == .maUpgrade then some .networkUpgradeAllowed else none
      naps := none }

/-! ## The 5GSM capability -/

/-- The PDU session types "IPv4", "IPv6", "IPv4v6" or "Ethernet" (reflective QoS, maximum number of
packet filters). -/
def isIpOrEth : PduSessionType → Bool
  | .ipv4 | .ipv6 | .ipv4v6 | .ethernet => true
  | _ => false

/-- The request is for an MA PDU session or a PDU session that the network may upgrade. -/
def maCaps (i : Intent) : Bool := i.kind.isMa

/-- The 5GSM capability IE of the request. -/
@[req "REQ-24501-6.4.1.2-024" "REQ-24501-6.4.1.2-032" "REQ-24501-6.4.1.2-036" "REQ-24501-6.4.1.2-039"
  "REQ-24501-6.4.1.2-061" "REQ-24501-6.4.1.2-062" "REQ-24501-6.4.1.2-063" "REQ-24501-6.4.1.2-064"
  "REQ-24501-6.4.1.2-083" "REQ-24501-6.4.1.2-084" "REQ-24501-6.4.1.2-085" "REQ-24501-6.4.1.2-025"
  "REQ-24501-6.4.1.2-026" "REQ-24501-6.4.1.2-027" "REQ-24501-6.4.1.2-033" "REQ-24501-6.4.1.2-034"
  "REQ-24501-6.4.1.2-037" "REQ-24501-6.4.1.2-038"]
def capability (i : Intent) (p : Params) (ty : PduSessionType) : Capability5GSM :=
  let ma := maCaps i
  { tpmic := p.tpmic
    atsssSt := if ma then p.atsssSt else 0
    eptS1 := p.eptS1 && ty == .ethernet
    mh6Pdu := p.mh6 && (ty == .ipv6 || ty == .ipv4v6)
    rqos := p.supportsRqos && p.requestRqos && isIpOrEth ty
    ext := some (⟨ma && p.mpquicIp, ma && p.mpquicUdp, ma && p.mptcp, if ma then p.atsssLl else 0,
        p.rtpmmii, p.sdnaepc, p.apmqf⟩,
      some (⟨p.e8pcpdei && ty == .ethernet, ma && p.mpquicE⟩, 0)) }

/-- The Maximum number of supported packet filters IE: included iff the UE can support more than
16 packet filters for an IP or Ethernet PDU session. -/
@[req "REQ-24501-6.4.1.2-028" "REQ-24501-6.4.1.2-029" "REQ-24501-6.4.1.2-030"
  "REQ-24501-6.4.1.2-031" "REQ-24501-8.3.1.4-001"]
def maxPf (p : Params) (ty : PduSessionType) : Option MaxPacketFilters :=
  if isIpOrEth ty && 16 < p.maxPacketFilters then some ⟨min p.maxPacketFilters 1024⟩ else none

/-! ## Extended protocol configuration options -/

/-- The Extended protocol configuration options of the request: each supported feature adds its
indicator (clause 6.4.1.2). -/
@[req "REQ-24501-6.4.1.2-075" "REQ-24501-6.4.1.2-077" "REQ-24501-6.4.1.2-078" "REQ-24501-6.4.1.2-079"
  "REQ-24501-6.4.1.2-086" "REQ-24501-6.4.1.2-087" "REQ-24501-6.4.1.2-088" "REQ-24501-6.4.1.2-090"
  "REQ-24501-6.4.1.2-091" "REQ-24501-6.4.1.2-092" "REQ-24501-6.4.1.2-093" "REQ-24501-6.4.1.2-097"
  "REQ-24501-6.4.1.2-100" "REQ-24501-6.4.1.2-101" "REQ-24501-6.4.1.2-102"]
def epco (i : Intent) (p : Params) (ty : PduSessionType) : List EpcoItem :=
  (if p.psDataOffSupported && i.kind != .maOtherAccess && !(i.kind == .handover && i.access == .threeGpp)
    then [.psDataOffStatus p.psDataOffActivated] else []) ++
  (if p.rds then [.rdsRequest] else []) ++
  (if p.dnsTls then [.dnsSecurityInfoIndicator p.dnsTlsProtocols] else []) ++
  (if i.kind == .maNew && p.supportsPdnAsMaUp then [.atsssRequest] else []) ++
  (if p.supportsS1 && p.qos2Octets then [.qosRules2Octets] else []) ++
  (if p.supportsS1 && p.flowDesc2Octets then [.qosFlowDescriptions2Octets] else []) ++
  (if p.urspInEps then [.urspProvisioningInEps] else []) ++
  (if p.singleReg && p.localAddrTft && ty != .unstructured then [.localAddressInTft] else []) ++
  (if p.ecsConfig then [.ecsConfigSupport] else []) ++
  (if p.dnsAddresses && (ty == .ipv4 || ty == .ipv4v6) then [.dnsIpv4Request] else []) ++
  (if p.dnsAddresses && (ty == .ipv6 || ty == .ipv4v6) then [.dnsIpv6Request] else []) ++
  (if p.easRediscovery then [.easRediscovery] else []) ++
  (if p.needsPvs && !p.onboarding then [.pvsInformationRequest] else []) ++
  (if p.edc then [.edcSupport] else []) ++
  (if p.pcscf then [.pcscfRequest] else []) ++
  (if p.macRange then [.macAddressRangeSupport] else [])

/-! ## Requested MBS container -/

/-- The cases in which the UE includes the Requested MBS container IE: a new PDU session, the
transfer of a PDN connection, the handover from non-3GPP to 3GPP access and the user-plane
resources over 3GPP access of an MA PDU session (`access` is the target access). -/
def mbsJoinCase (i : Intent) : Bool :=
  match i.kind with
  | .new | .maNew | .maUpgrade | .epsTransfer | .maEpsTransfer | .untrustedTransfer => true
  | .handover | .maOtherAccess => i.access == .threeGpp

/-- The Requested MBS container: the sessions to join, without the local-service sessions whose
MBS service area does not contain the UE (the UE should not request them), `none` when no session
remains. The operation of every entry is "Join multicast MBS session" and the type of the
multicast MBS session ID is TMGI or source specific IP multicast address (the constructors of
`MbsSessionId`). -/
@[req "REQ-24501-6.4.1.2-018" "REQ-24501-6.4.1.2-019" "REQ-24501-6.4.1.2-023"]
def mbsContainer (i : Intent) (p : Params) : Option RequestedMbsContainer :=
  match mbsJoinCase i, p.mbs with
  | false, _ | _, none => none
  | true, some c =>
    let l := (c.sessions.filter fun s => !p.mbsOutsideArea s).map fun s => { s with op := .join }
    if l.isEmpty then none else some ⟨l⟩

theorem mbsContainer_join (i : Intent) (p : Params) (c : RequestedMbsContainer)
    (h : mbsContainer i p = some c) :
    ∀ s ∈ c.sessions, s.op = .join := by
  unfold mbsContainer at h
  split at h
  · simp at h
  · simp at h
  · simp only at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      intro s hs
      simp only [List.mem_map] at hs
      obtain ⟨x, _, rfl⟩ := hs
      rfl

theorem mbsContainer_not_outside (i : Intent) (p : Params) (c : RequestedMbsContainer)
    (h : mbsContainer i p = some c) :
    ∀ s ∈ c.sessions, ∃ s', p.mbsOutsideArea s' = false ∧ s = { s' with op := .join } := by
  unfold mbsContainer at h
  split at h
  · simp at h
  · simp at h
  · simp only at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h
      subst h
      intro s hs
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hs
      obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hs
      exact ⟨x, by simpa using hx, rfl⟩

/-- The SMF uses the default DNN when the request has none (clause 6.4.1.2). -/
@[req "REQ-24501-6.4.1.2-117"]
def effectiveDnn (requested default_ : Option Dnn) : Option Dnn := requested <|> default_

theorem effectiveDnn_none (d : Option Dnn) : effectiveDnn none d = d := by simp [effectiveDnn]

/-! ## The request -/

/-- The PDU SESSION ESTABLISHMENT REQUEST of clause 6.4.1.2, or `none` when the UE shall not
request (a `Refusal`) or no PDU session ID / PTI / stored ID is available. -/
@[req "REQ-24501-6.4.1.2-001" "REQ-24501-6.4.1.2-005" "REQ-24501-6.4.1.2-018"
  "REQ-24501-6.4.1.2-035" "REQ-24501-6.4.1.2-040" "REQ-24501-6.4.1.2-080"
  "REQ-24501-6.4.1.2-081" "REQ-24501-6.4.1.2-082" "REQ-24501-6.4.1.2-098"
  "REQ-24501-6.4.1.2-099" "REQ-24501-6.4.1.2-103" "REQ-24501-8.3.1.10-001"
  "REQ-24501-8.3.1.10-002" "REQ-24501-8.3.1.14-001" "REQ-24501-8.3.1.12-002"]
def buildRequest (e : Env) (i : Intent) (p : Params) : Option Request :=
  if mayRequest e i then
    match allocPti e, info e i p with
    | some pti, some inf =>
      let ty := (sessionType i p).getD p.chosenType
      let newNonEm := i.kind != .handover && !i.kind.isExisting && !i.emergency
      some
        { pti := pti
          integrity := p.integrity
          sessionType := sessionType i p
          sscMode := sscMode i p
          capability := some (capability i p ty)
          maxPf := maxPf p ty
          alwaysOn := if p.alwaysOn && !i.kind.isExisting then some ⟨true⟩ else none
          dnContainer := if newNonEm then p.dnContainer else none
          epco := epco i p ty
          ipHc := p.ipHcAgreed && (ty == .ipv4 || ty == .ipv6 || ty == .ipv4v6)
          ehc := p.ehcAgreed && ty == .ethernet
          dsTtMac := if p.tpmic && ty == .ethernet then p.dsTtMac else none
          residence := if p.tpmic then p.residence else none
          portMgmt := if p.tpmic then p.portMgmt else none
          suggestedIid := if ty == .ipv6 || ty == .ipv4v6 then p.suggestedIid else none
          slaa := p.slaa
          mbs := mbsContainer i p
          pairId := p.pairId
          rsn := p.rsn
          urspReport := p.urspReport
          info := inf }
    | _, _ => none
  else none

/-! ## Theorems -/

theorem buildRequest_mayRequest {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) : mayRequest e i = true := by
  unfold buildRequest at h
  split at h
  · assumption
  · simp at h

/-- Clause 6.4.1.2: the PTI is unused. -/
theorem buildRequest_pti_unused {e : Env} {i : Intent} {p : Params} {r : Request}
    (h : buildRequest e i p = some r) : r.pti ∉ e.usedPtis := by
  unfold buildRequest at h
  split at h
  · split at h
    · rename_i pti inf hp _
      simp only [Option.some.injEq] at h
      subst h
      exact allocPti_unused hp
    · simp at h
  · simp at h

/-- A new PDU session gets an ID that is not used over either access. -/
theorem info_new_id_unused {e : Env} {i : Intent} {p : Params} {inf : PduSessionInfo}
    (hk : i.kind.isExisting = false) (h : info e i p = some inf) :
    ∃ n, inf.psi = some ⟨n.toUInt8⟩ ∧ n ∉ e.usedIds := by
  unfold info at h
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
  cases ha : allocId e with
  | none => simp [ha] at h
  | some n =>
    simp only [ha, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨n, rfl, allocId_unused ha⟩

/-- The request type of the UL NAS TRANSPORT message is the one of `requestType`. -/
theorem info_requestType {e : Env} {i : Intent} {p : Params} {inf : PduSessionInfo}
    (h : info e i p = some inf) : inf.requestType = some (requestType i) := by
  unfold info at h
  cases hh : (if i.kind.isExisting then p.storedId else allocId e) with
  | none => simp [hh] at h
  | some n => simp only [hh, Option.map_some, Option.some.injEq] at h; subst h; rfl

/-- Neither DNN nor S-NSSAI for an emergency PDU session or for onboarding services. -/
theorem info_emergency_no_slice {e : Env} {i : Intent} {p : Params} {inf : PduSessionInfo}
    (hem : i.emergency = true) (h : info e i p = some inf) : inf.snssai = none ∧ inf.dnn = none := by
  unfold info at h
  cases hh : (if i.kind.isExisting then p.storedId else allocId e) with
  | none => simp [hh] at h
  | some n => simp only [hh, Option.map_some, Option.some.injEq] at h; subst h; simp [hem]

theorem info_onboarding_no_slice {e : Env} {i : Intent} {p : Params} {inf : PduSessionInfo}
    (hon : p.onboarding = true) (h : info e i p = some inf) : inf.snssai = none ∧ inf.dnn = none := by
  unfold info at h
  cases hh : (if i.kind.isExisting then p.storedId else allocId e) with
  | none => simp [hh] at h
  | some n => simp only [hh, Option.map_some, Option.some.injEq] at h; subst h; simp [hon]

/-- When a case of "the UE shall not request a PDU session establishment" applies, no request is
built. -/
@[req "REQ-24501-6.4.1.1-001"]
theorem buildRequest_refused {e : Env} {i : Intent} {p : Params} {r : Refusal}
    (h : r ∈ refusals e i) : buildRequest e i p = none := by
  unfold buildRequest mayRequest
  cases hr : refusals e i with
  | nil => simp [hr] at h
  | cons a l => simp

/-- Registered for emergency services over the current access, the UE builds no request for a
non-emergency PDU session over that access. -/
@[req "REQ-24501-6.4.1.2-006"]
theorem buildRequest_nonEmergency_refused {e : Env} {i : Intent} {p : Params}
    (he : i.emergency = false) (h : e.regEmergency e.currentAccess = true)
    (ha : i.access = e.currentAccess) : buildRequest e i p = none :=
  buildRequest_refused (nonEmergency_refused he h ha)

/-- Registered for emergency services over the current access, the UE builds no request for an
emergency PDU session over the other access; a request that transfers an existing one is not
refused for this reason. -/
@[req "REQ-24501-6.4.1.2-007"]
theorem buildRequest_emergencyOtherAccess {e : Env} {i : Intent} {p : Params}
    (he : i.emergency = true) (h : e.regEmergency e.currentAccess = true)
    (ha : i.access ≠ e.currentAccess) :
    (i.kind.isExisting = false → buildRequest e i p = none) ∧
      (i.kind.isExisting = true → .emergencyOnOtherAccess ∉ refusals e i) := by
  constructor
  · intro hk
    exact buildRequest_refused (r := .emergencyOnOtherAccess)
      (by rw [mem_refusals]; simp [conds, he, h, ha, hk])
  · intro hk
    rw [mem_refusals]; simp [conds, hk]

/-- An emergency PDU session uses SSC mode 1, present in the request. -/
theorem request_emergency_ssc1 {e : Env} {i : Intent} {p : Params} {r : Request}
    (hem : i.emergency = true) (h : buildRequest e i p = some r) : r.sscMode = some .mode1 := by
  unfold buildRequest at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp [sscMode, hem]
    · simp at h
  · simp at h

/-- Reflective QoS is only indicated for IP and Ethernet PDU session types. -/
theorem capability_rqos {i : Intent} {p : Params} {ty : PduSessionType}
    (h : (capability i p ty).rqos = true) : isIpOrEth ty = true := by
  simp [capability] at h; exact h.2

/-- ATSSS bits are only set for MA PDU sessions (or upgradable ones). -/
theorem capability_mptcp_ma {i : Intent} {p : Params} {ty : PduSessionType}
    {c4 : Cap4} {r : Option (Cap5 × Nat)} (h : (capability i p ty).ext = some (c4, r))
    (hm : c4.mptcp = true) : i.kind.isMa = true := by
  simp only [capability, maCaps, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, _⟩ := h
  subst h1
  simp at hm; exact hm.1

/-- The maximum number of packet filters is only indicated above 16. -/
theorem maxPf_gt16 {p : Params} {ty : PduSessionType} {m : MaxPacketFilters}
    (h : maxPf p ty = some m) : 16 < p.maxPacketFilters ∧ 17 ≤ m.count := by
  unfold maxPf at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    simp_all [Bool.and_eq_true, decide_eq_true_eq]; omega
  · simp at h

end FiveGLean.TS24501.SM.Est
