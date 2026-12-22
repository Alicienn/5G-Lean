/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Eap5g
import FiveGLean.TS24502.Transport

/-!
# TS 24.502 clauses 7.1, 7.3 and 7.3A: IKE SA and signalling IPsec SA establishment

IKEv2 (RFC 7296) exchanges between the UE and the gateway (N3IWF for untrusted access, TNGF
for trusted access) with EAP-5G, seen at the level of the payloads TS 24.502 constrains.
Key derivation and authentication are those of TS 33.501.
-/

namespace FiveGLean.TS24502.Establishment

open FiveGLean.Spec FiveGLean.Core FiveGLean.TS24502 FiveGLean.TS24502.Eap5g
open FiveGLean.TS24501.IE.Mm1 (MobileIdentity)

/-- The kind of access, which selects the gateway. -/
inductive Access where
  | untrusted | trusted
  deriving DecidableEq, Repr

/-- IKE exchanges, with who may initiate them. -/
inductive Procedure where
  | ikeSaAndSignallingSa | userPlaneChildSa
  deriving DecidableEq, Repr

/-- The UE initiates the IKE SA and signalling SA establishment, the gateway the user plane
child SAs. -/
@[req "REQ-24502-7.1-001"]
def initiator : Procedure → Transport.Sender
  | .ikeSaAndSignallingSa => .ue
  | .userPlaneChildSa => .gateway

/-! ## Initial IKE_AUTH (untrusted access) -/

/-- What the UE knows when starting the IKE_AUTH exchange. -/
structure UeConfig where
  hasN3iwfRootCertificate : Bool
  /-- Valid Access Identity 1 (MPS). -/
  mpsAccessIdentity : Bool
  randomIdentity : Bytes
  deriving Repr, DecidableEq

/-- The payloads of the first IKE_AUTH request. -/
structure FirstAuthRequest where
  hasAuth : Bool
  /-- IDi of type ID_KEY_ID. -/
  idiKeyId : Bytes
  certReq : Bool
  /-- HPA_INFO Notify payload indicating MPS. -/
  hpaInfoMps : Bool
  deriving Repr, DecidableEq

/-- No AUTH payload (intention to use EAP), random ID_KEY_ID identity, CERTREQ iff the root
certificate is provisioned, HPA_INFO iff Access Identity 1. -/
@[req "REQ-24502-7.3.2.1-002" "REQ-24502-7.3.2.1-003" "REQ-24502-7.3.2.1-004" "REQ-24502-7.3.2.1-005"]
def firstAuthRequest (c : UeConfig) : FirstAuthRequest :=
  ⟨false, c.randomIdentity, c.hasN3iwfRootCertificate, c.mpsAccessIdentity⟩

@[req "REQ-24502-7.3.2.1-006"]
theorem hpaInfo_iff_mps (c : UeConfig) : (firstAuthRequest c).hpaInfoMps = c.mpsAccessIdentity := rfl

/-- UE progress through the procedure. -/
inductive UePhase where
  | ikeInitSent | authSent | eapStarted | awaitingFinalResponse | established
  | released
  deriving DecidableEq, Repr

/-- IKE_SA_INIT completed: the UE starts IKE_AUTH (and reports the access stratum connection
established to the upper layers). -/
structure InitDone where
  nextPhase : UePhase
  request : FirstAuthRequest
  accessStratumEstablished : Bool
  deriving Repr, DecidableEq

@[req "REQ-24502-7.3.2.1-001" "REQ-24502-7.3.1-001"]
def onIkeSaInitResponse (c : UeConfig) : InitDone := ⟨.authSent, firstAuthRequest c, true⟩

/-- The IKE_AUTH response to the first request. -/
structure FirstAuthResponse where
  eapStart : Bool
  idr : Bytes
  certificate : Bool
  deriving Repr, DecidableEq

/-- The N3IWF answers with EAP-Request/5G-Start, its identifier as IDr and its certificate
iff requested. -/
@[req "REQ-24502-7.3.2.1-007" "REQ-24502-7.3.2.1-008" "REQ-24502-7.3.2.1-009" "REQ-24502-7.3.3.1A-002"]
def n3iwfFirstResponse (n3iwfId : Bytes) (r : FirstAuthRequest) : Option FirstAuthResponse :=
  if r.hasAuth then none else some ⟨true, n3iwfId, r.certReq⟩

theorem certificate_iff_requested (i : Bytes) (c : UeConfig) :
    (n3iwfFirstResponse i (firstAuthRequest c)).map (·.certificate) =
      some c.hasN3iwfRootCertificate := rfl

/-! ### MPS priority (7.3.2.1, 7.3A.2.2) -/

/-- Operator policy on MPS and the network load. -/
structure PriorityContext where
  operatorAllowsMps : Bool
  /-- Rejecting nothing would cause network instability. -/
  instabilityRisk : Bool
  deriving Repr, DecidableEq

/-- The gateway may treat a UE that indicates MPS with priority when policy allows. -/
@[req "REQ-24502-7.3.2.1-010" "REQ-24502-7.3A.2.2-004" "REQ-24502-7.3A.2.2-005"]
def mayPrioritise (p : PriorityContext) (mpsIndicated : Bool) : Bool :=
  p.operatorAllowsMps && mpsIndicated

/-- A prioritised UE is not rejected unless doing so would cause network instability. -/
@[req "REQ-24502-7.3.2.1-011" "REQ-24502-7.3A.2.2-006"]
def mayReject (p : PriorityContext) (prioritised overloaded : Bool) : Bool :=
  overloaded && (!prioritised || p.instabilityRisk)

theorem prioritised_not_rejected (p : PriorityContext) (h : p.instabilityRisk = false) (o : Bool) :
    mayReject p true o = false := by
  simp [mayReject, h]

/-! ## The EAP-5G session (7.3.3, 7.3A.2) -/

/-- AN parameters and identities available to the UE. -/
structure AnInput where
  guami : Option Guami := none
  plmn : PlmnIdIe
  requestedNssai : Option FiveGLean.TS24501.IE.Mm2.Nssai := none
  cause : EstablishmentCause
  /-- Set when the UE accesses SNPN services. -/
  nid : Option FiveGLean.TS23003.Nid := none
  onboarding : Bool := false
  guti : Option MobileIdentity := none
  suci : MobileIdentity

/-- The UE identity: the 5G-GUTI if available, otherwise the SUCI. -/
@[req "REQ-24502-7.3A.2.3-008"]
def ueIdentity (i : AnInput) : MobileIdentity := i.guti.getD i.suci

/-- AN parameters of the first EAP-Response/5G-NAS over untrusted access: GUAMI, selected
PLMN, requested NSSAI, cause, NID for SNPN access, onboarding indication. -/
@[req "REQ-24502-7.3.3.1A-005"]
def anParamsUntrusted (i : AnInput) : List AnParam :=
  i.guami.toList.map .guami ++ [.selectedPlmn i.plmn] ++
    i.requestedNssai.toList.map .requestedNssai ++ [.establishmentCause i.cause] ++
    i.nid.toList.map .selectedNid ++ (if i.onboarding then [.onboardingIndication] else [])

/-- Over trusted access the UE identity is added. -/
@[req "REQ-24502-7.3A.2.3-005"]
def anParamsTrusted (i : AnInput) : List AnParam :=
  anParamsUntrusted i ++ [.ueIdentity (ueIdentity i)]

/-- The NSSAI, cause and PLMN parameters always reach the gateway; the identity is present in
trusted access. -/
theorem anParamsTrusted_identity (i : AnInput) :
    .ueIdentity (ueIdentity i) ∈ anParamsTrusted i ∧
      .establishmentCause i.cause ∈ anParamsTrusted i := by
  simp [anParamsTrusted, anParamsUntrusted]

/-- Anonymous SUCI in SNPN access: the username becomes `anonymous` followed by 16 hex
digits of a 64-bit random number. -/
@[req "REQ-24502-7.3A.2.3-006"]
def anonymousUsername (random : Fin (2 ^ 64)) : List Char :=
  "anonymous".toList ++ FiveGLean.TS23003.hexFixed 16 random.val

theorem anonymousUsername_length (r : Fin (2 ^ 64)) : (anonymousUsername r).length = 25 := by
  simp [anonymousUsername, FiveGLean.TS23003.hexFixed_length]

/-- Parameters longer than 255 octets go to Extended-AN-parameters, the others to
AN-parameters. -/
@[req "REQ-24502-7.3A.2.3-007"]
def splitExtended (ps : List Param) : List Param × List Param :=
  (ps.filter fun p => decide (p.value.length ≤ 255),
   ps.filter fun p => decide (255 < p.value.length))

theorem splitExtended_short (ps : List Param) :
    ∀ p ∈ (splitExtended ps).1, p.value.length < 256 ^ 1 := by
  intro p hp
  simp [splitExtended, List.mem_filter] at hp
  simpa using Nat.lt_succ_of_le hp.2

/-- The first EAP-Response/5G-NAS: AN-parameters, extended ones if any, and the NAS message
(for example a REGISTRATION REQUEST). -/
@[req "REQ-24502-7.3.3.1A-003" "REQ-24502-7.3.3.1A-004" "REQ-24502-7.3A.2.3-003" "REQ-24502-7.3A.2.3-004"]
def startResponse (identifier : UInt8) (an : List AnParam) (nas : Bytes) : Msg :=
  let s := splitExtended (an.map AnParam.toParam)
  ⟨identifier, .responseNas s.1 nas s.2⟩

/-- A NAS message from the AMF is relayed in EAP-Request/5G-NAS, one from the UE in
EAP-Response/5G-NAS. -/
@[req "REQ-24502-7.3.3.1A-008" "REQ-24502-7.3.3.1A-009" "REQ-24502-7.3.3.1A-010" "REQ-24502-7.3.3.1A-011"]
def relayDownlink (identifier : UInt8) (nas : Bytes) : Msg := ⟨identifier, .requestNas nas⟩

@[req "REQ-24502-7.3A.2.3-011" "REQ-24502-7.3A.2.3-012" "REQ-24502-7.3A.2.3-013"]
def relayUplink (identifier : UInt8) (nas : Bytes) : Msg := ⟨identifier, .responseNas [] nas []⟩

theorem relay_carries_nas (i : UInt8) (nas : Bytes) :
    (relayDownlink i nas).body = .requestNas nas ∧
      (relayUplink i nas).body = .responseNas [] nas [] := ⟨rfl, rfl⟩

/-- Gateway side of the EAP-5G session. -/
inductive GwPhase where
  | idle | started | notified
  | succeeded | failed
  deriving DecidableEq, Repr

inductive GwEvent where
  /-- IKE_AUTH without AUTH payload (untrusted) or NAI from the TNAP (trusted). -/
  | sessionTrigger
  | uplinkNas (nas : Bytes)
  | downlinkNas (nas : Bytes)
  /-- The N3IWF key or TNGF key from the AMF after successful authentication. -/
  | keyFromAmf
  | notificationAck
  | stop
  deriving DecidableEq, Repr

inductive GwOutput where
  | exchange (b : Body)
  | toAmf (nas : Bytes)
  | eapSuccess
  | eapFailure
  deriving DecidableEq, Repr

/-- One step of the gateway. In trusted access the key is followed by the 5G-Notification
with the TNGF contact information and EAP-Success is sent only on its acknowledgement. -/
@[req "REQ-24502-7.3.3.1A-007" "REQ-24502-7.3.3.2-001" "REQ-24502-7.3.3.3-002" "REQ-24502-7.3.3.1A-001"]
def gwStep (a : Access) (contact : List Param) : GwPhase → GwEvent → GwPhase × List GwOutput
  | .idle, .sessionTrigger => (.started, [.exchange .start])
  | .started, .uplinkNas n => (.started, [.toAmf n])
  | .started, .downlinkNas n => (.started, [.exchange (.requestNas n)])
  | .started, .keyFromAmf =>
    match a with
    | .untrusted => (.succeeded, [.eapSuccess])
    | .trusted => (.notified, [.exchange (.notification contact)])
  | .notified, .notificationAck => (.succeeded, [.eapSuccess])
  | .started, .stop | .notified, .stop => (.failed, [.eapFailure])
  | s, _ => (s, [])

/-- TNGF behaviour: 5G-Start on the NAI, NAS forwarded to the AMF, notification with the
contact information on reception of the TNGF key. -/
@[req "REQ-24502-7.3A.2.3-001" "REQ-24502-7.3A.2.3-002" "REQ-24502-7.3A.2.3-009" "REQ-24502-7.3A.2.3-014"]
def tngfStep := gwStep .trusted

@[req "REQ-24502-7.3A.2.3-015" "REQ-24502-7.3A.2.4-001" "REQ-24502-7.3A.2.5-001"]
theorem trusted_success_needs_ack (c : List Param) (_n : Bytes) :
    gwStep .trusted c .started .keyFromAmf = (.notified, [.exchange (.notification c)]) ∧
      gwStep .trusted c .notified .notificationAck = (.succeeded, [.eapSuccess]) ∧
      gwStep .trusted c .started .stop = (.failed, [.eapFailure]) := ⟨rfl, rfl, rfl⟩

/-- EAP-Success is only sent after the AMF provided the key. -/
def reachesSuccess (a : Access) (es : List GwEvent) : Bool :=
  (es.foldl (fun s e => (gwStep a [] s e).1) .idle) == .succeeded

theorem success_requires_key (a : Access) (es : List GwEvent) (h : .keyFromAmf ∉ es) :
    reachesSuccess a es = false := by
  have key : ∀ (es : List GwEvent) (s : GwPhase), .keyFromAmf ∉ es → (s = .idle ∨ s = .started ∨ s = .failed) →
      (es.foldl (fun s e => (gwStep a [] s e).1) s) ≠ .succeeded := by
    intro es
    induction es with
    | nil => intro s _ hs; rcases hs with rfl | rfl | rfl <;> simp
    | cons e es ih =>
      intro s hk hs
      simp only [List.mem_cons, not_or] at hk
      refine ih _ hk.2 ?_
      have he := hk.1
      rcases hs with rfl | rfl | rfl <;> cases e <;> simp_all [gwStep]
  have := key es .idle h (Or.inl rfl)
  simpa [reachesSuccess, beq_eq_false_iff_ne] using this

/-- The UE answers 5G-Notification with the acknowledgement. -/
@[req "REQ-24502-7.3A.2.3-016"]
def ueOnNotification (identifier : UInt8) : Msg := ⟨identifier, .notificationAck⟩

/-- The UE stops the session when the upper layers have no more 5G-NAS messages. -/
@[req "REQ-24502-7.3.3.3-001"]
def ueOnNoMoreNas (identifier : UInt8) : Msg := ⟨identifier, .stop⟩

/-- On EAP-Failure the UE deletes the IKE SA context without an INFORMATIONAL exchange. -/
structure FailureAction where
  deleteIkeContext : Bool
  sendDeletePayload : Bool
  deriving DecidableEq, Repr

@[req "REQ-24502-7.3.3.3-003"]
def ueOnEapFailure : FailureAction := ⟨true, false⟩

/-! ### Access attempts with mps-PriorityAccess -/

/-- Such attempts get high priority and are rejected only under extreme load. -/
@[req "REQ-24502-7.3.3.1A-006" "REQ-24502-7.3A.2.3-010"]
def rejectAccessAttempt (c : EstablishmentCause) (overloaded extremeLoad : Bool) : Bool :=
  if c = .mpsPriorityAccess then extremeLoad else overloaded

theorem mps_rejected_only_extreme (o : Bool) :
    rejectAccessAttempt .mpsPriorityAccess o false = false := by
  simp [rejectAccessAttempt]

/-! ## Final IKE_AUTH and the accepted case (7.3.2.2) -/

/-- The UE's request attributes. Address attributes carry no value (length 0). -/
structure FinalAuthRequest where
  ip4Requested : Bool
  ip6Requested : Bool
  ip4ValueLength : Nat := 0
  ip6ValueLength : Nat := 0
  mobikeSupported : Bool
  /-- TIMEOUT_PERIOD_FOR_LIVENESS_CHECK attribute indicating support. -/
  livenessTimeoutSupported : Bool
  /-- AUTH payload, present in the first request over trusted access. -/
  hasAuth : Bool
  deriving Repr, DecidableEq

structure UeCapabilities where
  wantsIp4 : Bool
  wantsIp6 : Bool
  mobike : Bool
  /-- Optional support of TIMEOUT_PERIOD_FOR_LIVENESS_CHECK. -/
  livenessTimeout : Bool
  deriving Repr, DecidableEq

/-- INTERNAL_IPv4/IPv6 attributes empty with length 0, MOBIKE_SUPPORTED iff supported, the
liveness timeout attribute iff the UE supports it. -/
@[req "REQ-24502-7.3.2.2-001" "REQ-24502-7.3.2.2-002" "REQ-24502-7.3.2.2-003" "REQ-24502-7.3.2.2-004"]
def finalAuthRequest (a : Access) (c : UeCapabilities) : FinalAuthRequest :=
  { ip4Requested := c.wantsIp4, ip6Requested := c.wantsIp6,
    mobikeSupported := c.mobike, livenessTimeoutSupported := c.livenessTimeout,
    hasAuth := a == .trusted }

@[req "REQ-24502-7.3.2.2-005" "REQ-24502-7.3.2.2-012" "REQ-24502-7.3.2.2-013"]
theorem finalAuthRequest_options (a : Access) (c : UeCapabilities) :
    (finalAuthRequest a c).mobikeSupported = c.mobike ∧
      (finalAuthRequest a c).livenessTimeoutSupported = c.livenessTimeout ∧
      (finalAuthRequest a c).ip4ValueLength = 0 ∧ (finalAuthRequest a c).ip6ValueLength = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- What the gateway has to assign. -/
structure Assignment where
  ueIp4 : Vector UInt8 4
  ueIp6 : Vector UInt8 16
  nasIp4 : Vector UInt8 4
  nasIp6 : Vector UInt8 16
  nasPort : Nat
  /-- Liveness timeout in seconds, if the gateway chooses to send one. -/
  livenessTimeout : Option Nat

structure FinalAuthResponse where
  ueIp4 : Option IpAddr
  ueIp6 : Option IpAddr
  nasIp4 : Option IpAddr
  nasIp6 : Option IpAddr
  nasPort : Nat
  mobikeSupported : Bool
  livenessTimeout : Option Nat

/-- The CFG_REPLY, NAS_IPx_ADDRESS, NAS_TCP_PORT and MOBIKE_SUPPORTED payloads of the
response carrying the AUTH payload. -/
@[req "REQ-24502-7.3.2.2-006" "REQ-24502-7.3.2.2-007" "REQ-24502-7.3.2.2-008" "REQ-24502-7.3.2.2-009"]
def finalAuthResponse (g : Assignment) (r : FinalAuthRequest) : FinalAuthResponse :=
  { ueIp4 := if r.ip4Requested then some (.v4 g.ueIp4) else none
    ueIp6 := if r.ip6Requested then some (.v6 g.ueIp6) else none
    nasIp4 := if r.ip4Requested then some (.v4 g.nasIp4) else none
    nasIp6 := if r.ip6Requested then some (.v6 g.nasIp6) else none
    nasPort := g.nasPort
    mobikeSupported := r.mobikeSupported
    livenessTimeout := g.livenessTimeout }

@[req "REQ-24502-7.3.2.2-010" "REQ-24502-7.3.2.2-011" "REQ-24502-7.3.2.2-014"]
theorem finalAuthResponse_consistent (g : Assignment) (r : FinalAuthRequest) :
    ((finalAuthResponse g r).nasIp4.isSome = (finalAuthResponse g r).ueIp4.isSome) ∧
      ((finalAuthResponse g r).nasIp6.isSome = (finalAuthResponse g r).ueIp6.isSome) ∧
      (finalAuthResponse g r).nasPort = g.nasPort := by
  cases h4 : r.ip4Requested <;> cases h6 : r.ip6Requested <;> simp [finalAuthResponse, h4, h6]

/-- The UE runs the liveness check when it got or has a configured timeout. -/
@[req "REQ-24502-7.3.2.2-015"]
def livenessCheckActive (received preconfigured : Option Nat) : Bool :=
  received.isSome || preconfigured.isSome

/-- Once the IKE SA and signalling SA are established, NAS flows over TCP inside the
signalling SA, in both accesses. -/
inductive NasCarrier where
  | eap5g | tcpInSignallingSa
  deriving DecidableEq, Repr

@[req "REQ-24502-7.3.2.2-016" "REQ-24502-7.3A.3.2-004"]
def nasCarrier (established : Bool) : NasCarrier :=
  if established then .tcpInSignallingSa else .eap5g

/-! ## Trusted access (7.3A.2.2, 7.3A.3) -/

/-- The EAP-Response/Identity of the UE in trusted access. -/
structure IdentityResponse where
  /-- NAI of clause 28.7.6 of TS 23.003. -/
  nai : List Char
  deriving Repr, DecidableEq

/-- The UE answers EAP-Request/Identity with its NAI, `#mps` appended when it has Access
Identity 1 and NAI decoration for MPS is configured. -/
@[req "REQ-24502-7.3A.2.2-001" "REQ-24502-7.3A.2.2-002" "REQ-24502-7.3A.2.2-003"]
def identityResponse (nai : List Char) (mpsIdentity decorateForMps : Bool) : IdentityResponse :=
  ⟨if mpsIdentity && decorateForMps then nai ++ "#mps".toList else nai⟩

/-- Cipher suite of the trusted access signalling SA: integrity protection with NULL
encryption. -/
structure SaProtection where
  integrity : Bool
  nullEncryption : Bool
  deriving DecidableEq, Repr

/-- After EAP-5G and with a local address, the UE connects to the TNGF address received in
the 5G-Notification. -/
structure TrustedIkeStart where
  peer : IpAddr
  protection : SaProtection
  /-- IDi: NAI format of the 5G-GUTI or of the SUCI used in EAP-5G. -/
  idi : MobileIdentity
  deriving Repr, DecidableEq

@[req "REQ-24502-7.3A.3.1-001" "REQ-24502-7.3A.3.1-002" "REQ-24502-7.3A.3.1-003"]
def trustedIkeStart (contact : IpAddr) (i : AnInput) : TrustedIkeStart :=
  ⟨contact, ⟨true, true⟩, ueIdentity i⟩

/-- The trusted access establishment follows clause 7.3.2.2 with the TNGF instead of the
N3IWF and a single IKE_AUTH exchange carrying AUTH. -/
@[req "REQ-24502-7.3A.3.2-001" "REQ-24502-7.3A.3.2-002" "REQ-24502-7.3A.3.2-003"]
theorem trusted_single_exchange (c : UeCapabilities) :
    (finalAuthRequest .trusted c).hasAuth = true ∧ (finalAuthRequest .untrusted c).hasAuth = false :=
  ⟨rfl, rfl⟩

/-! ## N5CW devices over trusted WLAN (7.3A.4) -/

/-- A trusted WLAN access network is one realization of a TNAN. -/
@[req "REQ-24502-7.3A.4.1-001"]
inductive TnanRealization where
  | tnap
  /-- TWAN: a trusted WLAN access point and the trusted WLAN interworking function. -/
  | twan
  deriving DecidableEq, Repr

/-- NAS signalling capabilities of a device. -/
structure DeviceCapability where
  nasOverWlan : Bool
  nasOver3gpp : Bool
  deriving DecidableEq, Repr

/-- An N5CW device has no NAS over WLAN; it reaches 5GCN through a TWAN with a TWIF, and may
still use NAS over 3GPP access. -/
@[req "REQ-24502-7.3A.4.1-002" "REQ-24502-7.3A.4.1-003"]
def accessVia (d : DeviceCapability) : TnanRealization := if d.nasOverWlan then .tnap else .twan

theorem n5cw_uses_twan (d : DeviceCapability) (h : d.nasOverWlan = false) :
    accessVia d = .twan := by simp [accessVia, h]

/-- The decorated NAI of a roaming N5CW device (TS 23.003 clauses 28.7.7.1 and 28.7.7.2). -/
inductive N5cwNai where
  | plain
  | decoratedForVplmn
  | decoratedForNonSubscribedSnpn
  deriving DecidableEq, Repr

inductive Roaming where
  | no | vplmn | nonSubscribedSnpn
  deriving DecidableEq, Repr

/-- On EAP-Request/Identity from the TWAP the N5CW device answers with the NAI of clause
28.7.7, decorated when roaming. -/
@[req "REQ-24502-7.3A.4.2-001" "REQ-24502-7.3A.4.2-002" "REQ-24502-7.3A.4.2-003"]
def n5cwNai : Roaming → N5cwNai
  | .no => .plain
  | .vplmn => .decoratedForVplmn
  | .nonSubscribedSnpn => .decoratedForNonSubscribedSnpn

@[req "REQ-24502-7.3A.4.2-004" "REQ-24502-7.3A.4.2-005"]
theorem roaming_nai_decorated (r : Roaming) (h : r ≠ .no) : n5cwNai r ≠ .plain := by
  cases r <;> simp_all [n5cwNai]

/-! ## TNAN information of a REGISTRATION REJECT (7.3A.5) -/

structure TnanInfo where
  ssid : Option Nat := none
  tngfId : Option (List Char) := none
  deriving DecidableEq, Repr

/-- The retry after a REGISTRATION REJECT: the SSID to connect to and the TNGF ID taken into
the NAI. -/
structure TnanRetry where
  ssid : Nat
  naiTngfId : Option (List Char)
  deriving DecidableEq, Repr

/-- A UE supporting slice-based TNGF selection retrying with the same requested NSSAI uses
the received SSID (else keeps the previous one) and TNGF ID (else builds the NAI without),
then authenticates with that NAI. -/
@[req "REQ-24502-7.3A.5-001" "REQ-24502-7.3A.5-002" "REQ-24502-7.3A.5-003" "REQ-24502-7.3A.5-004"]
def tnanRetry (supportsSliceTngf sameNssai : Bool) (previousSsid : Nat)
    (info : Option TnanInfo) : Option TnanRetry :=
  if supportsSliceTngf && sameNssai then
    info.map fun i => ⟨i.ssid.getD previousSsid, i.tngfId⟩
  else none

theorem tnanRetry_keeps_ssid (p : Nat) (t : Option (List Char)) :
    tnanRetry true true p (some ⟨none, t⟩) = some ⟨p, t⟩ := rfl

/-! ## FT re-authentication (7.3A.4.3, 7.3A.7) -/

/-- Moving to another TNAP or TWAP of the same mobility domain with FT, no new EAP session is
started over non-3GPP access. -/
@[req "REQ-24502-7.3A.4.3-001" "REQ-24502-7.3A.7-001"]
def newEapSessionOnMobility (bothSupportFt sameMobilityDomain : Bool) : Bool :=
  !(bothSupportFt && sameMobilityDomain)

/-! ## UE behind a 5G-RG (7.3.6, 7.3A.6) -/

inductive RgBackhaul where
  | wAgf | ngRan
  deriving DecidableEq, Repr

inductive RgStep where
  | establishWcpSignalling | register | establishPduSession
  deriving DecidableEq, Repr

/-- Steps of the 5G-RG before it can carry the UE's traffic. -/
@[req "REQ-24502-7.3.6-001" "REQ-24502-7.3A.6-001"]
def rgSetup : RgBackhaul → List RgStep
  | .wAgf => [.establishWcpSignalling, .register, .establishPduSession]
  | .ngRan => [.register, .establishPduSession]

theorem rg_wcp_first : (rgSetup .wAgf).head? = some .establishWcpSignalling := rfl

end FiveGLean.TS24502.Establishment
