/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Mobility.Radio
import FiveGLean.TS29561.DnAuth

/-!
# TS 23.502: annexes on MBSR, SMF selection, GERAN/UTRAN interworking, DN-AAA over EPC and on-path N6 signalling (annexes D, E, G, H and K)

The rules of these annexes as executable functions.
-/

namespace FiveGLean.TS23502.Annexes

open FiveGLean.Spec
open FiveGLean.TS23501.Mobility (SmCapability)
open FiveGLean.TS29561 (AuthzData IpSet)

/-! ## UE presence in an Area of Interest (D.1) -/

/-- The node serving the UE; a MBSR or MWAB-gNB arrangement may provide an additional
ULI. -/
inductive ServingNode where
  | ordinary
  | mbsr (additionalUli : Option Nat)
  | mwabGnb (additionalUli : Option Nat)
  deriving DecidableEq, Repr

/-- The additional ULI, when the UE is served by a MBSR or a MWAB-gNB. -/
def ServingNode.additionalUli : ServingNode → Option Nat
  | .ordinary => none
  | .mbsr u => u
  | .mwabGnb u => u

/-- The locations the AMF takes into account to determine presence in an Area of
Interest: with a MBSR or MWAB-gNB it may also consider the additional ULI. -/
@[req "REQ-23502-D.1-001" "REQ-23502-D.1-002"]
def amfPresenceLocations (node : ServingNode) (uli : Nat) (considerAdditional : Bool) : List Nat :=
  uli :: if considerAdditional then node.additionalUli.toList else []

/-! ## Delegated discovery (E) -/

/-- What the AMF asks the NRF to discover. -/
inductive DiscoveryTarget where
  | hSmf
  | smf
  | hPcf
  deriving DecidableEq, Repr

/-- A Nnrf_NFDiscovery Request of the AMF. -/
structure NfDiscoveryRequest where
  target : DiscoveryTarget
  maxInstances : Option Nat
  deriving DecidableEq, Repr

/-- The AMF may indicate in its discovery request the maximum number of H-SMF, SMF or
H-PCF instances the NRF is to return. -/
@[req "REQ-23502-E.1-001" "REQ-23502-E.2-003" "REQ-23502-E.3-001"]
def amfDiscoveryRequest (target : DiscoveryTarget) (indicate : Bool) (maximum : Nat) :
    NfDiscoveryRequest :=
  ⟨target, if indicate then some maximum else none⟩

/-- A status subscription of the AMF at the NRF. -/
structure NfStatusSubscribe where
  operation : String
  smf : Nat
  information : String
  deriving DecidableEq, Repr

/-- When a V-SMF or I-SMF answers Nsmf_PDUSession_CreateSMContext and the AMF has not
stored its SMF Service Area, the AMF obtains it from the NRF. -/
@[req "REQ-23502-E.1-002" "REQ-23502-E.2-005"]
def amfOnSmContextResponse (storedAreas : List (Nat × List Nat)) (smf : Nat) :
    Option NfStatusSubscribe :=
  if storedAreas.any (·.1 == smf) then none
  else some ⟨"Nnrf_NFManagement_NFStatusSubscribe", smf, "SMF Service Area"⟩

/-- Profile of a SMF or I-SMF registered at the NRF. -/
structure SmfProfile where
  instanceId : Nat
  snssais : List Nat
  dnns : List String
  tais : List Nat
  capabilities : List String
  deriving DecidableEq, Repr

/-- Discovery and selection parameters. -/
structure SelectionCriteria where
  snssai : Nat
  dnn : Option String
  tai : Nat
  capability : Option String
  deriving DecidableEq, Repr

/-- Whether a profile supports the criteria. -/
def SmfProfile.supports (p : SmfProfile) (c : SelectionCriteria) : Bool :=
  p.snssais.contains c.snssai && c.dnn.all p.dnns.contains && p.tais.contains c.tai &&
    c.capability.all p.capabilities.contains

/-- The discovery response to the SCP includes the profiles of the SMFs or I-SMFs that
match the request. -/
@[req "REQ-23502-E.2-001" "REQ-23502-E.2-004"]
def smfDiscoveryResponse (registered : List SmfProfile) (criteria : SelectionCriteria) :
    List SmfProfile :=
  registered.filter (·.supports criteria)

/-- What the SCP does with a delegated discovery request. -/
inductive ScpOutcome where
  /-- Case A: forward the request to the selected SMF. -/
  | forward (smf : Nat)
  /-- Case B: answer the AMF with the error "NF not found". -/
  | nfNotFound
  deriving DecidableEq, Repr

/-- Depending on the information available, from the NRF response or its own
discovery, the SCP takes Case A (some SMF supports the criteria) or Case B (none). -/
@[req "REQ-23502-E.2-002"]
def scpOutcome (fromNrf ownDiscovery : List SmfProfile) (criteria : SelectionCriteria)
    (select : SmfProfile → List SmfProfile → SmfProfile) : ScpOutcome :=
  match (fromNrf ++ ownDiscovery).filter (·.supports criteria) with
  | [] => .nfNotFound
  | first :: others => .forward (select first others).instanceId

/-! ## GERAN/UTRAN access through the SMF+PGW-C (G) -/

/-- Radio access of the UE. -/
inductive Rat where
  | eutran
  | geran
  | utran
  deriving DecidableEq, Repr

/-- Whether the access is GERAN or UTRAN. -/
def Rat.geranOrUtran : Rat → Bool
  | .eutran => false
  | _ => true

/-- Policy held by the SMF+PGW-C. -/
structure SmfPgwcPolicy where
  pccRules : List Nat
  sessionPolicy : Option Nat
  deriving DecidableEq, Repr

/-- On a modification initiated by the PCF, the SMF+PGW-C may receive PCC Rules and
PDU Session Policy Information, and keeps them. -/
@[req "REQ-23502-G-001"]
def onPcfModification (current : SmfPgwcPolicy) (rules : Option (List Nat))
    (sessionPolicy : Option Nat) : SmfPgwcPolicy :=
  ⟨rules.getD current.pccRules, sessionPolicy <|> current.sessionPolicy⟩

/-- A PDN connection. -/
structure PdnConnection where
  id : Nat
  ethernet : Bool
  deriving DecidableEq, Repr

/-- Connections kept, and exchanged over N7, for a UE served by an access: in
GERAN/UTRAN the Ethernet PDN connections are released, so nothing about the Ethernet
PDU Session Type is exchanged over N7. -/
@[req "REQ-23502-G-002"]
def connectionsOverN7 (rat : Rat) (connections : List PdnConnection) : List PdnConnection :=
  if rat.geranOrUtran then connections.filter (!·.ethernet) else connections

/-- In GERAN/UTRAN no Ethernet connection is left for N7. -/
theorem no_ethernet_in_geran_utran (rat : Rat) (cs : List PdnConnection)
    (h : rat.geranOrUtran = true) : ∀ c ∈ connectionsOverN7 rat cs, c.ethernet = false := by
  intro c hc
  simp [connectionsOverN7, h] at hc
  exact hc.2

/-- When the UE moves between E-UTRAN and GERAN/UTRAN, the SMF+PGW-C may invoke an SM
Policy Association Modification for the Policy Control Request Triggers that are met.
Returns the triggers reported. -/
@[req "REQ-23502-G-003"]
def modificationOnRatChange (source target : Rat) (armed : List String)
    (met : String → Bool) (invoke : Bool) : Option (List String) :=
  if source.geranOrUtran != target.geranOrUtran && invoke && armed.any met then
    some (armed.filter met)
  else none

/-! ## Secondary authentication over EPC (H.1) -/

/-- A PGW candidate for a PDN connection. -/
structure PgwCandidate where
  id : Nat
  smfPgwc : Bool
  deriving DecidableEq, Repr

/-- A DNN requiring secondary authentication by a DN-AAA Server is served by a
SMF+PGW-C. -/
@[req "REQ-23502-H.1-001"]
def pgwsForDnn (requiringSecondaryAuth : List String) (dnn : String)
    (candidates : List PgwCandidate) : List PgwCandidate :=
  if requiringSecondaryAuth.contains dnn then candidates.filter (·.smfPgwc) else candidates

/-- PCO of a PDN connectivity request. -/
structure Pco where
  pduSessionId : Option Nat
  eapSupport : Bool
  dnIdentity : Option String
  deriving DecidableEq, Repr

/-- The PCO of the UE: with a PDU Session ID included it may indicate support for
EAP-based secondary authentication over EPC, and it may include the DN-specific
identity. -/
@[req "REQ-23502-H.1-002" "REQ-23502-H.1-003" "REQ-23502-H.2.1-001" "REQ-23502-H.2.1-002"]
def uePco (pduSessionId : Option Nat) (capable indicate : Bool) (dnIdentity : Option String) :
    Pco :=
  ⟨pduSessionId, pduSessionId.isSome && capable && indicate, dnIdentity⟩

/-- The SMF+PGW-C may reject the PDN connection when the UE does not support EAP-based
secondary authentication and local policy makes it mandatory for the DN. -/
@[req "REQ-23502-H.1-004"]
def rejectsPdn (policyMandatory : Bool) (pco : Pco) (reject : Bool) : Bool :=
  reject && policyMandatory && !pco.eapSupport

/-- The 5GSM capability sent when a PDU Session is established may indicate support of
secondary authentication over EPC. -/
@[req "REQ-23502-H.1-005"]
def capabilityAtEstablishment (supports indicate : Bool) : List SmCapability :=
  if supports && indicate then [.secondaryAuthOverEpc] else []

/-! ## Secondary authentication over EPC, procedure (H.2) -/

/-- Secondary DN authorization may be invoked: the dialogue of TS 29.561 starts. -/
@[req "REQ-23502-H.2.1-003"]
def invokeSecondaryAuthorization (invoke : Bool) :
    FiveGLean.TS29561.State × List FiveGLean.TS29561.Action :=
  if invoke then FiveGLean.TS29561.step .idle .start else (.idle, [])

/-- The acceptance of the DN-AAA may provide an IP address for the UE and other DN
authorization data. -/
@[req "REQ-23502-H.2.1-004"]
def dnAaaAccept (address : Option IpSet) (data : Option AuthzData) : FiveGLean.TS29561.Answer :=
  .accept (data.getD {}) (address.getD {})

/-- With dynamic PCC the SMF+PGW-C may retrieve the PDU Session related policy
information and the PCC rules from the PCF, such as the authorized Session-AMBR. -/
@[req "REQ-23502-H.2.1-005"]
def retrievePolicy (current pcf : SmfPgwcPolicy) (dynamicPcc retrieve : Bool) : SmfPgwcPolicy :=
  if dynamicPcc && retrieve then pcf else current

/-- What the network tells the UE about uplink data in the PCO. -/
inductive UplinkIndication where
  | notAllowed
  | allowed
  deriving DecidableEq, Repr

/-- The UE sends no uplink data until it has received "UpLink Data is ALLOWED". -/
@[req "REQ-23502-H.2.1-006"]
def ueUplinkData (received : List UplinkIndication) (queued : List Nat) : List Nat :=
  if received.contains .allowed then queued else []

/-- State of a PDN connection under secondary authentication. -/
inductive Pdn where
  | authenticating (roundTrips : Nat)
  | active
  | released
  deriving DecidableEq, Repr

/-- Events of the DN-AAA and SMF+PGW-C. -/
inductive PdnEvent where
  | authRound
  | authSuccess
  | revoke
  | reauthorize
  | reauthenticate
  | release
  deriving DecidableEq, Repr

/-- The authentication may take any number of round trips, as the method requires. -/
@[req "REQ-23502-H.2.1-007"]
def step : Pdn → PdnEvent → Pdn
  | .authenticating n, .authRound => .authenticating (n + 1)
  | .authenticating _, .authSuccess => .active
  | .active, .reauthenticate => .authenticating 0
  | .active, .revoke => .released
  | _, .release => .released
  | s, _ => s

/-- A request of the DN-AAA Server about a PDN connection. -/
inductive DnAaaRequest where
  | revoke (connection : Nat)
  | update (connection : Nat) (data : AuthzData)
  | release (connection : Nat)
  deriving DecidableEq, Repr

/-- The DN-AAA Server may revoke the authorization of a PDN connection or update its
DN authorization data. -/
@[req "REQ-23502-H.2.1-008"]
def dnAaaChange (connection : Nat) (revoke : Bool) (newData : Option AuthzData) :
    Option DnAaaRequest :=
  if revoke then some (.revoke connection) else newData.map (.update connection)

/-- According to the request, the SMF+PGW-C may release or update the PDN connection.
The connections are listed with their authorization data. -/
@[req "REQ-23502-H.2.1-009"]
def onDnAaaRequest (connections : List (Nat × AuthzData)) (request : DnAaaRequest) (act : Bool) :
    List (Nat × AuthzData) :=
  if !act then connections
  else match request with
    | .revoke c => connections.filter (·.1 != c)
    | .release c => connections.filter (·.1 != c)
    | .update c new => connections.map fun x => if x.1 == c then (c, x.2.update new) else x

/-- Who starts a Secondary Re-authentication. -/
inductive ReauthInitiator where
  | dnAaa
  | smfPgwc
  deriving DecidableEq, Repr

/-- The step of Figure 4.3.2.3-1 the procedure starts from. -/
def ReauthInitiator.firstStep : ReauthInitiator → String
  | .dnAaa => "4a"
  | .smfPgwc => "4b"

/-- At any time after establishment the DN-AAA Server or the SMF+PGW-C may initiate
Secondary Re-authentication, which starts from step 4a or step 4b respectively.
Returns the new state and the first step. -/
@[req "REQ-23502-H.2.1-010" "REQ-23502-H.2.1-011"]
def secondaryReauthentication (state : FiveGLean.TS29561.State) (initiator : ReauthInitiator)
    (initiate : Bool) : FiveGLean.TS29561.State × Option String :=
  match state with
  | .established _ _ =>
      if initiate then ((FiveGLean.TS29561.reauthenticate state).1, some initiator.firstStep)
      else (state, none)
  | _ => (state, none)

/-- Indication of the SMF+PGW-C that the UE cannot be reached for re-authentication. -/
structure UeUnreachable where
  connection : Nat
  deriving DecidableEq, Repr

/-- On that indication the DN-AAA Server may keep the PDN connection (no request) or
request its release. -/
@[req "REQ-23502-H.2.1-012"]
def dnAaaOnUnreachable (indication : UeUnreachable) (requestRelease : Bool) :
    Option DnAaaRequest :=
  if requestRelease then some (.release indication.connection) else none

/-- A DN-AAA Re-authorization. -/
structure Reauthorization where
  connection : Nat
  authenticates : Bool
  figureSteps : List Nat
  deriving DecidableEq, Repr

/-- Based on local policy the DN-AAA may re-authorize without re-authentication, using
steps 5 and 6 of Figure H.2.1-1. -/
@[req "REQ-23502-H.2.1-013" "REQ-23502-H.2.1-014"]
def dnAaaReauthorization (connection : Nat) (localPolicy initiate involveSteps : Bool) :
    Option Reauthorization :=
  if localPolicy && initiate then
    some ⟨connection, false, if involveSteps then [5, 6] else []⟩
  else none

/-! ## On-path N6 signalling (K.1) -/

/-- Connect-UDP rule the SMF gives the UPF. -/
structure ProxyRule where
  asProxy : Nat
  transport : String
  method : String
  deriving DecidableEq, Repr

/-- For UDP traffic encrypted end to end, the SMF may configure the UPF to connect to
an HTTP/3 AS proxy with connect-udp. -/
@[req "REQ-23502-K.1-001"]
def smfConfigureConnectUdp (udp encryptedEndToEnd configure : Bool) (asProxy : Nat) :
    Option ProxyRule :=
  if udp && encryptedEndToEnd && configure then some ⟨asProxy, "HTTP/3", "connect-udp"⟩
  else none

/-- Depending on implementation the UPF may use the same QUIC connection for different
UEs or one per UE: the connection of each UE. -/
@[req "REQ-23502-K.1-002"]
def upfQuicConnections (sameConnection : Bool) (ues : List Nat) : List (Nat × Nat) :=
  ues.map fun ue => (ue, if sameConnection then 0 else ue)

/-- A downlink datagram of the AS. -/
structure Datagram where
  udpPacket : List Nat
  mediaInformation : Option String
  deriving DecidableEq, Repr

/-- The AS may provide media related information together with the UDP media packets
within datagrams. -/
@[req "REQ-23502-K.1-003"]
def asDatagram (udpPacket : List Nat) (information : String) (provide : Bool) : Datagram :=
  ⟨udpPacket, if provide then some information else none⟩

/-- The service operations an AF may use. -/
inductive AfOperation where
  | nnefAfSessionWithQos
  | npcfPolicyAuthorizationCreate
  deriving DecidableEq, Repr

/-- On-path N6 Signalling Information. -/
structure OnPathN6Information where
  connectUdpSupported : Bool
  asProxyAddress : Nat
  deriving DecidableEq, Repr

/-- The request of an AF. -/
structure AfRequest where
  operation : AfOperation
  qos : Option Nat
  onPath : Option OnPathN6Information
  deriving DecidableEq, Repr

/-- The AF uses the NEF or PCF operation and may provide QoS information and On-path
N6 Signalling Information indicating connect-udp support, with the AS proxy address. -/
@[req "REQ-23502-K.1-004"]
def afRequest (viaNef : Bool) (qos : Option Nat) (provideOnPath : Bool) (asProxyAddress : Nat) :
    AfRequest :=
  ⟨if viaNef then .nnefAfSessionWithQos else .npcfPolicyAuthorizationCreate, qos,
    if provideOnPath then some ⟨true, asProxyAddress⟩ else none⟩

/-- A PCC rule for on-path signalling. -/
structure PccRule where
  onPath : OnPathN6Information
  protocolDescription : Option String
  deriving DecidableEq, Repr

/-- The PCC rule of the PCF may also include the Protocol Description. -/
@[req "REQ-23502-K.1-005"]
def pcfPccRule (information : OnPathN6Information) (description : String)
    (includeDescription : Bool) : PccRule :=
  ⟨information, if includeDescription then some description else none⟩

/-- A downlink packet detection rule with its Protocol Description. -/
structure DownlinkPdr where
  flow : String
  protocolDescription : Option String
  deriving DecidableEq, Repr

/-- The Protocol Description in the PDR may optionally indicate the use of
UDP-Option. -/
@[req "REQ-23502-K.1-006"]
def downlinkPdr (flow : String) (indicateUdpOption : Bool) : DownlinkPdr :=
  ⟨flow, if indicateUdpOption then some "UDP-Option" else none⟩

/-- The offer of the UPF in its HTTP/3 CONNECT request. -/
structure ConnectOffer where
  forwardedMode : Bool
  securityProposals : List String
  deriving DecidableEq, Repr

/-- For traffic carried over QUIC the UPF may offer the Forwarded Mode to the AS proxy
and negotiate the security of the media related information. -/
@[req "REQ-23502-K.1-007"]
def upfForwardedModeOffer (overQuic offer : Bool) (security : List String) : ConnectOffer :=
  if overQuic && offer then ⟨true, security⟩ else ⟨false, []⟩

end FiveGLean.TS23502.Annexes
