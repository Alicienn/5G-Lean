/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: DN-AAA authorization, L2TP and signalling storms (clauses 4.3.1 to 4.3.2.4)

Executable model of the secondary authentication/authorization of a PDU Session
by a DN-AAA Server, of secondary re-authentication and of the L2TP setup between
the UPF and the DN.
-/

namespace FiveGLean.TS23502.SecondaryAuth

open FiveGLean.Spec

/-- AMF and SMF behaviour towards signalling storm analytics. -/
inductive AnalyticsUse where
  | notSubscribed
  | subscribed (mitigate : Bool)
  deriving DecidableEq, Repr

/-- AMF and SMFs may subscribe to NWDAF signalling storm analytics and may then
take mitigation actions based on the received analytics. -/
@[req "REQ-23502-4.3.1-001"]
def mitigates (use : AnalyticsUse) (analyticsReportStorm : Bool) : Bool :=
  match use with
  | .notSubscribed => false
  | .subscribed m => m && analyticsReportStorm

/-- Optional content of the DN-AAA successful answer. -/
structure DnAuthInfo where
  dnResponseContainer : Bool
  authorizationData : Bool
  notifyRequest : Bool
  allocatedAddress : Option Nat
  deriving DecidableEq, Repr

/-- Answer of the DN-AAA Server during the authentication exchange. -/
inductive AaaAnswer where
  | challenge
  | success (info : DnAuthInfo)
  | failure
  deriving DecidableEq, Repr

/-- State of the secondary authentication of one PDU Session. -/
inductive AuthState where
  | exchanging (rounds : Nat)
  | authorized (info : DnAuthInfo)
  | rejected
  deriving DecidableEq, Repr

/-- The authentication message exchange (step 3) repeats until the DN-AAA Server
confirms success; the success may carry the DN response container,
authorization data, a notification request and an IP address or prefix. -/
@[req "REQ-23502-4.3.2.3-001" "REQ-23502-4.3.2.3-002"]
def authStep : AuthState → AaaAnswer → AuthState
  | .exchanging n, .challenge => .exchanging (n + 1)
  | .exchanging _, .success i => .authorized i
  | .exchanging _, .failure => .rejected
  | s, _ => s

/-- What the SMF does with a successful answer of the DN-AAA Server. -/
inductive SmfUse where
  /-- Take the SM PDU DN Response Container as the sign of success and send it to the UE. -/
  | forwardResponseContainer (container : List UInt8)
  /-- Apply the DN Authorization Data. -/
  | applyAuthorizationData (data : List Nat)
  /-- Notify the DN-AAA Server of the addresses, N6 routing information or MAC addresses. -/
  | subscribeDnAaaNotification
  /-- Give the PDU Session this IP address or IPv6 prefix. -/
  | assignAddress (address : Nat)
  deriving DecidableEq, Repr

/-- The content that the DN-AAA Server may put in its successful answer. -/
structure DnAaaSuccess where
  /-- SM PDU DN Response Container. -/
  responseContainer : Option (List UInt8)
  /-- DN Authorization Data. -/
  authorizationData : Option (List Nat)
  /-- The request to get notified. -/
  notificationRequested : Bool
  /-- IP address or IPv6 prefix for the PDU Session. -/
  address : Option Nat
  deriving DecidableEq, Repr

/-- The DN-AAA Server may provide an SM PDU DN Response Container to indicate success, DN
Authorization Data, a request to be notified and an IP address or IPv6 prefix; the SMF acts on
each one that is present. -/
@[req "REQ-23502-4.3.2.3-003" "REQ-23502-4.3.2.3-004" "REQ-23502-4.3.2.3-006"]
def onDnAaaSuccess (a : DnAaaSuccess) : List SmfUse :=
  (a.responseContainer.map .forwardResponseContainer).toList ++
    (a.authorizationData.map .applyAuthorizationData).toList ++
    (if a.notificationRequested then [.subscribeDnAaaNotification] else []) ++
    (a.address.map .assignAddress).toList

/-- What a DN-AAA Server may ask to be notified of for a PDU Session. -/
inductive DnAaaNotifyItem where
  | ipAddresses
  | n6RoutingInformation
  | ueMacAddresses
  deriving DecidableEq, Repr

/-- The request of the DN-AAA Server to get notified, naming what it wants: the allocated IP
addresses, and/or the N6 traffic routing information or the MAC addresses of the UE. -/
@[req "REQ-23502-4.3.2.3-005"]
def dnAaaNotificationRequest (wanted : List DnAaaNotifyItem) : Option (List DnAaaNotifyItem) :=
  if wanted.isEmpty then none else some wanted

/-- Any number of challenges keeps the session in the exchange. -/
theorem authStep_challenges (k n : Nat) :
    (List.replicate k AaaAnswer.challenge).foldl authStep (.exchanging n) =
      .exchanging (n + k) := by
  induction k generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, List.foldl_cons, authStep, ih]
    congr 1
    omega

/-- PDU Session types relevant to VLAN handling. -/
inductive SessionType where
  | ip
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- An interface of the UPF on which Ethernet frames of a PDU Session travel. -/
inductive FrameInterface where
  /-- N6. -/
  | n6
  /-- N19. -/
  | n19
  /-- The internal interface. -/
  | internal
  deriving DecidableEq, Repr

/-- An instruction of the SMF to the UPF on the VLAN information of the frames. -/
structure VlanInstruction where
  /-- Where the frames are received and sent. -/
  interfaces : List FrameInterface
  /-- The VLAN tags to handle. -/
  tags : List Nat
  deriving DecidableEq, Repr

/-- For a PDU Session of Ethernet type, the SMF may instruct the UPF to handle the VLAN
information of its frames received and sent on N6, N19 or the internal interface. -/
@[req "REQ-23502-4.3.2.3-007"]
def vlanHandling (t : SessionType) (chooses : Bool) (tags : List Nat) :
    Option VlanInstruction :=
  if t == .ethernet && chooses then some ⟨[.n6, .n19, .internal], tags⟩ else none

/-- Events after establishment sent by the DN-AAA Server. -/
inductive AaaEvent where
  | revoke
  | update (authData : Nat)
  deriving DecidableEq, Repr

/-- SMF action on the PDU Session. -/
inductive SessionAction where
  | release
  | modify (authData : Nat)
  | none
  deriving DecidableEq, Repr

/-- On a DN-AAA revocation or authorization update, the SMF may release or update the PDU
Session accordingly (`act`). -/
@[req "REQ-23502-4.3.2.3-009"]
def onAaaEvent (event : AaaEvent) (act : Bool) : SessionAction :=
  if act then
    match event with
    | .revoke => .release
    | .update d => .modify d
  else .none

/-- The authorization that the DN-AAA Server holds for a PDU Session. -/
structure DnAuthorization where
  /-- The session is authorized. -/
  authorized : Bool
  /-- DN authorization data. -/
  data : Nat
  deriving DecidableEq, Repr

/-- The DN-AAA Server may revoke the authorization of a PDU Session or update its DN
authorization data. -/
@[req "REQ-23502-4.3.2.3-008"]
def dnAaaChange (a : DnAuthorization) : AaaEvent → DnAuthorization
  | .revoke => { a with authorized := false }
  | .update d => { a with data := d }

/-- Who starts a secondary re-authentication. -/
inductive Initiator where
  | dnAaa
  | smf
  deriving DecidableEq, Repr

/-- Secondary re-authentication may be started at any time after establishment by
the DN-AAA Server (step 3a) or by the SMF (step 3b). -/
@[req "REQ-23502-4.3.2.3-010" "REQ-23502-4.3.2.3-011"]
def reauthStart (established : Bool) (by_ : Initiator) : Option String :=
  if established then some (match by_ with | .dnAaa => "3a" | .smf => "3b") else Option.none

/-- Parameters of the DN-AAA initiated re-authentication request. -/
structure ReauthRequest where
  gpsi : Option Nat
  addresses : List Nat
  deriving DecidableEq, Repr

/-- The step 3a message includes the GPSI if available and the IP or MAC
addresses of the PDU Session. -/
@[req "REQ-23502-4.3.2.3-012"]
def mkReauthRequest (gpsi : Option Nat) (addresses : List Nat) : Option ReauthRequest :=
  if addresses.isEmpty then Option.none else some ⟨gpsi, addresses⟩

/-- A step 3a request always identifies the session by at least one address. -/
theorem mkReauthRequest_addresses (g : Option Nat) (a : List Nat) (r : ReauthRequest)
    (h : mkReauthRequest g a = some r) : r.addresses ≠ [] ∧ r.gpsi = g := by
  unfold mkReauthRequest at h
  cases a <;> simp at h
  subst h
  simp

/-- After an unsuccessful re-authentication the SMF may release the PDU Session and notify the
DN-AAA Server (`releaseAndNotify`). The second component says whether it notifies. -/
@[req "REQ-23502-4.3.2.3-013"]
def onReauthFailure (releaseAndNotify : Bool) : SessionAction × Bool :=
  if releaseAndNotify then (.release, true) else (.none, false)

/-- What the DN-AAA Server decides for a session whose UE cannot be reached. -/
inductive UnreachableDecision where
  /-- Keep the PDU Session. -/
  | keep
  /-- Request its release. -/
  | requestRelease
  deriving DecidableEq, Repr

/-- When the SMF informs the DN-AAA Server that the UE is not reachable for re-authentication,
the server may keep the PDU Session or request its release. -/
@[req "REQ-23502-4.3.2.3-014"]
def onUeUnreachable (keeps : Bool) : UnreachableDecision :=
  if keeps then .keep else .requestRelease

/-- DN-AAA re-authorization without re-authentication starts at step 4. -/
@[req "REQ-23502-4.3.2.3-015" "REQ-23502-4.3.2.3-016"]
def reauthorizationStart (localPolicyRequires : Bool) : Option Nat :=
  if localPolicyRequires then some 4 else Option.none

/-- L2TP tunnel parameters, from the DN-AAA Server or local configuration. -/
structure TunnelParams where
  lns : String
  deriving DecidableEq, Repr

/-- PAP and CHAP authentication information in the Protocol Configuration Options. -/
structure PcoAuthentication where
  /-- PAP user name and password. -/
  pap : Option (String × String)
  /-- CHAP challenge and response. -/
  chap : Option (List UInt8 × List UInt8)
  deriving DecidableEq, Repr

/-- The PDU Session establishment may include in the PCO authentication information for PAP,
CHAP or both. -/
@[req "REQ-23502-4.3.2.4-002"]
def pcoAuthentication (includes : Bool) (pap : Option (String × String))
    (chap : Option (List UInt8 × List UInt8)) : Option PcoAuthentication :=
  if includes && (pap.isSome || chap.isSome) then some ⟨pap, chap⟩ else none

/-- Information identifying the L2TP session. -/
structure L2tpSessionInfo where
  callingNumber : String
  calledNumber : String
  hasPapChap : Bool
  deriving DecidableEq, Repr

/-- N4 content that sets up the L2TP session. -/
structure L2tpSetup where
  tunnel : TunnelParams
  session : L2tpSessionInfo
  deriving DecidableEq, Repr

/-- Inputs of the SMF L2TP decision. -/
structure L2tpContext where
  required : Bool
  aaaParams : Option TunnelParams
  localParams : Option TunnelParams
  supi : String
  dnn : String
  pcoAuth : Bool
  deriving DecidableEq, Repr

/-- The SMF decides from local configuration whether L2TP is required and takes
the tunnel parameters from the DN-AAA Server or from local configuration. -/
@[req "REQ-23502-4.3.2.4-004"]
def tunnelParams (c : L2tpContext) : Option TunnelParams :=
  if c.required then c.aaaParams.orElse fun _ => c.localParams else Option.none

/-- The SMF may determine from its local configuration, for the DNN, that a PDU Session needs an
L2TP session. -/
@[req "REQ-23502-4.3.2.4-003"]
def l2tpRequired (configuredDnns : List String) (dnn : String) : Bool :=
  configuredDnns.contains dnn

/-- LNS addressing information. -/
inductive LnsAddress where
  /-- An IP address. -/
  | ip (address : Nat)
  /-- A hostname. -/
  | hostname (name : String)
  deriving DecidableEq, Repr

/-- L2TP Tunnel parameters carrying the LNS addressing information, an IP address or a
hostname. -/
@[req "REQ-23502-4.3.2.4-005"]
def lnsTunnelParams : LnsAddress → TunnelParams
  | .ip address => ⟨toString address⟩
  | .hostname name => ⟨name⟩

/-- The SMF may send (`sends`) tunnel and session information to the UPF over N4; the session
information carries the calling number, the DNN and the PAP/CHAP data of the PCO. `none`: nothing
of it is sent. -/
@[req "REQ-23502-4.3.2.4-006" "REQ-23502-4.3.2.4-007"]
def l2tpSetup (sends : Bool) (c : L2tpContext) : Option L2tpSetup :=
  if sends then (tunnelParams c).map fun t => ⟨t, ⟨c.supi, c.dnn, c.pcoAuth⟩⟩ else Option.none

/-- No L2TP setup is sent when L2TP is not required. -/
theorem l2tpSetup_none (sends : Bool) (c : L2tpContext) (h : c.required = false) :
    l2tpSetup sends c = Option.none := by
  simp [l2tpSetup, tunnelParams, h]

/-- UPF behaviour once the setup is received. -/
structure LnsReply where
  ueAddress : Option Nat
  dnsServer : Option Nat
  deriving DecidableEq, Repr

/-- The UPF may decide to set up a new tunnel (`newTunnel`), and has to when it holds none to the
LNS; if the SMF asked the UPF to allocate the address, the UPF may take it from the LNS
(`fromLns`), which may also provide information such as the DNS server address. -/
@[req "REQ-23502-4.3.2.4-008" "REQ-23502-4.3.2.4-009"]
def upfHandle (tunnels : List TunnelParams) (s : L2tpSetup) (newTunnel upfAllocates fromLns : Bool)
    (reply : LnsReply) : List TunnelParams × Option Nat × Option Nat :=
  (if newTunnel || !tunnels.contains s.tunnel then s.tunnel :: tunnels else tunnels,
   if upfAllocates && fromLns then reply.ueAddress else Option.none, reply.dnsServer)

end FiveGLean.TS23502.SecondaryAuth
