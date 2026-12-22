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
@[req "REQ-23502-4.3.2.3-001" "REQ-23502-4.3.2.3-002"
  "REQ-23502-4.3.2.3-003" "REQ-23502-4.3.2.3-004"]
def authStep : AuthState → AaaAnswer → AuthState
  | .exchanging n, .challenge => .exchanging (n + 1)
  | .exchanging _, .success i => .authorized i
  | .exchanging _, .failure => .rejected
  | s, _ => s

/-- Additional information the SMF receives with a successful authorization. -/
@[req "REQ-23502-4.3.2.3-005" "REQ-23502-4.3.2.3-006"]
def requestedExtras : AuthState → Bool × Option Nat
  | .authorized i => (i.notifyRequest, i.allocatedAddress)
  | _ => (false, none)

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

/-- For Ethernet PDU Sessions the SMF may instruct the UPF to handle VLAN tags on
N6, N19 or the internal interface. -/
@[req "REQ-23502-4.3.2.3-007"]
def vlanInstruction (t : SessionType) (configured : Bool) : Bool :=
  t == .ethernet && configured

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

/-- A DN-AAA revocation or authorization update makes the SMF release or update
the PDU Session. -/
@[req "REQ-23502-4.3.2.3-008" "REQ-23502-4.3.2.3-009"]
def onAaaEvent : AaaEvent → SessionAction
  | .revoke => .release
  | .update d => .modify d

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

/-- After an unsuccessful re-authentication the SMF may release the session and
notifies the DN-AAA Server, which decides whether to keep it or to ask for its
release. -/
@[req "REQ-23502-4.3.2.3-013" "REQ-23502-4.3.2.3-014"]
def onReauthFailure (smfReleases aaaKeeps : Bool) : SessionAction × Bool :=
  if smfReleases then (.release, true)
  else (if aaaKeeps then .none else .release, true)

/-- Failed re-authentication is always notified. -/
theorem onReauthFailure_notifies (a b : Bool) : (onReauthFailure a b).2 = true := by
  cases a <;> rfl

/-- DN-AAA re-authorization without re-authentication starts at step 4. -/
@[req "REQ-23502-4.3.2.3-015" "REQ-23502-4.3.2.3-016"]
def reauthorizationStart (localPolicyRequires : Bool) : Option Nat :=
  if localPolicyRequires then some 4 else Option.none

/-- L2TP tunnel parameters, from the DN-AAA Server or local configuration. -/
structure TunnelParams where
  lns : String
  deriving DecidableEq, Repr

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
@[req "REQ-23502-4.3.2.4-003" "REQ-23502-4.3.2.4-004" "REQ-23502-4.3.2.4-005"]
def tunnelParams (c : L2tpContext) : Option TunnelParams :=
  if c.required then c.aaaParams.orElse fun _ => c.localParams else Option.none

/-- The SMF sends tunnel and session information to the UPF over N4; the session
information carries the calling number, the DNN and the PAP/CHAP data of the PCO. -/
@[req "REQ-23502-4.3.2.4-006" "REQ-23502-4.3.2.4-007" "REQ-23502-4.3.2.4-002"
  "REQ-23502-4.3.2.4-001"]
def l2tpSetup (c : L2tpContext) : Option L2tpSetup :=
  (tunnelParams c).map fun t => ⟨t, ⟨c.supi, c.dnn, c.pcoAuth⟩⟩

/-- No L2TP setup is sent when L2TP is not required. -/
theorem l2tpSetup_none (c : L2tpContext) (h : c.required = false) :
    l2tpSetup c = Option.none := by
  simp [l2tpSetup, tunnelParams, h]

/-- UPF behaviour once the setup is received. -/
structure LnsReply where
  ueAddress : Option Nat
  dnsServer : Option Nat
  deriving DecidableEq, Repr

/-- The UPF may open a new tunnel when none exists to the LNS; if the SMF asked
the UPF to allocate the address, the UPF may take it from the LNS, which may also
provide information such as the DNS server address. -/
@[req "REQ-23502-4.3.2.4-008" "REQ-23502-4.3.2.4-009" "REQ-23502-4.3.2.4-010"]
def upfHandle (tunnels : List TunnelParams) (s : L2tpSetup) (upfAllocates : Bool)
    (reply : LnsReply) : List TunnelParams × Option Nat × Option Nat :=
  (if tunnels.contains s.tunnel then tunnels else s.tunnel :: tunnels,
   if upfAllocates then reply.ueAddress else Option.none, reply.dnsServer)

end FiveGLean.TS23502.SecondaryAuth
