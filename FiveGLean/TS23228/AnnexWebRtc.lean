/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexQ

/-!
# TS 23.228 Annexes S, T, U and V: business trunking, TWAN, WebRTC access and untrusted WLAN

IP-PBX sessions through Application Servers, location reporting from WLAN, the WebRTC entities
(WIC, eP-CSCF, eIMS-AGW, WAF, WWSF) and the registration scenarios of WebRTC clients.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## Annex S: business trunking -/

/-- The assertion of IP-PBX identities and the routing of terminating sessions are done by AS,
which may or may not also host a business trunking application. -/
@[req "REQ-23228-S.2.1-001"]
structure TrunkingAs where
  hostsTrunking : Bool := false
  deriving DecidableEq, Repr

/-- The IBCF may deploy Gq' when the PBX side follows the peering based interconnect. -/
@[req "REQ-23228-S.2.2.1-001"]
def mayDeployGq (peeringCompliant : Bool) : Bool := peeringCompliant

/-- A request from an IP-PBX: the screened request gets a P-Served-User-Identity with the PBX
domain taken from its certificate. -/
structure TrunkRequest where
  servedUser : Option String := none
  assertedIdentity : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23228-S.2.2.2.1-001" "REQ-23228-S.2.2.2.2-001"]
def screenFromPbx (certificateDomain : String) (passes : TrunkRequest → Bool)
    (r : TrunkRequest) : Option TrunkRequest :=
  if passes r then some { r with servedUser := some ("sip:" ++ certificateDomain) } else none

theorem served_user_from_certificate (d : String) (p : TrunkRequest → Bool) (r r' : TrunkRequest)
    (h : screenFromPbx d p r = some r') : r'.servedUser = some ("sip:" ++ d) := by
  unfold screenFromPbx at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · exact absurd h (by simp)

/-- Without a subscription in the HSS the I-CSCF sends the request to a Transit Function. -/
@[req "REQ-23228-S.2.2.2.1-002"]
def icscfForTrunk (subscribed : Bool) : String := if subscribed then "S-CSCF" else "Transit Function"

/-- The AS triggered by iFC may act on the asserted identity, identify the IP-PBX of an
enterprise user, and query the HSS over Sh. -/
@[req "REQ-23228-S.2.2.2.1-003" "REQ-23228-S.2.2.2.1-004" "REQ-23228-S.2.2.2.2-002"
  "REQ-23228-S.2.2.3.1-001"]
def enterpriseActions (pbxOf : String → Option String) (queryHss : Bool) (r : TrunkRequest) :
    Option String × Bool :=
  (r.assertedIdentity.bind pbxOf, queryHss)

@[req "REQ-23228-S.2.2.3.1-002" "REQ-23228-S.2.2.3.2-001"]
def terminatingPbx (pbxOf : String → Option String) (user : String) : Option String := pbxOf user

/-! ## Annex T and V: WLAN access -/

/-- TWAN location information is reported as in clause E.7 with its own definition (TS 23.402),
a Geographical Identifier may be generated from it, and it may be needed for SMS over IP
regulation. -/
@[req "REQ-23228-T.1-001" "REQ-23228-T.1-002" "REQ-23228-T.1-003" "REQ-23228-T.1-004"]
def twanLocation (table : List (String × GeographicalId)) (policy : Bool) (ssid : String) :
    LocationInfo × Option GeographicalId :=
  ({ networkProvided := some ssid }, toGeographicalId table policy ssid)

/-- The cell information a UE on untrusted WLAN sends: the most recently seen cell, with when it
was seen, apart from the access information of the transport in use. -/
structure WlanAccessInfo where
  currentAccess : String := "untrusted WLAN"
  cellId : Option String
  collectedAt : Nat
  deriving DecidableEq, Repr

/-- The age of the cell information. -/
def WlanAccessInfo.age (i : WlanAccessInfo) (now : Nat) : Nat := now - i.collectedAt

@[req "REQ-23228-V.2-001" "REQ-23228-V.2-002" "REQ-23228-V.2-003" "REQ-23228-V.2-004"]
def wlanInfoFor (lastCell : Option (String × Nat)) (now : Nat) : WlanAccessInfo :=
  match lastCell with
  | some (c, t) => { cellId := some c, collectedAt := t }
  | none => { cellId := none, collectedAt := now }

theorem age_of_fresh_cell (c : String) (t now : Nat) :
    (wlanInfoFor (some (c, t)) now).age now = now - t := rfl

/-! ## Annex U: WebRTC access -/

/-- Codecs for WebRTC access to IMS are those of TS 26.114, not those of the WebRTC RFCs. -/
@[req "REQ-23228-U.1.0-001"]
def codecRequirementSource : String := "TS 26.114"

/-- The signalling options of the WIC to eP-CSCF interface; SIP over WebSocket is the
information model. -/
inductive WebSignalling where
  | sipOverWebSocket | restHttp | xmppOverWebSocket
  deriving DecidableEq, Repr

/-- The eP-CSCF supports at least one client-to-network protocol. -/
@[req "REQ-23228-U.1.3.3-001" "REQ-23228-U.1.1-001"]
def epcscfValid (supported : List WebSignalling) : Bool := !supported.isEmpty

/-- A WIC should not use media multiplexing; the multiplexed part of an SDP offer is removed at
the entry of the IMS network. -/
structure WebOffer where
  media : List String
  bundled : List String := []
  deriving DecidableEq, Repr

@[req "REQ-23228-U.1.1-002" "REQ-23228-U.1.1-003" "REQ-23228-U.1.3.3-007"]
def removeMultiplexing (o : WebOffer) : WebOffer := { o with bundled := [] }

theorem no_bundle_in_ims (o : WebOffer) : (removeMultiplexing o).bundled = [] := rfl

/-- A WIC may not be able to read the ISIM or USIM, so identities come from elsewhere; any IP
access with internet reachability can carry a WIC, with that access's QoS limits. -/
@[req "REQ-23228-U.1.1-004" "REQ-23228-U.1.3.1-001"]
structure Wic where
  hasIsimAccess : Bool := false
  accessNetwork : String
  deriving DecidableEq, Repr

/-- The eP-CSCF relays IMS authentication and registration between W2 and Mw, verifies the
authorization information and that the WWSF may allocate identities, and performs Trusted Node
Authentication. -/
structure WebRegistration where
  authorizationValid : Bool
  wwsfAuthorized : Bool
  useImsAuthentication : Bool
  deriving DecidableEq, Repr

inductive WebRegStep where
  | relayImsAuth | verifyAuthorization | verifyWwsf | trustedNodeAuth
  deriving DecidableEq, Repr

@[req "REQ-23228-U.1.3.3-002" "REQ-23228-U.1.3.3-003" "REQ-23228-U.1.3.3-004"
  "REQ-23228-U.1.3.3-005"]
def epcscfRegister (r : WebRegistration) : Option (List WebRegStep) :=
  if r.useImsAuthentication then some [.relayImsAuth]
  else if r.authorizationValid && r.wwsfAuthorized then
    some [.verifyAuthorization, .verifyWwsf, .trustedNodeAuth]
  else none

theorem unauthorized_wwsf_refused (a : Bool) :
    epcscfRegister (WebRegistration.mk a false false) = none := by
  cases a <;> rfl

/-- The eP-CSCF controls the media plane interworking of the eIMS-AGW and agrees by signalling
whether RTP and RTCP share a port, configuring (de)multiplexing when the core cannot. -/
@[req "REQ-23228-U.1.3.3-006" "REQ-23228-U.1.3.3-008" "REQ-23228-U.1.3.4-010"]
def muxConfig (wicMux coreSupportsMux : Bool) : Bool := wicMux && !coreSupportsMux

theorem demux_needed_only_without_core_support (b : Bool) : muxConfig b true = false := by
  cases b <;> rfl

/-- The eIMS-AGW sits in the network of the eP-CSCF and offers e2ae media security with
DTLS-SRTP, NAT traversal with ICE, transcoding, media optimization and the WebRTC interworking
extensions. -/
structure EimsAgw where
  network : String
  e2aeDtlsSrtp : Bool := true
  ice : Bool := true
  transcoding : Bool := false
  mediaOptimization : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-23228-U.1.3.4-001" "REQ-23228-U.1.3.4-002" "REQ-23228-U.1.3.4-003"
  "REQ-23228-U.1.3.4-004"]
def agwFor (epcscfNetwork : String) : EimsAgw := { network := epcscfNetwork }

theorem agw_colocated (n : String) : (agwFor n).network = n ∧ (agwFor n).ice = true := ⟨rfl, rfl⟩

@[req "REQ-23228-U.1.3.4-005" "REQ-23228-U.1.3.4-009"]
def agwTranscode (g : EimsAgw) (browser ims : List String) : Bool :=
  g.transcoding && needsTranscoding browser ims

/-- The media carried over data channels and how the eIMS-AGW interworks it: T.140 and BFCP
relayed at transport level, MSRP relayed or through a B2BUA. -/
inductive DataMedia where
  | t140 | msrp | bfcp
  deriving DecidableEq, Repr

@[req "REQ-23228-U.1.3.4-006" "REQ-23228-U.1.3.4-007" "REQ-23228-U.1.3.4-008"
  "REQ-23228-U.1.5.1-001"]
def agwFunction (m : DataMedia) (relayMsrp : Bool) : String :=
  match m with
  | .t140 => "transport interworking T.140"
  | .msrp => if relayMsrp then "transport relay DC to TCP" else "MSRP B2BUA"
  | .bfcp => "transport interworking BFCP"

@[req "REQ-23228-U.1.5.2-001" "REQ-23228-U.1.5.3-001"]
def peerTransport : DataMedia → String
  | .t140 => "RTP"
  | .msrp => "TCP"
  | .bfcp => "TCP"

/-- DTLS runs over UDP and may run over TCP, to traverse NATs that block UDP, for MSRP, BFCP and
T.140. -/
@[req "REQ-23228-U.1.5.1-002" "REQ-23228-U.1.5.2-002" "REQ-23228-U.1.5.3-002"]
def dtlsTransports (udpBlocked : Bool) : List String :=
  if udpBlocked then ["TCP", "UDP"] else ["UDP"]

theorem udp_always_supported (b : Bool) : "UDP" ∈ dtlsTransports b := by
  cases b <;> simp [dtlsTransports]

/-- The token a WAF issues: user identities, the WWSF and WAF, and a lifetime. -/
structure WebToken where
  user : String
  wwsf : String
  waf : String
  expires : Nat
  deriving DecidableEq, Repr

/-- The WAF issues the token to the WWSF, authenticating the user itself or trusting the WWSF, and
may belong to the operator or a third party. -/
@[req "REQ-23228-U.1.3.5-001" "REQ-23228-U.1.3.5-002" "REQ-23228-U.1.3.5-003"
  "REQ-23228-U.1.4.5-001"]
def issueToken (authenticates userOk trustsWwsf : Bool) (user wwsf waf : String) (now life : Nat) :
    Option WebToken :=
  if (authenticates && userOk) || (!authenticates && trustsWwsf) then
    some { user, wwsf, waf, expires := now + life }
  else none

theorem token_expires (a o t : Bool) (u w f : String) (n l : Nat) (k : WebToken)
    (h : issueToken a o t u w f n l = some k) : k.expires = n + l := by
  unfold issueToken at h
  split at h
  · obtain rfl := Option.some.inj h
    rfl
  · exact absurd h (by simp)

/-- A UE learns the WWSF URI from the UICC, by the DNS mechanism before registering, or by other
means. -/
@[req "REQ-23228-U.2.0-001" "REQ-23228-U.2.0-002" "REQ-23228-U.2.0-003"]
def wwsfUri (uicc dns other : Option String) : Option String := uicc.or (dns.or other)

/-- The three WebRTC registration scenarios. -/
inductive WebScenario where
  | imsAuthentication | webAuthentication | identityPool
  deriving DecidableEq, Repr

@[req "REQ-23228-U.2.1.1-001" "REQ-23228-U.2.1.1-002" "REQ-23228-U.2.1.1-004"
  "REQ-23228-U.2.1.1-009"]
def WebScenario.wwsfOwner : WebScenario → String
  | .imsAuthentication => "operator or third party"
  | .webAuthentication => "operator or third party"
  | .identityPool => "typically third party"

/-- The detailed procedures of each scenario are those of its clause. -/
@[req "REQ-23228-U.2.1.1-003" "REQ-23228-U.2.1.1-008" "REQ-23228-U.2.1.1-013"]
def WebScenario.clause : WebScenario → String
  | .imsAuthentication => "U.2.1.2"
  | .webAuthentication => "U.2.1.3"
  | .identityPool => "U.2.1.4"

/-- How users are authenticated and get identities: by the WWSF or WAF with a web scheme (or only
authorized), the WWSF finding or assigning identities, the S-CSCF handling one registration per
WIC. -/
@[req "REQ-23228-U.2.1.1-005" "REQ-23228-U.2.1.1-006" "REQ-23228-U.2.1.1-010"
  "REQ-23228-U.2.1.1-011"]
def identityFor (s : WebScenario) (webUser : String) (directory pool : String → Option String) :
    Option String :=
  match s with
  | .imsAuthentication => none
  | .webAuthentication => directory webUser
  | .identityPool => pool webUser

/-- Registrations are individual per WIC. -/
@[req "REQ-23228-U.2.1.1-007" "REQ-23228-U.2.1.1-012"]
def registrationsFor (wics : List String) : List (String × Nat) := wics.mapIdx fun i w => (w, i)

theorem one_registration_per_wic (l : List String) : (registrationsFor l).length = l.length :=
  List.length_mapIdx

/-- With web authentication the identities may be given to the WIC with the token and are then
used in the request; a token with a lifetime may need refresh, and some steps of the flow may
be skipped. -/
@[req "REQ-23228-U.2.1.3-001" "REQ-23228-U.2.1.3-002" "REQ-23228-U.2.1.3-003"]
def webRegisterIdentity (fromToken : Option String) (token : WebToken) (now : Nat) :
    Option String × Bool :=
  (fromToken, decide (token.expires ≤ now))

@[req "REQ-23228-U.2.1.3-004" "REQ-23228-U.2.1.3-005"]
def webFlowSteps (needsTlsAndDownload needsStep2 : Bool) : List Nat :=
  (if needsTlsAndDownload then [1] else []) ++ (if needsStep2 then [2] else []) ++ [3]

/-- The pool: an operator may give the WWSF unlimited associations, one user's WICs sharing the
public identity and each having its own private identity; the user may be left unauthenticated
yet authorized, and the lifetime (or an eP-CSCF indication) tells when an association can be
reassigned. -/
structure PoolAssociation where
  publicId : String
  privateId : String
  expires : Nat
  deriving DecidableEq, Repr

@[req "REQ-23228-U.2.1.4-001" "REQ-23228-U.2.1.4-002" "REQ-23228-U.2.1.4-003"
  "REQ-23228-U.2.1.4-004"]
def assignFromPool (publicId : String) (nextPrivate : Nat) (expires : Nat) : PoolAssociation :=
  { publicId, privateId := publicId ++ "-wic" ++ toString nextPrivate, expires }

theorem wics_share_public_identity (p : String) (a b e f : Nat) :
    (assignFromPool p a e).publicId = (assignFromPool p b f).publicId := rfl

@[req "REQ-23228-U.2.1.4-005" "REQ-23228-U.2.1.4-006"]
def reassignable (a : PoolAssociation) (now : Nat) (indicatedFree : Bool) : Bool :=
  indicatedFree || decide (a.expires ≤ now)

theorem expired_reassignable (a : PoolAssociation) (n : Nat) (h : a.expires ≤ n) :
    reassignable a n false = true := by
  simp [reassignable, h]

/-- The offer may carry SRTP, ICE and data channels; the eP-CSCFs do not apply OMR and drop
received OMR information, while intermediates may insert media gateways, preferably supporting
transparent media, else ignoring that information. -/
structure PlaneOptimization where
  srtp : Bool
  ice : Bool
  dataChannel : Bool
  omr : List Omr.RealmInstance := []
  transparent : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23228-U.2.4-001" "REQ-23228-U.2.4-002" "REQ-23228-U.2.4-006"]
def atEpcscf (o : PlaneOptimization) : PlaneOptimization := { o with omr := [] }

theorem omr_discarded (o : PlaneOptimization) : (atEpcscf o).omr = [] := rfl

@[req "REQ-23228-U.2.4-003" "REQ-23228-U.2.4-004" "REQ-23228-U.2.4-005"]
def atIntermediate (insertsGateway supportsTransparent : Bool) (o : PlaneOptimization) :
    PlaneOptimization :=
  if insertsGateway && !supportsTransparent then { o with transparent := false } else o

theorem transparent_kept_without_gateway (s : Bool) (o : PlaneOptimization) :
    atIntermediate false s o = o := by
  simp [atIntermediate]

end FiveGLean.TS23228
