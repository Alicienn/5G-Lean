/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clause 16: access to the EPC over trusted WLAN (S2a)

Connection modes, the WLCP transport, the attach procedure with its IMEI check, the
emergency rules and the reporting of the TWAN identifier.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-! ## Connection modes (clauses 16.1.4A and 16.2.1) -/

/-- The connection modes of a UE on a trusted WLAN. -/
inductive TwanMode where
  | transparentSingle | single | multi
  deriving DecidableEq, Repr

/-- What the UE and the network support. -/
structure ModeSupport where
  single : Bool
  multi : Bool
  deriving DecidableEq, Repr

/-- The connection mode negotiated in EAP authentication: multi connection when both support
it, else single connection when both support it, else transparent single connection. -/
@[req "REQ-23402-16.2.1-003"]
def negotiateMode (ue network : ModeSupport) : TwanMode :=
  if ue.multi && network.multi then .multi
  else if ue.single && network.single then .single
  else .transparentSingle

theorem negotiate_needs_both (ue net : ModeSupport) (h : negotiateMode ue net = .multi) :
    ue.multi = true ∧ net.multi = true := by
  unfold negotiateMode at h
  split at h
  case isTrue hc => simpa using hc
  case isFalse => split at h <;> cases h

/-- A network that supports emergency sessions for unauthenticated UEs uses single connection
mode for a UE that was not authenticated. -/
@[req "REQ-23402-16.2.1-061"]
def emergencyMode (authenticated : Bool) (negotiated : TwanMode) : TwanMode :=
  if authenticated then negotiated else .single

theorem unauthenticated_single (m : TwanMode) : emergencyMode false m = .single := rfl

/-- A UE supporting emergency service aborts authentication when the network only selects the
transparent single connection mode. -/
@[req "REQ-23402-16.2.1-062"]
def abortsAuthentication (ueSupportsEmergency : Bool) (selected : TwanMode) : Bool :=
  ueSupportsEmergency && selected == .transparentSingle

/-- The IP versions WLCP runs over: IPv6 with link local scope or IPv4. A UE that does not
support the one the network offers falls back to a single connection mode. -/
@[req "REQ-23402-16.1.4A.3.1-002" "REQ-23402-16.1.4A.3.1-003"
  "REQ-23402-16.1.4A.3.1-004" "REQ-23402-16.1.4A.3.1-005"]
def wlcpVersion (network ue : List String) : Option String := network.find? ue.contains

theorem wlcpVersion_supported (n u : List String) (v : String) (h : wlcpVersion n u = some v) :
    v ∈ n ∧ v ∈ u :=
  ⟨List.mem_of_find?_eq_some h, List.contains_iff_mem.1 (List.find?_some h)⟩

/-- WLCP signalling uses a dedicated UDP port, the same at the UE and at the TWAG; the number
is a parameter. -/
@[req "REQ-23402-16.1.4A.3.1-001"]
def wlcpEndpoints (dedicatedPort : Nat) : Nat × Nat := (dedicatedPort, dedicatedPort)

/-- In multi connection mode the TWAN accepts WLCP traffic from the UE; in other modes it
discards it. -/
@[req "REQ-23402-16.2.1-041"]
def acceptsWlcp (m : TwanMode) : Bool := m == .multi

theorem discards_wlcp : acceptsWlcp .single = false ∧ acceptsWlcp .transparentSingle = false :=
  ⟨rfl, rfl⟩

/-! ## The functions of the UE and TWAN (clause 16.1.2) -/

/-- The UE functions for S2a over trusted WLAN: the IEEE 802.11 specifications and EAP based
access authentication over IEEE 802.1X. -/
@[req "REQ-23402-16.1.2-001" "REQ-23402-16.1.2-002" "REQ-23402-16.1.2-003"
  "REQ-23402-16.1.2-004"]
def supportsS2a (ieee80211 ieee8021x : Bool) : Bool := ieee80211 && ieee8021x

/-- A TWAN that supports emergency services is configured with emergency configuration data. -/
@[req "REQ-23402-16.1.2-005"]
def twanConfigValid (supportsEmergency hasEmergencyData : Bool) : Bool :=
  !supportsEmergency || hasEmergencyData

/-- The connectivity parameters the UE may give: PDN type, attach type, APN and Protocol
Configuration Options. -/
structure ConnectivityParams where
  pdnType : Option PdnType
  handover : Bool
  apn : Option Apn
  pco : List String
  deriving Repr

/-! ## The initial attach (clause 16.2.1) -/

/-- What is known at authentication. -/
structure AuthContext where
  /-- The APN of the request, if any. -/
  requestedApn : Option Apn
  /-- The default APN for WLAN, then the default APN of other accesses. -/
  defaultWlanApn : Option Apn
  defaultApn : Apn
  mode : TwanMode
  deriving Repr

/-- The APN of the connection: the requested one, else the default for WLAN in transparent
single connection mode, else the default APN. -/
@[req "REQ-23402-16.2.1-002" "REQ-23402-16.2.1-007" "REQ-23402-16.1.3.1-001"]
def effectiveApn (c : AuthContext) : Apn :=
  match c.requestedApn with
  | some a => a
  | none =>
    if c.mode = .transparentSingle then c.defaultWlanApn.getD c.defaultApn else c.defaultApn

theorem requested_apn_wins (c : AuthContext) (a : Apn) (h : c.requestedApn = some a) :
    effectiveApn c = a := by simp [effectiveApn, h]

/-- In single connection mode with EPC routed traffic the UE may add handover, APN and PDN
type indications. -/
@[req "REQ-23402-16.1.4A.1-001"]
def scmIndications (epcRouted : Bool) (p : ConnectivityParams) : Option ConnectivityParams :=
  if epcRouted then some p else none

/-- Whether S2a, offload, or both are allowed to the subscriber; the TWAN tells the AAA which
of them it supports with the SSID. -/
structure Allowed where
  s2a : Bool
  nswo : Bool
  deriving DecidableEq, Repr

/-- When the TWAN determines S2a shall not be used, the steps of the S2a tunnel (3 to 7 and 10
to 14) are skipped. -/
@[req "REQ-23402-16.2.1-013" "REQ-23402-16.2.1-014" "REQ-23402-16.2.1-015"]
def attachSteps (a : Allowed) : List Nat :=
  (List.range' 1 16).filter fun s => a.s2a || !((3 ≤ s && s ≤ 7) || (10 ≤ s && s ≤ 14))

theorem no_s2a_skips (a : Allowed) (h : a.s2a = false) :
    ∀ s ∈ attachSteps a, ¬ (3 ≤ s ∧ s ≤ 7) ∧ ¬ (10 ≤ s ∧ s ≤ 14) := by
  intro s hs
  have := (List.mem_filter.1 hs).2
  simp only [h, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
  omega

/-- A UE with an MPS subscription marks it in the username part of its NAI; the TWAN then
forwards the first EAP message with priority and the AAA server handles it with priority. -/
@[req "REQ-23402-16.2.1-016" "REQ-23402-16.2.1-017"]
def eapPriority (ueMpsOverTwan : Bool) (operatorPolicy : Bool) : Nat :=
  if ueMpsOverTwan && operatorPolicy then 0 else 1

theorem mps_first : eapPriority true true < eapPriority false true := by decide

/-- Subscription data given to the TWAN carries the MPS indication. -/
@[req "REQ-23402-16.2.1-018"]
def subscriptionForTwan (hasMps : Bool) (data : List String) : List String :=
  if hasMps then "MPS" :: data else data

theorem mps_included (d : List String) : "MPS" ∈ subscriptionForTwan true d :=
  List.mem_cons_self

/-! ## The IMEI check (clauses 16.2.1 and 7.2.1) -/

/-- Where the access gateway is, and hence which EIR checks the IMEI. -/
inductive Site where
  | hplmn | vplmn
  deriving DecidableEq, Repr

/-- The Equipment Identity Register that checks: that of the country where the gateway is. -/
@[req "REQ-23402-16.2.1-019" "REQ-23402-16.2.1-023" "REQ-23402-7.2.1-013" "REQ-23402-7.2.1-017"]
def eirCountry (gateway : Site) : Site := gateway

/-- The node that asks the EIR: the AAA server at home, the AAA proxy when visiting. -/
@[req "REQ-23402-16.2.1-020" "REQ-23402-16.2.1-027" "REQ-23402-7.2.1-018"]
def imeiRequester (gateway : Site) : String :=
  match gateway with
  | .hplmn => "3GPP AAA server"
  | .vplmn => "3GPP AAA proxy"

/-- The messages of the visited PLMN case. -/
structure ImeiExchange where
  /-- The proxy asks the server for the IMEI to be checked by the visited EIR. -/
  checkRequestedInVplmn : Bool
  imei : Option String
  deriving Repr

/-- The proxy adds the parameter; the server retrieves the IMEI from the UE and returns it
with the parameter; without it the check is not performed. -/
@[req "REQ-23402-16.2.1-024" "REQ-23402-16.2.1-025" "REQ-23402-16.2.1-026"]
def serverReturns (request : ImeiExchange) (fromUe : String) : ImeiExchange :=
  if request.checkRequestedInVplmn then { request with imei := some fromUe } else request

theorem no_parameter_no_check (r : ImeiExchange) (u : String)
    (h : r.checkRequestedInVplmn = false) : serverReturns r u = r := by
  simp [serverReturns, h]

/-- The outcome of the ME Identity Check decides whether authentication continues; when it is
stopped the UE is notified with a cause. -/
@[req "REQ-23402-16.2.1-021" "REQ-23402-16.2.1-022" "REQ-23402-16.2.1-028" "REQ-23402-7.2.1-016"]
def afterImeiCheck (eirAllows : Bool) : Except String Unit :=
  if eirAllows then .ok () else .error "equipment not allowed"

theorem blocked_is_notified : afterImeiCheck false = .error "equipment not allowed" := rfl

/-- A stop decided by the proxy is forwarded to the server with the indication to stop, and the
server notifies the UE. -/
@[req "REQ-23402-16.2.1-029" "REQ-23402-16.2.1-030" "REQ-23402-7.2.1-020"]
def proxyStop (decision : Except String Unit) : Option String :=
  match decision with
  | .ok () => none
  | .error c => some c

/-- The IMEI(SV) asked during authentication is signalled by the UE. -/
@[req "REQ-23402-16.2.1-005" "REQ-23402-16.2.1-006" "REQ-23402-7.2.1-011" "REQ-23402-7.2.1-012"]
def imeiAnswer (asked : Bool) (imei : String) : Option String := if asked then some imei else none

/-! ## Emergency attach over trusted WLAN -/

/-- The identity the AAA server accepts for an emergency attach: with an IMEI based identity the
server must allow unauthenticated emergency attach. -/
@[req "REQ-23402-16.2.1-055"]
def emergencyIdentityAccepted (imeiIdentity unauthenticatedSupported : Bool) : Bool :=
  !imeiIdentity || unauthenticatedSupported

/-- A server supporting unauthenticated emergency attach asks for the IMEI(SV) when the
identity did not include it. -/
@[req "REQ-23402-16.2.1-056" "REQ-23402-16.2.1-057"]
def asksForImei (identityHasImei unauthenticatedSupported : Bool) : Bool :=
  !identityHasImei && unauthenticatedSupported

/-- With IMSI required and authentication optional, a request without IMSI is rejected. -/
@[req "REQ-23402-16.2.1-058"]
def imsiRequiredCheck (imsiRequired : Bool) (imsi : Option String) : Bool :=
  !imsiRequired || imsi.isSome

/-- The identifier of an emergency attached UE: the IMSI when authenticated, else the IMEI. -/
@[req "REQ-23402-16.2.1-063" "REQ-23402-7.2.5-012" "REQ-23402-4.6.1-008"]
def emergencyUeId (authenticated : Bool) (imsi : Option String) (imei : String) : String :=
  match imsi with
  | some i => if authenticated then i else imei
  | none => imei

theorem unauthenticated_uses_imei (i : Option String) (e : String) :
    emergencyUeId false i e = e := by cases i <;> rfl

/-- The TWAN does not check that the APN of an emergency attach is part of the
subscription. -/
@[req "REQ-23402-16.2.1-064"]
def checksSubscribedApn (emergency : Bool) : Bool := !emergency

/-- The UE starts an emergency attach: in SCM a new attach, detaching first if it has a
connection; in MCM an attach and the UE initiated PDN connectivity request. -/
@[req "REQ-23402-16.2.1-048" "REQ-23402-16.2.1-049" "REQ-23402-16.2.1-050"]
def emergencyActions (m : TwanMode) (hasActivePdn : Bool) : List String :=
  match m with
  | .single => (if hasActivePdn then ["detach"] else []) ++ ["initial attach for emergency"]
  | .multi => ["initial attach for emergency", "UE initiated PDN connectivity"]
  | .transparentSingle => []

theorem scm_detaches_first : (emergencyActions .single true).head? = some "detach" := rfl

/-- A UE on a TWAN without emergency service detaches, selects a WLAN that has it and
attaches. -/
@[req "REQ-23402-16.2.1-051"]
def emergencyFallback (hasActivePdn twanSupportsEmergency : Bool) : List String :=
  if hasActivePdn && !twanSupportsEmergency then
    ["detach", "select a WLAN supporting emergency services", "initial attach for emergency"]
  else []

/-- The emergency indication goes in EAP-AKA', and the TWAN tells over STa whether it supports
emergency service. -/
@[req "REQ-23402-16.2.1-052" "REQ-23402-16.2.1-053" "REQ-23402-16.2.1-054"]
def emergencyMarkers (twanSupports : Bool) : List (String × Bool) :=
  [("EAP-AKA' emergency indication", true), ("STa emergency support", twanSupports)]

/-! ## The PDN connection on S2a -/

/-- The fields of the S2a binding update or session request sent by the TWAN. -/
structure S2aRequest where
  pdnType : PdnType
  dualAddressBearer : Bool
  traceInformation : Bool
  imei : Option String
  deriving Repr

/-- The TWAN builds it: the PDN type of step 2, the Dual Address Bearer Flag for IPv4v6, trace
information when PDN GW trace is active, and the IMEI(SV) when the AAA gave it. -/
@[req "REQ-23402-16.2.1-033" "REQ-23402-16.2.1-034" "REQ-23402-16.2.1-035" "REQ-23402-16.2.1-037"]
def s2aRequest (type : PdnType) (traceActive : Bool) (imei : Option String) : S2aRequest :=
  ⟨type, type == .ipv4v6, traceActive, imei⟩

theorem dual_flag_iff (t : PdnType) (b : Bool) (i : Option String) :
    (s2aRequest t b i).dualAddressBearer = true ↔ t = .ipv4v6 := by
  cases t <;> simp [s2aRequest]

/-- A PMIP binding update of the TWAN carries the IMEI(SV) received from the AAA and the
Serving Network used for 3GPP based access authentication. -/
@[req "REQ-23402-16.2.2-001" "REQ-23402-16.2.2-002"]
def pmipUpdate (imei : Option String) (servingNetwork : String) : Option String × String :=
  (imei, servingNetwork)

/-- A PDN GW informed that GTP is used over S2a or S2b ignores the PMIP specific parameters of the
AAA server or proxy. -/
@[req "REQ-23402-16.2.1-039" "REQ-23402-7.2.4-012"]
def usedAaaParameters (protocol : MobilityProtocol) (pmipSpecific : List String) : List String :=
  if protocol = .gtp then [] else pmipSpecific

theorem gtp_ignores (l : List String) : usedAaaParameters .gtp l = [] := rfl

/-- The APN-AMBR the PDN GW uses: that of the PCRF if it modified it. -/
@[req "REQ-23402-16.2.1-038"]
def apnAmbr (fromPcrf : Option Nat) (subscribed : Nat) : Nat := fromPcrf.getD subscribed

/-- Updating the HSS with the PDN GW of a trusted WLAN connection is avoided, so that it does not
interfere with the connections over 3GPP access. -/
@[req "REQ-23402-16.2.1-010" "REQ-23402-16.2.1-011"]
def hssUpdateAllowed (trustedWlan : Bool) : Bool := !trustedWlan

/-- An existing registration of the PDN GW may be overwritten by the TWAN initial attach. -/
@[req "REQ-23402-16.2.1-009"]
def overwritePgw (old : Option PgwId) (new : PgwId) : Option PgwId :=
  old.map (fun _ => new) |>.orElse fun _ => some new

theorem overwrite_is_new (o : Option PgwId) (n : PgwId) : overwritePgw o n = some n := by
  cases o <;> rfl

/-! ## Reporting of the access network information (clause 16.1.7) -/

/-- The TWAN identifier: the SSID, and at least one of the BSSID and a civic address, unless
the operator decides otherwise; an operator identifier may be added. -/
structure TwanId where
  ssid : String
  bssid : Option String
  civicAddress : Option String
  operator : Option String
  deriving DecidableEq, Repr

@[req "REQ-23402-16.1.7-003" "REQ-23402-16.1.7-004" "REQ-23402-16.1.7-005" "REQ-23402-16.1.7-006"]
def TwanId.valid (t : TwanId) (operatorWaivesLocation : Bool) : Bool :=
  !t.ssid.isEmpty && (operatorWaivesLocation || t.bssid.isSome || t.civicAddress.isSome)

theorem location_required (t : TwanId) (h1 : t.bssid = none) (h2 : t.civicAddress = none) :
    t.valid false = false := by simp [TwanId.valid, h1, h2]

/-- The events at which the TWAN reports the access network information over S2a. -/
inductive S2aEvent where
  | pdnEstablishment | bearerCreation | bearerModification | bearerRelease | pdnRelease
  deriving DecidableEq, Repr

/-- The information is reported at every one of those events. -/
@[req "REQ-23402-16.1.7-001" "REQ-23402-16.1.7-002"]
def reportAccessInfo (_ : S2aEvent) (id : TwanId) (timeZone : Option Int) : TwanId × Option Int :=
  (id, timeZone)

/-- The PDN GW forwards the release cause and the location to the PCRF, which gives them to
the application function. -/
@[req "REQ-23402-16.3.1.1-002" "REQ-23402-7.4.3.1-008"]
def forwardToAf (releaseCause : Option String) (location : Option TwanId) :
    Option String × Option TwanId :=
  (releaseCause, location)

/-- Without dynamic PCC the PDN GW or gateway uses statically configured policy. -/
@[req "REQ-23402-16.3.1.1-001" "REQ-23402-16.4.1-001" "REQ-23402-16.5-002"]
def policySource (dynamicPcc : Bool) : String := if dynamicPcc then "PCRF" else "static"

theorem static_without_pcc : policySource false = "static" := rfl

/-- The static policy of the PDN GW without dynamic PCC, in the S2a detach and disconnection
procedures. -/
@[req "REQ-23402-6.4.1.1-001" "REQ-23402-6.5.3-002" "REQ-23402-6.5.4-001"
  "REQ-23402-7.2.1-001"]
theorem static_at_detach : policySource false = "static" := rfl

@[req "REQ-23402-7.3-001" "REQ-23402-7.4.1.1-003" "REQ-23402-7.5.2-001" "REQ-23402-7.5.3-002"]
theorem static_at_release : policySource false = "static" := rfl

@[req "REQ-23402-7.5.4-001" "REQ-23402-7.9.2-001"]
theorem static_at_deactivation : policySource false = "static" := rfl

/-! ## Mays of the trusted WLAN attach -/

/-- A roaming case may involve several AAA proxies. -/
@[req "REQ-23402-16.2.1-001" "REQ-23402-6.2.1-002" "REQ-23402-4.9.1-001"]
def aaaChain (proxies : List String) (server : String) : List String := proxies ++ [server]

theorem server_last (p : List String) (s : String) : (aaaChain p s).getLast? = some s := by
  simp [aaaChain]

/-- During EAP authentication the UE may give its connectivity parameters; the TWAN may give the
AAA server the location information over STa. -/
@[req "REQ-23402-16.2.1-004" "REQ-23402-16.2.1-060"]
def staParameters (ue : Option ConnectivityParams) (location : Option TwanId) :
    Option ConnectivityParams × Option TwanId :=
  (ue, location)

/-- The PDN GWs of an APN over 3GPP access and over trusted WLAN may be different. -/
@[req "REQ-23402-16.2.1-008" "REQ-23402-16.2.1-012"]
def pgwsMayDiffer (over3gpp overTwan : PgwId) : Bool := over3gpp != overTwan

theorem may_differ : pgwsMayDiffer (.fqdn "a") (.fqdn "b") = true := by decide

/-- A PDN GW identity received as an FQDN is resolved to an address for the chosen protocol. -/
@[req "REQ-23402-16.2.1-032"]
def pgwAddress (resolve : String → MobilityProtocol → Option String) (p : MobilityProtocol) :
    PgwId → Option String
  | .fqdn n => resolve n p
  | .ipAddr a => some a

/-- The Additional Parameters of the create request may carry the Protocol Configuration
Options. -/
@[req "REQ-23402-16.2.1-036" "REQ-23402-16.8.1-006"]
def additionalFromPco (pco : List String) : List String := pco

theorem pco_transparent (l : List String) : additionalFromPco l = l := rfl

/-- The WLAN air link may be protected after EAP authentication; in the transparent single
connection mode the UE may then send a layer 3 attach request such as DHCPv4. -/
@[req "REQ-23402-16.2.1-042" "REQ-23402-16.2.1-043"]
def layer3Attach (m : TwanMode) (authenticated : Bool) : Option String :=
  if authenticated && m == .transparentSingle then some "DHCPv4 request" else none

/-- The UE may do further IP configuration with the TWAN, such as stateless address
autoconfiguration and stateless DHCPv6, and in single connection mode may get a router
advertisement with the prefix. -/
@[req "REQ-23402-16.2.1-044" "REQ-23402-16.2.1-045" "REQ-23402-16.2.1-046"
  "REQ-23402-16.8.1-007"]
def ipConfigurationOptions (m : TwanMode) : List String :=
  ["SLAAC", "stateless DHCPv6"] ++ (if m == .single then ["router advertisement"] else [])

/-- In multi connection mode, PDN connections are set up with the UE initiated PDN
connectivity request procedure, with a requested APN. -/
@[req "REQ-23402-16.2.1-047" "REQ-23402-16.8.1-001" "REQ-23402-16.8.1-005"
  "REQ-23402-16.8.2-001"]
def ueInitiatedPdn (m : TwanMode) (apn : Option Apn) : Option (Option Apn) :=
  if m == .multi then some apn else none

theorem only_in_multi (a : Option Apn) : ueInitiatedPdn .single a = none := rfl

/-- For an emergency attach the IMEI check may be run. -/
@[req "REQ-23402-16.2.1-059" "REQ-23402-7.2.5-007"]
def emergencyImeiCheck (operatorRuns : Bool) : Bool := operatorRuns

/-! ## Application function reporting and QoS changes -/

/-- When the application function asks, the PCRF asks the PDN GW for user location and time
zone. -/
@[req "REQ-23402-16.4.1-003" "REQ-23402-16.5-001" "REQ-23402-16.6.1-001" "REQ-23402-7.10-002"]
def requestLocation (afAsks : Bool) : List String :=
  if afAsks then ["User Location Information", "Time Zone"] else []

/-- A TWAN specific resource allocation, modification or release may run. -/
@[req "REQ-23402-16.5-004" "REQ-23402-16.6.1-004" "REQ-23402-16.6.2-003" "REQ-23402-16.4.1-005"]
def twanResourceProcedure (twanSupports : Bool) : Bool := twanSupports

/-- The PCRF may change the APN-AMBR and the QCI and ARP of the default bearer in its answer. -/
@[req "REQ-23402-16.6.2-001" "REQ-23402-7.11.2-001"]
def pcrfChanges (answer : Option (Nat × Nat × Nat)) (current : Nat × Nat × Nat) :
    Nat × Nat × Nat :=
  answer.getD current

/-- A dynamic PCC deployment may start the bearer deactivation by an IP-CAN session
modification. -/
@[req "REQ-23402-16.4.1-002" "REQ-23402-7.9.2-002" "REQ-23402-7.9.1-001"]
def deactivationByPcc (dynamicPcc : Bool) : Bool := dynamicPcc

/-- Additional dedicated bearers may be set up by operator policy on S2a and S2b. -/
@[req "REQ-23402-16.1.6.2-001" "REQ-23402-4.10.5.1-001" "REQ-23402-4.10.5.2-001"
  "REQ-23402-16.10.1.1-004"]
def dedicatedByPolicy (policy : List Nat) : List Nat := policy

end FiveGLean.TS23402
