/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.S6bMessages

/-!
# TS 29.273 clauses 9.1 and 9.2: behaviour of the S6b nodes and S6b AVPs

The PDN GW, the 3GPP AAA Server and Proxy, the late-arriving request detection, the termination,
abort and re-authorization procedures, the application and AVP formats and the session handling.
-/

namespace FiveGLean.TS29273.S6b

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Sta FiveGLean.TS29273.Swx

/-! ## The reference point (clause 9.1.1) -/

/-- The uses of S6b beyond authentication and authorization. -/
inductive S6bUse where
  | mobilityAndQos
  | pgwReallocation
  | pcscfRestoration
  deriving DecidableEq, Repr

/-- S6b retrieves and updates mobility parameters including static QoS; with S2c it asks for a
PDN GW reallocation, and it asks for the P-CSCF restoration for WLAN. -/
def uses (s2c : Bool) : List S6bUse :=
  .mobilityAndQos :: .pcscfRestoration :: (if s2c then [.pgwReallocation] else [])

@[req "REQ-29273-9.1.1-001" "REQ-29273-9.1.1-002" "REQ-29273-9.1.1-003"]
theorem uses_listed : .mobilityAndQos ∈ uses false ∧ .pgwReallocation ∈ uses true ∧
    .pcscfRestoration ∈ uses false := by decide

/-! ## The PDN GW, DSMIPv6 (clause 9.1.2.1.2) -/

/-- The EAP payload of a DER: an EAP-Response/Identity built from IDi first, then the responses of
the UE. -/
inductive Ikev2Message where
  | authWithoutPayload (idi : String)
  | authWithEap (eap : List UInt8)
  | authWithAuth
  deriving DecidableEq, Repr

inductive PgwAction where
  | sendDerIdentity (identity : String)
  | sendDer (eap : List UInt8)
  | continueIkev2
  deriving DecidableEq, Repr

def pgwOnIkev2 : Ikev2Message → PgwAction
  | .authWithoutPayload i => .sendDerIdentity i
  | .authWithEap e => .sendDer e
  | .authWithAuth => .continueIkev2

/-- The PDN GW relays the identity and the EAP responses to the server, and goes on with IKEv2
after a successful authentication. -/
@[req "REQ-29273-9.1.2.1.2-001" "REQ-29273-9.1.2.1.2-002" "REQ-29273-9.1.2.1.2-003"]
theorem pgw_relays (i : String) (e : List UInt8) :
    pgwOnIkev2 (.authWithoutPayload i) = .sendDerIdentity i ∧
      pgwOnIkev2 (.authWithEap e) = .sendDer e := ⟨rfl, rfl⟩

/-- A DEA's payload goes to the UE in IKE_AUTH; after AUTH the PDN GW continues. -/
def pgwOnDea (d : DsmipDea) : Option (List UInt8) := d.eapPayload

@[req "REQ-29273-9.1.2.1.2-004" "REQ-29273-9.1.2.1.2-005"]
theorem pgw_payload_to_ue (d : DsmipData) : pgwOnDea (buildDsmipDea d) = d.eap ∧
    pgwOnIkev2 .authWithAuth = .continueIkev2 := ⟨rfl, rfl⟩

/-- Without the IPv6 Home Network Prefix in the IKE_AUTH request, the initial attach indicator
is set. -/
def initialAttachIndicator (prefixAssigned : Bool) : Bool := !prefixAssigned

/-- An IP version is accepted when the downloaded APN configuration allows it: 0 IPv4, 1 IPv6,
2 IPv4v6. -/
def acceptsVersion (allowed version : Nat) : Bool := allowed == 2 || allowed == version

@[req "REQ-29273-9.1.2.1.2-006" "REQ-29273-9.1.2.1.2-007"]
theorem attach_indicator_and_versions : initialAttachIndicator false = true ∧
    initialAttachIndicator true = false ∧ acceptsVersion 2 0 = true ∧
    acceptsVersion 1 0 = false := by decide

/-- A relocation to an FQDN is resolved, a trace information starts a session, and an
unavailable server is replaced; a redirect back to the old server ends everything and re-sends
with the failure indication. -/
@[req "REQ-29273-9.1.2.1.2-008" "REQ-29273-9.1.2.1.2-009"
  "REQ-29273-9.1.2.1.2-010" "REQ-29273-9.1.2.1.2-011"]
theorem pgw_failover (resolve : String → String) (f : String) (u : Bool) :
    pgwAddress resolve (.fqdn f) = resolve f ∧ traceSession true true = true ∧
      Swm.failover true .success ≠ Swm.failover true .redirect ∧
      (u = true → (buildDsmipDer ⟨"", [], "", true, "", [], none, none, none, false, none, u,
        false, none⟩).aaaFailure = true) := by
  refine ⟨rfl, rfl, by decide, fun h => h⟩

/-! ## The 3GPP AAA Server, DSMIPv6 (clause 9.1.2.1.3) -/

/-- The result of a successful authentication, or success with relocation. -/
def serverResult (differentPgw relocate differentServer : Bool) : Result :=
  if differentServer then .redirect
  else if differentPgw || relocate then .successRelocateHa
  else .success

/-- Success returns the authentication information; a wildcard authorized APN is returned in the
Service-Selection of the APN configuration with the mobility features. -/
def apnsReturned (requested : String) (wildcard : Bool) : String := if wildcard then "*" else requested

@[req "REQ-29273-9.1.2.1.3-001" "REQ-29273-9.1.2.1.3-002"
  "REQ-29273-9.1.2.1.3-003" "REQ-29273-9.1.2.1.3-004"]
theorem success_and_wildcard (a : String) : serverResult false false false = .success ∧
    apnsReturned a true = "*" ∧ apnsReturned a false = a := ⟨rfl, rfl, rfl⟩

/-- A user served by another PDN GW, or a closer one selected at the initial attach, gives
DIAMETER_SUCCESS_RELOCATE_HA with the new identity. -/
def closerPgwAllowed (careOfAddress initialAttach : Bool) : Bool := careOfAddress && initialAttach

@[req "REQ-29273-9.1.2.1.3-005" "REQ-29273-9.1.2.1.3-006" "REQ-29273-9.1.2.1.3-007"]
theorem relocation_cases : serverResult true false false = .successRelocateHa ∧
    closerPgwAllowed true true = true ∧ closerPgwAllowed true false = false ∧
    serverResult false (closerPgwAllowed true true) false = .successRelocateHa :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A user served by another server is redirected to it, a lost server is notified on SWx, and
the method is EAP-AKA. -/
@[req "REQ-29273-9.1.2.1.3-008" "REQ-29273-9.1.2.1.3-009" "REQ-29273-9.1.2.1.3-010"]
theorem redirect_failure (p g : Bool) : serverResult p g true = .redirect ∧
    swxFailureIndication true true = true ∧ Swa.methodFor none = .aka := ⟨rfl, rfl, rfl⟩

/-- Exceptions are DIAMETER_UNABLE_TO_COMPLY. -/
@[req "REQ-29273-9.1.2.1.3-011"]
theorem s6b_exception : akaResult true true = .unableToComply := rfl

/-- The trust relationship marked over STa, SWa or SWm, when one is known. -/
def trustFromMarks (marked : List (String × Bool)) (identity : String) : Option Bool :=
  marked.lookup identity

/-- The server decides trust from the identity and what was marked during access
authentication; it omits AN-Trusted when it cannot. -/
@[req "REQ-29273-9.1.2.1.3-012" "REQ-29273-9.1.2.1.3-013" "REQ-29273-9.1.2.1.3-014"]
theorem an_trusted_optional (m : List (String × Bool)) (i : String) (h : m.lookup i = none) :
    trustFromMarks m i = none := by
  simpa [trustFromMarks] using h

/-- For trusted access the BBF access is determined from the UE local IP address; else it is
ignored. -/
def bbfAccess (trusted : Bool) (localIp : String) (bbfAddresses : List String) : Bool :=
  trusted && Swm.bbfFromLocalIp localIp bbfAddresses

@[req "REQ-29273-9.1.2.1.3-015" "REQ-29273-9.1.2.1.3-016" "REQ-29273-9.1.2.1.3-017"]
theorem bbf_only_trusted (ip : String) (l : List String) : bbfAccess false ip l = false ∧
    bbfAccess true ip [ip] = true ∧ reflectiveQos (some 0) = true := by
  refine ⟨rfl, ?_, rfl⟩
  simp [bbfAccess, Swm.bbfFromLocalIp]

/-! ## The 3GPP AAA Proxy -/

/-- The proxy records the state and may select a closer PDN GW for a visiting PDN GW. -/
def proxyRelocates (careOfAddress pgwVisited initialAttach : Bool) : Bool :=
  careOfAddress && pgwVisited && initialAttach

@[req "REQ-29273-9.1.2.1.4-001" "REQ-29273-9.1.2.1.4-002"
  "REQ-29273-9.1.2.1.4-003" "REQ-29273-9.1.2.1.4-004"]
theorem proxy_dsmip (s : ProxyState) (sid : Nat) :
    (s.record sid "authenticated" .success).lookup sid = some "authenticated" ∧
      proxyRelocates true true true = true ∧ proxyRelocates true false true = false ∧
      Result.successRelocateHa.code = 2009 :=
  ⟨record_lookup s sid "authenticated", rfl, rfl, rfl⟩

/-! ## The PDN GW, PMIPv6 and GTPv2 (clause 9.1.2.2.2) -/

/-- The server the PDN GW addresses: the one given by the access network, else any. -/
def addressedServer (assigned : Option (String × String)) (fallback : String × String) :
    String × String := assigned.getD fallback

/-- A PBU or Create Session Request establishing a connection triggers an authorization request
to the server given with the request, with the APN. -/
@[req "REQ-29273-9.1.2.2.2-001" "REQ-29273-9.1.2.2.2-002"
  "REQ-29273-9.1.2.2.2-003" "REQ-29273-9.1.2.2.2-004"]
theorem aar_to_given_server (s d : String × String) (c : AuthContext) :
    addressedServer (some s) d = s ∧ addressedServer none d = d ∧ (buildAar c).apn = c.apn :=
  ⟨rfl, rfl, rfl⟩

/-- The emergency indication is set for emergency connections, the PDN GW identity and PLMN only
in the initial request. -/
@[req "REQ-29273-9.1.2.2.2-005" "REQ-29273-9.1.2.2.2-006" "REQ-29273-9.1.2.2.2-007"]
theorem emergency_and_initial (c : AuthContext) (h : c.initial = false)
    (he : c.emergency = false) : (buildAar c).pgwIdentity = none ∧ (buildAar c).plmn = none ∧
      (buildAar c).emergencyIndication = false := by
  simp [buildAar, h, he]

/-- Success lets the PDN GW connect the user. -/
def connects (r : Result) : Bool := r == .success

/-- What the PDN GW does with a Trace-Info of the answer. -/
inductive TraceEffect where
  | start
  | stop (reference : String)
  | ignore
  deriving DecidableEq, Repr

def traceEffect (gtp : Bool) (info : Option (String ⊕ String)) : TraceEffect :=
  match gtp, info with
  | true, _ => .ignore
  | false, some (.inl _) => .start
  | false, some (.inr r) => .stop r
  | false, none => .ignore

/-- With PMIPv6 a Trace-Data starts a trace and a Trace-Reference stops one; with GTPv2 the
information is ignored. -/
@[req "REQ-29273-9.1.2.2.2-008" "REQ-29273-9.1.2.2.2-009" "REQ-29273-9.1.2.2.2-010"]
theorem trace_effects (d r : String) (i : Option (String ⊕ String)) :
    traceEffect false (some (.inl d)) = .start ∧ traceEffect false (some (.inr r)) = .stop r ∧
      traceEffect true i = .ignore := ⟨rfl, rfl, rfl⟩

/-! ## The 3GPP AAA Server, authorization (clause 9.1.2.2.3) -/

/-- What the server finds about the user of an authorization request. -/
structure ServerView where
  profileAvailable : Bool
  activeAccessSession : Bool
  authorisedApns : List String
  wildcard : Bool
  emergency : Bool
  deriving DecidableEq, Repr

/-- The APN is authorized when listed, through the wildcard, or for an emergency request. -/
def apnAuthorised (v : ServerView) (apn : String) : Bool :=
  v.authorisedApns.contains apn || v.wildcard || v.emergency

def authorisationResult (v : ServerView) (apn : String) : Result :=
  if !v.activeAccessSession then .authorizationRejected
  else if apnAuthorised v apn then .success else .authorizationRejected

/-- Without an active access authorization session the request is rejected. -/
@[req "REQ-29273-9.1.2.2.3-001" "REQ-29273-9.1.2.2.3-002" "REQ-29273-9.1.2.2.3-003"]
theorem no_session_rejected (v : ServerView) (a : String) (h : v.activeAccessSession = false) :
    authorisationResult v a = .authorizationRejected := by
  simp [authorisationResult, h]

/-- An authorized APN or an emergency request gives success, an unauthorized one rejection. -/
@[req "REQ-29273-9.1.2.2.3-004" "REQ-29273-9.1.2.2.3-005"
  "REQ-29273-9.1.2.2.3-006" "REQ-29273-9.1.2.2.3-007"]
theorem authorisation_by_apn (v : ServerView) (a : String) (h : v.activeAccessSession = true) :
    (apnAuthorised v a = true → authorisationResult v a = .success) ∧
      (apnAuthorised v a = false → authorisationResult v a = .authorizationRejected) := by
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> simp [authorisationResult, h, h']

/-- The HSS is updated with the PDN GW of the APN, unless the request is for emergency; for an
emergency request the identity is stored by policy for a non-roaming authenticated user. -/
def hssUpdates (emergency policyStatic roaming authenticated : Bool) : List String :=
  if !emergency then ["pgwForApn"]
  else if policyStatic && !roaming && authenticated then ["emergencyPgw"] else []

@[req "REQ-29273-9.1.2.2.3-008" "REQ-29273-9.1.2.2.3-009"]
theorem hss_updates (s r a : Bool) : hssUpdates false s r a = ["pgwForApn"] ∧
    hssUpdates true true false true = ["emergencyPgw"] ∧ hssUpdates true s true a = [] := by
  refine ⟨rfl, rfl, ?_⟩
  cases s <;> cases a <;> rfl

/-- The answer when the server has no profile: it asks the HSS for the server serving the user;
a different one redirects, an unknown user is reported and a profile is deleted and the
authorization rejected. -/
inductive ProfileFetch where
  | otherServer (name : String)
  | userUnknown
  | profile
  deriving DecidableEq, Repr

def withoutProfile : ProfileFetch → RedirectAnswer × Bool
  | .otherServer s => (redirectAnswer s, false)
  | .userUnknown => (⟨.userUnknown, []⟩, false)
  | .profile => (⟨.authorizationRejected, []⟩, true)

@[req "REQ-29273-9.1.2.2.3-010" "REQ-29273-9.1.2.2.3-011"
  "REQ-29273-9.1.2.2.3-012" "REQ-29273-9.1.2.2.3-013"]
theorem without_profile (s : String) : (withoutProfile (.otherServer s)).1.redirectHosts =
    ["aaa://" ++ s] ∧ (withoutProfile .userUnknown).1.result = .userUnknown := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.2.3-014" "REQ-29273-9.1.2.2.3-015"]
theorem profile_deleted_and_rejected : (withoutProfile .profile).1.result = .authorizationRejected
    ∧ (withoutProfile .profile).2 = true := ⟨rfl, rfl⟩

/-! ### Late arriving requests (TS 29.274 clauses 13.2 and 13.3) -/

/-- An existing session context. -/
structure ExistingSession where
  pgw : String
  timestamp : Option Nat
  deriving DecidableEq, Repr

/-- A new request is more recent when either side has no timestamp, or when it is later. -/
def moreRecent (old new : Option Nat) : Bool :=
  match old, new with
  | some o, some n => o < n
  | _, _ => true

/-- The result of a request colliding with a session of the same UE and APN but another PDN
GW. -/
def collisionResult (e : ExistingSession) (pgw : String) (ts : Option Nat) : Result :=
  if pgw == e.pgw then .success
  else if moreRecent e.timestamp ts then .success else .lateOverlapping

/-- A colliding request is accepted only when it has a more recent Origination Time Stamp; with
none for one of the sessions it counts as more recent. -/
@[req "REQ-29273-9.1.2.2.3-016" "REQ-29273-9.1.2.2.3-017" "REQ-29273-9.1.2.2.3-018"]
theorem late_request_rejected (e : ExistingSession) (p : String) (o n : Nat)
    (hp : p ≠ e.pgw) (ho : e.timestamp = some o) (h : n ≤ o) :
    collisionResult e p (some n) = .lateOverlapping ∧ moreRecent none (some n) = true ∧
      moreRecent (some o) none = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [collisionResult, moreRecent, hp, ho, Nat.not_lt.mpr h]

/-- A request has timed out when the time since its origination exceeds the maximum wait. -/
def timedOut (now origination maxWait : Nat) : Bool := origination + maxWait < now

def waitResult (now : Nat) (origination maxWait : Option Nat) : Result :=
  match origination, maxWait with
  | some o, some w => if timedOut now o w then .timedOutRequest else .success
  | _, _ => .success

/-- A request known to have timed out is rejected, also when checked again after the HSS. -/
@[req "REQ-29273-9.1.2.2.3-019" "REQ-29273-9.1.2.2.3-020" "REQ-29273-9.1.2.2.3-021"]
theorem timed_out_rejected (now o w : Nat) (h : o + w < now) :
    waitResult now (some o) (some w) = .timedOutRequest := by
  simp [waitResult, timedOut, h]

@[req "REQ-29273-9.1.2.2.4-001" "REQ-29273-9.1.2.2.4-002" "REQ-29273-9.1.2.2.4-003"]
theorem proxy_authorisation (s : ProxyState) (sid : Nat) (m r : Nat) :
    (s.record sid "authorized" .success).lookup sid = some "authorized" ∧ Swm.limitQos m r ≤ m :=
  ⟨record_lookup s sid "authorized", Nat.min_le_right r m⟩

/-! ## Session termination (clauses 9.1.2.3.2 to 9.1.2.3.4) -/

/-- The PDN GW terminates the session when the PDN connection is disconnected or handed over, and
on success releases its resources. -/
def pgwTerminates (disconnected handedOver : Bool) : Bool := disconnected || handedOver

@[req "REQ-29273-9.1.2.3.2-001" "REQ-29273-9.1.2.3.2-002"]
theorem pgw_terminates : pgwTerminates true false = true ∧ pgwTerminates false true = true ∧
    releasesOnResult .success = true := ⟨rfl, rfl, rfl⟩

/-- The server releases an existing session of the user; an unknown session or another user's
session is answered with DIAMETER_UNKNOWN_SESSION_ID. -/
@[req "REQ-29273-9.1.2.3.3-001" "REQ-29273-9.1.2.3.3-002" "REQ-29273-9.1.2.3.3-003"]
theorem str_server (l : List SessionKey) (sid : Nat) (u : String) :
    (l.any (fun s => s.sessionId == sid && s.user == u) = true →
      (strAnswer l sid u true).1 = .success) ∧
    (l.any (fun s => s.sessionId == sid && s.user == u) = false →
      (strAnswer l sid u true).1 = .unknownSessionId) := by
  refine ⟨fun h => by simp [strAnswer, h], fun h => by simp [strAnswer, h]⟩

/-- The proxy routes the STR and the STA and releases the resources. -/
@[req "REQ-29273-9.1.2.3.4-001" "REQ-29273-9.1.2.3.4-002" "REQ-29273-9.1.2.3.4-003"]
theorem str_proxy (s : ProxyState) (sid : Nat) (a : Node) (h : a ≠ .aaaServer) :
    proxyRoute a a = .aaaServer ∧ proxyRoute .aaaServer a = a ∧
      (s.release sid .success).lookup sid = none :=
  ⟨route_to_server a h, route_to_access a, release_success s sid⟩

/-! ## Detach (clause 9.1.2.4) -/

/-- What the PDN GW does on an ASR. -/
structure AsrEffect where
  result : Result
  releaseSession : Bool
  terminatePdn : Bool
  sendStr : Bool
  deriving DecidableEq, Repr

def pgwOnAsr (known dsmip terminationOk needsStr : Bool) : AsrEffect :=
  if !known then ⟨.unknownSessionId, false, false, false⟩
  else if !terminationOk then ⟨.unableToComply, false, false, false⟩
  else ⟨.success, true, dsmip, needsStr⟩

/-- An unknown session is answered with DIAMETER_UNKNOWN_SESSION_ID; PMIPv6, GTPv2 and MIPv4 keep
the PDN connection, DSMIPv6 terminates it. -/
@[req "REQ-29273-9.1.2.4.2-001" "REQ-29273-9.1.2.4.2-002"
  "REQ-29273-9.1.2.4.2-003" "REQ-29273-9.1.2.4.2-004"]
theorem pgw_asr (s : Bool) : (pgwOnAsr false true true s).result = .unknownSessionId ∧
    (pgwOnAsr true false true s).terminatePdn = false ∧
    (pgwOnAsr true true true s).terminatePdn = true ∧
    (pgwOnAsr true true true s).result = .success := by
  cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A failed termination gives DIAMETER_UNABLE_TO_COMPLY, and a required STR has the cause
ADMINISTRATIVE. -/
@[req "REQ-29273-9.1.2.4.2-005" "REQ-29273-9.1.2.4.2-006" "REQ-29273-9.1.2.4.2-007"]
theorem pgw_asr_failure (d n : Bool) : (pgwOnAsr true d false n).result = .unableToComply ∧
    (pgwOnAsr true d true true).sendStr = true ∧ terminationAdministrative = 4 := ⟨rfl, rfl, rfl⟩

/-- A separate abort per active PDN connection. -/
def abortRequests (connections : List (String × String)) : List String := connections.map (·.2)

/-- What the server does with the context on the answer. -/
def releasesContext (r : Result) : Bool := r == .success || r == .unknownSessionId

@[req "REQ-29273-9.1.2.4.3-001" "REQ-29273-9.1.2.4.3-002"
  "REQ-29273-9.1.2.4.3-003" "REQ-29273-9.1.2.4.3-004"]
theorem server_context (l : List (String × String)) :
    (abortRequests l).length = l.length ∧ releasesContext .success = true ∧
      releasesContext .unableToComply = false ∧ releasesContext .unknownSessionId = true := by
  refine ⟨by simp [abortRequests], rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.4.3-005"]
theorem str_answered : (strAnswer [⟨1, "u", none⟩] 1 "u" true).1 = .success := by decide

/-- The proxy routes the ASR and ASA, overrides Auth-Session-State when it needs an STR and then
absorbs it, and routes STR and STA. -/
@[req "REQ-29273-9.1.2.4.4-001" "REQ-29273-9.1.2.4.4-002"
  "REQ-29273-9.1.2.4.4-003" "REQ-29273-9.1.2.4.4-004"]
theorem proxy_abort (s : Option Nat) (h : proxyAsrState true s ≠ s) (a : Node) :
    strExpected s = false ∧ (proxyOnStr true).forwarded = false ∧
      proxyRoute .aaaServer a = a :=
  ⟨(proxy_override_iff true s h).2, proxy_str_overridden.1, route_to_access a⟩

@[req "REQ-29273-9.1.2.4.4-005" "REQ-29273-9.1.2.4.4-006"
  "REQ-29273-9.1.2.4.4-007" "REQ-29273-9.1.2.4.4-008"]
theorem proxy_abort_routes (s : ProxyState) (sid : Nat) (a : Node) (h : a ≠ .aaaServer) :
    (proxyOnStr false).forwarded = true ∧ proxyRoute a a = .aaaServer ∧
      (s.release sid .success).lookup sid = none :=
  ⟨rfl, route_to_server a h, release_success s sid⟩

/-! ## Re-authorization (clause 9.1.2.5.2) -/

/-- The sessions a re-authorization is sent for: all active ones, only the IMS APN for P-CSCF
restoration. -/
def rarTargets (restoration : Bool) (sessions : List (Nat × String)) : List (Nat × String) :=
  if restoration then sessions.filter (·.2 == "ims") else sessions

/-- The procedure is in two steps, RAR and then the authorization request, for every active
session. -/
@[req "REQ-29273-9.1.2.5.2-001" "REQ-29273-9.1.2.5.2-002"]
theorem rar_targets (s : List (Nat × String)) : rarTargets false s = s ∧
    ∀ x ∈ rarTargets true s, x.2 = "ims" := by
  refine ⟨rfl, fun x hx => ?_⟩
  simp only [rarTargets, ite_true, List.mem_filter, beq_iff_eq] at hx
  exact hx.2

/-- What the PDN GW does on a RAR. -/
inductive RarHandling where
  | error (r : Result)
  | authorisation (mandatoryOnly : Bool)
  | terminateBasicRestoration
  | dsmipAuthorisation (mandatoryOnly : Bool)
  deriving DecidableEq, Repr

def pgwOnRar (authorizeAndAuthenticate dsmip trustUpdate restorationExtended
    restorationBasic : Bool) : RarHandling :=
  if authorizeAndAuthenticate then .error .invalidAvpValue
  else if restorationBasic then .terminateBasicRestoration
  else if dsmip then .dsmipAuthorisation trustUpdate
  else .authorisation restorationExtended

/-- A request to authorize and authenticate is an invalid value; PMIPv6 and GTPv2 authorize,
the basic P-CSCF restoration terminates the session and the extended one may send only the
mandatory AVPs. -/
@[req "REQ-29273-9.1.2.5.2-003" "REQ-29273-9.1.2.5.2-004"
  "REQ-29273-9.1.2.5.2-005" "REQ-29273-9.1.2.5.2-006"]
theorem pgw_rar_checks (d t e b : Bool) : pgwOnRar true d t e b = .error .invalidAvpValue ∧
    pgwOnRar false false false false false = .authorisation false ∧
    pgwOnRar false false false true false = .authorisation true := by
  cases d <;> cases t <;> cases e <;> cases b <;> exact ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.2-007" "REQ-29273-9.1.2.5.2-008"
  "REQ-29273-9.1.2.5.2-009" "REQ-29273-9.1.2.5.2-010"]
theorem pgw_rar_dsmip (d t e : Bool) : pgwOnRar false d t e true = .terminateBasicRestoration ∧
    pgwOnRar false true t e false = .dsmipAuthorisation t ∧
    Result.invalidAvpValue.code = 5004 := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

/-- The server's answer to the authorization request after a RAR. -/
def reauthResult (trustOnly restorationTrigger allowed : Bool) : Result × Bool :=
  if trustOnly || restorationTrigger then (.success, true)
  else if allowed then (.success, false) else (.authorizationRejected, false)

/-- A trust only or restoration only request is answered with success and only the mandatory
AVPs; otherwise the checks decide. -/
@[req "REQ-29273-9.1.2.5.2-011" "REQ-29273-9.1.2.5.2-012"
  "REQ-29273-9.1.2.5.2-013" "REQ-29273-9.1.2.5.2-014"]
theorem reauth_results (a : Bool) : reauthResult true false a = (.success, true) ∧
    reauthResult false true a = (.success, true) ∧
    reauthResult false false false = (.authorizationRejected, false) := ⟨rfl, rfl, rfl⟩

/-- What the PDN GW keeps after a re-authorization. -/
def pgwUpdate (stored received : List String) (trustOnly restorationOnly hasData : Bool) :
    List String :=
  if trustOnly || (restorationOnly && !hasData) then stored else received

/-- Success overwrites the stored data with the received one; only-trust and restoration keep
it, unless data are present. -/
@[req "REQ-29273-9.1.2.5.2-015" "REQ-29273-9.1.2.5.2-016"
  "REQ-29273-9.1.2.5.2-018" "REQ-29273-9.1.2.5.2-019"]
theorem pgw_update (s r : List String) : reauthResult false false true = (.success, false) ∧
    pgwUpdate s r false false false = r ∧ pgwUpdate s r true false false = s ∧
    pgwUpdate s r false true false = s ∧ pgwUpdate s r false true true = r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A session is terminated when the subscriber is no longer authorized for the APN. -/
@[req "REQ-29273-9.1.2.5.2-017"]
theorem unauthorised_terminated (a : List String) (c : PdnConnection) (he : c.emergency = false)
    (hn : c.apn ∉ a) : c ∈ releasedOnSuccess a [c] := (pgw_change_and_release a c he hn).2

/-- The trace rules of the authorization apply to the re-authorization. -/
@[req "REQ-29273-9.1.2.5.2-020" "REQ-29273-9.1.2.5.2-021" "REQ-29273-9.1.2.5.2-022"]
theorem reauth_trace_effects (d r : String) (i : Option (String ⊕ String)) :
    traceEffect false (some (.inl d)) = .start ∧ traceEffect false (some (.inr r)) = .stop r ∧
      traceEffect true i = .ignore := trace_effects d r i

/-! ## MIPv4 (clauses 9.1.2.6.2 to 9.1.2.6.4) -/

/-- On an RRQ the PDN GW asks for authorization with the APN of the RRQ. -/
@[req "REQ-29273-9.1.2.6.2-001" "REQ-29273-9.1.2.6.2-002" "REQ-29273-9.1.2.6.2-003"]
theorem mip4_rrq (c : Mip4Context) : (buildMip4Request c).apn = c.apnFromRrq ∧
    (buildMip4Request c).userName = c.identity ∧
    (buildMip4Request c).authRequestType = 2 := ⟨rfl, rfl, rfl⟩

/-- On success the PDN GW verifies the MN-HA authentication extension with the key, and then
connects the user and sends the RRP. -/
def pgwOnMip4Success (r : Result) (aeValid : Bool) : Bool := r == .success && aeValid

@[req "REQ-29273-9.1.2.6.2-004" "REQ-29273-9.1.2.6.2-005" "REQ-29273-9.1.2.6.2-006"]
theorem mip4_verified (c : Mip4Context) (h : c.hasKeyForSpi = false) :
    (buildMip4Request c).mnHaSpi = some c.spi ∧ pgwOnMip4Success .success true = true ∧
      pgwOnMip4Success .success false = false :=
  ⟨(mip4_spi c).mpr h, rfl, rfl⟩

/-! The server updates the PDN GW of the APN, or of the default APN (`apnForUpdate`). -/

@[req "REQ-29273-9.1.2.6.3-001" "REQ-29273-9.1.2.6.3-002"
  "REQ-29273-9.1.2.6.3-003" "REQ-29273-9.1.2.6.3-004"]
theorem mip4_apn_update (d : String) (v : ServerView) (a : String)
    (h : v.activeAccessSession = false) : apnForUpdate none d = d ∧
      apnForUpdate (some a) d = a ∧ authorisationResult v a = .authorizationRejected :=
  ⟨rfl, rfl, no_session_rejected v a h⟩

/-- An authorized APN, or the default one when none was asked, is returned; a matching SPI gives
the session key, an unknown one or an unauthorized APN a rejection. -/
@[req "REQ-29273-9.1.2.6.3-005" "REQ-29273-9.1.2.6.3-006"
  "REQ-29273-9.1.2.6.3-007" "REQ-29273-9.1.2.6.3-008"]
theorem mip4_spi_results (d : Mip4Data) (s : Nat) (hr : d.redirect = none)
    (ha : d.authorised = true) (hs : d.spiRequested = some s) (hn : d.keys.lookup s = none)
    (def_ : String) : mip4Result d = .authorizationRejected ∧ apnForUpdate none def_ = def_ := by
  refine ⟨?_, rfl⟩
  simp [mip4Result, hr, ha, hs, hn]

/-- An unauthorized APN is rejected, and without a profile the HSS answers as for PMIPv6. -/
@[req "REQ-29273-9.1.2.6.3-009" "REQ-29273-9.1.2.6.3-010"
  "REQ-29273-9.1.2.6.3-011" "REQ-29273-9.1.2.6.3-012"]
theorem mip4_unauthorised (d : Mip4Data) (h : d.authorised = false) (hr : d.redirect = none) :
    mip4Result d = .authorizationRejected ∧
      (withoutProfile .userUnknown).1.result = .userUnknown := by
  refine ⟨?_, rfl⟩
  simp [mip4Result, h, hr]

@[req "REQ-29273-9.1.2.6.3-013" "REQ-29273-9.1.2.6.3-014"]
theorem mip4_profile_deleted : (withoutProfile .profile).1.result = .authorizationRejected ∧
    (withoutProfile .profile).2 = true := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.6.4-001" "REQ-29273-9.1.2.6.4-002" "REQ-29273-9.1.2.6.4-003"]
theorem mip4_proxy (s : ProxyState) (sid : Nat) (m r : Nat) :
    (s.record sid "authorized" .success).lookup sid = some "authorized" ∧ Swm.limitQos m r ≤ m :=
  proxy_authorisation s sid m r

/-! ## Commands (clause 9.2.2.6) -/

def rarHeader : Header := ⟨.rar, true, .aaaServer, .pgw⟩

/-- The RAR is command 258 with the R bit, from the server or proxy to the PDN GW. -/
@[req "REQ-29273-9.2.2.6.1-001" "REQ-29273-9.2.2.6.1-002"]
theorem rar_command : rarHeader.cmd.code = 258 ∧ rarHeader.request = true ∧
    rarHeader.receiver = .pgw := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.2.2.6.2-001" "REQ-29273-9.2.2.6.2-002"]
theorem raa_command : rarHeader.answer.cmd.code = 258 ∧ rarHeader.answer.request = false ∧
    rarHeader.answer.sender = .pgw := ⟨rfl, rfl, rfl⟩

/-! ## AVPs (clause 9.2.3) -/

/-- The AVPs of S6b share the bit numbering of STa. -/
@[req "REQ-29273-9.2.3.0-001" "REQ-29273-9.2.3.0-002"]
theorem s6b_bit_zero (m : Nat) : hasBit m 0 = (m &&& 0x00000001 == 1) := bit_zero m

def s6bAvpCodes : List (String × Nat) :=
  [("MIP6-Agent-Info", 486), ("MIP6-Feature-Vector", 124), ("Visited-Network-Identifier", 600),
    ("RAR-Flags", 1522), ("QoS-Capability", 578), ("QoS-Resources", 508), ("Trace-Info", 1505),
    ("Service-Selection", 493), ("Trust-Relationship-Update", 1515),
    ("AAA-Failure-Indication", 1518), ("DER-S6b-Flags", 1523)]

/-- The vendor identifier of 3GPP. -/
def vendor3gpp : Nat := 10415

/-- Three decimal digits, with leading zeros. -/
def threeDigits (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (3 - s.length) '0') ++ s

/-- The Visited-Network-Identifier of an MNC and an MCC. -/
def visitedNetworkIdentifier (mnc mcc : Nat) : String :=
  "mnc" ++ threeDigits mnc ++ ".mcc" ++ threeDigits mcc ++ ".3gppnetwork.org"

@[req "REQ-29273-9.2.3.1.1-001"]
theorem s6b_codes_distinct : (s6bAvpCodes.map (·.2)).Nodup := by decide

/-- The vendor identifier is 10415, and a two digit MNC gets a leading zero. -/
@[req "REQ-29273-9.2.3.1.2-001" "REQ-29273-9.2.3.1.2-002" "REQ-29273-9.2.3.1.2-003"]
theorem visited_network_format : vendor3gpp = 10415 ∧
    visitedNetworkIdentifier 15 234 = "mnc015.mcc234.3gppnetwork.org" := by
  refine ⟨rfl, by decide⟩

def RarFlags.encode (f : RarFlags) : Nat :=
  bitMask (([(f.trustRelationshipUpdate, 0), (f.pcscfRestoration, 1)].filter (·.1)).map (·.2))

def RarFlags.decode (m : Nat) : RarFlags := ⟨hasBit m 0, hasBit m 1⟩

/-- RAR-Flags: bit 0 asks only for the trust relationship, bit 1 for the P-CSCF restoration. -/
@[req "REQ-29273-9.2.3.1.5-001" "REQ-29273-9.2.3.1.5-002"
  "REQ-29273-9.2.3.1.5-003" "REQ-29273-9.2.3.1.5-004"]
theorem rarFlags_round_trip (f : RarFlags) : RarFlags.decode f.encode = f ∧
    RarFlags.encode { pcscfRestoration := true } = 2 := by
  obtain ⟨a, b⟩ := f
  cases a <;> cases b <;> decide

/-- The AVPs of PMIPv6 and GTPv2 mode. -/
def s6bPmipAvpCodes : List (String × Nat) :=
  [("MIP6-Agent-Info", 486), ("MIP6-Feature-Vector", 124), ("Origination-Time-Stamp", 1536),
    ("Maximum-Wait-Time", 1537), ("Emergency-Services", 1538)]

@[req "REQ-29273-9.2.3.2.1-001"]
theorem pmip_codes_distinct : (s6bPmipAvpCodes.map (·.2)).Nodup := by decide

/-- The PDN GW identifies itself with an IP address when one serves every access and protocol,
and otherwise with its FQDN; a known FQDN is used by the MAG, FA, server and HSS. -/
def agentIdentity (singleAddress : Option String) (fqdn : String) : Swm.PgwId :=
  match singleAddress with
  | some a => .address a
  | none => .fqdn fqdn

def knownIdentity (fqdn : Option String) (address : String) : Swm.PgwId :=
  match fqdn with
  | some f => .fqdn f
  | none => .address address

@[req "REQ-29273-9.2.3.2.2-001" "REQ-29273-9.2.3.2.2-002" "REQ-29273-9.2.3.2.2-003"]
theorem agent_identity (a f : String) : agentIdentity (some a) f = .address a ∧
    agentIdentity none f = .fqdn f ∧ knownIdentity (some f) a = .fqdn f := ⟨rfl, rfl, rfl⟩

/-- The capabilities of the NAS in a request, and the supported ones in an answer. -/
def answerCapabilities (indicated supported : Mip6Flags) : Mip6Flags :=
  { integrated := indicated.integrated && supported.integrated
    pmip6 := indicated.pmip6 && supported.pmip6
    assignLocalIp := indicated.assignLocalIp && supported.assignLocalIp
    mip4 := indicated.mip4 && supported.mip4
    optimizedIdle := indicated.optimizedIdle && supported.optimizedIdle
    gtpv2 := indicated.gtpv2 && supported.gtpv2 }

/-- The answer never authorizes a capability the NAS did not indicate. -/
@[req "REQ-29273-9.2.3.2.3-001" "REQ-29273-9.2.3.2.3-002"]
theorem capabilities_subset (i s : Mip6Flags)
    (h : (answerCapabilities i s).pmip6 = true) : i.pmip6 = true ∧ s.pmip6 = true := by
  simpa [answerCapabilities] using h

/-- Milliseconds since 1 January 1900 UTC, from milliseconds since 1970. -/
def originationStamp (unixMillis : Nat) : Nat := unixMillis + 2208988800 * 1000

@[req "REQ-29273-9.2.3.2.6-001"]
theorem stamp_epoch : originationStamp 0 = 2208988800000 := rfl

def s6bFeatureListId : Nat := 1

@[req "REQ-29273-9.2.3.4-001"]
theorem s6b_feature_list : s6bFeatureListId = 1 := rfl

/-- Feature bit 0: P-CSCF restoration for WLAN. A PDN GW which did not announce it gets no RAR
for it. -/
def restorationRarAllowed (featureMask : Nat) : Bool := hasBit featureMask 0

@[req "REQ-29273-9.2.3.5-001" "REQ-29273-9.2.3.5-002" "REQ-29273-9.2.3.5-003"]
theorem no_feature_no_restoration : restorationRarAllowed 0 = false ∧
    restorationRarAllowed 1 = true := by decide

/-- The AVPs of MIPv4 mode. -/
def s6bMip4AvpCodes : List (String × Nat) :=
  [("MIP6-Agent-Info", 486), ("MIP6-Feature-Vector", 124), ("QoS-Capability", 578),
    ("QoS-Resources", 508), ("MIP-MN-HA-SPI", 491), ("MIP-Session-Key", 343),
    ("Service-Selection", 493)]

@[req "REQ-29273-9.2.3.6.1-001"]
theorem mip4_codes_distinct : (s6bMip4AvpCodes.map (·.2)).Nodup := by decide

@[req "REQ-29273-9.2.3.6.2-001" "REQ-29273-9.2.3.6.2-002" "REQ-29273-9.2.3.6.2-003"]
theorem mip4_agent_identity (a f : String) : agentIdentity (some a) f = .address a ∧
    agentIdentity none f = .fqdn f ∧ knownIdentity (some f) a = .fqdn f := agent_identity a f

@[req "REQ-29273-9.2.3.6.3-001" "REQ-29273-9.2.3.6.3-002"]
theorem mip4_capabilities (i s : Mip6Flags) (h : (answerCapabilities i s).mip4 = true) :
    i.mip4 = true ∧ s.mip4 = true := by
  simpa [answerCapabilities] using h

/-- DER-S6b-Flags bit 0: Initial-Attach-Indicator. -/
def derS6bFlags (initialAttach : Bool) : Nat := bitMask (if initialAttach then [0] else [])

@[req "REQ-29273-9.2.3.7-001" "REQ-29273-9.2.3.7-002"]
theorem der_s6b_flags : derS6bFlags true = 1 ∧ derS6bFlags false = 0 := by decide

/-! ## Session handling (clause 9.2.4) -/

/-- An S6b session identifies the PDN connection of one user and APN. -/
structure S6bSession where
  sessionId : Nat
  user : String
  apn : String
  alive : Bool
  deriving DecidableEq, Repr

/-- The session ends when the connection is disconnected or handed over. -/
def onConnectionEvent (s : S6bSession) (disconnected handedOver : Bool) : S6bSession :=
  { s with alive := s.alive && !(disconnected || handedOver) }

/-- The sessions keep state with one Session-Id and no Auth-Session-State, and end with the PDN
connection. -/
@[req "REQ-29273-9.2.4-001" "REQ-29273-9.2.4-002" "REQ-29273-9.2.4-003" "REQ-29273-9.2.4-004"]
theorem s6b_session_handling (s : S6bSession) : Iface.s6b.session.keepsState = true ∧
    Iface.s6b.session.stableSessionId = true ∧ Iface.s6b.session.authSessionState = none ∧
    (onConnectionEvent s true false).alive = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [onConnectionEvent]

end FiveGLean.TS29273.S6b
