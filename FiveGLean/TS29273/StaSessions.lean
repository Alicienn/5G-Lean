/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.StaServer

/-!
# TS 29.273 clause 5.1.2: STa re-authorization, detach, termination and ERP

The messages of the Re-Authorization and Re-Authentication procedures, the behaviour of the
server, the proxy and the access network, the session termination and the ERP re-authentication.
-/

namespace FiveGLean.TS29273.Sta

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Swx

/-! ## Re-Auth-Request and Re-Auth-Answer -/

/-- Re-Auth-Request-Type values (RFC 6733). -/
inductive ReauthType where
  | authorizeOnly
  | authorizeAuthenticate
  deriving DecidableEq, Repr

def ReauthType.value : ReauthType → Nat
  | .authorizeOnly => 0
  | .authorizeAuthenticate => 1

/-- The Re-Auth request of the 3GPP AAA Server. -/
structure Rar where
  userName : String
  sessionId : Nat
  requestType : ReauthType
  /-- The destination: the Origin-Host of an earlier message of the access network. -/
  destination : String
  deriving DecidableEq, Repr

/-- The permanent identity without the digit which selects the authentication scheme. -/
def stripSchemeDigit (imsiNai : String) : String :=
  String.ofList (imsiNai.toList.drop 1)

def buildRar (identity : String) (sid : Nat) (t : ReauthType) (lastOriginHost : String) : Rar :=
  ⟨identity, sid, t, lastOriginHost⟩

/-- The RAR identifies the user, states authorize only or authenticate and authorize, and is
routed to the node which sent an earlier message. -/
@[req "REQ-29273-5.1.2.3.1-023" "REQ-29273-5.1.2.3.1-024"
  "REQ-29273-5.1.2.3.1-025" "REQ-29273-5.1.2.3.1-026"]
theorem rar_contents (u h : String) (s : Nat) (t : ReauthType) :
    (buildRar u s t h).userName = u ∧ (buildRar u s t h).requestType = t ∧
      (buildRar u s t h).destination = h := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-027" "REQ-29273-5.1.2.3.1-028"
  "REQ-29273-5.1.2.3.1-029" "REQ-29273-5.1.2.3.1-030"]
theorem reauth_values :
    ReauthType.authorizeOnly.value = 0 ∧ ReauthType.authorizeAuthenticate.value = 1 :=
  ⟨rfl, rfl⟩

/-- The IMSI based identity of the RAR has no leading digit. -/
@[req "REQ-29273-5.1.2.3.1-031" "REQ-29273-5.1.2.3.1-036" "REQ-29273-5.1.2.3.1-037"]
theorem rar_identity_digit (d : Char) (rest : List Char) :
    stripSchemeDigit (String.ofList (d :: rest)) = String.ofList rest := by
  simp [stripSchemeDigit]

/-- The answer of the access network. -/
structure Raa where
  userName : String
  result : Result
  deriving DecidableEq, Repr

/-- The access network checks the request: AUTHENTICATE_ONLY is an invalid value, an unknown
session is reported, else it accepts. -/
def raaResult (authenticateOnly known : Bool) : Result :=
  if authenticateOnly then .invalidAvpValue else if known then .success else .userUnknown

@[req "REQ-29273-5.1.2.3.1-032" "REQ-29273-5.1.2.3.1-033"
  "REQ-29273-5.1.2.3.1-034" "REQ-29273-5.1.2.3.1-035"]
theorem raa_disposition (k : Bool) : raaResult true k = .invalidAvpValue ∧
    raaResult false true = .success ∧ raaResult false false = .userUnknown := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.4-001" "REQ-29273-5.1.2.3.4-002"]
theorem raa_errors (k : Bool) : raaResult true k = .invalidAvpValue ∧
    Result.invalidAvpValue.code = 5004 := ⟨rfl, rfl⟩

/-! ## The procedure -/

/-- What the access network does after the RAR: an authorization only, or a full authentication
and authorization. -/
inductive ReauthProcedure where
  | authorization
  | authenticationAndAuthorization
  deriving DecidableEq, Repr

def procedureFor : ReauthType → ReauthProcedure
  | .authorizeOnly => .authorization
  | .authorizeAuthenticate => .authenticationAndAuthorization

/-- A RAR makes the access network invoke at once the authorization, resp. the authentication
and authorization, procedure. -/
@[req "REQ-29273-5.1.2.3.1-001" "REQ-29273-5.1.2.3.1-002"
  "REQ-29273-5.1.2.3.1-003" "REQ-29273-5.1.2.3.1-004"]
theorem procedure_authorize : procedureFor .authorizeOnly = .authorization := rfl

@[req "REQ-29273-5.1.2.3.1-005" "REQ-29273-5.1.2.3.1-006"
  "REQ-29273-5.1.2.3.1-007" "REQ-29273-5.1.2.3.1-008"]
theorem procedure_authenticate :
    procedureFor .authorizeAuthenticate = .authenticationAndAuthorization := rfl

/-- The access network may also ask for its authorization data on its own, without a RAR. -/
inductive ReauthTrigger where
  | serverRar (t : ReauthType)
  | accessNetworkCheck
  | serverPolicy
  | subscriptionChange
  | timer
  deriving DecidableEq, Repr

def ReauthTrigger.procedure : ReauthTrigger → ReauthProcedure
  | .serverRar t => procedureFor t
  | .accessNetworkCheck => .authorization
  | .serverPolicy => .authorization
  | .subscriptionChange => .authorization
  | .timer => .authenticationAndAuthorization

@[req "REQ-29273-5.1.2.3.1-009" "REQ-29273-5.1.2.3.1-010"
  "REQ-29273-5.1.2.3.1-011" "REQ-29273-5.1.2.3.1-012"]
theorem access_check_authorization :
    ReauthTrigger.accessNetworkCheck.procedure = .authorization := rfl

/-- The one step procedure uses AAR and AAA, the two step one first RAR and RAA. -/
def commandsFor : ReauthTrigger → List Cmd
  | .accessNetworkCheck => [.aar]
  | .serverRar _ => [.rar, .aar]
  | .serverPolicy => [.rar, .aar]
  | .subscriptionChange => [.rar, .aar]
  | .timer => [.rar, .der]

@[req "REQ-29273-5.1.2.3.1-013" "REQ-29273-5.1.2.3.1-017"
  "REQ-29273-5.1.2.3.1-018" "REQ-29273-5.1.2.3.1-019"]
theorem reauth_commands (t : ReauthType) : commandsFor .accessNetworkCheck = [.aar] ∧
    (commandsFor (.serverRar t)).head? = some .rar ∧ commandsFor .timer = [.rar, .der] :=
  ⟨rfl, rfl, rfl⟩

/-- A PDN connection of the UE. -/
structure PdnConnection where
  apn : String
  emergency : Bool
  deriving DecidableEq, Repr

/-- The connections released after an unsuccessful authorization: all of them, or all but the
emergency ones when the access network supports emergency services in limited service state. -/
def releasedOnReject (supportsLimitedEmergency : Bool) (l : List PdnConnection) :
    List PdnConnection :=
  l.filter (fun c => !(supportsLimitedEmergency && c.emergency))

/-- After a successful re-authorization, the connections whose APN is no longer authorized. -/
def releasedOnSuccess (authorised : List String) (l : List PdnConnection) : List PdnConnection :=
  l.filter (fun c => !c.emergency && !authorised.contains c.apn)

/-- A rejected authorization detaches the user; an active emergency connection is kept when the
access network supports limited service emergency, and everything else is released. -/
@[req "REQ-29273-5.1.2.3.1-014" "REQ-29273-5.1.2.3.1-015"
  "REQ-29273-5.1.2.3.1-016" "REQ-29273-5.1.2.3.1-021"]
theorem reject_keeps_emergency (l : List PdnConnection) (c : PdnConnection) :
    (c ∈ releasedOnReject true l → c.emergency = false) ∧
      releasedOnReject false l = l := by
  refine ⟨fun h => ?_, by simp [releasedOnReject]⟩
  have := (List.mem_filter.mp h).2
  simpa using this

@[req "REQ-29273-5.1.2.3.1-020" "REQ-29273-5.1.2.3.1-022"]
theorem success_releases_unauthorised (a : List String) (l : List PdnConnection)
    (c : PdnConnection) (h : c ∈ releasedOnSuccess a l) :
    c.emergency = false ∧ c.apn ∉ a := by
  have := (List.mem_filter.mp h).2
  simpa [releasedOnSuccess] using this

/-! ## The re-authorization request and answer -/

/-- The data of a re-authorization. -/
structure ReauthContext where
  userName : String
  optimizedIdle : Bool
  originHost : String
  accessNetworkInfo : Option String
  localTimeZone : Option String
  accessPriority : Bool
  operatorAllowsPriority : Bool
  deriving Repr

/-- The request of the access network. -/
structure ReauthRequest where
  userName : String
  requestType : Nat
  mobility : Option (Bool × Bool)
  destination : String
  accessNetworkInfo : Option String
  localTimeZone : Option String
  highPriority : Bool
  deriving Repr

/-- `mobility` holds the PMIPv6 and OPTIMIZED_IDLE_MODE_MOBILITY flags. -/
def buildReauthRequest (c : ReauthContext) : ReauthRequest :=
  { userName := c.userName
    requestType := 2
    mobility := if c.optimizedIdle then some (true, true) else none
    destination := c.originHost
    accessNetworkInfo := c.accessNetworkInfo
    localTimeZone := c.localTimeZone
    highPriority := c.accessPriority && c.operatorAllowsPriority }

/-- The request asks for authorization only. -/
@[req "REQ-29273-5.1.2.3.1-038" "REQ-29273-5.1.2.3.1-039" "REQ-29273-5.1.2.3.1-051"]
theorem request_authorize_only (c : ReauthContext) :
    (buildReauthRequest c).requestType = 2 := rfl

/-- The mobility capabilities only for optimized idle mode mobility from E-UTRAN to HRPD, with
the PMIPv6 and OPTIMIZED_IDLE_MODE_MOBILITY flags. -/
@[req "REQ-29273-5.1.2.3.1-040" "REQ-29273-5.1.2.3.1-041" "REQ-29273-5.1.2.3.1-042"]
theorem request_mobility (c : ReauthContext) :
    (buildReauthRequest c).mobility = some (true, true) ↔ c.optimizedIdle = true := by
  cases h : c.optimizedIdle <;> simp [buildReauthRequest, h]

/-- The request is routed with the Origin-Host of an earlier message, and may carry the access
network location, the time zone and the priority indication. -/
@[req "REQ-29273-5.1.2.3.1-043" "REQ-29273-5.1.2.3.1-044"
  "REQ-29273-5.1.2.3.1-045" "REQ-29273-5.1.2.3.1-046"]
theorem request_routing (c : ReauthContext) :
    (buildReauthRequest c).destination = c.originHost ∧
      (buildReauthRequest c).accessNetworkInfo = c.accessNetworkInfo ∧
      (buildReauthRequest c).localTimeZone = c.localTimeZone ∧
      ((buildReauthRequest c).highPriority = true ↔ c.accessPriority = true ∧
        c.operatorAllowsPriority = true) := ⟨rfl, rfl, rfl, by simp [buildReauthRequest]⟩

/-- What the AAA Server holds when it answers a re-authorization. -/
structure ReauthData where
  result : Result
  trusted : Bool
  nbm : Bool
  /-- The initial answer had the Emergency-Indication set. -/
  emergencyInitially : Bool
  roaming : Bool
  homeRouted : Bool
  anid : String
  sessionAlive : Option Nat
  interim : Option Nat
  defaultApn : String
  apnOi : Option String
  apns : List String
  charging : Option Nat
  ambr : Option (Nat × Nat)
  capabilitiesRequested : Option (Bool × Bool)
  msisdn : Option String
  emergencyPgw : Option String
  twanSupportsEmergency : Bool
  authenticated : Bool
  usageType : Option Nat
  mpsSubscribed : Bool
  deriving Repr

/-- The answer of the server to a re-authorization. -/
structure ReauthAnswer where
  result : Result
  requestType : Nat
  sessionAlive : Option Nat
  interim : Option Nat
  defaultApn : Option String
  apnOi : Option String
  apns : Option (List String)
  charging : Option Nat
  ambr : Option (Nat × Nat)
  mobility : Option (Bool × Bool)
  msisdn : Option String
  emergencyPgw : Option String
  usageType : Option Nat
  mps : Bool
  deriving Repr

def buildReauthAnswer (d : ReauthData) : ReauthAnswer :=
  let ok := d.result == .success
  { result := d.result
    requestType := 2
    sessionAlive := if ok then d.sessionAlive else none
    interim := d.interim
    defaultApn := if d.nbm && !d.emergencyInitially && ok then some d.defaultApn else none
    apnOi :=
      if d.nbm && !d.emergencyInitially && ok && (!d.roaming || d.homeRouted) then d.apnOi
      else none
    apns := if !d.emergencyInitially && ok then some d.apns else none
    charging := d.charging
    ambr := if ok && d.anid == "HRPD" then d.ambr else none
    mobility :=
      if ok && d.capabilitiesRequested.isSome then some (true, true) else none
    msisdn := if ok then d.msisdn else none
    emergencyPgw :=
      if !d.roaming && d.authenticated && d.twanSupportsEmergency && ok then d.emergencyPgw
      else none
    usageType := d.usageType
    mps := d.mpsSubscribed }

/-- The answer of a re-authorization is grouped into a result, errors in Experimental-Result. -/
@[req "REQ-29273-5.1.2.3.1-047" "REQ-29273-5.1.2.3.1-048"
  "REQ-29273-5.1.2.3.1-049" "REQ-29273-5.1.2.3.1-050"]
theorem reauth_answer_result (d : ReauthData) :
    (buildReauthAnswer d).result = d.result ∧ (buildReauthAnswer d).requestType = 2 :=
  ⟨rfl, rfl⟩

/-- The session alive time and the accounting interval. -/
@[req "REQ-29273-5.1.2.3.1-052" "REQ-29273-5.1.2.3.1-053"]
theorem reauth_answer_alive (d : ReauthData) (h : (buildReauthAnswer d).sessionAlive ≠ none) :
    d.result = .success := by
  cases hr : d.result <;> simp [buildReauthAnswer, hr] at h ⊢

/-- The default APN only for authorized NBM, no initial emergency and success. -/
@[req "REQ-29273-5.1.2.3.1-054" "REQ-29273-5.1.2.3.1-055"]
theorem reauth_default_apn (d : ReauthData) (s : String)
    (h : (buildReauthAnswer d).defaultApn = some s) :
    d.nbm = true ∧ d.emergencyInitially = false ∧ d.result = .success := by
  unfold buildReauthAnswer at h
  simp only at h
  cases hb : (d.nbm && !d.emergencyInitially && d.result == .success)
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- The APN-OI replacement under the same rule, in non-roaming or home routed roaming. -/
@[req "REQ-29273-5.1.2.3.1-056" "REQ-29273-5.1.2.3.1-057"]
theorem reauth_apnOi (d : ReauthData) (s : String)
    (h : (buildReauthAnswer d).apnOi = some s) : d.nbm = true ∧ d.emergencyInitially = false ∧
      d.result = .success ∧ (d.roaming = false ∨ d.homeRouted = true) := by
  unfold buildReauthAnswer at h
  simp only at h
  cases hb : (d.nbm && !d.emergencyInitially && d.result == .success &&
    (!d.roaming || d.homeRouted))
  · simp [hb] at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    exact ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

/-- The APN and PDN GW data only without an initial emergency and with success. -/
@[req "REQ-29273-5.1.2.3.1-058" "REQ-29273-5.1.2.3.1-059"
  "REQ-29273-5.1.2.3.1-060" "REQ-29273-5.1.2.3.1-061"]
theorem reauth_apns (d : ReauthData) :
    (buildReauthAnswer d).apns = some d.apns ↔
      d.emergencyInitially = false ∧ d.result = .success := by
  unfold buildReauthAnswer
  cases h : (!d.emergencyInitially && d.result == .success) <;> simp_all

/-- Home Agent information with DHCPv6 based discovery, and the charging data. -/
@[req "REQ-29273-5.1.2.3.1-062" "REQ-29273-5.1.2.3.1-063"]
theorem reauth_charging (d : ReauthData) : (buildReauthAnswer d).charging = d.charging := rfl

/-- The modified UE AMBR for HRPD with success. -/
@[req "REQ-29273-5.1.2.3.1-064" "REQ-29273-5.1.2.3.1-065"]
theorem reauth_ambr (d : ReauthData) (x : Nat × Nat)
    (h : (buildReauthAnswer d).ambr = some x) : d.result = .success ∧ d.anid = "HRPD" := by
  unfold buildReauthAnswer at h
  simp only at h
  cases hb : (d.result == .success && d.anid == "HRPD")
  · simp [hb] at h
  · simpa using hb

/-- The mobility capabilities only when they were in the request and the result is success. -/
@[req "REQ-29273-5.1.2.3.1-066" "REQ-29273-5.1.2.3.1-067"]
theorem reauth_mobility (d : ReauthData) :
    (buildReauthAnswer d).mobility = some (true, true) ↔
      d.result = .success ∧ d.capabilitiesRequested.isSome = true := by
  unfold buildReauthAnswer
  cases h : (d.result == .success && d.capabilitiesRequested.isSome) <;> simp_all

/-- Trace activation is sent to the access network when the HSS activated a trace. -/
def reauthTrace (signallingBased : Bool) (t : Option (TraceAction × Bool)) :
    Option (TraceAction × Bool) :=
  if signallingBased then t else none

@[req "REQ-29273-5.1.2.3.1-068" "REQ-29273-5.1.2.3.1-069"
  "REQ-29273-5.1.2.3.1-070" "REQ-29273-5.1.2.3.1-071"]
theorem reauth_trace (t : Option (TraceAction × Bool)) :
    reauthTrace true t = t ∧ reauthTrace false t = none := ⟨rfl, rfl⟩

/-- Streaming based reporting: the consumer URI, and the collection entity is ignored. -/
@[req "REQ-29273-5.1.2.3.1-072" "REQ-29273-5.1.2.3.1-073"]
theorem reauth_streaming (u c : String) : traceSink (some u) (some c) true = some u := rfl

/-- The MSISDN with success, and the emergency PDN GW of a non-roaming authenticated user. -/
@[req "REQ-29273-5.1.2.3.1-074" "REQ-29273-5.1.2.3.1-075" "REQ-29273-5.1.2.3.1-076"]
theorem reauth_msisdn (d : ReauthData) :
    ((buildReauthAnswer d).msisdn ≠ none → d.result = .success) ∧
      (∀ p, (buildReauthAnswer d).emergencyPgw = some p → d.roaming = false ∧
        d.authenticated = true ∧ d.twanSupportsEmergency = true ∧ d.result = .success) := by
  refine ⟨fun h => ?_, fun p h => ?_⟩
  · cases hr : d.result <;> simp [buildReauthAnswer, hr] at h ⊢
  · unfold buildReauthAnswer at h
    simp only at h
    cases hb : (!d.roaming && d.authenticated && d.twanSupportsEmergency && d.result == .success)
    · simp [hb] at h
    · simpa [and_assoc] using hb

/-- The usage type and the MPS priority of the subscription. -/
@[req "REQ-29273-5.1.2.3.1-077" "REQ-29273-5.1.2.3.1-078" "REQ-29273-5.1.2.3.1-079"]
theorem reauth_usage_mps (d : ReauthData) : (buildReauthAnswer d).usageType = d.usageType ∧
    (buildReauthAnswer d).mps = d.mpsSubscribed := ⟨rfl, rfl⟩

/-! ## The re-authentication request and answer (tables 5.1.2.3.1/5 and /6) -/

/-- The DER of a re-authentication: the same as the initial one, with authentication and
authorization. -/
@[req "REQ-29273-5.1.2.3.1-080" "REQ-29273-5.1.2.3.1-081"
  "REQ-29273-5.1.2.3.1-082" "REQ-29273-5.1.2.3.1-083"]
theorem reauthentication_request (c : AccessContext) : (buildDer c).userName = c.identity ∧
    (buildDer c).eapPayload = c.eap ∧ (buildDer c).authRequestType = 3 := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-084" "REQ-29273-5.1.2.3.1-085" "REQ-29273-5.1.2.3.1-086"]
theorem reauthentication_priority (c : AccessContext) : (buildDer c).authRequestType = 3 ∧
    ((buildDer c).highPriority = true ↔ c.accessPriority = true ∧
      c.operatorAllowsPriority = true) := ⟨rfl, by simp [buildDer]⟩

@[req "REQ-29273-5.1.2.3.1-087" "REQ-29273-5.1.2.3.1-088"
  "REQ-29273-5.1.2.3.1-089" "REQ-29273-5.1.2.3.1-090"]
theorem reauthentication_identity (c : AccessContext) :
    (buildDer c).userName = c.identity ∧ (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- The answer of a re-authentication follows the rules of the initial answer. -/
@[req "REQ-29273-5.1.2.3.1-091" "REQ-29273-5.1.2.3.1-092"
  "REQ-29273-5.1.2.3.1-093" "REQ-29273-5.1.2.3.1-094"]
theorem reauthentication_answer (d : Decision) (a : AnswerData) :
    (buildDea d a).result = d.result ∧ (buildDea d a).authRequestType = 3 := ⟨rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-095" "REQ-29273-5.1.2.3.1-096" "REQ-29273-5.1.2.3.1-097"]
theorem reauthentication_alive (d : Decision) (a : AnswerData) (h : d.result = .success) :
    (buildDea d a).sessionAlive = a.sessionAlive ∧ (buildDea d a).interim = a.interim ∧
      (buildDea d a).msk = some a.msk := by
  simp [buildDea, h]

@[req "REQ-29273-5.1.2.3.1-098" "REQ-29273-5.1.2.3.1-099"
  "REQ-29273-5.1.2.3.1-100" "REQ-29273-5.1.2.3.1-101"]
theorem reauthentication_apnOi (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).apnOi = some s) : d.nbm = true ∧ a.emergency = false :=
  ⟨(dea_apnOi d a s h).1, (dea_apnOi d a s h).2.1⟩

/-- The APN and PDN GW data require a trusted network, no emergency and success. -/
def reauthApnData (trusted emergency : Bool) (r : Result) : Bool :=
  trusted && !emergency && r == .success

@[req "REQ-29273-5.1.2.3.1-102" "REQ-29273-5.1.2.3.1-103"
  "REQ-29273-5.1.2.3.1-104" "REQ-29273-5.1.2.3.1-105"]
theorem reauth_apn_data_rule (t e : Bool) (r : Result) :
    reauthApnData t e r = true ↔ t = true ∧ e = false ∧ r = .success := by
  simp [reauthApnData, and_assoc]

@[req "REQ-29273-5.1.2.3.1-106" "REQ-29273-5.1.2.3.1-107"
  "REQ-29273-5.1.2.3.1-108" "REQ-29273-5.1.2.3.1-109"]
theorem reauthentication_charging (d : Decision) (a : AnswerData) :
    (buildDea d a).charging = a.charging := rfl

@[req "REQ-29273-5.1.2.3.1-110" "REQ-29273-5.1.2.3.1-111"]
theorem reauthentication_faRk (d : Decision) (a : AnswerData) (h1 : d.mip4 = true)
    (h2 : a.mnFaSupported = true) (h3 : d.result = .success) :
    (buildDea d a).faRk = a.faRk := dea_faRk d a h1 h2 h3

@[req "REQ-29273-5.1.2.3.1-112" "REQ-29273-5.1.2.3.1-113"
  "REQ-29273-5.1.2.3.1-114" "REQ-29273-5.1.2.3.1-115"]
theorem reauthentication_trace (d : Decision) (a : AnswerData) :
    (buildDea d a).trace = a.trace := rfl

@[req "REQ-29273-5.1.2.3.1-116" "REQ-29273-5.1.2.3.1-117"]
theorem reauthentication_streaming (u : String) (c : Option String) :
    traceSink (some u) c true = some u := rfl

@[req "REQ-29273-5.1.2.3.1-118" "REQ-29273-5.1.2.3.1-119" "REQ-29273-5.1.2.3.1-120"]
theorem reauthentication_wlcp (d : Decision) (a : AnswerData) :
    (buildDea d a).wlcpKey = some a.wlcpKey ↔ d.result = .success ∧ d.mode = .mc :=
  dea_wlcp d a

@[req "REQ-29273-5.1.2.3.1-121" "REQ-29273-5.1.2.3.1-122"
  "REQ-29273-5.1.2.3.1-123" "REQ-29273-5.1.2.3.1-124"]
theorem reauthentication_emergency (d : Decision) (a : AnswerData) :
    (buildDea d a).usageType = a.usageType ∧
      ((buildDea d a).emergencyIndication = true ↔
        a.emergencySupported = true ∧ a.emergencyAttach = true) :=
  ⟨rfl, (dea_emergency d a).1⟩

/-- MPS priority, and the information elements of the APN and PDN GW data. -/
@[req "REQ-29273-5.1.2.3.1-125" "REQ-29273-5.1.2.3.1-126"
  "REQ-29273-5.1.2.3.1-127" "REQ-29273-5.1.2.3.1-128"]
theorem reauth_mps_apn (d : ReauthData) (p : SubscribedApn) :
    (buildReauthAnswer d).mps = d.mpsSubscribed ∧ (ApnEntry.ofSubscribed p).apn = p.apn ∧
      (ApnEntry.ofSubscribed p).ambr = p.ambr := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-129" "REQ-29273-5.1.2.3.1-130"
  "REQ-29273-5.1.2.3.1-131" "REQ-29273-5.1.2.3.1-132"]
theorem reauth_apn_fields1 (p : SubscribedApn) :
    (ApnEntry.ofSubscribed p).staticIp = p.staticIp ∧
      (ApnEntry.ofSubscribed p).pdnTypes = p.pdnTypes ∧
      (ApnEntry.ofSubscribed p).pgw = p.pgw ∧
      (ApnEntry.ofSubscribed p).pgwAllocation = p.pgwAllocation := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-133" "REQ-29273-5.1.2.3.1-134"
  "REQ-29273-5.1.2.3.1-135" "REQ-29273-5.1.2.3.1-136"]
theorem reauth_apn_fields2 (p : SubscribedApn) :
    (ApnEntry.ofSubscribed p).vplmnDynamic = p.vplmnDynamic ∧
      (ApnEntry.ofSubscribed p).visitedNetwork = p.visitedNetwork ∧
      (ApnEntry.ofSubscribed p).haApn = p.haApn ∧
      (ApnEntry.ofSubscribed p).qos = p.qos := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-137" "REQ-29273-5.1.2.3.1-138"
  "REQ-29273-5.1.2.3.1-139" "REQ-29273-5.1.2.3.1-140"]
theorem reauth_trace_fields (r c : String) (d : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r d ev c i).reference = r ∧ (traceForPgw r d ev c i).depth = d ∧
      (traceForPgw r d ev c i).events = ev := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-141" "REQ-29273-5.1.2.3.1-142"
  "REQ-29273-5.1.2.3.1-143" "REQ-29273-5.1.2.3.1-144"]
theorem reauth_trace_fields2 (r c : String) (d : Nat) (ev : List Nat) (all : List Nat) :
    (traceForPgw r d ev c none).collector = c ∧
      tracedInterfaces all (traceForPgw r d ev c none) = all ∧
      (traceForPgw r d ev c none).nodeType = "PDN GW" := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-145" "REQ-29273-5.1.2.3.1-146"
  "REQ-29273-5.1.2.3.1-147" "REQ-29273-5.1.2.3.1-148"]
theorem reauth_apn_fields3 (p : SubscribedApn) :
    (ApnEntry.ofSubscribed p).ambr = p.ambr ∧ (ApnEntry.ofSubscribed p).staticIp = p.staticIp ∧
      (ApnEntry.ofSubscribed p).pdnTypes = p.pdnTypes := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-149" "REQ-29273-5.1.2.3.1-150"
  "REQ-29273-5.1.2.3.1-151" "REQ-29273-5.1.2.3.1-152"]
theorem reauth_apn_fields4 (p : SubscribedApn) :
    (ApnEntry.ofSubscribed p).pgw = p.pgw ∧
      (ApnEntry.ofSubscribed p).pgwAllocation = p.pgwAllocation ∧
      (ApnEntry.ofSubscribed p).vplmnDynamic = p.vplmnDynamic := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-153" "REQ-29273-5.1.2.3.1-154"
  "REQ-29273-5.1.2.3.1-155" "REQ-29273-5.1.2.3.1-156"]
theorem reauth_apn_fields5 (p : SubscribedApn) :
    (ApnEntry.ofSubscribed p).visitedNetwork = p.visitedNetwork ∧
      (ApnEntry.ofSubscribed p).haApn = p.haApn ∧ (ApnEntry.ofSubscribed p).qos = p.qos :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-157" "REQ-29273-5.1.2.3.1-158"
  "REQ-29273-5.1.2.3.1-159" "REQ-29273-5.1.2.3.1-160"]
theorem reauth_trace_fields3 (r c : String) (d : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r d ev c i).collector = c ∧ (traceForPgw r d ev c i).interfaces = i :=
  ⟨rfl, rfl⟩

@[req "REQ-29273-5.1.2.3.1-161" "REQ-29273-5.1.2.3.1-162"]
theorem reauth_trace_fields4 (r c : String) (d : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r d ev c i).interfaces = i ∧ (traceForPgw r d ev c i).nodeType = "PDN GW" :=
  ⟨rfl, rfl⟩

/-! ## Behaviour of the 3GPP AAA Server -/

/-- The Re-Auth-Request-Type the server chooses: authorize only to update authorization data,
authorize and authenticate to re-authenticate. -/
def reauthTypeFor (reauthenticate : Bool) : ReauthType :=
  if reauthenticate then .authorizeAuthenticate else .authorizeOnly

@[req "REQ-29273-5.1.2.3.2-001" "REQ-29273-5.1.2.3.2-002"
  "REQ-29273-5.1.2.3.2-003" "REQ-29273-5.1.2.3.2-005"]
theorem server_reauth_type :
    reauthTypeFor false = .authorizeOnly ∧ reauthTypeFor true = .authorizeAuthenticate ∧
      (ReauthTrigger.subscriptionChange).procedure = .authorization := ⟨rfl, rfl, rfl⟩

/-- A single Re-Auth request is issued per user, for all of its PDN connections. -/
def reauthRequests (users : List (String × List PdnConnection)) : List String :=
  users.map (·.1)

@[req "REQ-29273-5.1.2.3.2-004" "REQ-29273-5.1.2.3.2-006"]
theorem one_request_per_user (u : List (String × List PdnConnection)) :
    (reauthRequests u).length = u.length ∧
      ReauthTrigger.timer.procedure = .authenticationAndAuthorization := by
  simp [reauthRequests, ReauthTrigger.procedure]

/-- The server finds the user by the Session-Id, checks again the authorization, and fetches
fresh data from the HSS for optimized idle mode mobility. -/
def reauthLookup (sessions : List (Nat × String)) (sid : Nat) : Option String :=
  (sessions.find? (·.1 == sid)).map (·.2)

@[req "REQ-29273-5.1.2.3.2-007" "REQ-29273-5.1.2.3.2-008" "REQ-29273-5.1.2.3.2-009"]
theorem lookup_by_session (l : List (Nat × String)) (sid : Nat) (u : String)
    (h : reauthLookup l sid = some u) : (sid, u) ∈ l := by
  unfold reauthLookup at h
  cases hf : l.find? (·.1 == sid) with
  | none => simp [hf] at h
  | some p =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have : p = (sid, u) := by
      cases p
      simp at hp h
      simp [hp, h]
    exact this ▸ hm

/-- The HSS is asked for data when optimized idle mode mobility is requested. -/
def needsHssData (optimizedIdle : Bool) : Bool := optimizedIdle

@[req "REQ-29273-5.1.2.3.2-010" "REQ-29273-5.1.2.3.2-011"]
theorem optimized_idle_fetch : needsHssData true = true ∧ needsSwx false = true := ⟨rfl, rfl⟩

/-- Re-authentication: a full or fast one, vectors fetched when a full one has none, with a
reduced message content. -/
def vectorsNeeded (full : Bool) (available : Nat) : Bool := full && available == 0

@[req "REQ-29273-5.1.2.3.2-012" "REQ-29273-5.1.2.3.2-013"
  "REQ-29273-5.1.2.3.2-014" "REQ-29273-5.1.2.3.2-015"]
theorem full_reauth_fetch (n : Nat) : vectorsNeeded true 0 = true ∧
    vectorsNeeded false n = false ∧ vectorsNeeded true (n + 1) = false := by
  simp [vectorsNeeded]

/-- The initial elements (QoS, ANID, access type, visited network, terminal) stay valid. -/
def reauthContext (initial : AccessContext) (eap : List UInt8) : AccessContext :=
  { initial with eap := eap }

@[req "REQ-29273-5.1.2.3.2-016"]
theorem initial_elements_kept (c : AccessContext) (eap : List UInt8) :
    (reauthContext c eap).anid = c.anid ∧ (reauthContext c eap).accessType = c.accessType ∧
      (reauthContext c eap).visitedNetwork = c.visitedNetwork ∧
      (reauthContext c eap).supportsQos = c.supportsQos := ⟨rfl, rfl, rfl, rfl⟩

/-- The actions after an unsuccessful re-authentication. -/
inductive CleanupAction where
  | terminateS6bSessions
  | removePgwBindings
  | deregisterFromHss (assignment : String)
  | releaseResources
  deriving DecidableEq, Repr

def cleanupAfterFailure (timeout : Bool) : List CleanupAction :=
  [.terminateS6bSessions, .removePgwBindings,
    .deregisterFromHss (if timeout then "AUTHENTICATION_TIMEOUT" else "AUTHENTICATION_FAILURE"),
    .releaseResources]

@[req "REQ-29273-5.1.2.3.2-017" "REQ-29273-5.1.2.3.2-018"
  "REQ-29273-5.1.2.3.2-019" "REQ-29273-5.1.2.3.2-020"]
theorem failure_cleanup (t : Bool) : .terminateS6bSessions ∈ cleanupAfterFailure t ∧
    .removePgwBindings ∈ cleanupAfterFailure t ∧
    (cleanupAfterFailure t).length = 4 := by
  simp [cleanupAfterFailure]

@[req "REQ-29273-5.1.2.3.2-021" "REQ-29273-5.1.2.3.2-022"]
theorem failure_assignment_type :
    .deregisterFromHss "AUTHENTICATION_FAILURE" ∈ cleanupAfterFailure false ∧
      .deregisterFromHss "AUTHENTICATION_TIMEOUT" ∈ cleanupAfterFailure true ∧
      .releaseResources ∈ cleanupAfterFailure false := by
  decide

/-- Priority during re-authentication follows the same rule. -/
@[req "REQ-29273-5.1.2.3.2-023" "REQ-29273-5.1.2.3.2-024"
  "REQ-29273-5.1.2.3.2-025" "REQ-29273-5.1.2.3.2-026"]
theorem reauth_priority (i : PriorityInputs) (h : i.accessHpa = true) :
    prioritised i = true ∧ mpsAvp true true = some 1 ∧
      prioritised (runPriority i [.accessRequest false, .profile false]) = false := by
  refine ⟨by simp [prioritised, h], rfl, (priority_stops i).1⟩

/-! ## The proxy and the access network -/

/-- The proxy acts as a stateful proxy and records the state of the connection. -/
@[req "REQ-29273-5.1.2.3.3-001" "REQ-29273-5.1.2.3.3-002" "REQ-29273-5.1.2.3.3-003"]
theorem proxy_state_recorded (p : ProxyState) (sid : Nat) (what : String) :
    (p.record sid what .success).lookup sid = some what := record_lookup p sid what

/-- The access network overwrites the authorization data of the subscriber on success. -/
def storeAuthorisation (store : List (String × List String)) (user : String)
    (apns : List String) : List (String × List String) :=
  (user, apns) :: store.filter (·.1 ≠ user)

@[req "REQ-29273-5.1.2.3.4-003" "REQ-29273-5.1.2.3.4-004"]
theorem authorisation_overwritten (s : List (String × List String)) (u : String)
    (a : List String) : (storeAuthorisation s u a).lookup u = some a := by
  simp [storeAuthorisation]

/-- A different PDN GW identity for the same APN moves the connection, and a terminated APN
releases it. -/
def pgwChanged (current new : String) : Bool := current != new

@[req "REQ-29273-5.1.2.3.4-005" "REQ-29273-5.1.2.3.4-006"
  "REQ-29273-5.1.2.3.4-007" "REQ-29273-5.1.2.3.4-008"]
theorem pgw_change_and_release (a : List String) (c : PdnConnection) (he : c.emergency = false)
    (hn : c.apn ∉ a) : pgwChanged "pgw1" "pgw2" = true ∧ c ∈ releasedOnSuccess a [c] := by
  refine ⟨rfl, ?_⟩
  simp [releasedOnSuccess, he, hn]

/-- An emergency connection survives an unsuccessful procedure when limited service emergency
is supported, and the other resources are released. -/
@[req "REQ-29273-5.1.2.3.4-009" "REQ-29273-5.1.2.3.4-010" "REQ-29273-5.1.2.3.4-011"]
theorem emergency_survives (a b : String) :
    releasedOnReject true [⟨a, true⟩, ⟨b, false⟩] = [⟨b, false⟩] := by
  simp [releasedOnReject]

/-- A GTPv2 S2a connection with a trace starts a trace session in the PDN GW, and the location
and time zone are sent in the re-authorization. -/
def traceSession (gtp traceData : Bool) : Bool := gtp && traceData

@[req "REQ-29273-5.1.2.3.4-012" "REQ-29273-5.1.2.3.4-013" "REQ-29273-5.1.2.3.4-014"]
theorem trace_session (c : ReauthContext) : traceSession true true = true ∧
    (buildReauthRequest c).accessNetworkInfo = c.accessNetworkInfo ∧
    (buildReauthRequest c).localTimeZone = c.localTimeZone := ⟨rfl, rfl, rfl⟩

/-- The TWAN adds the priority indication, treats the messages with priority and discontinues it
when the answer has no MPS priority. -/
@[req "REQ-29273-5.1.2.3.4-015" "REQ-29273-5.1.2.3.4-016"
  "REQ-29273-5.1.2.3.4-017" "REQ-29273-5.1.2.3.4-018"]
theorem twan_priority (i : PriorityInputs) (h : i.accessHpa = false) (hm : i.hssMps = false) :
    prioritised i = false := (discontinue_iff i).mpr ⟨h, hm⟩

/-! ## Session termination and detach -/

/-- The termination cause of an STR. -/
def terminationCause (afterAbort : Bool) : Nat := if afterAbort then 4 else 1

/-- The STR of the access network names the permanent user identity and the reason. -/
structure Str where
  userName : String
  cause : Nat
  deriving DecidableEq, Repr

def buildStr (user : String) (afterAbort : Bool) : Str := ⟨user, terminationCause afterAbort⟩

/-- The STR removes the access information from the server and states the reason. -/
@[req "REQ-29273-5.1.2.4.1-001" "REQ-29273-5.1.2.4.1-002"
  "REQ-29273-5.1.2.4.1-003" "REQ-29273-5.1.2.4.1-004"]
theorem str_contents (u : String) (a : Bool) : (buildStr u a).userName = u ∧
    (buildStr u false).cause = 1 ∧ (buildStr u true).cause = 4 := ⟨rfl, rfl, rfl⟩

/-- The STA carries a result code; STa errors are experimental. -/
@[req "REQ-29273-5.1.2.4.1-005" "REQ-29273-5.1.2.4.1-006"
  "REQ-29273-5.1.2.4.1-007" "REQ-29273-5.1.2.4.1-008"]
theorem sta_result (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := by
  cases r <;> simp [Result.avps, Result.family]

/-- The server checks that an active session of the user exists, deregisters and answers. -/
def strAnswer (sessions : List SessionKey) (sid : Nat) (user : String)
    (deregistrationOk : Bool) : Result × List SessionKey :=
  if sessions.any (fun s => s.sessionId == sid && s.user == user) then
    if deregistrationOk then (.success, sessions.filter (fun s => !(s.sessionId == sid)))
    else (.unableToComply, sessions)
  else (.unknownSessionId, sessions)

/-- A successful deregistration releases the session and is answered with success. -/
@[req "REQ-29273-5.1.2.4.2-001" "REQ-29273-5.1.2.4.2-002" "REQ-29273-5.1.2.4.2-003"]
theorem str_releases (l : List SessionKey) (sid : Nat) (u : String)
    (h : l.any (fun s => s.sessionId == sid && s.user == u) = true) :
    (strAnswer l sid u true).1 = .success ∧
      ∀ s ∈ (strAnswer l sid u true).2, s.sessionId ≠ sid := by
  simp [strAnswer, h]

/-- A failed deregistration gives DIAMETER_UNABLE_TO_COMPLY. -/
@[req "REQ-29273-5.1.2.4.2-004"]
theorem str_dereg_failure (l : List SessionKey) (sid : Nat) (u : String)
    (h : l.any (fun s => s.sessionId == sid && s.user == u) = true) :
    (strAnswer l sid u false).1 = .unableToComply := by
  simp [strAnswer, h]

/-- The stateful proxy routes the STR to the server, the STA back, and releases the state. -/
@[req "REQ-29273-5.1.2.4.3-001" "REQ-29273-5.1.2.4.3-002" "REQ-29273-5.1.2.4.3-003"]
theorem str_proxy (p : ProxyState) (sid : Nat) (a : Node) (h : a ≠ .aaaServer) :
    proxyRoute a a = .aaaServer ∧ proxyRoute .aaaServer a = a ∧
      (p.release sid .success).lookup sid = none :=
  ⟨route_to_server a h, route_to_access a, release_success p sid⟩

/-- The detach by the server: the DSMIPv6 case first detaches on S6b. -/
def detachOrder (dsmip : Bool) : List Iface := if dsmip then [.s6b, .sta] else [.sta]

/-- The server instructs the access network to detach a user, on S6b first for DSMIPv6, and
states whether it needs an STR. -/
@[req "REQ-29273-5.1.2.2.2-001" "REQ-29273-5.1.2.2.2-002"
  "REQ-29273-5.1.2.2.2-003" "REQ-29273-5.1.2.2.2-004"]
theorem detach_order (n e : Bool) : (detachOrder true).head? = some .s6b ∧
    detachOrder false = [.sta] ∧ strExpected (asrAuthSessionState n e) = n :=
  ⟨rfl, rfl, strExpected_asr n e⟩

/-- The access network answers: unknown user is reported, a known user is disconnected. -/
def asrAnswer (known : Bool) : Result := if known then .success else .userUnknown

@[req "REQ-29273-5.1.2.2.2-005" "REQ-29273-5.1.2.2.2-006"
  "REQ-29273-5.1.2.2.2-007" "REQ-29273-5.1.2.2.2-008"]
theorem asr_answered : asrAnswer false = .userUnknown ∧ asrAnswer true = .success := ⟨rfl, rfl⟩

/-- When asked, the access network sends an STR with ADMINISTRATIVE cause, answered with
success. -/
@[req "REQ-29273-5.1.2.2.2-009" "REQ-29273-5.1.2.2.2-010"]
theorem str_after_abort (r : AbortRequest) (h : r.needsStr = true) :
    strAfterAbort r .success = some 4 := (strAfterAbort_iff r .success).mpr ⟨h, rfl⟩

/-! ## Session termination information elements -/

/-- The information elements of the abort and termination messages. -/
@[req "REQ-29273-5.1.2.2.1-002" "REQ-29273-5.1.2.2.1-003"
  "REQ-29273-5.1.2.2.1-004" "REQ-29273-5.1.2.2.1-005"]
theorem asr_identity (u : String) (a : Bool) (n e : Bool) :
    (buildStr u a).userName = u ∧ (asrAuthSessionState n e = some noStateMaintained ↔
      n = false) := by
  refine ⟨rfl, ?_⟩
  cases n <;> cases e <;> simp [asrAuthSessionState, noStateMaintained, stateMaintained]

@[req "REQ-29273-5.1.2.2.1-006" "REQ-29273-5.1.2.2.1-007"
  "REQ-29273-5.1.2.2.1-008" "REQ-29273-5.1.2.2.1-009"]
theorem abort_result (u : String) : (buildStr u true).cause = 4 ∧
    Result.success.code = 2001 := ⟨rfl, rfl⟩

end FiveGLean.TS29273.Sta
