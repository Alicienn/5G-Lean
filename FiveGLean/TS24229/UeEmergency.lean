/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeRequests

/-!
# TS 24.229 clauses 5.1.6.1 to 5.1.6.10: emergency service at the UE

Domain selection, emergency registration and its timers, emergency session set-up (without
registration, within an emergency registration and within a normal one), the 380 (Alternative
Service) treatment, the emerg-request timer and the UPDATE sent when the network detects an
emergency call that the UE did not.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Domain selection and registration (clauses 5.1.6.1, 5.1.6.2) -/

/-- What decides how an emergency call is attempted. -/
structure EmergencyContext where
  imsSelected : Bool
  homeNetwork : Bool
  registered : Bool
  emergencyBearersDefined : Bool := false
  emergencyBearersSupported : Bool := false
  credentials : Bool := true
  deriving DecidableEq, Repr

/-- The way the UE attempts the call. -/
inductive EmergencyPlan where
  /-- Access technology specific procedures of the CS domain. -/
  | circuitSwitched
  /-- Initial emergency registration, then set-up within it (clause 5.1.6.8.3). -/
  | emergencyRegistration
  /-- Set-up within the normal registration (clause 5.1.6.8.4). -/
  | normalRegistration
  /-- Set-up without registration (clause 5.1.6.8.2). -/
  | unregistered
  deriving DecidableEq, Repr

/-- The plan of clause 5.1.6.1. -/
@[req "REQ-24229-5.1.6.1-002" "REQ-24229-5.1.6.1-004" "REQ-24229-5.1.6.1-006"
  "REQ-24229-5.1.6.1-009"]
def emergencyPlan (c : EmergencyContext) : EmergencyPlan :=
  if !c.imsSelected then .circuitSwitched
  else if !c.credentials then .unregistered
  else if c.homeNetwork && c.registered && !c.emergencyBearersDefined then .normalRegistration
  else .emergencyRegistration

@[req "REQ-24229-5.1.6.1-008" "REQ-24229-5.1.6.1-011" "REQ-24229-5.1.6.1-012"
  "REQ-24229-5.1.6.1-013"]
theorem registers_unless_usable (c : EmergencyContext) (hi : c.imsSelected = true)
    (hc : c.credentials = true)
    (h : c.homeNetwork = false ∨ c.registered = false ∨ c.emergencyBearersDefined = true) :
    emergencyPlan c = .emergencyRegistration := by
  rcases h with h | h | h <;> simp [emergencyPlan, hi, hc, h]

/-- Each case that registers then attempts the call within the emergency registration: at home
with emergency bearers, at home unregistered, or away from home. -/
theorem emergency_cases :
    emergencyPlan ⟨true, true, true, true, true, true⟩ = .emergencyRegistration ∧
      emergencyPlan ⟨true, true, false, false, false, true⟩ = .emergencyRegistration ∧
      emergencyPlan ⟨true, false, false, false, false, true⟩ = .emergencyRegistration := by
  decide

@[req "REQ-24229-5.1.6.1-031"]
theorem no_credentials_unregistered (c : EmergencyContext) (hi : c.imsSelected = true)
    (hc : c.credentials = false) : emergencyPlan c = .unregistered := by
  simp [emergencyPlan, hi, hc]

/-- Whether the UE is at home is determined by access specific means; here it is a
comparison of the serving network with the home network or subscribed SNPN. -/
def atHome (serving home : String) : Bool := serving == home

/-- The emerg-reg and emerg-reg-retry timers of an emergency registration attempt. -/
structure EmergencyTimers where
  emergReg : Bool := false
  emergRetry : Bool := false
  deriving DecidableEq, Repr

/-- The events that start and stop the timers. -/
inductive TimerEvent where
  | decideIms | registrationNotNeeded | finalResponse | sendRegister
  | finalFromPcscf | emergRegExpired
  deriving DecidableEq, Repr

/-- Start and stop rules of the two timers, for a UE supporting them. -/
@[req "REQ-24229-5.1.6.1-014" "REQ-24229-5.1.6.1-015" "REQ-24229-5.1.6.1-016"
  "REQ-24229-5.1.6.1-017"]
def stepTimers (t : EmergencyTimers) : TimerEvent → EmergencyTimers
  | .decideIms => { t with emergReg := true }
  | .registrationNotNeeded | .finalResponse => { emergReg := false, emergRetry := false }
  | .sendRegister => { t with emergRetry := true }
  | .finalFromPcscf => { t with emergRetry := false }
  | .emergRegExpired => { emergReg := false, emergRetry := false }

/-- What happens to the attempt. -/
inductive AttemptOutcome where
  /-- Retry through this P-CSCF, restarting emerg-reg-retry. -/
  | retry (pcscf : String)
  /-- Emergency registration failed (TS 23.167 clause 6.1). -/
  | failed
  /-- Also abort the IP-CAN procedures and select another domain (TS 23.167 clause H.5). -/
  | failedSelectDomain
  deriving DecidableEq, Repr

/-- A failed attempt at one P-CSCF (retry timer expiry or fatal transport error, before any
2xx): try the next one, else give up. -/
def onAttemptFailed (remaining : List String) : AttemptOutcome :=
  match remaining with
  | a :: _ => .retry a
  | [] => .failed

@[req "REQ-24229-5.1.6.1-023"]
def onEmergRegExpiry (bearer : Bool) : AttemptOutcome :=
  if bearer then .failed else .failedSelectDomain

/-- A timer value configured in the ISIM or USIM file takes precedence over the management
object. -/
def configuredTimer (simFile managed : Option Nat) : Option Nat := simFile.or managed

@[req "REQ-24229-5.1.6.1-024" "REQ-24229-5.1.6.1-025" "REQ-24229-5.1.6.1-026"
  "REQ-24229-5.1.6.1-027"]
def emergRegTimer (simFile managed : Option Nat) : Option Nat := configuredTimer simFile managed

/-- The emerg-reg-retry timer can be pre-configured by the management object only; else the
value of table 7.8.1 applies. -/
@[req "REQ-24229-5.1.6.1-029" "REQ-24229-5.1.6.1-030"]
def emergRetryTimer (managed : Option Nat) (tableValue : Nat) : Nat := managed.getD tableValue

/-- The UE's emergency registration: at most one is valid. -/
structure EmergencyRegistration where
  contact : String
  address : String
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- A new emergency registration replaces any other one. -/
def registerEmergency (_old : Option EmergencyRegistration) (new : EmergencyRegistration) :
    Option EmergencyRegistration := some new

/-- A new initial emergency registration is needed when the address changed while the previous
one has not expired. -/
@[req "REQ-24229-5.1.6.2A-001" "REQ-24229-5.1.6.2A-002" "REQ-24229-5.1.6.2A-003"]
def needsNewRegistration (r : EmergencyRegistration) (now : Nat) (address : String) : Bool :=
  decide (now < r.expiresAt) && r.address != address

/-- The registration is needed before the request of the call: without a valid one, or when a
new one is needed. -/
@[req "REQ-24229-5.1.6.2-001"]
def registrationBeforeCall (current : Option EmergencyRegistration) (now : Nat)
    (address : String) : Bool :=
  current.all fun r => decide (r.expiresAt ≤ now) || needsNewRegistration r now address

/-- The identity in From and To of an emergency REGISTER. -/
@[req "REQ-24229-5.1.6.2-006" "REQ-24229-5.1.6.2-007" "REQ-24229-5.1.6.2-008"
  "REQ-24229-5.1.6.2-009"]
def emergencyRegisterId (provisioned : List String) (registeredDefault : Option String)
    (temporary : String) : String :=
  provisioned.head?.getD (registeredDefault.getD temporary)

/-- The emergency REGISTER: the normal one with "sos" in the Contact URI. -/
@[req "REQ-24229-5.1.6.2-004" "REQ-24229-5.1.6.2-005"]
def buildEmergencyRegister (c : UeConfig) (ids : Identities) (impu : String)
    (protectedSession : Bool) : Msg :=
  buildRegister c ids impu protectedSession
    |>.remove "Contact"
    |>.add [{ contactHeader c with value := contactUri c ++ ";sos" }]

/-- The emergency registration and its signalling and media are handled apart from the
others: it owns its bindings and sessions. -/
def separateStores (normal emergency : RegStore) (impu contact : String) :
    RegStore × RegStore := (normal, onDeregisterOk emergency impu contact)

theorem emergency_leaves_normal (n e : RegStore) (i c : String) :
    (separateStores n e i c).1 = n := rfl

/-- 420 or 403 with the body "anonymous-emergencycall" make the UE call without
registration (420 only without GPRS-IMS-Bundled authentication). -/
@[req "REQ-24229-5.1.6.2-015" "REQ-24229-5.1.6.2-014"]
def fallbackUnregistered (code : Nat) (gprsBundled anonymousCall : Bool) : Bool :=
  anonymousCall && (code == 403 || (code == 420 && !gprsBundled))

/-- A 420 without GPRS-IMS-Bundled support and with the anonymous-emergencycall body. -/
theorem fallback_on_420 : fallbackUnregistered 420 false true = true := rfl

/-! ## Subscription, reregistration, authentication, deregistration (5.1.6.3 to 5.1.6.6) -/

def subscribeAfterEmergency (_st : RegistrationState) : Option Msg := none

/-- An emergency reregistration is user-initiated only with an emergency dialog, a standalone
transaction or a new emergency call. -/
@[req "REQ-24229-5.1.6.4-001" "REQ-24229-5.1.6.4-002" "REQ-24229-5.1.6.4-003"
  "REQ-24229-5.1.6.4-004"]
def mayReregisterEmergency (emergencyDialog standalone newCall : Bool) : Bool :=
  emergencyDialog || standalone || newCall

@[req "REQ-24229-5.1.6.4-005"]
theorem no_reregistration_otherwise : mayReregisterEmergency false false false = false := rfl

def emergencyChallenge (s : SecurityScheme) : Option ChallengeClause := challengeClause s

/-- There is no user-initiated deregistration of an emergency registration. -/
def mayDeregisterEmergency : Bool := false

/-! ## Request-URI of an emergency request (clause 5.1.6.8.1) -/

/-- The emergency service URNs. -/
@[req "REQ-24229-5.1.6.8.1-003"]
def sosUrns : List String :=
  ["urn:service:sos", "urn:service:sos.ambulance", "urn:service:sos.police",
   "urn:service:sos.fire", "urn:service:sos.marine", "urn:service:sos.mountain",
   "urn:service:sos.ecall.manual", "urn:service:sos.ecall.automatic"]

/-- The Request-URI: the service URN of the 380 Contact if there is one, else the URN of the
determined service type (as indicated with local emergency numbers), else the generic one. -/
def emergencyRequestUri (contactOf380 service : Option String) : String :=
  contactOf380.getD (service.getD "urn:service:sos")

@[req "REQ-24229-5.1.6.8.1-001"]
def emergencyUrnOfNumber (table : List (String × String)) (number : String) : String :=
  ((table.find? (·.1 == number)).map (·.2)).getD "urn:service:sos"

/-- A translated number is always an emergency URN when the table only holds those. -/
theorem emergencyUrnOfNumber_sos (t : List (String × String)) (n : String)
    (h : ∀ p ∈ t, p.2 ∈ sosUrns) : emergencyUrnOfNumber t n ∈ sosUrns := by
  unfold emergencyUrnOfNumber
  cases hf : t.find? (·.1 == n) with
  | none => simp [sosUrns]
  | some p => simpa using h p (List.mem_of_find?_eq_some hf)

/-- A 380 to an emergency INVITE is acknowledged and the session ended; with the right
P-Asserted-Identity the user may be shown the reason text and clause 5.1.6.8.3 or
5.1.6.8.4 applies. -/
def on380Emergency (assertedId lastPath : String) : List String × Bool :=
  (["ACK", "terminate"], assertedId == lastPath)

/-- The emerg-request timer runs from the initial INVITE until a 18x; its expiry fails the
request. -/
@[req "REQ-24229-5.1.6.8.1-010" "REQ-24229-5.1.6.8.1-011"]
def requestTimerFailed (deadline now : Nat) (provisional : Bool) : Bool :=
  !provisional && decide (deadline ≤ now)

@[req "REQ-24229-5.1.6.8.1-012" "REQ-24229-5.1.6.8.1-013" "REQ-24229-5.1.6.8.1-014"
  "REQ-24229-5.1.6.8.1-015"]
def emergRequestTimer (simFile managed : Option Nat) : Option Nat :=
  configuredTimer simFile managed

@[req "REQ-24229-5.1.6.8.1-016"]
theorem emergRequest_precedence (a b : Nat) : emergRequestTimer (some a) (some b) = some a := rfl

/-! ## Set-up without registration (clause 5.1.6.8.2) -/

/-- Responses and requests of the emergency session may come on unprotected ports; anything
else there is rejected or discarded. -/
def acceptUnprotected (belongsToEmergencySession : Bool) : Bool := belongsToEmergencySession

/-- The steps before an unregistered emergency session. -/
@[req "REQ-24229-5.1.6.8.2-003"]
def canStartUnregistered (address pcscf bearer : Bool) : Bool := address && pcscf && bearer

/-- The location of the UE, when known. -/
inductive Location where
  | byReference (uri : String)
  | byValue (contentId : String)
  | unknown
  deriving DecidableEq, Repr

/-- The Geolocation header fields: by reference or by value with "yes" routing, none when the
UE has no location. -/
@[req "REQ-24229-5.1.6.8.2-017" "REQ-24229-5.1.6.8.2-018" "REQ-24229-5.1.6.8.2-019"]
def geolocationHeaders : Location → List Header
  | .byReference u => [hdr "Geolocation" u, hdr "Geolocation-Routing" "yes"]
  | .byValue cid =>
    [hdr "Geolocation" ("cid:" ++ cid), hdr "Geolocation-Routing" "yes",
     { name := "Content-Disposition", value := "render", params := [pv "handling" "optional"] }]
  | .unknown => []

/-- Recv-Info and Accept announcing current location discovery, when the access allows it and
the UE supports it. -/
@[req "REQ-24229-5.1.6.8.2-020"]
def locationDiscoveryHeaders (supported : Bool) : List Header :=
  if supported then
    [hdr "Recv-Info" "g.3gpp.current-location-discovery",
     hdr "Accept" "application/vnd.3gpp.current-location-discovery+xml"]
  else []

/-- What the emergency INVITE is built from. -/
structure EmergencyInvite where
  urn : String
  address : String
  unprotectedPort : Nat
  instanceId : String := ""
  pcscf : String
  pcscfPort : Option Nat := none
  accessInfo : Option String := none
  equipmentId : Option String := none
  location : Location := .unknown
  discovery : Bool := false
  udp : Bool := true
  keep : Bool := true
  deriving DecidableEq, Repr

/-- The port for the initial INVITE: the one learned at discovery, else the SIP default. -/
@[req "REQ-24229-5.1.6.8.2-005" "REQ-24229-5.1.6.8.2-022"]
def emergencyRoute (i : EmergencyInvite) : Header :=
  hdr "Route" ("sip:" ++ i.pcscf ++ ":" ++ toString (registerDestPort i.pcscfPort))

/-- The INVITE of an emergency session without registration: anonymous From, the service URN
in Request-URI and To, the P-CSCF as only route, no GRUU. -/
@[req "REQ-24229-5.1.6.8.2-007" "REQ-24229-5.1.6.8.2-008" "REQ-24229-5.1.6.8.2-009"
  "REQ-24229-5.1.6.8.2-021"]
def buildUnregisteredInvite (i : EmergencyInvite) : Msg :=
  { start := .request "INVITE" i.urn
    headers :=
      [fromHeader true "", hdr "To" i.urn, emergencyRoute i] ++
      (i.accessInfo.toList.map (hdr "P-Access-Network-Info")) ++
      (i.equipmentId.toList.map (hdr "P-Preferred-Identity")) ++
      [{ name := "Contact", value := "sip:" ++ i.address ++ ":" ++ toString i.unprotectedPort,
         params := [pv "+sip.instance" i.instanceId] },
       { name := "Via", value := i.address ++
           (if i.udp then ":" ++ toString i.unprotectedPort else ""),
         params := (if i.udp then [flag "rport"] else []) ++
           (if i.keep then [flag "keep"] else []) }] ++
      geolocationHeaders i.location ++ locationDiscoveryHeaders i.discovery }

@[req "REQ-24229-5.1.6.8.2-011" "REQ-24229-5.1.6.8.2-012"]
def unregisteredAccessHeaders (i : EmergencyInvite) : List Header :=
  i.accessInfo.toList.map (hdr "P-Access-Network-Info") ++
    i.equipmentId.toList.map (hdr "P-Preferred-Identity")

@[req "REQ-24229-5.1.6.8.2-013" "REQ-24229-5.1.6.8.2-015"]
def unregisteredContactVia (i : EmergencyInvite) : List Header :=
  (buildUnregisteredInvite i).all "Contact" ++ (buildUnregisteredInvite i).all "Via"

/-- A timer B, F or H expiry may be treated like that of timer F; behind a NAT a TCP
connection is kept for the whole session; a "keep" value starts keep-alives. -/
@[req "REQ-24229-5.1.6.8.2-024" "REQ-24229-5.1.6.8.2-025"]
def emergencyKeep (behindNat tcp keepValue : Bool) : Bool × Bool :=
  (behindNat && tcp, keepValue && behindNat)

/-! ## Set-up within a registration (clauses 5.1.6.8.3 and 5.1.6.8.4) -/

/-- The INVITE within a registration: the registered identity in From and in one or two
P-Preferred-Identity fields, the service URN in Request-URI and To, and the location. -/
@[req "REQ-24229-5.1.6.8.3-001" "REQ-24229-5.1.6.8.3-002" "REQ-24229-5.1.6.8.3-003"
  "REQ-24229-5.1.6.8.3-004"]
def buildRegisteredInvite (urn impu : String) (telUri : Option String)
    (accessInfo : Option String) (location : Location) (discovery : Bool)
    (contact : String) : Msg :=
  { start := .request "INVITE" urn
    headers :=
      [hdr "From" impu, hdr "To" urn] ++
      accessInfo.toList.map (hdr "P-Access-Network-Info") ++
      (impu :: telUri.toList).map (hdr "P-Preferred-Identity") ++
      [hdr "Contact" contact] ++
      geolocationHeaders location ++ locationDiscoveryHeaders discovery }

@[req "REQ-24229-5.1.6.8.3-006"]
def emergencyIdentityHeaders (impu : String) (telUri : Option String) : List Header :=
  (impu :: telUri.toList).map (hdr "P-Preferred-Identity")

theorem one_or_two_identities (i : String) (t : Option String) :
    1 ≤ (emergencyIdentityHeaders i t).length ∧ (emergencyIdentityHeaders i t).length ≤ 2 := by
  cases t <;> simp [emergencyIdentityHeaders]

@[req "REQ-24229-5.1.6.8.3-009" "REQ-24229-5.1.6.8.3-010" "REQ-24229-5.1.6.8.3-007"
  "REQ-24229-5.1.6.8.3-008"]
def emergencyLocationHeaders (location : Location) (discovery : Bool) : List Header :=
  geolocationHeaders location ++ locationDiscoveryHeaders discovery

@[req "REQ-24229-5.1.6.8.4-003" "REQ-24229-5.1.6.8.4-004" "REQ-24229-5.1.6.8.4-005"
  "REQ-24229-5.1.6.8.4-006"]
def normalRegistrationInvite (urn impu : String) (telUri accessInfo : Option String)
    (location : Location) (discovery : Bool) (contact : String) : Msg :=
  buildRegisteredInvite urn impu telUri accessInfo location discovery contact

@[req "REQ-24229-5.1.6.8.4-007" "REQ-24229-5.1.6.8.4-008" "REQ-24229-5.1.6.8.4-009"
  "REQ-24229-5.1.6.8.4-012"]
def normalRegistrationLocation (location : Location) (discovery : Bool) : List Header :=
  emergencyLocationHeaders location discovery

/-- Without a public GRUU the Contact carries the address with the port of the mechanism. -/
@[req "REQ-24229-5.1.6.8.4-010" "REQ-24229-5.1.6.8.4-011"]
def emergencyContact (pubGruu : Option String) (address : String) (s : SecurityScheme)
    (p : UePorts) : String :=
  pubGruu.getD ("sip:" ++ address ++ ":" ++ toString (requestPort s p))

/-- What follows a 380 with an "emergency" body to an emergency call. -/
inductive After380 where
  | circuitSwitched
  /-- Emergency registration (in another network if the UE already had one), then call. -/
  | emergencyRegistration
  | implementationSpecific
  deriving DecidableEq, Repr

/-- The CS domain is tried first when available and not yet tried; then an emergency
registration if the network asks for it, else an implementation specific action. -/
@[req "REQ-24229-5.1.6.8.3-011" "REQ-24229-5.1.6.8.3-012"]
def after380InEmergencyRegistration (csAvailable csTried askRegistration : Bool) : After380 :=
  if csAvailable && !csTried then .circuitSwitched
  else if askRegistration then .emergencyRegistration
  else .implementationSpecific

@[req "REQ-24229-5.1.6.8.4-013" "REQ-24229-5.1.6.8.4-014" "REQ-24229-5.1.6.8.4-015"]
def after380InNormalRegistration (csAvailable csTried askRegistration : Bool) : After380 :=
  if askRegistration then .emergencyRegistration
  else if csAvailable && !csTried then .circuitSwitched
  else .implementationSpecific

/-! ## Release and late detection (clauses 5.1.6.9 and 5.1.6.10) -/

def emergencyReleaseReason (cause : Nat) : Header := releaseReason cause none

/-- What the initial request lacked for an emergency call. -/
structure InitialRequestContent where
  pubGruuSaved : Bool
  pubGruuSent : Bool
  protectedPortSent : Bool
  locationKnown : Bool
  locationSent : Bool
  deriving DecidableEq, Repr

/-- An UPDATE is needed when a 1xx or 200 asserts an emergency number and the request lacked
the public GRUU (or the protected port without one) or the known location. -/
@[req "REQ-24229-5.1.6.10-001"]
def needsUpdate (assertedEmergency : Bool) (c : InitialRequestContent) : Bool :=
  assertedEmergency &&
    ((c.pubGruuSaved && !c.pubGruuSent) || (!c.pubGruuSaved && !c.protectedPortSent) ||
      (c.locationKnown && !c.locationSent))

/-- The UPDATE: access information, location, and the public GRUU or registered address. -/
@[req "REQ-24229-5.1.6.10-002" "REQ-24229-5.1.6.10-003" "REQ-24229-5.1.6.10-004"
  "REQ-24229-5.1.6.10-005"]
def buildEmergencyUpdate (target : String) (accessInfo : Option String) (location : Location)
    (contact : String) : Msg :=
  { start := .request "UPDATE" target
    headers := accessInfo.toList.map (hdr "P-Access-Network-Info") ++
      geolocationHeaders location ++ [hdr "Contact" contact] }

@[req "REQ-24229-5.1.6.10-006"]
def updateContact (pubGruu : Option String) (address : String) (s : SecurityScheme)
    (p : UePorts) : String := emergencyContact pubGruu address s p

def indicateNature (assertedEmergency : Bool) : Bool := assertedEmergency

#guard emergencyPlan ⟨true, true, true, false, false, true⟩ = .normalRegistration
#guard emergencyPlan ⟨true, false, true, false, false, true⟩ = .emergencyRegistration
#guard emergencyRegisterId [] none "t" = "t"
#guard (geolocationHeaders .unknown) = []

/-! ## ACK and the dialog addresses of an emergency session without registration -/

/-- "P-Access-Network-Info" in the ACK is optional; when inserted it is the location
identifier that routed the emergency call. -/
def emergencyAck (target : String) (insert : Bool) (i : EmergencyInvite) : Msg :=
  { start := .request "ACK" target
    headers := if insert then i.accessInfo.toList.map (hdr "P-Access-Network-Info")
      else [] }

@[req "REQ-24229-5.1.6.8.2-026" "REQ-24229-5.1.6.8.2-027"]
theorem emergencyAck_accessInfo (t a : String) (i : EmergencyInvite)
    (h : i.accessInfo = some a) :
    (emergencyAck t false i).has "P-Access-Network-Info" = false ∧
      (emergencyAck t true i).headers = [hdr "P-Access-Network-Info" a] := by
  constructor
  · rfl
  · simp [emergencyAck, h]

/-- The equipment identifier is the one the access technology defines. -/
theorem unregistered_equipment_id (i : EmergencyInvite) (e : String)
    (h : i.equipmentId = some e) :
    hdr "P-Preferred-Identity" e ∈ unregisteredAccessHeaders i := by
  simp [unregisteredAccessHeaders, h]

/-- The Contact of the INVITE of an emergency session without registration. -/
def unregisteredContact (i : EmergencyInvite) : Header :=
  { name := "Contact", value := "sip:" ++ i.address ++ ":" ++ toString i.unprotectedPort,
    params := [pv "+sip.instance" i.instanceId] }

/-- Its Via, over UDP. -/
def unregisteredUdpVia (i : EmergencyInvite) : Header :=
  { name := "Via", value := i.address ++ ":" ++ toString i.unprotectedPort,
    params := [flag "rport"] ++ (if i.keep then [flag "keep"] else []) }

/-- Contact and Via carry the UE address and its unprotected port. -/
@[req "REQ-24229-5.1.6.8.2-029"]
theorem unregistered_contact_via (i : EmergencyInvite) (h : i.udp = true) :
    unregisteredContact i ∈ (buildUnregisteredInvite i).headers ∧
      unregisteredUdpVia i ∈ (buildUnregisteredInvite i).headers := by
  constructor
  · simp [buildUnregisteredInvite, unregisteredContact]
  · simp [buildUnregisteredInvite, unregisteredUdpVia, h, String.append_assoc]

/-- The Request-URI of the INVITE is the service URN. -/
@[req "REQ-24229-5.1.6.8.4-002"]
theorem normalRegistrationInvite_urn (urn impu : String) (tel info : Option String)
    (loc : Location) (d : Bool) (contact : String) :
    (normalRegistrationInvite urn impu tel info loc d contact).start =
      .request "INVITE" urn := rfl

/-- With both the management object leaf and the ISIM or USIM file configured, the file takes
precedence for the Timer_Emerg-reg value. -/
@[req "REQ-24229-5.1.6.1-028"]
def emergRegTimerWithBoth (simFile managed : Option Nat) : Option Nat :=
  emergRegTimer simFile managed

/-- The Contact header field of an unregistered emergency request is built from the IP address
and the unprotected port, so it carries neither a public nor a temporary GRUU. -/
@[req "REQ-24229-5.1.6.8.2-014"]
theorem unregistered_contact_no_gruu (i : EmergencyInvite) :
    (unregisteredContact i).value = "sip:" ++ i.address ++ ":" ++ toString i.unprotectedPort ∧
      (unregisteredContact i).params.any (·.name == "gr") = false := ⟨rfl, rfl⟩

/-- Over UDP, the initial RLOS request has the same Contact and Via header fields: the IP
address and the unprotected port, and "rport" without a value. -/
@[req "REQ-24229-L.3.1.7.3.2-017" "REQ-24229-L.3.1.7.3.2-022"]
theorem rlos_contact_and_via (i : EmergencyInvite) (h : i.udp = true) :
    unregisteredContact i ∈ (buildUnregisteredInvite i).headers ∧
      unregisteredUdpVia i ∈ (buildUnregisteredInvite i).headers :=
  unregistered_contact_via i h

/-- P-Access-Network-Info of the initial RLOS request: the current point of attachment. -/
@[req "REQ-24229-L.3.1.7.3.2-015"]
def rlosAccessHeaders (i : EmergencyInvite) : List Header :=
  i.accessInfo.toList.map (hdr "P-Access-Network-Info")

/-- A UE behind a NAT that sent the initial RLOS request over TCP keeps the connection. -/
@[req "REQ-24229-L.3.1.7.3.2-029"]
def rlosKeep (behindNat tcp keepValue : Bool) : Bool × Bool :=
  emergencyKeep behindNat tcp keepValue

end FiveGLean.TS24229
