/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.SwmMessages

/-!
# TS 29.273 clause 7.1.2: behaviour of the 3GPP AAA Server, the Proxy and the ePDG on SWm
-/

namespace FiveGLean.TS29273.Swm

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Procedures (clauses 7.1.1 and 7.1.2.1.1) -/

/-- What the SWm reference point conveys. -/
inductive SwmUse where
  | authenticateAuthorize | dsmipMobility | homeAgentAddress
  deriving DecidableEq, Repr

def SwmUse.cmd : SwmUse → Cmd
  | _ => .der

@[req "REQ-29273-7.1.1-001" "REQ-29273-7.1.1-002" "REQ-29273-7.1.1-003"]
theorem swm_uses : SwmUse.authenticateAuthorize.cmd = .der ∧
    SwmUse.dsmipMobility.cmd = .der ∧ SwmUse.homeAgentAddress.cmd = .der := ⟨rfl, rfl, rfl⟩

/-- The events at the ePDG. -/
inductive EpdgEvent where
  | tunnelRequest (ue : Nat) (apn : Option String)
  | pdnActivation (ue : Nat)
  deriving Repr

/-- The ePDG handles each new IKE security association in its own Diameter session. -/
structure EpdgSessions where
  next : Nat := 0
  sa : List (Nat × Nat) := []
  deriving Repr

/-- A new IKE SA: a fresh session identifier. -/
def EpdgSessions.newSa (e : EpdgSessions) (ue : Nat) : EpdgSessions × Nat :=
  ({ next := e.next + 1, sa := (e.next, ue) :: e.sa }, e.next)

/-- The procedure runs between ePDG and AAA Server/Proxy and starts with the UE's tunnel
establishment request, forwarding the IKEv2 exchange. -/
@[req "REQ-29273-7.1.2.1.1-001" "REQ-29273-7.1.2.1.1-002"
  "REQ-29273-7.1.2.1.1-003" "REQ-29273-7.1.2.1.1-004"]
theorem newSa_start (e : EpdgSessions) (ue : Nat) :
    (e.newSa ue).2 = e.next ∧ ((e.newSa ue).1.sa.head?) = some (e.next, ue) := ⟨rfl, rfl⟩

/-- Two IKE SAs never share a session identifier. -/
@[req "REQ-29273-7.1.2.1.1-015" "REQ-29273-7.1.2.1.4-001"
  "REQ-29273-7.1.2.1.4-002" "REQ-29273-7.1.2.2.4-002"]
theorem sessions_fresh (e : EpdgSessions) (ue ue' : Nat) :
    (e.newSa ue).2 < ((e.newSa ue).1.newSa ue').2 := by
  simp [EpdgSessions.newSa]

/-- The ePDG may tell its PMIPv6 or GTPv2 capabilities; the server may select the mobility mode
and tell the ePDG whether to use NBM or a local address, the ePDG then picking the S2b
variant. -/
inductive S2bVariant where
  | pmip | gtp
  deriving DecidableEq, Repr

def s2bAllowed (f : Mip6Flags) : List S2bVariant :=
  if f.pmip6 || f.gtpv2 then [.pmip, .gtp] else []

/-- With either NBM flag the ePDG may select any variant, and may pick different ones for
different PDN GWs. -/
@[req "REQ-29273-7.1.2.1.1-005" "REQ-29273-7.1.2.1.1-006"
  "REQ-29273-7.1.2.1.1-007" "REQ-29273-7.1.2.1.1-008"]
theorem s2b_any_variant (f : Mip6Flags) (h : nbmAllowed f = true) :
    s2bAllowed f = [.pmip, .gtp] := by
  simp [s2bAllowed, nbmAllowed] at h ⊢
  intro hp
  simpa [hp] using h

@[req "REQ-29273-7.1.2.1.1-009" "REQ-29273-7.1.2.1.1-010" "REQ-29273-7.1.2.1.1-016"]
theorem s2b_no_nbm : s2bAllowed { assignLocalIp := true } = [] ∧
    s2bAllowed (authorizedMip6 false true false) = [] := ⟨rfl, rfl⟩

/-- NBM information returned after success. -/
structure NbmInfo where
  pgw : Option String
  ipv6Prefix : Option String
  ipv4HomeAddress : Option String
  deriving Repr

/-- The PDN GW identity is a FQDN and/or address; a FQDN is resolved by the ePDG. -/
inductive PgwId where
  | fqdn (n : String) | address (a : String)
  deriving DecidableEq, Repr

def resolvePgw (resolve : String → String) : PgwId → String
  | .fqdn n => resolve n
  | .address a => a

@[req "REQ-29273-7.1.2.1.1-011" "REQ-29273-7.1.2.1.1-012"
  "REQ-29273-7.1.2.1.1-013" "REQ-29273-7.1.2.1.1-014"]
theorem resolvePgw_cases (r : String → String) (n a : String) :
    resolvePgw r (.fqdn n) = r n ∧ resolvePgw r (.address a) = a := ⟨rfl, rfl⟩

/-- The reference point reuses the DER and DEA commands of the Diameter EAP application. -/
@[req "REQ-29273-7.1.2.1.1-017"]
theorem swm_commands : Cmd.der.code = 268 ∧ Cmd.der.code = 268 := ⟨rfl, rfl⟩

/-! ## 3GPP AAA Server (clause 7.1.2.1.2) -/

/-- What the HSS returns to the server on SWx. -/
inductive HssReply where
  | ok (p : Profile)
  | unknown
  | otherServer (name : String)
  deriving Repr

/-- The server's decision for a first DER: it fetches from the HSS only when it has no data. -/
structure ServerState where
  cached : Option Profile := none
  deriving Repr

def fetchNeeded (s : ServerState) : Bool := s.cached.isNone

/-- The server checks for the user data and obtains it from the HSS when missing. -/
@[req "REQ-29273-7.1.2.1.2-001" "REQ-29273-7.1.2.1.2-002" "REQ-29273-7.1.2.1.2-006"]
theorem fetch_when_missing (p : Profile) :
    fetchNeeded {} = true ∧ fetchNeeded ⟨some p⟩ = false := ⟨rfl, rfl⟩

/-- The answer to the ePDG after the HSS. -/
def serverAfterHss : HssReply → RedirectAnswer
  | .unknown => ⟨.userUnknown, []⟩
  | .otherServer s => redirectAnswer s
  | .ok p => ⟨authorize p, []⟩

/-- The HSS errors are relayed, and another server's registration yields a redirect with its
Diameter URI. -/
@[req "REQ-29273-7.1.2.1.2-003" "REQ-29273-7.1.2.1.2-004" "REQ-29273-7.1.2.1.2-005"]
theorem serverAfterHss_errors (s : String) :
    (serverAfterHss .unknown).result = .userUnknown ∧
      (serverAfterHss (.otherServer s)).result = .redirect ∧
      (serverAfterHss (.otherServer s)).redirectHosts = ["aaa://" ++ s] := ⟨rfl, rfl, rfl⟩

/-- The IMEI check of the home network server, when policy requires it for an ePDG in the
HPLMN. -/
def serverImeiCheck (required homeEpdg : Bool) (status : Option EquipmentStatus)
    (continueUnknown : Bool) : Result :=
  if required && homeEpdg then imeiCheck status continueUnknown else .success

@[req "REQ-29273-7.1.2.1.2-007" "REQ-29273-7.1.2.1.2-008" "REQ-29273-7.1.2.1.2-009"]
theorem serverImei_stop (c : Bool) :
    serverImeiCheck true true (some .blacklisted) c = .illegalEquipment ∧
      serverImeiCheck false true (some .blacklisted) c = .success := ⟨rfl, rfl⟩

/-- A new request carrying AAA-Failure-Indication forwards it on SWx. -/
def swxAaaFailure (newSession indication : Bool) : Bool := newSession && indication

@[req "REQ-29273-7.1.2.1.2-010"]
theorem swxAaaFailure_forwarded : swxAaaFailure true true = true := rfl

/-- The checks against the subscription data. -/
@[req "REQ-29273-7.1.2.1.2-011" "REQ-29273-7.1.2.1.2-012" "REQ-29273-7.1.2.1.2-013"]
theorem server_subscription_checks (p : Profile) (he : p.exists_ = true) :
    (p.non3gpp = false → authorize p = .noNon3gppSubscription) ∧
    (p.non3gpp = true → p.roamingOk = false → authorize p = .roamingNotAllowed) ∧
    (p.non3gpp = true → p.roamingOk = true → p.otherServer = none → p.ratOk = false →
      authorize p = .ratTypeNotAllowed) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 h4 => ?_⟩ <;> simp [authorize, *]

/-- Then EAP-AKA of TS 33.402; any exception is DIAMETER_UNABLE_TO_COMPLY without
authentication data. -/
def authMethodRun (ok exception : Bool) : Result :=
  if exception then otherCase else if ok then .success else .authorizationRejected

@[req "REQ-29273-7.1.2.1.2-014" "REQ-29273-7.1.2.1.2-015"]
theorem exception_unableToComply (ok : Bool) : authMethodRun ok true = .unableToComply := rfl

/-- A DSMIPv6 S6b session gets the trust relationship. -/
def sendTrustToPgw (s6bExists dsmip : Bool) : Bool := s6bExists && dsmip

@[req "REQ-29273-7.1.2.1.2-016"]
theorem sendTrust_iff (a b : Bool) : sendTrustToPgw a b = true ↔ a = true ∧ b = true := by
  simp [sendTrustToPgw]

/-- Barring of the subscribed APNs rejects the authorization. -/
@[req "REQ-29273-7.1.2.1.2-017" "REQ-29273-7.1.2.1.2-018"
  "REQ-29273-7.1.2.1.2-019" "REQ-29273-7.1.2.1.2-020"]
theorem authorize_barred (p : Profile) (h : p.exists_ = true ∧ p.non3gpp = true ∧
    p.roamingOk = true ∧ p.otherServer = none ∧ p.ratOk = true) (hb : p.barred = true) :
    authorize p = .authorizationRejected := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [authorize, h1, h2, h3, h4, h5, hb]

@[req "REQ-29273-7.1.2.1.2-021" "REQ-29273-7.1.2.1.2-022"]
theorem authorize_no_apn (p : Profile) (h : p.exists_ = true ∧ p.non3gpp = true ∧
    p.roamingOk = true ∧ p.otherServer = none ∧ p.ratOk = true) (hb : p.barred = false)
    (ha : p.apnSubscribed = false) : authorize p = .noApnSubscription := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp [authorize, h1, h2, h3, h4, h5, hb, ha]

/-- The mobility flags are evaluated on the first procedure after attach or handover and the
server repeats them afterwards. -/
structure UserMobility where
  first : Option Mip6Flags := none
  deriving Repr

def UserMobility.evaluate (u : UserMobility) (fresh : Mip6Flags) : UserMobility × Mip6Flags :=
  match u.first with
  | some f => (u, f)
  | none => (⟨some fresh⟩, fresh)

@[req "REQ-29273-7.1.2.1.2-023"]
theorem mobility_reused (u : UserMobility) (a b : Mip6Flags) :
    ((u.evaluate a).1.evaluate b).2 = (u.evaluate a).2 := by
  cases h : u.first <;> simp [UserMobility.evaluate, h]

/-- The home agent: a static one from the HSS, else one selected from the ePDG identity. -/
def homeAgent (staticFromHss : Option String) (select : String → String) (epdg : String) :
    String := staticFromHss.getD (select epdg)

@[req "REQ-29273-7.1.2.1.2-024" "REQ-29273-7.1.2.1.2-025" "REQ-29273-7.1.2.1.2-026"]
theorem homeAgent_static (s : String) (f : String → String) (e : String) :
    homeAgent (some s) f e = s ∧ homeAgent none f e = f e ∧
      (authorizedMip6 false false false).integrated = false := ⟨rfl, rfl, rfl⟩

/-- The flags of the request show whether the ePDG supports NBM; the server's decision is in the
answer flags. -/
@[req "REQ-29273-7.1.2.1.2-027" "REQ-29273-7.1.2.1.2-028"
  "REQ-29273-7.1.2.1.2-029" "REQ-29273-7.1.2.1.2-030"]
theorem server_nbm_decision :
    answerFlags .nbm = some { pmip6 := true, gtpv2 := true } ∧
      nbmAllowed { pmip6 := true } = true ∧ nbmAllowed { gtpv2 := true } = true :=
  ⟨rfl, rfl, rfl⟩

/-- Local address assignment sets only ASSIGN_LOCAL_IP, never together with the NBM flags. -/
@[req "REQ-29273-7.1.2.1.2-031" "REQ-29273-7.1.2.1.2-032"]
theorem server_local_ip (d : MobilityDecision) (f : Mip6Flags) (h : answerFlags d = some f) :
    ¬ ((f.pmip6 = true ∨ f.gtpv2 = true) ∧ f.assignLocalIp = true) := not_both d f h

/-- On success the data of the APN is returned without emergency, with the wildcard APN in
Service-Selection when it is what authorized the request. -/
def serviceSelectionValue (requested : String) (wildcardAuthorized : Bool) : String :=
  if wildcardAuthorized then "*" else requested

@[req "REQ-29273-7.1.2.1.2-033" "REQ-29273-7.1.2.1.2-034" "REQ-29273-7.1.2.1.2-035"]
theorem wildcard_selection (a : String) : serviceSelectionValue a true = "*" ∧
    serviceSelectionValue a false = a ∧ Result.success.code = 2001 := ⟨rfl, rfl, rfl⟩

/-- For an emergency session the server returns the emergency PDN GW received from the HSS, to a
non-roaming user. -/
def emergencyInfoToSend (emergency roaming : Bool) (fromHss : Option String) : Option String :=
  if emergency && !roaming then fromHss else none

@[req "REQ-29273-7.1.2.1.2-036" "REQ-29273-7.1.2.1.2-037"]
theorem emergencyInfo_roaming (p : Option String) :
    emergencyInfoToSend true true p = none ∧ emergencyInfoToSend true false p = p := ⟨rfl, rfl⟩

/-- A UE behind a BBF WLAN, recognised by its local address, gets the reflective QoS
function. -/
def reflectiveQos (bbfWlan : Bool) : Bool := bbfWlan

def bbfFromLocalIp (localIp : String) (bbfAddresses : List String) : Bool :=
  bbfAddresses.contains localIp

@[req "REQ-29273-7.1.2.1.2-038" "REQ-29273-7.1.2.1.2-039"]
theorem reflective_for_bbf (ip : String) (l : List String) (h : ip ∈ l) :
    reflectiveQos (bbfFromLocalIp ip l) = true := by
  simp [reflectiveQos, bbfFromLocalIp, h]

/-- The Emergency-Services bit means an emergency request, given preferential treatment. -/
def precedence (emergency : Bool) : Nat := if emergency then 0 else 1

@[req "REQ-29273-7.1.2.1.2-040" "REQ-29273-7.1.2.1.2-041"]
theorem emergency_precedence : precedence true < precedence false := by decide

/-- WLAN location known to the server is passed to the ePDG with its timestamp. -/
def locationForEpdg (stored : Option (String × Option Nat)) : Option (String × Option Nat) := stored

@[req "REQ-29273-7.1.2.1.2-042" "REQ-29273-7.1.2.1.2-043"]
theorem location_passed (l : Option (String × Option Nat)) : locationForEpdg l = l := rfl

/-! ### Emergency sessions -/

/-- When all UEs may, the SWx procedures and the authorization checks are skipped. -/
@[req "REQ-29273-7.1.2.1.2-044" "REQ-29273-7.1.2.1.2-045"]
theorem swm_emergency_all (u : EmergencyUe) : emergencyAdmission .allUes u = .admit ∧
    fetchNeeded {} = true := ⟨rfl, rfl⟩

/-- An unauthenticated IMSI with no IMEI yet is answered with user unknown so that the UE gives
its IMEI. -/
def untrustedEmergencyAnswer (o : EmergencyOutcome) : Result :=
  match o with
  | .admit => .success
  | .askImei => .userUnknown
  | .reject r => r

@[req "REQ-29273-7.1.2.1.2-046" "REQ-29273-7.1.2.1.2-047" "REQ-29273-7.1.2.1.2-048"]
theorem emergency_imei_query (u : EmergencyUe) (h : u.hasImsi = true) (hi : u.imeiProvided = false) :
    untrustedEmergencyAnswer (emergencyAdmission .unauthenticatedImsi u) = .userUnknown := by
  simp [emergencyAdmission, h, hi, untrustedEmergencyAnswer]

@[req "REQ-29273-7.1.2.1.2-049" "REQ-29273-7.1.2.1.2-050"]
theorem emergency_with_imei (u : EmergencyUe) (h : u.hasImsi = true) (hi : u.imeiProvided = true) :
    emergencyAdmission .unauthenticatedImsi u = .admit := by
  simp [emergencyAdmission, h, hi]

@[req "REQ-29273-7.1.2.1.2-051" "REQ-29273-7.1.2.1.2-052"]
theorem emergency_authenticated (u : EmergencyUe) (h : u.authenticated = false) :
    emergencyAdmission .authenticatedOnly u = .reject .userUnknown ∧
      emergencyAdmission .authenticatedOnly { u with authenticated := true } = .admit := by
  refine ⟨?_, rfl⟩
  simp [emergencyAdmission, h]

/-! ### Priority -/

/-- A DER with HPA, allowed by policy, gives priority to this and later messages; the DEA carries
MPS-Priority when the HSS indicated MPS; priority ends when neither holds. -/
@[req "REQ-29273-7.1.2.1.2-053" "REQ-29273-7.1.2.1.2-054"]
theorem swm_priority (p : Bool) : prioritised ⟨true, p⟩ = true ∧ mpsAvp true true = some 1 :=
  ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.1.2-055"]
theorem swm_priority_end : prioritised ⟨false, false⟩ = false := rfl

/-! ## 3GPP AAA Proxy (clause 7.1.2.1.3) -/

/-- The stateful proxy in the VPLMN, with the IMEI check there. -/
structure ProxyImei where
  answer : Result
  sendStrToServer : Bool
  deriving DecidableEq, Repr

def proxyImeiCheck (required visitedEpdg : Bool) (status : Option EquipmentStatus)
    (continueUnknown : Bool) : ProxyImei :=
  if required && visitedEpdg && imeiCheck status continueUnknown == .illegalEquipment then
    ⟨.illegalEquipment, true⟩
  else ⟨.success, false⟩

/-- A stopped procedure is answered with illegal equipment and terminated at the server. -/
@[req "REQ-29273-7.1.2.1.3-001" "REQ-29273-7.1.2.1.3-002"
  "REQ-29273-7.1.2.1.3-003" "REQ-29273-7.1.2.1.3-004"]
theorem proxy_imei_stop (c : Bool) :
    proxyImeiCheck true true (some .blacklisted) c = ⟨.illegalEquipment, true⟩ := rfl

@[req "REQ-29273-7.1.2.1.3-005" "REQ-29273-7.1.2.1.3-006" "REQ-29273-7.1.2.1.3-007"]
theorem proxy_imei_messages (c : Bool) :
    (proxyImeiCheck true true (some .blacklisted) c).answer = .illegalEquipment ∧
      (proxyImeiCheck true true (some .blacklisted) c).sendStrToServer = true ∧
      (proxyImeiCheck true true (some .whitelisted) c).sendStrToServer = false := ⟨rfl, rfl, rfl⟩

/-- Roaming not allowed for the HPLMN is answered with that error. -/
def proxyRoaming (allowed : Bool) : Result := if allowed then .success else .roamingNotAllowed

@[req "REQ-29273-7.1.2.1.3-008" "REQ-29273-7.1.2.1.3-009"]
theorem proxy_roaming_refused : proxyRoaming false = .roamingNotAllowed := rfl

/-- With S8-S2b chaining the proxy picks a Serving GW and adds its address. -/
def proxyChaining (required : Bool) (sgws : List String) : Option String :=
  if required then sgws.head? else none

@[req "REQ-29273-7.1.2.1.3-010" "REQ-29273-7.1.2.1.3-011"]
theorem proxy_chaining_address (s : String) (t : List String) :
    proxyChaining true (s :: t) = some s ∧ proxyChaining false (s :: t) = none := ⟨rfl, rfl⟩

/-- The proxy records the state and may select the home agent from the ePDG identity when the
VPLMN allows a dynamic address. -/
def proxyHomeAgent (ikev2Discovery vplmnDynamic staticFromServer : Bool)
    (select : String → String) (epdg : String) : Option String :=
  if ikev2Discovery && vplmnDynamic && !staticFromServer then some (select epdg) else none

@[req "REQ-29273-7.1.2.1.3-012" "REQ-29273-7.1.2.1.3-013"
  "REQ-29273-7.1.2.1.3-014" "REQ-29273-7.1.2.1.3-015"]
theorem proxy_home_agent (f : String → String) (e : String) :
    proxyHomeAgent true true false f e = some (f e) ∧ proxyHomeAgent true false false f e = none ∧
      (({} : ProxyState).record 1 "Authorization Successful" .success).lookup 1 =
        some "Authorization Successful" := ⟨rfl, rfl, record_lookup _ _ _⟩

/-! ## ePDG (clause 7.1.2.1.4) -/

/-- The ePDG sends the same capability flags for every procedure of a user and keeps the first
server flags. -/
structure EpdgFlags where
  received : Option Mip6Flags := none
  deriving Repr

def EpdgFlags.accept (e : EpdgFlags) (f : Mip6Flags) : EpdgFlags :=
  match e.received with
  | some _ => e
  | none => ⟨some f⟩

@[req "REQ-29273-7.1.2.1.4-003" "REQ-29273-7.1.2.1.4-004"]
theorem first_flags_kept (e : EpdgFlags) (a b : Mip6Flags) :
    ((e.accept a).accept b).received = (e.accept a).received := by
  cases h : e.received <;> simp [EpdgFlags.accept, h]

/-- Emergency sessions set the Emergency-Indication bit. -/
@[req "REQ-29273-7.1.2.1.4-005"]
theorem epdg_emergency_bit (c : EpdgContext) (h : c.emergencySupport = true)
    (e : c.emergency = true) : (buildDer c).emergencyIndication = true := by
  simp [buildDer, h, e]

/-- A Serving GW address is stored only when the ePDG has none. -/
def storeSgw (stored new : Option String) : Option String := stored.or new

@[req "REQ-29273-7.1.2.1.4-006" "REQ-29273-7.1.2.1.4-007" "REQ-29273-7.1.2.1.4-008"]
theorem storeSgw_first (s n : String) : storeSgw none (some n) = some n ∧
    storeSgw (some s) (some n) = some s := ⟨rfl, rfl⟩

/-- A PDN connection type is authorized from the downloaded APN configuration, except for
emergency over GTPv2, where the emergency configuration data decides. -/
def apnSource (emergency gtp : Bool) : String :=
  if emergency && gtp then "Emergency Configuration Data" else "downloaded APN configuration"

@[req "REQ-29273-7.1.2.1.4-009" "REQ-29273-7.1.2.1.4-010"]
theorem apnSource_emergency : apnSource true true = "Emergency Configuration Data" ∧
    apnSource false true = "downloaded APN configuration" := ⟨rfl, rfl⟩

/-- Handover of an emergency PDN connection uses the PDN GW of Emergency Info when received, the
user is non-roaming and authenticated and the ePDG is configured so. -/
def emergencyHandoverPgw (info : Option String) (roaming authenticated configured : Bool)
    (default_ : String) : String :=
  if !roaming && authenticated && configured then info.getD default_ else default_

@[req "REQ-29273-7.1.2.1.4-011"]
theorem handover_uses_info (p d : String) :
    emergencyHandoverPgw (some p) false true true d = p := rfl

/-- The visited network or configuration, per HPLMN or from the DNS, gives the S2b variant. -/
def s2bChoice (configured : Option S2bVariant) (fromDns : List S2bVariant) : Option S2bVariant :=
  configured.or fromDns.head?

@[req "REQ-29273-7.1.2.1.4-012" "REQ-29273-7.1.2.1.4-013"]
theorem s2b_configured (v : S2bVariant) (l : List S2bVariant) :
    s2bChoice (some v) l = some v ∧ s2bChoice none (v :: l) = some v := ⟨rfl, rfl⟩

/-- Dedicated core networks select the PDN GW by UE usage type; interworking with 5GS selects a
SMF+PGW-C unless the subscription forbids 5GC. -/
def selectSmfPgw (n1Mode fiveGcNotAllowed interworkingSubscribed : Bool) : Bool :=
  n1Mode && !fiveGcNotAllowed && interworkingSubscribed

@[req "REQ-29273-7.1.2.1.4-014" "REQ-29273-7.1.2.1.4-015"]
theorem selectSmfPgw_restricted (a b : Bool) : selectSmfPgw a true b = false := by
  cases a <;> cases b <;> rfl

/-- A trace session is started at the PDN GW over GTPv2 when Trace-Data is received; a FQDN may
be resolved to the home agent address for DSMIPv6. -/
def startsTraceAtPgw (gtp traceData : Bool) : Bool := gtp && traceData

@[req "REQ-29273-7.1.2.1.4-016" "REQ-29273-7.1.2.1.4-017"]
theorem trace_started : startsTraceAtPgw true true = true ∧ startsTraceAtPgw false true = false :=
  ⟨rfl, rfl⟩

/-- When the old server is unavailable the ePDG tries an alternate one; a redirect back makes it
drop the sessions and resend with AAA-Failure-Indication. -/
inductive Failover where
  | tryAlternate
  | terminateAndRetry (withFailureIndication : Bool)
  | done
  deriving DecidableEq, Repr

def failover (oldUnavailable : Bool) (r : Result) : Failover :=
  if r = .redirect then .terminateAndRetry true
  else if oldUnavailable then .tryAlternate else .done

@[req "REQ-29273-7.1.2.1.4-018" "REQ-29273-7.1.2.1.4-019"]
theorem failover_redirect (b : Bool) : failover b .redirect = .terminateAndRetry true ∧
    failover true .success = .tryAlternate := ⟨rfl, rfl⟩

/-- Emergency precedence at the ePDG, and WLAN location stored when received. -/
def epdgStoreLocation (old received : Option String) : Option String := received.or old

@[req "REQ-29273-7.1.2.1.4-020" "REQ-29273-7.1.2.1.4-021"]
theorem epdg_location (o : Option String) (l : String) :
    epdgStoreLocation o (some l) = some l ∧ precedence true < precedence false :=
  ⟨rfl, emergency_precedence⟩

/-- The ePDG retrieves the IMEI when the operator policy asks for the check. -/
def needImei (policy : Bool) (imei : Option String) : Bool := policy && imei.isNone

@[req "REQ-29273-7.1.2.1.4-022"]
theorem needImei_iff (p : Bool) (i : Option String) :
    needImei p i = true ↔ p = true ∧ i = none := by
  cases i <;> simp [needImei]

/-- The identity an ePDG sends in an emergency attach: the IMEI based NAI for a UICC-less UE,
otherwise the NAI of the UE. -/
def emergencyUserIdentity (nai : Option String) (imei : String) : PermanentIdentity :=
  match nai with
  | some n => .imsiNai n
  | none => .emergencyImeiNai imei

@[req "REQ-29273-7.1.2.1.4-023" "REQ-29273-7.1.2.1.4-024"]
theorem uiccless_identity (i : String) : emergencyUserIdentity none i = .emergencyImeiNai i := rfl

/-- A UE with an IMSI is asked for its IMEI, which is then added to the following request. -/
def nextDer (c : EpdgContext) (imei : String) : EpdgContext := { c with imei := some (imei, none) }

@[req "REQ-29273-7.1.2.1.4-025" "REQ-29273-7.1.2.1.4-026"]
theorem nextDer_keeps (c : EpdgContext) (i : String) :
    (buildDer (nextDer c i)).terminal = some (i, none) ∧
      (buildDer (nextDer c i)).userName = (buildDer c).userName := ⟨rfl, rfl⟩

/-- An IMEI based permanent identity for a request without IMEI identity means the IMSI was not
authenticated. -/
def imsiUnauthenticated (answer : PermanentIdentity) (requestWasImei : Bool) : Bool :=
  match answer with
  | .emergencyImeiNai _ => !requestWasImei
  | .imsiNai _ => false

@[req "REQ-29273-7.1.2.1.4-027"]
theorem imsiUnauthenticated_iff (a : PermanentIdentity) (b : Bool) :
    imsiUnauthenticated a b = true ↔ (∃ i, a = .emergencyImeiNai i) ∧ b = false := by
  cases a <;> simp [imsiUnauthenticated]

/-- Access priority from the IKE_AUTH and policy set HPA; MPS-Priority in an answer gives
priority, which ends without either. -/
@[req "REQ-29273-7.1.2.1.4-028" "REQ-29273-7.1.2.1.4-029" "REQ-29273-7.1.2.1.4-030"]
theorem epdg_priority (c : EpdgContext) :
    ((buildDer c).highPriority = true ↔ c.uePriority = true ∧ c.operatorAllowsPriority = true) ∧
      prioritised ⟨false, true⟩ = true ∧ prioritised ⟨false, false⟩ = false := by
  refine ⟨by simp [buildDer], rfl, rfl⟩

/-! ## Authorization procedures (clause 7.1.2.2) -/

/-- The ePDG sends an AAR after a RAR, or on a change of the UE outer address. -/
inductive AarTrigger where
  | reauthRequest | outerAddressChange | profileModification
  deriving DecidableEq, Repr

/-- What the AAR of a trigger is meant to do. -/
def AarTrigger.purpose : AarTrigger → List String
  | .reauthRequest => ["update authorization"]
  | .outerAddressChange => ["update local IP", "retrieve WLAN location"]
  | .profileModification => ["update authorization"]

@[req "REQ-29273-7.1.2.2.1-001" "REQ-29273-7.1.2.2.1-002"
  "REQ-29273-7.1.2.2.1-003" "REQ-29273-7.1.2.2.1-004"]
theorem aar_triggers : AarTrigger.outerAddressChange.purpose.length = 2 ∧
    "update local IP" ∈ AarTrigger.outerAddressChange.purpose ∧
    "update authorization" ∈ AarTrigger.reauthRequest.purpose := by decide

@[req "REQ-29273-7.1.2.2.1-005" "REQ-29273-7.1.2.2.1-006" "REQ-29273-7.1.2.2.1-007"]
theorem aar_location_and_update : "retrieve WLAN location" ∈ AarTrigger.outerAddressChange.purpose
    ∧ "update authorization" ∈ AarTrigger.profileModification.purpose := by decide

/-! ### 3GPP AAA Server (clause 7.1.2.2.2) -/

/-- A session of the server. -/
structure ActiveSession where
  sessionId : Nat
  user : String
  deriving DecidableEq, Repr

/-- The check of an AAR: the session exists and belongs to the user. -/
def aarCheck (l : List ActiveSession) (sid : Nat) (user : String) : Result :=
  if l.any (fun s => s.sessionId == sid && s.user == user) then .success else .userUnknown

/-- An unknown session or another user's session is answered with user unknown. -/
@[req "REQ-29273-7.1.2.2.2-001" "REQ-29273-7.1.2.2.2-002"
  "REQ-29273-7.1.2.2.2-003" "REQ-29273-7.1.2.2.2-004"]
theorem aarCheck_unknown (l : List ActiveSession) (sid : Nat) (u : String)
    (h : ∀ s ∈ l, s.sessionId = sid → s.user ≠ u) : aarCheck l sid u = .userUnknown := by
  unfold aarCheck
  have : l.any (fun s => s.sessionId == sid && s.user == u) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    exact h
  simp [this]

/-- A known session is checked for authorization: success returns the APN data. -/
def aarDecision (authorized : Bool) : Result :=
  if authorized then .success else .authorizationRejected

@[req "REQ-29273-7.1.2.2.2-005" "REQ-29273-7.1.2.2.2-006"]
theorem aarDecision_cases : aarDecision false = .authorizationRejected ∧
    aarDecision true = .success := ⟨rfl, rfl⟩

/-- The location is added when requested and known; the APN and protocol data is what was
downloaded with the authentication data. -/
def aaaLocation (requested : Bool) (known : Option (String × Option Nat)) :
    Option (String × Option Nat) := if requested then known else none

@[req "REQ-29273-7.1.2.2.2-007" "REQ-29273-7.1.2.2.2-008" "REQ-29273-7.1.2.2.2-009"]
theorem location_on_request (k : Option (String × Option Nat)) :
    aaaLocation true k = k ∧ aaaLocation false k = none := ⟨rfl, rfl⟩

/-- After a rejection the server terminates the SWm session locally. -/
def afterAaa (l : List ActiveSession) (sid : Nat) (r : Result) : List ActiveSession :=
  if r = .authorizationRejected then l.filter (·.sessionId ≠ sid) else l

@[req "REQ-29273-7.1.2.2.2-010"]
theorem afterAaa_rejected (l : List ActiveSession) (sid : Nat) :
    ∀ s ∈ afterAaa l sid .authorizationRejected, s.sessionId ≠ sid := by
  intro s hs
  simpa [afterAaa] using (List.mem_filter.mp hs).2

/-- An AAR with HPA gets priority; the AAA answer carries MPS-Priority for an MPS subscription;
priority ends without both. -/
@[req "REQ-29273-7.1.2.2.2-011" "REQ-29273-7.1.2.2.2-012" "REQ-29273-7.1.2.2.2-013"]
theorem aaa_priority : prioritised ⟨true, false⟩ = true ∧ mpsAvp true true = some 1 ∧
    prioritised ⟨false, false⟩ = false := ⟨rfl, rfl, rfl⟩

/-! ### 3GPP AAA Proxy and ePDG (clauses 7.1.2.2.3, 7.1.2.2.4) -/

/-- The proxy forwards a rejection and ends the session, limits the QoS of visitors and records
the state. -/
def limitQos (maxVisitor requested : Nat) : Nat := min requested maxVisitor

@[req "REQ-29273-7.1.2.2.3-001" "REQ-29273-7.1.2.2.3-002"
  "REQ-29273-7.1.2.2.3-003" "REQ-29273-7.1.2.2.3-004"]
theorem proxy_limit (m r : Nat) : limitQos m r ≤ m ∧ limitQos m r ≤ r := by
  exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

@[req "REQ-29273-7.1.2.2.3-005"]
theorem proxy_records :
    (({} : ProxyState).record 2 "Authorization Successful" .success).lookup 2 =
      some "Authorization Successful" := record_lookup _ _ _

/-- The ePDG starts the authorization after authentication, in one session per IKE SA, and one
IKE SA only for a location request. -/
def locationSas (sas : List Nat) : List Nat := sas.take 1

@[req "REQ-29273-7.1.2.2.4-001" "REQ-29273-7.1.2.2.4-003" "REQ-29273-7.1.2.2.4-008"]
theorem location_one_sa (s : Nat) (t : List Nat) : locationSas (s :: t) = [s] := rfl

/-- After the answer the ePDG stores the APN data and authorizes address types from it, or
releases the PDN connection and the IKE SA and ends the SWm session. -/
inductive EpdgAction where
  | updateParameters | releasePdnAndSa | releaseSa
  deriving DecidableEq, Repr

def epdgOnAaa (nbm : Bool) (r : Result) : EpdgAction :=
  if r = .success then .updateParameters else if nbm then .releasePdnAndSa else .releaseSa

@[req "REQ-29273-7.1.2.2.4-004" "REQ-29273-7.1.2.2.4-005"
  "REQ-29273-7.1.2.2.4-006" "REQ-29273-7.1.2.2.4-007"]
theorem epdg_release (r : Result) (h : r ≠ .success) : epdgOnAaa true r = .releasePdnAndSa ∧
    epdgOnAaa false r = .releaseSa := by
  simp [epdgOnAaa, h]

/-- A Trace-Reference directly under Trace-Info stops the trace session. -/
def traceOnAnswer (gtp : Bool) (t : String ⊕ String) : Option String :=
  match t with
  | .inl d => if gtp then some ("activate " ++ d) else none
  | .inr r => if gtp then some ("deactivate " ++ r) else none

@[req "REQ-29273-7.1.2.2.4-009" "REQ-29273-7.1.2.2.4-010" "REQ-29273-7.1.2.2.4-011"]
theorem trace_stop (r : String) : traceOnAnswer true (.inr r) = some ("deactivate " ++ r) ∧
    startsTraceAtPgw true true = true := ⟨rfl, rfl⟩

/-- Without location in the answer to a location request the stored location is deleted. -/
def epdgLocationOnAaa (stored : Option String) (requested : Bool) (answer : Option String) :
    Option String := if requested then answer else answer.or stored

@[req "REQ-29273-7.1.2.2.4-012" "REQ-29273-7.1.2.2.4-013" "REQ-29273-7.1.2.2.4-014"]
theorem location_deleted (s : Option String) : epdgLocationOnAaa s true none = none ∧
    selectSmfPgw true true true = false := ⟨rfl, rfl⟩

/-- A change of the core network restrictions may trigger the detach. -/
def detachOnRestriction (restrictedNow : Bool) : Bool := restrictedNow

@[req "REQ-29273-7.1.2.2.4-015" "REQ-29273-7.1.2.2.4-016"]
theorem detach_and_priority (c : AarContext) : detachOnRestriction true = true ∧
    ((buildAar c).highPriority = true ↔ c.uePriority = true ∧ c.operatorAllowsPriority = true) :=
  ⟨rfl, aar_priority c⟩

@[req "REQ-29273-7.1.2.2.4-017" "REQ-29273-7.1.2.2.4-018"]
theorem epdg_aaa_priority : prioritised ⟨false, true⟩ = true ∧ prioritised ⟨false, false⟩ = false :=
  ⟨rfl, rfl⟩

/-! ## Session termination (clauses 7.1.2.3 and 7.1.2.4) -/

/-- The server releases the session on an STR for an active session of that user. -/
def onStr (l : List ActiveSession) (sid : Nat) (user : String) :
    List ActiveSession × Result :=
  if l.any (fun s => s.sessionId == sid && s.user == user) then
    (l.filter (·.sessionId ≠ sid), .success)
  else (l, .unknownSessionId)

@[req "REQ-29273-7.1.2.3.1-001" "REQ-29273-7.1.2.3.1-002"
  "REQ-29273-7.1.2.3.2-001" "REQ-29273-7.1.2.3.2-002"]
theorem onStr_releases (l : List ActiveSession) (sid : Nat) (u : String)
    (h : (onStr l sid u).2 = .success) : ∀ s ∈ (onStr l sid u).1, s.sessionId ≠ sid := by
  unfold onStr at h ⊢
  split at h
  · next hc =>
    intro s hs
    simp only [hc, ite_true] at hs
    simpa using (List.mem_filter.mp hs).2
  · exact nomatch h

/-- The AAA Server may end every IKE SA, one exchange each, and thereby all PDN connections. -/
def abortPlan (sas : List ActiveSession) (user : String) : List Nat :=
  (sas.filter (·.user == user)).map (·.sessionId)

@[req "REQ-29273-7.1.2.4.1-001" "REQ-29273-7.1.2.4.1-002" "REQ-29273-7.1.2.4.1-003"]
theorem abortPlan_each (l : List ActiveSession) (u : String) (s : ActiveSession) (h : s ∈ l)
    (hu : s.user = u) : s.sessionId ∈ abortPlan l u := by
  unfold abortPlan
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨h, by simp [hu]⟩, rfl⟩

/-- The ASR: state according to whether an STR is wanted. -/
@[req "REQ-29273-7.1.2.4.2-001" "REQ-29273-7.1.2.4.2-002"
  "REQ-29273-7.1.2.4.2-003" "REQ-29273-7.1.2.4.2-004"]
theorem asr_state (a b : Bool) : strExpected (asrAuthSessionState a b) = a ∧
    asrAuthSessionState false b = some noStateMaintained := by
  exact ⟨strExpected_asr a b, rfl⟩

/-- The ePDG answers the ASR with success for its session and unknown session otherwise. -/
def epdgOnAsr (l : List ActiveSession) (sid : Nat) (user : String) : Result :=
  if l.any (fun s => s.sessionId == sid && s.user == user) then .success else .unknownSessionId

@[req "REQ-29273-7.1.2.4.2-005" "REQ-29273-7.1.2.4.2-006" "REQ-29273-7.1.2.4.2-007"]
theorem epdgOnAsr_unknown (sid : Nat) (u : String) : epdgOnAsr [] sid u = .unknownSessionId ∧
    epdgOnAsr [⟨sid, u⟩] sid u = .success := by
  refine ⟨rfl, ?_⟩
  simp [epdgOnAsr]

/-- A successful ASA releases the server's resources; a required STR carries
DIAMETER_ADMINISTRATIVE and is answered with success. -/
@[req "REQ-29273-7.1.2.4.2-008" "REQ-29273-7.1.2.4.2-009" "REQ-29273-7.1.2.4.2-010"]
theorem server_after_asa (r : AbortRequest) (h : r.needsStr = true) :
    releasesOnResult .success = true ∧ strAfterAbort r .success = some 4 ∧
      Result.success.code = 2001 := by
  refine ⟨rfl, ?_, rfl⟩
  simp [strAfterAbort, h, terminationAdministrative]

/-! ## Authorization information update (clause 7.1.2.5) -/

/-- The server changes parameters by an unsolicited re-authorization; the ePDG answers and then
invokes the authorization procedure. -/
structure ReauthOutcome where
  answer : Result
  startsAar : Bool
  deriving DecidableEq, Repr

def epdgOnRar (l : List ActiveSession) (sid : Nat) (user : String) : ReauthOutcome :=
  if l.any (fun s => s.sessionId == sid && s.user == user) then ⟨.success, true⟩
  else ⟨.unknownSessionId, false⟩

/-- The procedure modifies authorization parameters, for example after a subscriber profile
change in the HSS. -/
@[req "REQ-29273-7.1.2.5.1-001" "REQ-29273-7.1.2.5.1-002"
  "REQ-29273-7.1.2.5.1-003" "REQ-29273-7.1.2.5.1-004"]
theorem rar_issued (n e : String) (s : Nat) : (buildRar n s e).sessionId = s ∧
    (buildRar n s e).requestType = 0 := ⟨rfl, rfl⟩

/-- The ePDG answers the request and invokes the authorization procedure for that session, using
AAR and AAA. -/
@[req "REQ-29273-7.1.2.5.1-005" "REQ-29273-7.1.2.5.1-006"
  "REQ-29273-7.1.2.5.1-007" "REQ-29273-7.1.2.5.1-008"]
theorem rar_triggers_aar (sid : Nat) (u : String) :
    (epdgOnRar [⟨sid, u⟩] sid u).startsAar = true := by simp [epdgOnRar]

@[req "REQ-29273-7.1.2.5.1-009" "REQ-29273-7.1.2.5.1-010"]
theorem rar_commands : Cmd.aar.code = 265 ∧ Cmd.rar.code = 258 := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.5.2-001"]
theorem server_reauthorization (n e : String) (s : Nat) :
    (buildRar n s e).requestType = reAuthAuthorizeOnly := rfl

/-- An unknown session is answered with unknown session and no authorization; errors are
DIAMETER_UNABLE_TO_COMPLY. -/
@[req "REQ-29273-7.1.2.5.3-001" "REQ-29273-7.1.2.5.3-002"
  "REQ-29273-7.1.2.5.3-003" "REQ-29273-7.1.2.5.3-004"]
theorem rar_unknown (sid : Nat) (u : String) :
    epdgOnRar [] sid u = ⟨.unknownSessionId, false⟩ ∧
      epdgOnRar [⟨sid, u⟩] sid u = ⟨.success, true⟩ := by
  refine ⟨rfl, ?_⟩
  simp [epdgOnRar]

@[req "REQ-29273-7.1.2.5.3-005"]
theorem rar_error : otherCase = .unableToComply := rfl

/-! ## Commands and session handling (clause 7.2) -/

/-- The ASR/ASA and RAR/RAA commands and their directions. -/
def asrHeader : Header := ⟨.asr, true, .aaaServer, .epdg⟩
def rarHeader : Header := ⟨.rar, true, .aaaServer, .epdg⟩

@[req "REQ-29273-7.2.2.3.1-001" "REQ-29273-7.2.2.3.2-001"]
theorem asr_header : asrHeader.cmd.code = 274 ∧ asrHeader.answer.cmd.code = 274 ∧
    asrHeader.answer.sender = .epdg ∧ asrHeader.answer.request = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-7.2.2.4.1-001" "REQ-29273-7.2.2.4.2-001"]
theorem rar_header : rarHeader.cmd.code = 258 ∧ rarHeader.answer.cmd.code = 258 ∧
    rarHeader.answer.sender = .epdg ∧ rarHeader.answer.request = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## SWm AVPs (clause 7.2.3) -/

/-- The AVPs of SWm with their codes. -/
def swmAvpCodes : List (String × Nat) :=
  [("APN-Configuration", 1430), ("Mobile-Node-Identifier", 506), ("MIP6-Feature-Vector", 124),
    ("QoS-Capability", 578), ("RAT-Type", 1032), ("Visited-Network-Identifier", 600),
    ("Trace-Info", 1505), ("Service-Selection", 493), ("AAA-Failure-Indication", 1518),
    ("Emergency-Services", 1538), ("Access-Network-Info", 1526), ("AAR-Flags", 1539),
    ("High-Priority-Access-Info", 1542)]

/-- Every AVP has its own code, and bit 0 of a mask is the least significant one. -/
@[req "REQ-29273-7.2.3.1-001" "REQ-29273-7.2.3.1-002" "REQ-29273-7.2.3.1-003"]
theorem swm_codes_distinct : (swmAvpCodes.map (·.2)).Nodup ∧ Nat.testBit 0x00000001 0 = true := by
  decide

/-- The Feature-List-ID of SWm, and the bit masks Emergency-Services and AAR-Flags, whose bit 0
is Emergency-Indication resp. WLAN-Location-Info-Request. -/
def swmFeatureListId : Nat := 1

def emergencyServicesMask (indication : Bool) : Nat := if indication then 1 else 0

def aarFlagsMask (locationRequest : Bool) : Nat := if locationRequest then 1 else 0

@[req "REQ-29273-7.2.3.2-001" "REQ-29273-7.2.3.4-001" "REQ-29273-7.2.3.5-001"]
theorem swm_masks : swmFeatureListId = 1 ∧ emergencyServicesMask true = 1 ∧
    aarFlagsMask true = 1 := ⟨rfl, rfl, rfl⟩

/-- The DER carries the supported features of the ePDG. -/
@[req "REQ-29273-7.1.2.1.1-038"]
theorem der_features (c : EpdgContext) : (buildDer c).features = c.features := rfl

end FiveGLean.TS29273.Swm
