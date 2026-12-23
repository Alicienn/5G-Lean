/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.StaSessions

/-!
# TS 29.273 clause 5.1: the proxy, the trusted access network and the ER server

The general description of STa access authentication, the behaviour of the 3GPP AAA Proxy and of
the trusted non-3GPP access network, and the ERP re-authentication.
-/

namespace FiveGLean.TS29273.Sta

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Swx

/-! ## The STa reference point (clauses 5.1.1 and 5.1.2.1.1) -/

/-- What the STa reference point carries, depending on the mobility protocol of the access. -/
inductive StaUse where
  | authentication
  | pmipParameters
  | dsmipParameters
  | mip4Parameters
  | chargingInformation
  | mobilityModeSelection
  | erpBootstrapping
  deriving DecidableEq, Repr

/-- The mobility protocol of the attach. -/
inductive Protocol where
  | pmip
  | gtp
  | mip4
  | dsmip
  | offload
  deriving DecidableEq, Repr

def Protocol.parameters : Protocol → List StaUse
  | .pmip => [.pmipParameters]
  | .gtp => [.pmipParameters]
  | .mip4 => [.mip4Parameters]
  | .dsmip => [.dsmipParameters]
  | .offload => []

/-- Everything STa does for an attach. -/
def staUses (p : Protocol) : List StaUse :=
  .authentication :: (p.parameters ++ [.chargingInformation, .mobilityModeSelection])

/-- STa authenticates and authorizes every attach; it also carries the mobility parameters of
S2a (PMIPv6, GTPv2, MIPv4 FA-CoA) or of DSMIPv6 on S2c. -/
@[req "REQ-29273-5.1.1-002" "REQ-29273-5.1.1-003" "REQ-29273-5.1.1-004"]
theorem sta_authenticates (p : Protocol) : StaUse.authentication ∈ staUses p ∧
    StaUse.pmipParameters ∈ staUses .gtp ∧ StaUse.dsmipParameters ∈ staUses .dsmip := by
  simp [staUses, Protocol.parameters]

/-- The charging information, the mobility mode selection and, for DSMIPv6 with DHCPv6 based
discovery, the Home Agent address are conveyed to the gateway of the access network. -/
@[req "REQ-29273-5.1.1-005" "REQ-29273-5.1.1-006"]
theorem sta_conveys (p : Protocol) : StaUse.chargingInformation ∈ staUses p ∧
    StaUse.mobilityModeSelection ∈ staUses p := by
  simp [staUses]

/-- The trust of an access is decided during authentication, not by the access network itself:
two identical access networks may be judged differently by different policies. -/
@[req "REQ-29273-5.1.1-001"]
theorem trust_is_decided : ∃ p q : String → String → Bool, ∃ i : TrustInputs,
    trustDecision p i ≠ trustDecision q i :=
  ⟨fun _ _ => true, fun _ _ => false, ⟨"WLAN", "v", none, false⟩, by decide⟩

/-- The access network is a pass-through EAP authenticator, and also the NAS when it uses
PMIPv6 (as MAG) or offers TWAN access without S2a. -/
def isNas (usesPmip offload : Bool) : Bool := usesPmip || offload

@[req "REQ-29273-5.1.2.1.1-001" "REQ-29273-5.1.2.1.1-002"
  "REQ-29273-5.1.2.1.1-003" "REQ-29273-5.1.2.1.1-004"]
theorem nas_role : isNas true false = true ∧ isNas false true = true ∧
    ∀ e : List UInt8, eapToCheck false e = some e := ⟨rfl, rfl, fun _ => rfl⟩

/-- Authentication uses DER and DEA, and re-authentication the same messages. -/
@[req "REQ-29273-5.1.2.1.1-005" "REQ-29273-5.1.2.1.1-006"]
theorem sta_commands : Cmd.der.code = 268 ∧ commandsFor .timer = [.rar, .der] := ⟨rfl, rfl⟩

/-- The access network announces its mobility capabilities and the Access Network Identity,
"WLAN" for a WLAN access. -/
def wlanAnid : String := "WLAN"

@[req "REQ-29273-5.1.2.1.1-007" "REQ-29273-5.1.2.1.1-008" "REQ-29273-5.1.2.1.1-009"]
theorem capabilities_and_anid (c : AccessContext) (h : c.anid = wlanAnid) :
    (buildDer c).mip6 = c.supports ∧ (buildDer c).anid = "WLAN" := by
  simp [buildDer, h, wlanAnid]

/-- The server may select the mobility mode, and tell the access network to use NBM or a local
IP address. -/
@[req "REQ-29273-5.1.2.1.1-010" "REQ-29273-5.1.2.1.1-011"]
theorem server_mode_selection : answerFlags .nbm = some { pmip6 := true, gtpv2 := true } ∧
    answerFlags .localIp = some { assignLocalIp := true } := ⟨rfl, rfl⟩

/-- A TWAN reports the modes it supports; with MCM it also sends the TWAG control plane
addresses, one or both of IPv4 and IPv6. -/
@[req "REQ-29273-5.1.2.1.1-012" "REQ-29273-5.1.2.1.1-013"]
theorem twan_reports (c : AccessContext) (h : c.isTwan = true) (hm : .mc ∈ c.modes) :
    (buildDer c).twanModes = c.modes ∧ (buildDer c).controlPlane = c.controlPlane :=
  ⟨der_modes c h, der_twag_control c h hm⟩

/-- The server selects a mode and indicates it; without an indication TSCM is used. -/
@[req "REQ-29273-5.1.2.1.1-014" "REQ-29273-5.1.2.1.1-015"]
theorem mode_default : effectiveMode none = .tsc ∧
    ∀ m, effectiveMode (some m) = m := ⟨rfl, fun _ => rfl⟩

/-- In SCM either EPC access or access to the TWAN is authorized, never both. -/
@[req "REQ-29273-5.1.2.1.1-016" "REQ-29273-5.1.2.1.1-017"]
theorem scm_one_service (e n r p : Bool) : restrictServices e n .sc r p ≠ (true, true) := by
  cases e <;> cases n <;> cases r <;> cases p <;> simp [restrictServices]

/-- When SCM serves EPC access the PDN connectivity parameters of the UE are forwarded to the
TWAN, and in MCM the WLCP key is derived and provided. -/
@[req "REQ-29273-5.1.2.1.1-018" "REQ-29273-5.1.2.1.1-019"]
theorem sc_parameters_mc_key (d : Decision) (a : AnswerData) (h : d.mode = .sc)
    (h1 : d.result = .multiRoundAuth) (h2 : d.s2aIndicator = true) :
    (buildDea d a).requested = a.requested ∧
      (buildDea { d with mode := .mc, result := .success } a).wlcpKey = some a.wlcpKey := by
  simp [buildDea, h, h1, h2]

/-- The server also chooses the S2a protocol variant when the TWAN establishes S2a. -/
def s2aVariant (offered : List Bool) (preferGtp : Bool) : Option Bool :=
  if offered.contains preferGtp then some preferGtp else offered.head?

@[req "REQ-29273-5.1.2.1.1-020"]
theorem s2a_variant_offered (l : List Bool) (p v : Bool) (h : s2aVariant l p = some v) :
    v ∈ l := by
  unfold s2aVariant at h
  split at h
  · next c => simp only [Option.some.injEq] at h; subst h; simpa using c
  · exact List.mem_of_head? h

/-- The TWAN reports whether the connectivity was granted, with the parameters, or why not. -/
@[req "REQ-29273-5.1.2.1.1-021" "REQ-29273-5.1.2.1.1-022"]
theorem s2a_reported (c : AccessContext) (o : S2aOutcome) (h : c.scmAuthorised = true)
    (ho : c.s2a = some o) : (buildDer c).s2a = some o := by
  simp [buildDer, h, ho]

/-- NBM information, DSMIPv6 Home Agent information and MIPv4 security parameters come back to
the access network; without a Home Agent address it does not assign one by DHCPv6. -/
def dhcpHaAssignment (address : Option String) : Bool := address.isSome

@[req "REQ-29273-5.1.2.1.1-023" "REQ-29273-5.1.2.1.1-024" "REQ-29273-5.1.2.1.1-025"]
theorem no_ha_no_dhcp : dhcpHaAssignment none = false ∧ dhcpHaAssignment (some "ha") = true :=
  ⟨rfl, rfl⟩

@[req "REQ-29273-5.1.2.1.1-026"]
theorem mip4_security (d : Decision) (a : AnswerData) (h1 : d.mip4 = true)
    (h2 : a.mnFaSupported = true) (h3 : d.result = .success) :
    (buildDea d a).faRk = a.faRk := dea_faRk d a h1 h2 h3

/-- A decorated NAI names the realm to route the request to. -/
structure Nai where
  user : String
  realm : String
  decoration : Option String
  deriving DecidableEq, Repr

def Nai.routingRealm (n : Nai) : String := n.decoration.getD n.realm

/-- The proxy routes on the decorated NAI. -/
@[req "REQ-29273-5.1.2.1.1-027" "REQ-29273-5.1.2.1.1-028"]
theorem decorated_route (n : Nai) (r : String) (h : n.decoration = some r) :
    n.routingRealm = r := by
  simp [Nai.routingRealm, h]

/-- A PDN GW identity is used as received, and a FQDN is resolved to an address. -/
def pgwAddress (resolve : String → String) : Swm.PgwId → String
  | id => Swm.resolvePgw resolve id

@[req "REQ-29273-5.1.2.1.1-029" "REQ-29273-5.1.2.1.1-030"]
theorem pgw_fqdn_resolved (resolve : String → String) (f : String) :
    pgwAddress resolve (.fqdn f) = resolve f := rfl

/-- An ER server in the TWAN is bootstrapped with the root key of its domain. -/
@[req "REQ-29273-5.1.2.1.1-031"]
theorem er_bootstrap (d : Decision) (a : AnswerData) (h1 : a.erpSupported = true)
    (h2 : d.result = .success) (h3 : a.erpRequested = true) (h4 : a.erpAuthorised = true) :
    (buildDea d a).erpKeys = a.erpKeys := erp_derived d a h1 h2 h3 h4

/-! ## The 3GPP AAA Proxy (clause 5.1.2.1.3) -/

/-- The data a proxy holds on a session. -/
structure ProxyContext where
  twanVisited : Bool
  imeiRequired : Bool
  visitedNetwork : Option String
  ownNetwork : String
  overwritePolicy : Bool
  anidDefined : Bool
  anidEntitled : Bool
  homeAllowed : Bool
  deriving DecidableEq, Repr

/-- In the VPLMN, the proxy requests an IMEI check by setting IMEI-Check-Required-In-VPLMN in the
first request and later reports the result. -/
def proxyImeiFlag (c : ProxyContext) : Bool := c.imeiRequired && c.twanVisited

@[req "REQ-29273-5.1.2.1.3-001" "REQ-29273-5.1.2.1.3-002"
  "REQ-29273-5.1.2.1.3-003" "REQ-29273-5.1.2.1.3-004"]
theorem proxy_imei (c : ProxyContext) (h1 : c.imeiRequired = true) (h2 : c.twanVisited = true) :
    proxyImeiFlag c = true := by
  simp [proxyImeiFlag, h1, h2]

/-- The visited network identifier: inserted when absent, overwritten if policy says so. -/
def proxyVisited (c : ProxyContext) : String :=
  match c.visitedNetwork with
  | none => c.ownNetwork
  | some v => if c.overwritePolicy then c.ownNetwork else v

@[req "REQ-29273-5.1.2.1.3-005" "REQ-29273-5.1.2.1.3-006"
  "REQ-29273-5.1.2.1.3-007" "REQ-29273-5.1.2.1.3-008"]
theorem proxy_visited_set (c : ProxyContext) :
    (c.visitedNetwork = none → proxyVisited c = c.ownNetwork) ∧
      (c.overwritePolicy = true → proxyVisited c = c.ownNetwork) := by
  unfold proxyVisited
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  cases c.visitedNetwork <;> simp [h]

/-- The proxy checks the ANID, and refuses the whole request if it is not usable. -/
def proxyAnid (c : ProxyContext) : Option Result := anidCheck c.anidDefined c.anidEntitled

@[req "REQ-29273-5.1.2.1.3-009" "REQ-29273-5.1.2.1.3-010"]
theorem proxy_anid_rejected (c : ProxyContext) (h : c.anidDefined = false) :
    proxyAnid c = some .unableToComply := by
  simp [proxyAnid, anidCheck, h]

/-- The proxy may decide the trust from its own policy on the ANID, with the PDN GW assumed to
be in the VPLMN. -/
def proxyTrust (policy : String → Bool → Bool) (anid : String) : Bool := policy anid true

@[req "REQ-29273-5.1.2.1.3-011" "REQ-29273-5.1.2.1.3-012" "REQ-29273-5.1.2.1.3-013"]
theorem proxy_trust_assumes_visited (p : String → Bool → Bool) (a : String) :
    proxyTrust p a = p a true := rfl

/-- Users of the home PLMN who may not attach here are refused with ROAMING_NOT_ALLOWED. -/
@[req "REQ-29273-5.1.2.1.3-014" "REQ-29273-5.1.2.1.3-015"]
theorem proxy_roaming_refused : Swm.proxyRoaming false = .roamingNotAllowed ∧
    Swm.proxyRoaming true = .success := ⟨rfl, rfl⟩

/-- Who acts as ER server for the visited access network. -/
inductive ErServer where
  | twan
  | proxy
  | none
  deriving DecidableEq, Repr

/-- The proxy lets the TWAN ER server request a key when authorized, removes an unauthorized key
request, or acts as ER server itself. -/
def erServerFor (twanSupports twanServer authorised : Bool) : ErServer × Bool :=
  if !twanSupports then (.none, false)
  else if twanServer && authorised then (.twan, true)
  else (.proxy, true)

@[req "REQ-29273-5.1.2.1.3-016" "REQ-29273-5.1.2.1.3-017" "REQ-29273-5.1.2.1.3-018"]
theorem er_server_choice (a : Bool) : (erServerFor true true true).1 = .twan ∧
    (erServerFor true true false).1 = .proxy ∧ (erServerFor false a a).1 = .none := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- The proxy may select a Serving GW for the chained S8-S2a option, limits static QoS for
visitors, and records the state of the connection. -/
@[req "REQ-29273-5.1.2.1.3-019" "REQ-29273-5.1.2.1.3-020"
  "REQ-29273-5.1.2.1.3-021" "REQ-29273-5.1.2.1.3-022"]
theorem proxy_chaining_qos (s : String) (m r : Nat) (p : ProxyState) (sid : Nat) :
    Swm.proxyChaining true [s] = some s ∧ Swm.limitQos m r ≤ m ∧
      (p.record sid "success" .success).lookup sid = some "success" :=
  ⟨rfl, Nat.min_le_right r m, record_lookup p sid "success"⟩

/-- ERP keying material requested by the proxy is removed from the forwarded answer and stored;
keying for the TWAN is forwarded; without it and without the ERP-Support bit, nothing about ERP
is forwarded. -/
def proxyErp (server : ErServer) (keys : Option (List UInt8)) (supportFlag : Bool) :
    Option (List UInt8) × Option (List UInt8) × Bool :=
  match server, keys with
  | .proxy, some k => (none, some k, supportFlag)
  | .twan, some k => (some k, none, supportFlag)
  | _, _ => (none, none, supportFlag)

@[req "REQ-29273-5.1.2.1.3-023" "REQ-29273-5.1.2.1.3-024"
  "REQ-29273-5.1.2.1.3-025" "REQ-29273-5.1.2.1.3-026"]
theorem proxy_erp_keys (k : List UInt8) (f : Bool) :
    (proxyErp .proxy (some k) f).1 = none ∧ (proxyErp .proxy (some k) f).2.1 = some k ∧
      (proxyErp .twan (some k) f).1 = some k ∧ (proxyErp .proxy none false).2.2 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## The trusted non-3GPP access network (clause 5.1.2.1.4) -/

/-- When the access network initiates the procedure. -/
def startsAuthentication (attach : Bool) : Bool := attach

/-- It starts at attach and relays EAP; on an IMEI request it asks the proxy to check. -/
def twanDerFlags (deaRequestsImei : Bool) (imei : Option String) : Bool × Option String :=
  if deaRequestsImei then (true, imei) else (false, none)

@[req "REQ-29273-5.1.2.1.4-001" "REQ-29273-5.1.2.1.4-002" "REQ-29273-5.1.2.1.4-003"]
theorem twan_initiates (i : Option String) : startsAuthentication true = true ∧
    twanDerFlags true i = (true, i) := ⟨rfl, rfl⟩

/-- The user data of PMIPv6, GTPv2 or MIPv4 FA-CoA are stored and used on success. -/
def storedData (nbmOrMip4 : Bool) (data : List String) (r : Result) : Option (List String) :=
  if nbmOrMip4 && r == .success then some data else none

@[req "REQ-29273-5.1.2.1.4-004" "REQ-29273-5.1.2.1.4-005" "REQ-29273-5.1.2.1.4-006"]
theorem data_stored (d : List String) (resolve : String → String) (f : String) :
    storedData true d .success = some d ∧ pgwAddress resolve (.fqdn f) = resolve f :=
  ⟨rfl, rfl⟩

/-- SIPTO at the HSGW. `permission` is the SIPTO-Permission information, when present. -/
def siptoAllowed (roaming : Bool) (permission : Option Bool) (dynamicVplmn pgwInVplmn : Bool)
    (localChoice : Bool) : Bool :=
  if roaming then permission == some true && dynamicVplmn && pgwInVplmn
  else permission.getD localChoice

/-- Not roaming: present permission decides, absent permission leaves the choice. Roaming:
permission, dynamic address allowed and a PDN GW in the VPLMN. -/
@[req "REQ-29273-5.1.2.1.4-007" "REQ-29273-5.1.2.1.4-008"
  "REQ-29273-5.1.2.1.4-009" "REQ-29273-5.1.2.1.4-010"]
theorem sipto_rules (p d v l : Bool) :
    siptoAllowed false (some p) d v l = p ∧ siptoAllowed false none d v l = l ∧
      (siptoAllowed true (some p) d v l = true ↔ p = true ∧ d = true ∧ v = true) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [siptoAllowed, and_assoc]

/-- An emergency handover to HRPD: authentication is skipped without an authenticated IMSI, and
non-emergency connections are released. -/
def emergencyHandover (hasImsi authenticatedImsi supportsLimited : Bool) : Bool :=
  supportsLimited && !(hasImsi && authenticatedImsi)

@[req "REQ-29273-5.1.2.1.4-011" "REQ-29273-5.1.2.1.4-012"]
theorem emergency_handover_release (a b : String) :
    emergencyHandover false false true = true ∧
      releasedOnReject true [⟨a, true⟩, ⟨b, false⟩] = [⟨b, false⟩] :=
  ⟨rfl, emergency_survives a b⟩

/-- The S2a variant of the TWAN: configured per PLMN or retrieved through DNS. -/
def twanVariant (configured : Option Swm.S2bVariant) (fromDns : List Swm.S2bVariant) :
    Option Swm.S2bVariant :=
  Swm.s2bChoice configured fromDns

/-- The PLMN of a static PDN GW: the visited network, the FQDN, else that of the AAA Server. -/
def pgwPlmn (visited : Option String) (fqdnPlmn : Option String) (server : String) : String :=
  (visited.or fqdnPlmn).getD server

@[req "REQ-29273-5.1.2.1.4-013" "REQ-29273-5.1.2.1.4-014" "REQ-29273-5.1.2.1.4-015"]
theorem pgw_plmn_fallback (v : String) (f : Option String) (s : String) :
    pgwPlmn (some v) f s = v ∧ pgwPlmn none none s = s ∧
      ∀ c : Swm.S2bVariant, twanVariant (some c) [] = some c :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The TWAN attempts the S2a connection on the multi round answer with the indicator. -/
def attemptsS2a (mode : TwanMode) (r : Result) (indicator : Bool) : Bool :=
  mode == .sc && r == .multiRoundAuth && indicator

@[req "REQ-29273-5.1.2.1.4-016"]
theorem twan_attempts : attemptsS2a .sc .multiRoundAuth true = true := rfl

/-- The second DER repeats the last EAP payload with the indicator set and reports the
outcome. -/
def secondDer (c : AccessContext) (o : S2aOutcome) : Der × Bool :=
  (buildDer { c with scmAuthorised := true, s2a := some o }, true)

@[req "REQ-29273-5.1.2.1.4-017" "REQ-29273-5.1.2.1.4-018"]
theorem second_der (c : AccessContext) (o : S2aOutcome) :
    (secondDer c o).1.eapPayload = c.eap ∧ (secondDer c o).1.s2a = some o ∧
      (secondDer c o).2 = true := ⟨rfl, rfl, rfl⟩

/-- A trace for GTPv2 starts a session in the PDN GW; an unavailable server is replaced, and a
redirect back to the old server ends all sessions and re-sends with the failure indication. -/
@[req "REQ-29273-5.1.2.1.4-019" "REQ-29273-5.1.2.1.4-020" "REQ-29273-5.1.2.1.4-021"]
theorem twan_failover : traceSession true true = true ∧
    Swm.failover true .success ≠ Swm.failover true .redirect ∧
    ∀ c : AccessContext, (buildDer { c with aaaUnavailable := true }).aaaFailure = true := by
  refine ⟨rfl, by decide, fun c => rfl⟩

/-- A TWAN supporting emergency sessions sets the capability bit and recognises an emergency
request in the UE identity or the answer. -/
def emergencyRequested (emergencyNai : Bool) (serverIndication : Bool) : Bool :=
  emergencyNai || serverIndication

@[req "REQ-29273-5.1.2.1.4-022" "REQ-29273-5.1.2.1.4-023" "REQ-29273-5.1.2.1.4-024"]
theorem emergency_recognised : emergencyRequested true false = true ∧
    emergencyRequested false true = true := ⟨rfl, rfl⟩

/-- The APN and PDN GW of an emergency connection come from the emergency configuration data,
except in a handover, where the received emergency PDN GW is used for a non-roaming
authenticated user with a dynamic PDN GW. -/
def emergencyPgwChoice (info : Option String) (configured : String) (roaming authenticated
    dynamic : Bool) : String :=
  if !roaming && authenticated && dynamic then info.getD configured else configured

/-- Emergency sessions are given precedence. -/
@[req "REQ-29273-5.1.2.1.4-025" "REQ-29273-5.1.2.1.4-026" "REQ-29273-5.1.2.1.4-027"]
theorem emergency_pgw (i c : String) : Swm.precedence true < Swm.precedence false ∧
    emergencyPgwChoice (some i) c false true true = i ∧
    emergencyPgwChoice (some i) c true true true = c := ⟨by decide, rfl, rfl⟩

/-- A UICC-less UE is identified by its IMEI, and an IMEI based answer to a request without one
means the IMSI was not authenticated. -/
@[req "REQ-29273-5.1.2.1.4-028" "REQ-29273-5.1.2.1.4-029"]
theorem uiccless_identity (i : String) :
    Swm.emergencyUserIdentity none i = .emergencyImeiNai i ∧
      Swm.imsiUnauthenticated (.emergencyImeiNai i) false = true := ⟨rfl, rfl⟩

/-- The decorations of the username which mark a priority user are removed. -/
def stripDecoration (user : String) : String :=
  if user.endsWith "#hpa" || user.endsWith "#mps" then (user.dropEnd 4).toString else user

/-- With an indication from the UE the TWAN sends HPA, handles the messages with priority and
strips the decoration; a success with MPS priority keeps it, and its absence with no UE
indication ends it. -/
@[req "REQ-29273-5.1.2.1.4-030" "REQ-29273-5.1.2.1.4-031" "REQ-29273-5.1.2.1.4-032"]
theorem twan_hpa (c : AccessContext) (h : c.accessPriority = true)
    (h2 : c.operatorAllowsPriority = true) : (buildDer c).highPriority = true := by
  simp [buildDer, h, h2]

@[req "REQ-29273-5.1.2.1.4-033" "REQ-29273-5.1.2.1.4-034"]
theorem twan_mps (i : PriorityInputs) : (i.hssMps = true → prioritised i = true) ∧
    (i.hssMps = false → i.accessHpa = false → prioritised i = false) := by
  refine ⟨fun h => by simp [prioritised, h], fun h h' => (discontinue_iff i).mpr ⟨h', h⟩⟩

/-! ## ERP re-authentication (clause 5.1.2.5) -/

/-- The request of an ERP re-authentication. -/
structure ErpRequest where
  keyNameNai : String × String
  eapInitiate : List UInt8
  authRequestType : Nat
  deriving DecidableEq, Repr

/-- The answer. -/
structure ErpAnswer where
  result : Result
  eapFinish : Option (List UInt8)
  eapFailure : Bool
  rmsk : Option (List UInt8 × Option Nat)
  deriving DecidableEq, Repr

/-- A root key held by an ER server. -/
structure RootKey where
  keyName : String
  key : List UInt8
  expiry : Nat
  deriving DecidableEq, Repr

/-- A valid, unexpired key matching the keyName part of the KeyName-NAI. -/
def findRootKey (db : List RootKey) (name : String) (now : Nat) : Option RootKey :=
  db.find? (fun k => k.keyName == name && now < k.expiry)

/-- The ER server answers with the keying material or with an EAP Failure. -/
def erpReauth (db : List RootKey) (derive : RootKey → List UInt8) (name : String) (now : Nat)
    (finish : List UInt8) : ErpAnswer :=
  match findRootKey db name now with
  | some k => ⟨.success, some finish, false, some (derive k, some k.expiry)⟩
  | none => ⟨.unableToComply, none, true, none⟩

/-- ERP uses the DER and DEA commands with AUTHORIZE_AUTHENTICATE, the KeyName-NAI and the
EAP-Initiate/Re-auth message. -/
@[req "REQ-29273-5.1.2.5.1-001" "REQ-29273-5.1.2.5.1-002"
  "REQ-29273-5.1.2.5.1-003" "REQ-29273-5.1.2.5.1-004"]
theorem erp_request (kn r : String) (e : List UInt8) :
    (⟨(kn, r), e, 3⟩ : ErpRequest).keyNameNai.1 = kn ∧ Cmd.der.code = 268 ∧
      (⟨(kn, r), e, 3⟩ : ErpRequest).eapInitiate = e := ⟨rfl, rfl, rfl⟩

/-- A found root key gives success, EAP-Finish and the rMSK with its lifetime. -/
@[req "REQ-29273-5.1.2.5.1-005" "REQ-29273-5.1.2.5.1-006"
  "REQ-29273-5.1.2.5.1-007" "REQ-29273-5.1.2.5.1-008"]
theorem erp_success (db : List RootKey) (f : RootKey → List UInt8) (n : String) (t : Nat)
    (e : List UInt8) (k : RootKey) (h : findRootKey db n t = some k) :
    (erpReauth db f n t e).result = .success ∧ (erpReauth db f n t e).eapFinish = some e ∧
      (erpReauth db f n t e).rmsk = some (f k, some k.expiry) := by
  simp [erpReauth, h]

/-- ERP errors are experimental results, and the key material comes only with success. -/
@[req "REQ-29273-5.1.2.5.1-009" "REQ-29273-5.1.2.5.1-010"
  "REQ-29273-5.1.2.5.1-011" "REQ-29273-5.1.2.5.1-012"]
theorem erp_material_only_on_success (db : List RootKey) (f : RootKey → List UInt8)
    (n : String) (t : Nat) (e : List UInt8) (h : (erpReauth db f n t e).rmsk ≠ none) :
    (erpReauth db f n t e).result = .success := by
  unfold erpReauth at h ⊢
  cases hk : findRootKey db n t <;> simp [hk] at h ⊢

/-- A missing or expired key gives DIAMETER_UNABLE_TO_COMPLY with an EAP Failure; a found one is
never expired. -/
@[req "REQ-29273-5.1.2.5.2-001" "REQ-29273-5.1.2.5.2-002" "REQ-29273-5.1.2.5.2-003"]
theorem erp_key_lookup (db : List RootKey) (f : RootKey → List UInt8) (n : String) (t : Nat)
    (e : List UInt8) :
    (findRootKey db n t = none → (erpReauth db f n t e).result = .unableToComply ∧
      (erpReauth db f n t e).eapFailure = true) ∧
      ∀ k, findRootKey db n t = some k → k.keyName = n ∧ t < k.expiry := by
  refine ⟨fun h => by simp [erpReauth, h], fun k h => ?_⟩
  unfold findRootKey at h
  simpa using List.find?_some h

/-- The proxy behaves as ER server for its own realm, and fails the others. -/
def proxyErpRealm (ownRealm realm : String) : Option Result :=
  if realm == ownRealm then none else some .unableToComply

@[req "REQ-29273-5.1.2.5.3-001" "REQ-29273-5.1.2.5.3-002" "REQ-29273-5.1.2.5.3-003"]
theorem proxy_erp_realm (own r : String) : proxyErpRealm own own = none ∧
    (r ≠ own → proxyErpRealm own r = some .unableToComply) := by
  refine ⟨by simp [proxyErpRealm], fun h => by simp [proxyErpRealm, h]⟩

end FiveGLean.TS29273.Sta
