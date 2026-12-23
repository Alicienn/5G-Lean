/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Emergency

/-!
# TS 24.302 clauses 7.4.1 to 7.4.1C: the ePDG accepts the tunnel

The IKE_AUTH response: the ePDG's identity, certificate, configuration payload (addresses, DNS,
P-CSCF, home agent, liveness timeout), the PDN GW selection on handover, external
authentication, the NBIFOM and N1 mode payloads, and the liveness check.
-/

namespace FiveGLean.TS24302.Epdg

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Tunnel

/-! ## Identity and certificate -/

/-- What the ePDG knows of the request. -/
structure Config where
  id : String
  defaultApn : String
  certificate : List UInt8
  emergencySupport : Bool
  externalAuth : Bool
  pcscfRestoration : Bool
  livenessPeriod : Option Nat
  deriving DecidableEq, Repr

/-- The first IKE_AUTH response: IDr with the ePDG identifier (ID_FQDN) and CERT if asked. -/
structure FirstResponse where
  idr : Nat × String
  cert : Option (List UInt8)
  emergencySupportNotify : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.1.1-001" "REQ-24302-7.4.1.1-003" "REQ-24302-7.4.1.1-004"
  "REQ-24302-7.4.1.1-005"]
def firstResponse (c : Config) (r : AuthRequest) : FirstResponse :=
  ⟨(idrType, c.id), if r.certReq then some c.certificate else none, c.emergencySupport⟩

theorem cert_iff_certreq (c : Config) (r : AuthRequest) :
    (firstResponse c r).cert.isSome = r.certReq := by
  unfold firstResponse; cases r.certReq <;> rfl

/-- The UE asks for the certificate only when provisioned with the root certificate, so it gets
one exactly then. -/
theorem certificate_end_to_end (c : Config) (u : Request) :
    (firstResponse c (authRequest u)).cert.isSome = u.rootCertificate :=
  cert_iff_certreq _ _

/-- The capability indication of emergency support. -/
@[req "REQ-24302-7.4.1.1-033"]
theorem emergency_support_indicated (c : Config) (r : AuthRequest) :
    (firstResponse c r).emergencySupportNotify = c.emergencySupport := rfl

/-- High priority: the ePDG should treat a UE that sends HPA_INFO with priority when policy
allows. -/
@[req "REQ-24302-7.4.1.1-002"]
def prioritise (hpaInfo policyAllows : Bool) : Bool := hpaInfo && policyAllows

/-! ## The final response (CFG_REPLY) -/

/-- How the UE's addresses are managed. -/
inductive Mobility where
  | nbm | dsmipv6
  deriving DecidableEq, Repr

/-- The restriction Notify added when only one address family is given. -/
inductive TypeNotify where
  | ipv4Only | ipv6Only
  deriving DecidableEq, Repr

/-- The addresses assigned by the ePDG (from the PDN GW with NBM, locally with DSMIPv6). -/
structure Addresses where
  ip4 : Option UInt32
  ip6 : Option UInt64
  typeNotify : Option TypeNotify
  deriving DecidableEq, Repr

/-- The assignment: each requested family that the subscription and network allow, with the
Notify when one of two requested families is withheld. -/
@[req "REQ-24302-7.4.1.1-006" "REQ-24302-7.4.1.1-007" "REQ-24302-7.4.1.1-008"
  "REQ-24302-7.4.1.1-009"]
def assign (want4 want6 : Bool) (get4 : Option UInt32) (get6 : Option UInt64) : Addresses :=
  let a4 := if want4 then get4 else none
  let a6 := if want6 then get6 else none
  ⟨a4, a6, if want4 && want6 then
    match a4, a6 with
    | some _, none => some .ipv4Only
    | none, some _ => some .ipv6Only
    | _, _ => none
  else none⟩

/-- A withheld family is exactly announced. -/
theorem assign_notify (g4 : UInt32) (g6 : UInt64) :
    (assign true true (some g4) none).typeNotify = some .ipv4Only ∧
      (assign true true none (some g6)).typeNotify = some .ipv6Only ∧
      (assign true true (some g4) (some g6)).typeNotify = none := ⟨rfl, rfl, rfl⟩

/-- The UE does not ask for the refused family again (7.2.2.1): the two ends agree. -/
theorem notify_end_to_end (apn : String) (g4 : UInt32) :
    ((assign true true (some g4) none).typeNotify = some .ipv4Only) ∧
      allowedType [⟨apn, false⟩] apn true = false := by
  refine ⟨rfl, ?_⟩
  simp [allowedType]

/-- With DSMIPv6 one local address is assigned, with its PDN type Notify. -/
@[req "REQ-24302-7.4.1.1-010" "REQ-24302-7.4.1.1-011"]
def assignLocal (want4 : Bool) (local4 : UInt32) (local6 : UInt64) : Addresses :=
  if want4 then ⟨some local4, none, some .ipv4Only⟩ else ⟨none, some local6, some .ipv6Only⟩

theorem assignLocal_one (w : Bool) (a : UInt32) (b : UInt64) :
    (assignLocal w a b).ip4.isSome ≠ (assignLocal w a b).ip6.isSome := by
  cases w <;> simp [assignLocal]

/-- DNS, P-CSCF and liveness attributes of the reply. -/
structure Reply where
  dns4 : Option (List UInt32)
  pcscf4 : List UInt32
  liveness : Option Nat
  deriving DecidableEq, Repr

/-- The DNS attribute is answered when asked (with zero or more addresses), P-CSCF
addresses may be, and the liveness timeout may be given; a UE that sent the attribute is one
input to that decision. -/
@[req "REQ-24302-7.4.1.1-012" "REQ-24302-7.4.1.1-013" "REQ-24302-7.4.1.1-014"
  "REQ-24302-7.4.1.1-034"]
def reply (c : Config) (r : CfgRequest) (dns pcscf : List UInt32) : Reply :=
  ⟨if r.dns4 then some dns else none, if r.pcscf4 then pcscf else [], c.livenessPeriod⟩

theorem dns_answered (c : Config) (r : CfgRequest) (d p : List UInt32) (h : r.dns4 = true) :
    (reply c r d p).dns4 = some d := by simp [reply, h]

theorem pcscf_only_requested (c : Config) (r : CfgRequest) (d p : List UInt32)
    (h : r.pcscf4 = false) : (reply c r d p).pcscf4 = [] := by simp [reply, h]

/-! ## The APN of the final response -/

/-- The default APN when none was given, else the APN given, unchanged, with ID type
ID_FQDN. -/
@[req "REQ-24302-7.4.1.1-015" "REQ-24302-7.4.1.1-016" "REQ-24302-7.4.1.1-017"]
def finalIdr (c : Config) (apn : Option String) (emergency : Bool) : Nat × Option String :=
  (idrType, if emergency then none else some (apn.getD c.defaultApn))

theorem given_apn_kept (c : Config) (a : String) : finalIdr c (some a) false = (idrType, some a) :=
  rfl

theorem default_apn (c : Config) : finalIdr c none false = (idrType, some c.defaultApn) := rfl

/-! ## PDN GW selection on handover -/

/-- A PDN GW identity from the AAA server. -/
structure Pgw where
  identity : String
  static : Bool
  deriving DecidableEq, Repr

/-- On handover attach the identities of the AAA server are used in PDN GW selection; with the
static allocation type they must be used. -/
@[req "REQ-24302-7.4.1.1-018" "REQ-24302-7.4.1.1-019"]
def selectPgw (handover : Bool) (fromAaa : List Pgw) (fromDns : List String) : List String :=
  if handover && !fromAaa.isEmpty then fromAaa.map (·.identity)
  else if fromAaa.any (·.static) then fromAaa.map (·.identity)
  else fromDns

theorem static_used (h : Bool) (a : List Pgw) (d : List String) (hs : a.any (·.static) = true) :
    selectPgw h a d = a.map (·.identity) := by
  cases h <;> cases ha : a <;> simp_all [selectPgw]

/-! ## Home agent address (DSMIPv6) -/

structure HomeAgent where
  ip6 : UInt64
  ip4 : Option UInt32
  deriving DecidableEq, Repr

/-- The HOME_AGENT_ADDRESS attribute: only with an IPv6 address for the APN; the IPv4 field
only when available and requested. -/
@[req "REQ-24302-7.4.1.1-021" "REQ-24302-7.4.1.1-022" "REQ-24302-7.4.1.1-023"]
def homeAgent (requested dsmipv6Chosen wantV4 : Bool) (ha6 : Option UInt64) (ha4 : Option UInt32) :
    Option HomeAgent :=
  if requested && dsmipv6Chosen then
    ha6.map fun a => ⟨a, if wantV4 then ha4 else none⟩
  else none

theorem no_ipv6_no_attribute (r d w : Bool) (h4 : Option UInt32) :
    homeAgent r d w none h4 = none := by
  simp [homeAgent]

/-- The ePDG supports IPsec ESP. -/
@[req "REQ-24302-7.4.1.1-020"]
def securityProtocol : Nat := 3

/-! ## External authentication -/

/-- The IKE_SA_INIT response of an ePDG that supports an external AAA server has
MULTIPLE_AUTH_SUPPORTED. -/
@[req "REQ-24302-7.4.1.1-024" "REQ-24302-7.4.1.1-025"]
def saInitNotifies (c : Config) : Bool := c.externalAuth

/-- The UE announces the additional authentication only when the ePDG supports it, otherwise
it disconnects (7.2.2.1). -/
theorem multiple_auth_end_to_end (c : Config) :
    externalAuth (saInitNotifies c) = .announce ↔ c.externalAuth = true := by
  unfold externalAuth saInitNotifies
  cases c.externalAuth <;> simp

/-- The method of the external AAA authentication. -/
inductive Method where
  | eapGtc | eapMd5
  deriving DecidableEq, Repr

/-- The action of the ePDG in the second authentication: after ANOTHER_AUTH_FOLLOWS it sends
AUTH; on a Legacy-Nak with EAP-GTC it may change the procedure, otherwise EAP-Failure. -/
inductive Action where
  | sendAuth | authenticateExternal (m : Method) | switchMethod | eapFailure
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.1.1-026" "REQ-24302-7.4.1.1-027" "REQ-24302-7.4.1.1-028"
  "REQ-24302-7.4.1.1-029"]
def onSecondAuth (anotherAuthFollows : Bool) (response : Option Method) : Option Action :=
  if anotherAuthFollows then some .sendAuth
  else response.map .authenticateExternal

@[req "REQ-24302-7.4.1.1-030" "REQ-24302-7.4.1.1-031"]
def onLegacyNak (containsGtc change : Bool) : Action :=
  if containsGtc && change then .switchMethod else .eapFailure

theorem nak_without_gtc_fails (c : Bool) : onLegacyNak false c = .eapFailure := rfl

/-- P-CSCF restoration support is relayed to the PDN GW. -/
@[req "REQ-24302-7.4.1.1-032"]
def relayRestoration (c : Config) (indicated : Bool) : Bool := c.pcscfRestoration && indicated

/-! ## NBIFOM (7.4.1B) and N1 mode (7.4.1C) -/

/-- The NBIFOM container comes back when the NBIFOM procedures require it. -/
@[req "REQ-24302-7.4.1B-001" "REQ-24302-7.4.1B-002"]
def nbifomReply (received : Option (List UInt8)) (required : Bool) (content : List UInt8) :
    Option (List UInt8) :=
  if received.isSome && required then some content else none

theorem nbifom_needs_request (r : Bool) (c : List UInt8) : nbifomReply none r c = none := rfl

/-- The N1_MODE_INFORMATION and N1_MODE_S_NSSAI_PLMN_ID payloads carry what the PDN GW
reported for the PDU session of the request. -/
structure N1Info where
  snssai : Option String
  plmn : Option String
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.1C-001" "REQ-24302-7.4.1C-002" "REQ-24302-7.4.1C-003"]
def n1Reply (capabilityInRequest : Bool) (fromPgw : N1Info) : Option N1Info :=
  if capabilityInRequest then some fromPgw else none

/-- The UE associates what it receives with the PDU session, replacing earlier values. -/
theorem n1_end_to_end (s p : String) (old : Association) :
    (n1Reply true ⟨some s, some p⟩).map (fun i => reassociate old i.snssai i.plmn) =
      some ⟨some s, some p⟩ := rfl

/-! ## Liveness check at the ePDG (7.4.1A) -/

/-- After a timeout without an answer the ePDG discards the SA and informs the PDN GW and the
AAA server. -/
inductive Release where
  | keep | probe | releaseAndNotify (pgw aaa : Bool)
  deriving DecidableEq, Repr

@[req "REQ-24302-7.4.1A-001" "REQ-24302-7.4.1A-002"]
def liveness (period now : Nat) (m : Monitor) : Release :=
  match (tick period now m).1 with
  | .ok => .keep
  | .probe => .probe
  | .failed => .releaseAndNotify true true

theorem release_after_silence (p now : Nat) (m : Monitor) (h : m.lastReceived + p ≤ now)
    (hp : m.probeSent = true) : liveness p now m = .releaseAndNotify true true := by
  have h1 : ¬ now < m.lastReceived + p := by omega
  simp [liveness, tick, h1, hp]

end FiveGLean.TS24302.Epdg
