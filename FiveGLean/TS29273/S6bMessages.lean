/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Swd

/-!
# TS 29.273 clause 9.1.2: S6b messages

The information elements exchanged between the PDN GW and the 3GPP AAA Server or Proxy: the
DSMIPv6 authentication, the PMIPv6 and GTPv2 authorization, the MIPv4 authorization, the session
termination, abort and re-authorization.
-/

namespace FiveGLean.TS29273.S6b

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Sta FiveGLean.TS29273.Swx

/-- The APN the server assigns the PDN GW identity to: the requested one, else the default. -/
def apnForUpdate (requested : Option String) (fallback : String) : String :=
  requested.getD fallback

/-! ## DSMIPv6 authentication and authorization (tables 9.1.2.1.1/1 and /2) -/

/-- What the PDN GW knows when it sends a DER. -/
structure DsmipContext where
  nai : String
  eap : List UInt8
  plmn : String
  /-- The PDN GW identity includes an FQDN. -/
  identityHasFqdn : Bool
  identity : String
  addresses : List String
  accessType : Option Nat
  /-- The APN of the IKE_AUTH message, when the UE sent one. -/
  apnFromUe : Option String
  qosCapability : Option (List Nat)
  initialAttach : Bool
  careOfAddress : Option String
  aaaUnavailable : Bool
  fixedBroadbandPolicy : Bool
  localIp : Option String
  deriving Repr

structure DsmipDer where
  userName : String
  eapPayload : List UInt8
  authRequestType : Nat
  plmn : Option String
  accessType : Option Nat
  identity : String
  addresses : List String
  mip6 : Mip6Flags
  apn : Option String
  qosCapability : Option (List Nat)
  careOfAddress : Option String
  aaaFailure : Bool
  localIp : Option String
  deriving Repr

/-- PMIP6_SUPPORTED and MIP4_SUPPORTED are never set: DSMIPv6 is used. -/
def buildDsmipDer (c : DsmipContext) : DsmipDer :=
  { userName := c.nai
    eapPayload := c.eap
    authRequestType := 3
    plmn := if c.identityHasFqdn then none else some c.plmn
    accessType := c.accessType
    identity := c.identity
    addresses := c.addresses
    mip6 := {}
    apn := c.apnFromUe
    qosCapability := c.qosCapability
    careOfAddress := c.careOfAddress
    aaaFailure := c.aaaUnavailable
    localIp := if c.fixedBroadbandPolicy then c.localIp else none }

/-- The user is identified in NAI form with the leading digit, the request asks for
authentication and authorization, and carries the EAP payload. -/
@[req "REQ-29273-9.1.2.1.1-001" "REQ-29273-9.1.2.1.1-002"
  "REQ-29273-9.1.2.1.1-003" "REQ-29273-9.1.2.1.1-004"]
theorem der_identity (c : DsmipContext) : (buildDsmipDer c).userName = c.nai ∧
    (buildDsmipDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.1.1-005" "REQ-29273-9.1.2.1.1-006" "REQ-29273-9.1.2.1.1-007"]
theorem der_type (c : DsmipContext) : (buildDsmipDer c).authRequestType = 3 ∧
    (buildDsmipDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- The PLMN identity is present when the PDN GW identity has no FQDN. -/
@[req "REQ-29273-9.1.2.1.1-008" "REQ-29273-9.1.2.1.1-009"]
theorem der_plmn (c : DsmipContext) :
    (buildDsmipDer c).plmn = some c.plmn ↔ c.identityHasFqdn = false := by
  cases h : c.identityHasFqdn <;> simp [buildDsmipDer, h]

/-- The access type when available, and the FQDN and IP addresses of the PDN GW. -/
@[req "REQ-29273-9.1.2.1.1-010" "REQ-29273-9.1.2.1.1-011"
  "REQ-29273-9.1.2.1.1-012" "REQ-29273-9.1.2.1.1-013"]
theorem der_pgw (c : DsmipContext) : (buildDsmipDer c).accessType = c.accessType ∧
    (buildDsmipDer c).identity = c.identity ∧ (buildDsmipDer c).addresses = c.addresses :=
  ⟨rfl, rfl, rfl⟩

/-- The mobility profile has neither PMIP6_SUPPORTED nor MIP4_SUPPORTED. -/
@[req "REQ-29273-9.1.2.1.1-014" "REQ-29273-9.1.2.1.1-015"]
theorem der_profile (c : DsmipContext) : (buildDsmipDer c).mip6.pmip6 = false ∧
    (buildDsmipDer c).mip6.mip4 = false := ⟨rfl, rfl⟩

/-- The APN is included only when the UE sent one. -/
@[req "REQ-29273-9.1.2.1.1-016" "REQ-29273-9.1.2.1.1-017" "REQ-29273-9.1.2.1.1-018"]
theorem der_apn (c : DsmipContext) : (buildDsmipDer c).apn = c.apnFromUe := rfl

/-- Without an APN from the UE the PDN GW identity is assigned to the default APN. -/
@[req "REQ-29273-9.1.2.1.1-019"]
theorem apn_default_when_absent (fallback : String) :
    apnForUpdate none fallback = fallback := rfl

/-- The QoS capabilities request a static QoS profile, at the initial attach. -/
@[req "REQ-29273-9.1.2.1.1-020" "REQ-29273-9.1.2.1.1-021"
  "REQ-29273-9.1.2.1.1-022" "REQ-29273-9.1.2.1.1-024"]
theorem der_qos_coa (c : DsmipContext) : (buildDsmipDer c).qosCapability = c.qosCapability ∧
    (buildDsmipDer c).careOfAddress = c.careOfAddress := ⟨rfl, rfl⟩

/-- The AAA failure indication, and the UE local IP address by local policy. -/
@[req "REQ-29273-9.1.2.1.1-023" "REQ-29273-9.1.2.1.1-025"
  "REQ-29273-9.1.2.1.1-026" "REQ-29273-9.1.2.1.1-027"]
theorem der_failure_ip (c : DsmipContext) : (buildDsmipDer c).aaaFailure = c.aaaUnavailable ∧
    (c.fixedBroadbandPolicy = true → (buildDsmipDer c).localIp = c.localIp) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [buildDsmipDer, h]

/-- The same identity and EAP rules hold for the following requests. -/
@[req "REQ-29273-9.1.2.1.1-028" "REQ-29273-9.1.2.1.1-029"
  "REQ-29273-9.1.2.1.1-030" "REQ-29273-9.1.2.1.1-031"]
theorem der_next (c : DsmipContext) : (buildDsmipDer c).userName = c.nai ∧
    (buildDsmipDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- What the AAA Server holds when it answers a DSMIPv6 request. -/
structure DsmipData where
  result : Result
  eap : Option (List UInt8)
  msk : List UInt8
  profile : Mip6Flags
  permanentUser : String
  apns : List String
  relocation : Option String
  sessionTime : Option Nat
  qosRequested : Bool
  staticProfile : Option Nat
  charging : Option Nat
  redirect : List String
  trusted : Option Bool
  trace : Option (TraceAction × Bool)
  deriving Repr

structure DsmipDea where
  result : Result
  eapPayload : Option (List UInt8)
  msk : Option (List UInt8)
  profile : Option Mip6Flags
  permanentUser : Option String
  apns : Option (List String)
  relocation : Option String
  sessionTime : Option Nat
  qos : Option Nat
  charging : Option Nat
  redirect : List String
  trusted : Option Bool
  trace : Option (TraceAction × Bool)
  deriving Repr

/-- The successful results which authorize the UE. -/
def authorised (r : Result) : Bool := r == .success || r == .successRelocateHa

def buildDsmipDea (d : DsmipData) : DsmipDea :=
  { result := d.result
    eapPayload := d.eap
    msk := if d.result == .success then some d.msk else none
    profile := if authorised d.result then some d.profile else none
    permanentUser := if d.result == .success then some d.permanentUser else none
    apns := if authorised d.result then some d.apns else none
    relocation := if d.result == .successRelocateHa then d.relocation else none
    sessionTime := if authorised d.result then d.sessionTime else none
    qos := if d.qosRequested && authorised d.result then d.staticProfile else none
    charging := d.charging
    redirect := if d.result == .redirect then d.redirect else []
    trusted := d.trusted
    trace := d.trace }

/-- The key is present only when the result is success. -/
@[req "REQ-29273-9.1.2.1.1-032" "REQ-29273-9.1.2.1.1-033"
  "REQ-29273-9.1.2.1.1-034" "REQ-29273-9.1.2.1.1-035"]
theorem dea_msk (d : DsmipData) :
    (buildDsmipDea d).msk = some d.msk ↔ d.result = .success := by
  cases h : d.result <;> simp [buildDsmipDea, h]

/-- Errors are sent in Result-Code, the S6b ones in Experimental-Result; multi round uses
DIAMETER_MULTI_ROUND_AUTH and the end DIAMETER_SUCCESS. -/
@[req "REQ-29273-9.1.2.1.1-036" "REQ-29273-9.1.2.1.1-037"
  "REQ-29273-9.1.2.1.1-038" "REQ-29273-9.1.2.1.1-039"]
theorem result_classes : Result.multiRoundAuth.code = 1001 ∧ Result.success.code = 2001 ∧
    ∀ r : Result, r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true :=
  ⟨rfl, rfl, sta_result⟩

/-- DIAMETER_SUCCESS_RELOCATE_HA tells the PDN GW to switch the Home Agent. -/
@[req "REQ-29273-9.1.2.1.1-040" "REQ-29273-9.1.2.1.1-041" "REQ-29273-9.1.2.1.1-042"]
theorem dea_relocate (d : DsmipData) (h : d.result = .successRelocateHa) :
    (buildDsmipDea d).relocation = d.relocation ∧ (buildDsmipDea d).profile = some d.profile ∧
      Result.successRelocateHa.code = 2009 := by
  refine ⟨?_, ?_, rfl⟩ <;> simp [buildDsmipDea, authorised, h]

/-- The permanent identity comes only with success, as IMSI in root NAI format. -/
@[req "REQ-29273-9.1.2.1.1-043" "REQ-29273-9.1.2.1.1-044"
  "REQ-29273-9.1.2.1.1-045" "REQ-29273-9.1.2.1.1-046"]
theorem dea_permanent (d : DsmipData) :
    (buildDsmipDea d).permanentUser = some d.permanentUser ↔ d.result = .success := by
  cases h : d.result <;> simp [buildDsmipDea, h]

/-- The APN data with the default and authorized APNs, and the relocation target only with the
relocation result. -/
@[req "REQ-29273-9.1.2.1.1-047" "REQ-29273-9.1.2.1.1-048"
  "REQ-29273-9.1.2.1.1-049" "REQ-29273-9.1.2.1.1-050"]
theorem dea_apns_relocation (d : DsmipData) :
    (authorised d.result = true → (buildDsmipDea d).apns = some d.apns ∧
      (buildDsmipDea d).sessionTime = d.sessionTime) ∧
    ((buildDsmipDea d).relocation ≠ none → d.result = .successRelocateHa) := by
  refine ⟨fun h => by simp [buildDsmipDea, h], fun h => ?_⟩
  cases hr : d.result <;> simp [buildDsmipDea, hr] at h ⊢

/-- The QoS resources only when the request had a QoS capability and authorization succeeded;
the profile template is 0. -/
def qosTemplate : Nat := 0

@[req "REQ-29273-9.1.2.1.1-051" "REQ-29273-9.1.2.1.1-052"
  "REQ-29273-9.1.2.1.1-053" "REQ-29273-9.1.2.1.1-054"]
theorem dea_qos (d : DsmipData) (h : (buildDsmipDea d).qos ≠ none) :
    d.qosRequested = true ∧ authorised d.result = true ∧ qosTemplate = 0 := by
  unfold buildDsmipDea at h
  cases hb : (d.qosRequested && authorised d.result)
  · simp [hb] at h
  · simp only [Bool.and_eq_true] at hb
    exact ⟨hb.1, hb.2, rfl⟩

/-- Redirect hosts with DIAMETER_REDIRECT_INDICATION, tried in order. -/
@[req "REQ-29273-9.1.2.1.1-055" "REQ-29273-9.1.2.1.1-056"
  "REQ-29273-9.1.2.1.1-057" "REQ-29273-9.1.2.1.1-058"]
theorem dea_redirect (d : DsmipData) (h : d.result = .redirect) :
    (buildDsmipDea d).redirect = d.redirect := by
  simp [buildDsmipDea, h]

@[req "REQ-29273-9.1.2.1.1-059" "REQ-29273-9.1.2.1.1-060" "REQ-29273-9.1.2.1.1-061"]
theorem dsmip_redirect_order (ok : String → Bool) (l : List String) (s : String)
    (h : tryHosts ok l = some s) : s ∈ l ∧ ok s = true := Sta.dea_redirect_order ok l s h

/-- The trust relationship is included when the server can decide it, and the trace activation
when the HSS activated it. -/
@[req "REQ-29273-9.1.2.1.1-062" "REQ-29273-9.1.2.1.1-063"
  "REQ-29273-9.1.2.1.1-064" "REQ-29273-9.1.2.1.1-065"]
theorem dea_trust_trace (d : DsmipData) : (buildDsmipDea d).trusted = d.trusted ∧
    (buildDsmipDea d).trace = d.trace := ⟨rfl, rfl⟩

/-- The content of the trace data, as for STa. -/
@[req "REQ-29273-9.1.2.1.1-066" "REQ-29273-9.1.2.1.1-067"
  "REQ-29273-9.1.2.1.1-068" "REQ-29273-9.1.2.1.1-069"]
theorem dea_trace_data (u : String) (c : Option String) : traceSink (some u) c true = some u :=
  rfl

@[req "REQ-29273-9.1.2.1.1-070" "REQ-29273-9.1.2.1.1-071"
  "REQ-29273-9.1.2.1.1-072" "REQ-29273-9.1.2.1.1-073"]
theorem dea_trace_fields (r col : String) (n : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r n ev col i).reference = r ∧ (traceForPgw r n ev col i).depth = n ∧
      (traceForPgw r n ev col i).events = ev := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.1.1-074" "REQ-29273-9.1.2.1.1-075" "REQ-29273-9.1.2.1.1-076"]
theorem dea_trace_interfaces (r col : String) (n : Nat) (ev : List Nat) (all : List Nat) :
    (traceForPgw r n ev col none).collector = col ∧
      tracedInterfaces all (traceForPgw r n ev col none) = all ∧
      (traceForPgw r n ev col none).nodeType = "PDN GW" := ⟨rfl, rfl, rfl⟩

/-! ## PMIPv6 and GTPv2 authorization (tables 9.1.2.2.1/1 and /2) -/

inductive S2Protocol where
  | pmip
  | gtp
  deriving DecidableEq, Repr

def S2Protocol.flags : S2Protocol → Mip6Flags
  | .pmip => { pmip6 := true }
  | .gtp => { gtpv2 := true }

/-- What the PDN GW knows when it sends an AAR. -/
structure AuthContext where
  identity : String
  /-- First request of the PDN GW for this APN. -/
  initial : Bool
  pgwIdentity : String
  identityHasFqdn : Bool
  plmn : String
  protocol : S2Protocol
  apn : String
  qosCapability : Option (List Nat)
  emergency : Bool
  originationTimeStamp : Option Nat
  maximumWaitTime : Option Nat
  supportsLateDetection : Bool
  supportsMaxWait : Bool
  deriving Repr

structure Aar where
  userName : String
  authRequestType : Nat
  pgwIdentity : Option String
  plmn : Option String
  features : Mip6Flags
  apn : String
  qosCapability : Option (List Nat)
  originationTimeStamp : Option Nat
  maximumWaitTime : Option Nat
  emergencyIndication : Bool
  deriving Repr

def buildAar (c : AuthContext) : Aar :=
  { userName := c.identity
    authRequestType := 2
    pgwIdentity := if c.initial || c.emergency then some c.pgwIdentity else none
    plmn := if c.initial && !c.identityHasFqdn then some c.plmn else none
    features := c.protocol.flags
    apn := c.apn
    qosCapability :=
      if c.initial && c.protocol == .pmip && !c.emergency then c.qosCapability else none
    originationTimeStamp := if c.supportsLateDetection then c.originationTimeStamp else none
    maximumWaitTime := if c.supportsMaxWait then c.maximumWaitTime else none
    emergencyIndication := c.emergency }

/-- The PDN GW updates its identity to the server and HSS, and may get static QoS data. -/
@[req "REQ-29273-9.1.2.2.1-001" "REQ-29273-9.1.2.2.1-002"
  "REQ-29273-9.1.2.2.1-003" "REQ-29273-9.1.2.2.1-004"]
theorem aar_identity (c : AuthContext) : (buildAar c).userName = c.identity ∧
    (buildAar c).apn = c.apn := ⟨rfl, rfl⟩

/-- The request asks for authorization only. -/
@[req "REQ-29273-9.1.2.2.1-005" "REQ-29273-9.1.2.2.1-006" "REQ-29273-9.1.2.2.1-007"]
theorem aar_authorize_only (c : AuthContext) : (buildAar c).authRequestType = 2 := rfl

/-- The PDN GW identity is on the first request of an APN, and for emergency connections. -/
@[req "REQ-29273-9.1.2.2.1-008" "REQ-29273-9.1.2.2.1-009" "REQ-29273-9.1.2.2.1-010"]
theorem aar_pgw_identity (c : AuthContext) :
    (c.initial = true → (buildAar c).pgwIdentity = some c.pgwIdentity) ∧
      (c.emergency = true → (buildAar c).pgwIdentity = some c.pgwIdentity) := by
  refine ⟨fun h => by simp [buildAar, h], fun h => by simp [buildAar, h]⟩

/-- The PLMN identity is present on the first request when the identity has no FQDN. -/
@[req "REQ-29273-9.1.2.2.1-011" "REQ-29273-9.1.2.2.1-012"]
theorem aar_plmn (c : AuthContext) (h : (buildAar c).plmn ≠ none) :
    c.initial = true ∧ c.identityHasFqdn = false := by
  unfold buildAar at h
  cases hb : (c.initial && !c.identityHasFqdn)
  · simp [hb] at h
  · simpa using hb

/-- The mobility features are those of the protocol used on S2a or S2b. -/
@[req "REQ-29273-9.1.2.2.1-013" "REQ-29273-9.1.2.2.1-014"
  "REQ-29273-9.1.2.2.1-015" "REQ-29273-9.1.2.2.1-016"]
theorem aar_features (c : AuthContext) :
    (c.protocol = .pmip → (buildAar c).features.pmip6 = true ∧
      (buildAar c).features.gtpv2 = false) ∧
    (c.protocol = .gtp → (buildAar c).features.gtpv2 = true ∧
      (buildAar c).features.pmip6 = false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [buildAar, S2Protocol.flags, h]

/-- The QoS capabilities only at the initial attach, not with GTPv2 and never for an emergency
connection. -/
@[req "REQ-29273-9.1.2.2.1-017" "REQ-29273-9.1.2.2.1-018"
  "REQ-29273-9.1.2.2.1-019" "REQ-29273-9.1.2.2.1-020"]
theorem aar_qos (c : AuthContext) (h : (buildAar c).qosCapability ≠ none) :
    c.initial = true ∧ c.protocol ≠ .gtp ∧ c.emergency = false := by
  unfold buildAar at h
  cases hb : (c.initial && c.protocol == .pmip && !c.emergency)
  · simp [hb] at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
    exact ⟨hb.1.1, by simp [hb.1.2], hb.2⟩

/-- The timestamps come from the MME, SGSN, TWAN or ePDG when the PDN GW supports the
procedures. -/
@[req "REQ-29273-9.1.2.2.1-021" "REQ-29273-9.1.2.2.1-022"
  "REQ-29273-9.1.2.2.1-023" "REQ-29273-9.1.2.2.1-024"]
theorem aar_timestamps (c : AuthContext) (h : c.supportsLateDetection = true) :
    (buildAar c).originationTimeStamp = c.originationTimeStamp := by
  simp [buildAar, h]

@[req "REQ-29273-9.1.2.2.1-025" "REQ-29273-9.1.2.2.1-026"]
theorem aar_wait_emergency (c : AuthContext) (h : c.supportsMaxWait = true) :
    (buildAar c).maximumWaitTime = c.maximumWaitTime ∧
      ((buildAar c).emergencyIndication = true ↔ c.emergency = true) := by
  simp [buildAar, h]

/-- What the server holds to answer an authorization. -/
structure AuthData where
  updateOk : Bool
  protocol : S2Protocol
  emergency : Bool
  sessionTime : Option Nat
  apns : List String
  qosRequested : Bool
  initial : Bool
  staticProfile : Option Nat
  redirect : List String
  serverRedirects : Bool
  trace : Option (TraceAction × Bool)
  traceActivatedAtSetup : Bool
  includeForGtp : Bool
  deriving Repr

structure Aaa where
  result : Result
  authRequestType : Nat
  features : Option Mip6Flags
  sessionTime : Option Nat
  apns : Option (List String)
  qos : Option Nat
  redirect : List String
  trace : Option (TraceAction × Bool)
  deriving Repr

def buildAaa (d : AuthData) : Aaa :=
  let result : Result :=
    if d.serverRedirects then .redirect
    else if d.updateOk then .success else .authorizationRejected
  let ok := result == .success
  { result := result
    authRequestType := 2
    features := if ok then some d.protocol.flags else none
    sessionTime := d.sessionTime
    apns :=
      if ok && !d.emergency && (d.protocol == .pmip || d.includeForGtp) then some d.apns else none
    qos := if d.qosRequested && ok && d.initial then d.staticProfile else none
    redirect := if result == .redirect then d.redirect else []
    trace := if d.protocol == .pmip then d.trace else none }

/-- Success means the PDN GW identity was updated, rejection that it was not. -/
@[req "REQ-29273-9.1.2.2.1-027" "REQ-29273-9.1.2.2.1-028"
  "REQ-29273-9.1.2.2.1-029" "REQ-29273-9.1.2.2.1-030"]
theorem aaa_result (d : AuthData) (h : d.serverRedirects = false) :
    (d.updateOk = true → (buildAaa d).result = .success) ∧
      (d.updateOk = false → (buildAaa d).result = .authorizationRejected) ∧
      (buildAaa d).authRequestType = 2 := by
  refine ⟨fun h' => by simp [buildAaa, h, h'], fun h' => by simp [buildAaa, h, h'], rfl⟩

/-- A successful authorization carries the mobility features of the request and the session
time. -/
@[req "REQ-29273-9.1.2.2.1-031" "REQ-29273-9.1.2.2.1-032"
  "REQ-29273-9.1.2.2.1-033" "REQ-29273-9.1.2.2.1-034"]
theorem aaa_features (d : AuthData) (h : (buildAaa d).result = .success) :
    (buildAaa d).features = some d.protocol.flags ∧ (buildAaa d).sessionTime = d.sessionTime := by
  have hf : (buildAaa d).features =
      if (buildAaa d).result == .success then some d.protocol.flags else none := rfl
  exact ⟨by rw [hf, h]; rfl, rfl⟩

/-- The user profile data are not included for an emergency connection. -/
@[req "REQ-29273-9.1.2.2.1-035" "REQ-29273-9.1.2.2.1-036" "REQ-29273-9.1.2.2.1-037"]
theorem aaa_apns_emergency (d : AuthData) (h : d.emergency = true) :
    (buildAaa d).apns = none := by
  simp [buildAaa, h]

/-- A static QoS profile only for a request with QoS capability at the initial attach which
succeeds. -/
@[req "REQ-29273-9.1.2.2.1-038" "REQ-29273-9.1.2.2.1-039" "REQ-29273-9.1.2.2.1-040"]
theorem aaa_qos (d : AuthData) (h : (buildAaa d).qos ≠ none) :
    d.qosRequested = true ∧ d.initial = true ∧ d.updateOk = true := by
  unfold buildAaa at h
  cases hs : d.serverRedirects <;> cases hu : d.updateOk <;> cases hq : d.qosRequested <;>
    cases hi : d.initial <;> simp_all

/-- The redirect of another server. -/
@[req "REQ-29273-9.1.2.2.1-041" "REQ-29273-9.1.2.2.1-042"
  "REQ-29273-9.1.2.2.1-043" "REQ-29273-9.1.2.2.1-044"]
theorem aaa_redirect (d : AuthData) (h : d.serverRedirects = true) :
    (buildAaa d).result = .redirect ∧ (buildAaa d).redirect = d.redirect := by
  simp [buildAaa, h]

@[req "REQ-29273-9.1.2.2.1-045" "REQ-29273-9.1.2.2.1-046" "REQ-29273-9.1.2.2.1-047"]
theorem aaa_redirect_order (ok : String → Bool) (l : List String) (s : String)
    (h : tryHosts ok l = some s) : s ∈ l ∧ ok s = true := Sta.dea_redirect_order ok l s h

/-- The trace data only for PMIPv6. -/
@[req "REQ-29273-9.1.2.2.1-048" "REQ-29273-9.1.2.2.1-049"
  "REQ-29273-9.1.2.2.1-050" "REQ-29273-9.1.2.2.1-051"]
theorem aaa_trace (d : AuthData) (h : (buildAaa d).trace ≠ none) : d.protocol = .pmip := by
  unfold buildAaa at h
  cases hp : d.protocol
  · rfl
  · simp [hp] at h

@[req "REQ-29273-9.1.2.2.1-052" "REQ-29273-9.1.2.2.1-053"
  "REQ-29273-9.1.2.2.1-054" "REQ-29273-9.1.2.2.1-055"]
theorem aaa_trace_streaming (u : String) (c : Option String) :
    traceSink (some u) c true = some u := rfl

/-- The APN entries carry the subscription fields, and need not be sent for GTPv2. -/
@[req "REQ-29273-9.1.2.2.1-056" "REQ-29273-9.1.2.2.1-057"
  "REQ-29273-9.1.2.2.1-058" "REQ-29273-9.1.2.2.1-059"]
theorem aaa_apn_entry (p : SubscribedApn) : (ApnEntry.ofSubscribed p).pgw = p.pgw ∧
    (ApnEntry.ofSubscribed p).qos = p.qos ∧ (ApnEntry.ofSubscribed p).ambr = p.ambr :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.2.1-060" "REQ-29273-9.1.2.2.1-061"
  "REQ-29273-9.1.2.2.1-062" "REQ-29273-9.1.2.2.1-063"]
theorem aaa_gtp_apns (d : AuthData) (h1 : d.protocol = .gtp) (h2 : d.includeForGtp = false) :
    (buildAaa d).apns = none := by
  simp [buildAaa, h1, h2]

@[req "REQ-29273-9.1.2.2.1-064" "REQ-29273-9.1.2.2.1-065" "REQ-29273-9.1.2.2.1-066"]
theorem aaa_trace_fields (r c : String) (n : Nat) (ev : List Nat) (all : List Nat) :
    (traceForPgw r n ev c none).collector = c ∧
      tracedInterfaces all (traceForPgw r n ev c none) = all ∧
      (traceForPgw r n ev c none).nodeType = "PDN GW" := ⟨rfl, rfl, rfl⟩

/-! ## MIPv4 authorization (tables 9.1.2.6.1/1 and /2) -/

structure Mip4Request where
  userName : String
  authRequestType : Nat
  pgwIdentity : String
  plmn : Option String
  features : Mip6Flags
  apn : Option String
  qosCapability : Option (List Nat)
  mnHaSpi : Option Nat
  deriving Repr

/-- What the PDN GW knows when an RRQ arrives. -/
structure Mip4Context where
  identity : String
  pgwIdentity : String
  identityHasFqdn : Bool
  plmn : String
  apnFromRrq : Option String
  qosCapability : Option (List Nat)
  initial : Bool
  spi : Nat
  hasKeyForSpi : Bool
  deriving Repr

def buildMip4Request (c : Mip4Context) : Mip4Request :=
  { userName := c.identity
    authRequestType := 2
    pgwIdentity := c.pgwIdentity
    plmn := if c.identityHasFqdn then none else some c.plmn
    features := { mip4 := true }
    apn := c.apnFromRrq
    qosCapability := if c.initial then c.qosCapability else none
    mnHaSpi := if c.hasKeyForSpi then none else some c.spi }

/-- Security parameters are exchanged, and the request names the user. -/
@[req "REQ-29273-9.1.2.6.1-001" "REQ-29273-9.1.2.6.1-002"
  "REQ-29273-9.1.2.6.1-003" "REQ-29273-9.1.2.6.1-004"]
theorem mip4_identity (c : Mip4Context) : (buildMip4Request c).userName = c.identity ∧
    (buildMip4Request c).pgwIdentity = c.pgwIdentity := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.6.1-005" "REQ-29273-9.1.2.6.1-006"
  "REQ-29273-9.1.2.6.1-007" "REQ-29273-9.1.2.6.1-008"]
theorem mip4_type (c : Mip4Context) : (buildMip4Request c).authRequestType = 2 ∧
    (buildMip4Request c).pgwIdentity = c.pgwIdentity := ⟨rfl, rfl⟩

/-- The PLMN when the identity has no FQDN. -/
@[req "REQ-29273-9.1.2.6.1-009" "REQ-29273-9.1.2.6.1-010"]
theorem mip4_plmn (c : Mip4Context) :
    (buildMip4Request c).plmn = some c.plmn ↔ c.identityHasFqdn = false := by
  cases h : c.identityHasFqdn <;> simp [buildMip4Request, h]

/-- The MIP4_SUPPORTED flag is set, and the APN of the RRQ is passed on. -/
@[req "REQ-29273-9.1.2.6.1-011" "REQ-29273-9.1.2.6.1-012"
  "REQ-29273-9.1.2.6.1-013" "REQ-29273-9.1.2.6.1-014"]
theorem mip4_features (c : Mip4Context) : (buildMip4Request c).features.mip4 = true ∧
    (buildMip4Request c).apn = c.apnFromRrq := ⟨rfl, rfl⟩

/-- A static QoS profile is requested at the initial attach. -/
@[req "REQ-29273-9.1.2.6.1-015" "REQ-29273-9.1.2.6.1-016" "REQ-29273-9.1.2.6.1-017"]
theorem mip4_qos (c : Mip4Context) (h : (buildMip4Request c).qosCapability ≠ none) :
    c.initial = true := by
  cases hi : c.initial <;> simp [buildMip4Request, hi] at h ⊢

/-- The security parameter index is sent when the PDN GW lacks the key. -/
@[req "REQ-29273-9.1.2.6.1-018" "REQ-29273-9.1.2.6.1-019"]
theorem mip4_spi (c : Mip4Context) :
    (buildMip4Request c).mnHaSpi = some c.spi ↔ c.hasKeyForSpi = false := by
  cases h : c.hasKeyForSpi <;> simp [buildMip4Request, h]

/-- What the server holds to answer a MIPv4 request. -/
structure Mip4Data where
  authorised : Bool
  redirect : Option (List String)
  qosRequested : Bool
  initial : Bool
  staticProfile : Option Nat
  sessionTime : Option Nat
  spiRequested : Option Nat
  keys : List (Nat × List UInt8)
  apns : List String
  deriving Repr

structure Mip4Answer where
  result : Result
  authRequestType : Nat
  features : Option Mip6Flags
  sessionTime : Option Nat
  qos : Option Nat
  redirect : List String
  sessionKey : Option (List UInt8)
  apns : Option (List String)
  deriving Repr

/-- The result: a redirect, else rejection for an unauthorized request or an unknown security
parameter index, else success. -/
def mip4Result (d : Mip4Data) : Result :=
  if d.redirect.isSome then .redirect
  else if !d.authorised then .authorizationRejected
  else match d.spiRequested with
    | some s => if (d.keys.lookup s).isSome then .success else .authorizationRejected
    | none => .success

def buildMip4Answer (d : Mip4Data) : Mip4Answer :=
  let ok := mip4Result d == .success
  { result := mip4Result d
    authRequestType := 2
    features := if ok then some { mip4 := true } else none
    sessionTime := d.sessionTime
    qos := if d.qosRequested && ok && d.initial then d.staticProfile else none
    redirect := d.redirect.getD []
    sessionKey := if ok then d.spiRequested.bind (fun x => d.keys.lookup x) else none
    apns := if ok then some d.apns else none }

/-- Success means the MAG or the PDN GW update was authorized. -/
@[req "REQ-29273-9.1.2.6.1-020" "REQ-29273-9.1.2.6.1-021"
  "REQ-29273-9.1.2.6.1-022" "REQ-29273-9.1.2.6.1-023"]
theorem mip4_result (d : Mip4Data) (h : (buildMip4Answer d).result = .success) :
    d.authorised = true ∧ (buildMip4Answer d).authRequestType = 2 := by
  refine ⟨?_, rfl⟩
  change mip4Result d = .success at h
  unfold mip4Result at h
  cases hr : d.redirect <;> cases ha : d.authorised <;> simp [hr, ha] at h ⊢

/-- A successful answer has MIP4_SUPPORTED and the session time. -/
@[req "REQ-29273-9.1.2.6.1-024" "REQ-29273-9.1.2.6.1-025" "REQ-29273-9.1.2.6.1-026"]
theorem mip4_answer_features (d : Mip4Data) (h : mip4Result d = .success) :
    (buildMip4Answer d).features = some { mip4 := true } ∧
      (buildMip4Answer d).sessionTime = d.sessionTime := by
  simp [buildMip4Answer, h]

@[req "REQ-29273-9.1.2.6.1-027" "REQ-29273-9.1.2.6.1-028" "REQ-29273-9.1.2.6.1-029"]
theorem mip4_answer_qos (d : Mip4Data) (h : (buildMip4Answer d).qos ≠ none) :
    d.qosRequested = true ∧ d.initial = true ∧ mip4Result d = .success := by
  unfold buildMip4Answer at h
  simp only at h
  cases hb : (d.qosRequested && mip4Result d == .success && d.initial)
  · simp [hb] at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hb.1.1, hb.2, hb.1.2⟩

/-- The redirect of another server, hosts tried in order. -/
@[req "REQ-29273-9.1.2.6.1-030" "REQ-29273-9.1.2.6.1-031"
  "REQ-29273-9.1.2.6.1-032" "REQ-29273-9.1.2.6.1-033"]
theorem mip4_redirect (d : Mip4Data) (l : List String) (h : d.redirect = some l) :
    (buildMip4Answer d).result = .redirect ∧ (buildMip4Answer d).redirect = l := by
  simp [buildMip4Answer, mip4Result, h]

@[req "REQ-29273-9.1.2.6.1-034" "REQ-29273-9.1.2.6.1-035"
  "REQ-29273-9.1.2.6.1-036" "REQ-29273-9.1.2.6.1-037"]
theorem mip4_redirect_order (ok : String → Bool) (l : List String) (s : String)
    (h : tryHosts ok l = some s) : s ∈ l ∧ ok s = true := Sta.dea_redirect_order ok l s h

/-- The MN-HA key of the security association is sent with success when the index was asked. -/
@[req "REQ-29273-9.1.2.6.1-038" "REQ-29273-9.1.2.6.1-039"
  "REQ-29273-9.1.2.6.1-040" "REQ-29273-9.1.2.6.1-041"]
theorem mip4_key (d : Mip4Data) (s : Nat) (k : List UInt8) (hs : d.spiRequested = some s)
    (hk : d.keys.lookup s = some k) (ha : d.authorised = true) (hr : d.redirect = none) :
    (buildMip4Answer d).sessionKey = some k ∧ (buildMip4Answer d).apns = some d.apns := by
  have : mip4Result d = .success := by simp [mip4Result, hr, ha, hs, hk]
  simp [buildMip4Answer, this, hs, hk]

@[req "REQ-29273-9.1.2.6.1-042" "REQ-29273-9.1.2.6.1-043" "REQ-29273-9.1.2.6.1-044"]
theorem mip4_apn_entry (p : SubscribedApn) : (ApnEntry.ofSubscribed p).pgw = p.pgw ∧
    (ApnEntry.ofSubscribed p).qos = p.qos ∧ (ApnEntry.ofSubscribed p).ambr = p.ambr :=
  ⟨rfl, rfl, rfl⟩

/-! ## Session termination, abort and re-authorization -/

/-- A PDN GW session-termination request. -/
structure Str where
  sessionId : Nat
  userName : String
  cause : Nat
  deriving DecidableEq, Repr

/-- DIAMETER_LOGOUT for a disconnection by the UE, DIAMETER_USER_MOVED for a handover to 3GPP
access. -/
def terminationFor (handover : Bool) : Nat := if handover then 7 else 1

/-- The PDN GW terminates a session identified by its Session-Id, naming the permanent identity
and the reason. -/
@[req "REQ-29273-9.1.2.3.1-001" "REQ-29273-9.1.2.3.1-002"
  "REQ-29273-9.1.2.3.1-003" "REQ-29273-9.1.2.3.1-004"]
theorem str_contents (sid : Nat) (u : String) (h : Bool) :
    (⟨sid, u, terminationFor h⟩ : Str).userName = u ∧
      (⟨sid, u, terminationFor h⟩ : Str).sessionId = sid := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.3.1-005" "REQ-29273-9.1.2.3.1-006" "REQ-29273-9.1.2.3.1-007"]
theorem termination_causes : terminationFor false = 1 ∧ terminationFor true = 7 := ⟨rfl, rfl⟩

/-- The answer has the result in Result-Code, S6b errors in Experimental-Result. -/
@[req "REQ-29273-9.1.2.3.1-008" "REQ-29273-9.1.2.3.1-009" "REQ-29273-9.1.2.3.1-010"]
theorem sta_result_classes (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := sta_result r

/-- The ASR: the permanent identity without the digit, and whether an STR is wanted. -/
structure Asr where
  userName : String
  authSessionState : Option Nat
  deriving DecidableEq, Repr

def buildAsr (identity : String) (needsStr explicit : Bool) : Asr :=
  ⟨identity, asrAuthSessionState needsStr explicit⟩

/-- The server initiates it, with NO_STATE_MAINTAINED when it wants no STR, and either nothing or
STATE_MAINTAINED when it does. -/
@[req "REQ-29273-9.1.2.4.1-001" "REQ-29273-9.1.2.4.1-002" "REQ-29273-9.1.2.4.1-003"]
theorem asr_state (u : String) (e : Bool) :
    (buildAsr u false e).authSessionState = some noStateMaintained ∧
      (buildAsr u true e).authSessionState ≠ some noStateMaintained := by
  cases e <;> simp [buildAsr, asrAuthSessionState, noStateMaintained, stateMaintained]

@[req "REQ-29273-9.1.2.4.1-004" "REQ-29273-9.1.2.4.1-005" "REQ-29273-9.1.2.4.1-006"]
theorem asr_contents (u : String) (n e : Bool) : (buildAsr u n e).userName = u ∧
    strExpected (buildAsr u n e).authSessionState = n := ⟨rfl, strExpected_asr n e⟩

/-- The answer result. -/
@[req "REQ-29273-9.1.2.4.1-007" "REQ-29273-9.1.2.4.1-008"
  "REQ-29273-9.1.2.4.1-009" "REQ-29273-9.1.2.4.1-010"]
theorem asa_result (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := sta_result r

/-- The abort terminates with cause ADMINISTRATIVE when the server wants an STR, answered with
success. -/
@[req "REQ-29273-9.1.2.4.1-011" "REQ-29273-9.1.2.4.1-012" "REQ-29273-9.1.2.4.1-013"]
theorem abort_str (r : AbortRequest) (h : r.needsStr = true) :
    strAfterAbort r .success = some 4 := (strAfterAbort_iff r .success).mpr ⟨h, rfl⟩

/-- The RAR flags of an S6b re-authorization. -/
structure RarFlags where
  trustRelationshipUpdate : Bool := false
  pcscfRestoration : Bool := false
  deriving DecidableEq, Repr

structure Rar where
  userName : String
  requestType : ReauthType
  flags : RarFlags
  deriving DecidableEq, Repr

/-- The re-authorization of the server: for trust, the trust flag only, and for the P-CSCF
restoration that flag only. -/
def buildRar (identity : String) (forTrust forRestoration : Bool) : Rar :=
  ⟨identity, .authorizeOnly, ⟨forTrust && !forRestoration, forRestoration⟩⟩

/-- The procedure sends the trust relationship to the PDN GW; for P-CSCF restoration only that
bit is set. -/
@[req "REQ-29273-9.1.2.5.1-001" "REQ-29273-9.1.2.5.1-002"]
theorem rar_flags (u : String) (t : Bool) :
    (buildRar u true false).flags.trustRelationshipUpdate = true ∧
      (buildRar u t true).flags = ⟨false, true⟩ := by
  cases t <;> exact ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-003" "REQ-29273-9.1.2.5.1-004"
  "REQ-29273-9.1.2.5.1-005" "REQ-29273-9.1.2.5.1-006"]
theorem rar_contents (u : String) (t r : Bool) : (buildRar u t r).userName = u ∧
    (buildRar u t r).requestType = .authorizeOnly := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-007" "REQ-29273-9.1.2.5.1-008"
  "REQ-29273-9.1.2.5.1-009" "REQ-29273-9.1.2.5.1-010"]
theorem raa_result (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := sta_result r

/-- The authorization request after a re-authorization request asks for authorization only. -/
@[req "REQ-29273-9.1.2.5.1-011" "REQ-29273-9.1.2.5.1-012"
  "REQ-29273-9.1.2.5.1-013" "REQ-29273-9.1.2.5.1-014"]
theorem aar_after_rar (c : AuthContext) : (buildAar c).userName = c.identity ∧
    (buildAar c).authRequestType = 2 := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-015" "REQ-29273-9.1.2.5.1-016" "REQ-29273-9.1.2.5.1-017"]
theorem aar_after_rar_identity (c : DsmipContext) :
    (buildDsmipDer c).accessType = c.accessType ∧ (buildDsmipDer c).identity = c.identity ∧
      (c.identityHasFqdn = false → (buildDsmipDer c).plmn = some c.plmn) :=
  ⟨rfl, rfl, fun h => (der_plmn c).mpr h⟩

@[req "REQ-29273-9.1.2.5.1-018" "REQ-29273-9.1.2.5.1-019" "REQ-29273-9.1.2.5.1-020" "REQ-29273-9.1.2.5.1-021"]
theorem aar_after_rar_apn (c : DsmipContext) (fallback : String) :
    (buildDsmipDer c).apn = c.apnFromUe ∧
      (c.apnFromUe = none → apnForUpdate (buildDsmipDer c).apn fallback = fallback) :=
  ⟨rfl, fun h => by simp [buildDsmipDer, apnForUpdate, h]⟩

/-- The PDN GW is capable of downloading a static QoS profile, at the initial attach only. -/
@[req "REQ-29273-9.1.2.5.1-022" "REQ-29273-9.1.2.5.1-023"]
theorem aar_after_rar_qos (c : AuthContext) (h : (buildAar c).qosCapability ≠ none) :
    c.initial = true := (aar_qos c h).1

/-- Result codes 1xxx are for multi round exchanges, 2xxx for success. -/
@[req "REQ-29273-9.1.2.5.1-024" "REQ-29273-9.1.2.5.1-025"
  "REQ-29273-9.1.2.5.1-026" "REQ-29273-9.1.2.5.1-027"]
theorem result_families : Result.multiRoundAuth.code / 1000 = 1 ∧ Result.success.code / 1000 = 2 :=
  by decide

/-- The answer of the re-authorization: the result and AUTHORIZE_ONLY. -/
@[req "REQ-29273-9.1.2.5.1-028" "REQ-29273-9.1.2.5.1-029"]
theorem reauth_answer (d : AuthData) (h : d.serverRedirects = false) (h' : d.updateOk = true) :
    (buildAaa d).result = .success ∧ (buildAaa d).authRequestType = 2 := by
  simp [buildAaa, h, h']

/-- The answer contains the default and authorized APNs with the profile and the session
time. -/
@[req "REQ-29273-9.1.2.5.1-030" "REQ-29273-9.1.2.5.1-031" "REQ-29273-9.1.2.5.1-032" "REQ-29273-9.1.2.5.1-033"]
theorem reauth_answer_data (d : AuthData) (h1 : d.serverRedirects = false)
    (h2 : d.updateOk = true) (h3 : d.emergency = false) (h4 : d.protocol = .pmip) :
    (buildAaa d).apns = some d.apns ∧ (buildAaa d).sessionTime = d.sessionTime := by
  refine ⟨by simp [buildAaa, h1, h2, h3, h4], rfl⟩

/-- The static QoS profile of the requested APN, at the initial attach with QoS capabilities. -/
@[req "REQ-29273-9.1.2.5.1-034" "REQ-29273-9.1.2.5.1-035" "REQ-29273-9.1.2.5.1-036"]
theorem reauth_answer_qos (d : AuthData) (h1 : d.serverRedirects = false)
    (h2 : d.updateOk = true) (h3 : d.qosRequested = true) (h4 : d.initial = true) :
    (buildAaa d).qos = d.staticProfile := by
  simp [buildAaa, h1, h2, h3, h4]

/-- The trace data of a PMIPv6 session. -/
@[req "REQ-29273-9.1.2.5.1-037" "REQ-29273-9.1.2.5.1-038" "REQ-29273-9.1.2.5.1-039"]
theorem reauth_answer_trace_data (d : AuthData) (h : d.protocol = .pmip) :
    (buildAaa d).trace = d.trace := by
  simp [buildAaa, h]

@[req "REQ-29273-9.1.2.5.1-040" "REQ-29273-9.1.2.5.1-041"
  "REQ-29273-9.1.2.5.1-042" "REQ-29273-9.1.2.5.1-043"]
theorem reauth_answer_trace (u : String) (c : Option String) :
    traceSink (some u) c true = some u := rfl

/-- The trust relationship is sent when the re-authorization was triggered by STa or SWm and the
server detects an S6b session. -/
def sendTrustOnS6b (triggeredByAccessAuth s6bSession : Bool) (trusted : Bool) : Option Bool :=
  if triggeredByAccessAuth && s6bSession then some trusted else none

@[req "REQ-29273-9.1.2.5.1-044" "REQ-29273-9.1.2.5.1-045"]
theorem trust_on_s6b (t : Bool) : sendTrustOnS6b true true t = some t ∧
    sendTrustOnS6b false true t = none := ⟨rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-046" "REQ-29273-9.1.2.5.1-047"
  "REQ-29273-9.1.2.5.1-048" "REQ-29273-9.1.2.5.1-049"]
theorem reauth_apn_entry (p : SubscribedApn) : (ApnEntry.ofSubscribed p).qos = p.qos ∧
    (ApnEntry.ofSubscribed p).staticIp = p.staticIp ∧
    (ApnEntry.ofSubscribed p).vplmnDynamic = p.vplmnDynamic := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-050" "REQ-29273-9.1.2.5.1-051"
  "REQ-29273-9.1.2.5.1-052" "REQ-29273-9.1.2.5.1-053"]
theorem reauth_trace_fields (r c : String) (n : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r n ev c i).reference = r ∧ (traceForPgw r n ev c i).depth = n ∧
      (traceForPgw r n ev c i).events = ev ∧ (traceForPgw r n ev c i).collector = c :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-9.1.2.5.1-054" "REQ-29273-9.1.2.5.1-055"]
theorem reauth_trace_interfaces (r c : String) (n : Nat) (ev : List Nat) (all : List Nat) :
    tracedInterfaces all (traceForPgw r n ev c none) = all ∧
      (traceForPgw r n ev c none).nodeType = "PDN GW" := ⟨rfl, rfl⟩

end FiveGLean.TS29273.S6b
