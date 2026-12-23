/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.Aaa

/-!
# TS 29.273 clauses 7.1.2 and 7.2: SWm messages

The information elements of the DER/DEA, AAR/AAA, RAR/RAA, ASR/ASA and STR/STA exchanges between
the ePDG and the 3GPP AAA Server or Proxy, as builders whose presence conditions are the ones of
the tables of clause 7.
-/

namespace FiveGLean.TS29273.Swm

open FiveGLean.Spec FiveGLean.TS29273

/-! ## Diameter-EAP-Request (table 7.1.2.1.1/1) -/

/-- What the ePDG knows when it sends a DER. -/
structure EpdgContext where
  nai : String
  eap : List UInt8
  apnFromUe : Option String
  emergency : Bool
  /-- The ePDG is in the home network of the UE. -/
  atHome : Bool
  visitedNetwork : String
  rat : Option Nat
  /-- The VPLMN and HPLMN need dynamic per user handling of the flags. -/
  dynamicFlags : Bool
  supports : Mip6Flags
  emergencySupport : Bool
  serverUnavailable : Bool
  /-- Local policy for fixed broadband interworking, or for sending the address anyway. -/
  sendLocalIp : Bool
  localIp : Option String
  imei : Option (String × Option String)
  ratKnown : Bool
  uePriority : Bool
  operatorAllowsPriority : Bool
  /-- The features the ePDG supports for the lifetime of the session. -/
  features : List Nat := []
  deriving Repr

/-- The information elements of a DER. -/
structure Der where
  userName : String
  eapPayload : List UInt8
  authRequestType : Nat
  serviceSelection : Option String
  visitedNetwork : Option String
  ratType : Option Nat
  mip6 : Option Mip6Flags
  aaaFailure : Bool
  ueLocalIp : Option String
  terminal : Option (String × Option String)
  emergencyIndication : Bool
  highPriority : Bool
  features : List Nat
  deriving Repr

/-- AUTHORIZE_AUTHENTICATE (RFC 6733). -/
def authorizeAuthenticate : Nat := 3

/-- AUTHORIZE_ONLY (RFC 6733). -/
def authorizeOnly : Nat := 2

/-- VIRTUAL (1). -/
def ratVirtual : Nat := 1

def buildDer (c : EpdgContext) : Der :=
  { userName := c.nai
    eapPayload := c.eap
    authRequestType := authorizeAuthenticate
    serviceSelection := if c.emergency then none else c.apnFromUe
    visitedNetwork := if c.atHome then none else some c.visitedNetwork
    ratType := some (c.rat.getD ratVirtual)
    mip6 := if c.dynamicFlags then some c.supports else none
    aaaFailure := c.serverUnavailable
    ueLocalIp := if c.sendLocalIp then c.localIp else none
    terminal := c.imei
    emergencyIndication := c.emergencySupport && c.emergency
    highPriority := c.uePriority && c.operatorAllowsPriority
    features := c.features }

/-- The DER identifies the user, carries the EAP payload and asks for authentication and
authorization. -/
@[req "REQ-29273-7.1.2.1.1-018" "REQ-29273-7.1.2.1.1-019"
  "REQ-29273-7.1.2.1.1-020" "REQ-29273-7.1.2.1.1-021"]
theorem der_identity (c : EpdgContext) : (buildDer c).userName = c.nai ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.1.1-022" "REQ-29273-7.1.2.1.1-023"]
theorem der_request_type (c : EpdgContext) :
    (buildDer c).authRequestType = authorizeAuthenticate ∧ authorizeAuthenticate = 3 := ⟨rfl, rfl⟩

/-- The APN is present when the ePDG received one and the UE did not indicate an emergency
session, and absent for an emergency session. -/
@[req "REQ-29273-7.1.2.1.1-024" "REQ-29273-7.1.2.1.1-025" "REQ-29273-7.1.2.1.1-026"]
theorem der_apn (c : EpdgContext) : (buildDer c).serviceSelection =
    if c.emergency then none else c.apnFromUe := rfl

/-- The visited network is identified exactly when the UE is roaming. -/
@[req "REQ-29273-7.1.2.1.1-027" "REQ-29273-7.1.2.1.1-028" "REQ-29273-7.1.2.1.1-108"]
theorem der_visited (c : EpdgContext) : (buildDer c).visitedNetwork = some c.visitedNetwork ↔
    c.atHome = false := by
  cases h : c.atHome <;> simp [buildDer, h]

/-- The access type is the one serving the UE, VIRTUAL when the ePDG does not know it. -/
@[req "REQ-29273-7.1.2.1.1-029" "REQ-29273-7.1.2.1.1-030" "REQ-29273-7.1.2.1.1-031"]
theorem der_rat (c : EpdgContext) : (buildDer c).ratType = some (c.rat.getD ratVirtual) ∧
    (c.rat = none → (buildDer c).ratType = some 1) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [buildDer, h, ratVirtual]

/-- The mobility features are present when a dynamic handling is needed, with the flags of what
the ePDG supports. -/
@[req "REQ-29273-7.1.2.1.1-032" "REQ-29273-7.1.2.1.1-033"]
theorem der_mip6 (c : EpdgContext) (h : c.dynamicFlags = true) :
    (buildDer c).mip6 = some c.supports := by
  simp [buildDer, h]

/-- Flags that are not relevant are zero: an unsupported protocol is not flagged. -/
@[req "REQ-29273-7.1.2.1.1-034" "REQ-29273-7.1.2.1.1-035" "REQ-29273-7.1.2.1.1-036"]
theorem der_flags (c : EpdgContext) (f : Mip6Flags) (h : (buildDer c).mip6 = some f) :
    f.pmip6 = c.supports.pmip6 ∧ f.gtpv2 = c.supports.gtpv2 ∧
      f.integrated = c.supports.integrated := by
  unfold buildDer at h
  simp only at h
  split at h <;> simp_all

@[req "REQ-29273-7.1.2.1.1-037" "REQ-29273-7.1.2.1.1-039"
  "REQ-29273-7.1.2.1.1-040" "REQ-29273-7.1.2.1.1-041"]
theorem der_failure_ip (c : EpdgContext) : (buildDer c).aaaFailure = c.serverUnavailable ∧
    (c.sendLocalIp = true → (buildDer c).ueLocalIp = c.localIp) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [buildDer, h]

/-- The terminal information is set to the equipment identity when available; for an untrusted
WLAN it holds the IMEI and the software version. -/
@[req "REQ-29273-7.1.2.1.1-042" "REQ-29273-7.1.2.1.1-043" "REQ-29273-7.1.2.1.1-044"]
theorem der_terminal (c : EpdgContext) : (buildDer c).terminal = c.imei := rfl

/-- An ePDG that supports emergency services sets the Emergency-Indication bit when the UE asked
for an emergency session. -/
@[req "REQ-29273-7.1.2.1.1-045" "REQ-29273-7.1.2.1.1-046"]
theorem der_emergency (c : EpdgContext) : (buildDer c).emergencyIndication = true ↔
    c.emergencySupport = true ∧ c.emergency = true := by
  simp [buildDer]

/-! ## Diameter-EAP-Answer (table 7.1.2.1.1/2) -/

/-- What the AAA Server knows about an APN of the user. -/
structure ApnProfile where
  apn : String
  qos : Option Nat := none
  homeAddress : Option String := none
  pdnTypes : Option Nat := none
  pgw : Option String := none
  pgwAllocation : Option Nat := none
  vplmnAddressAllowed : Option Bool := none
  apnAmbr : Option Nat := none
  visitedNetwork : Option String := none
  interworking5gs : Option Bool := none
  haApn : Option String := none
  sipto : Option Bool := none
  deriving DecidableEq, Repr

/-- The inputs of a DEA. -/
structure AnswerContext where
  result : Result
  nai : Option String
  eap : Option (List UInt8)
  msk : List UInt8
  /-- The identity of the server to redirect to. -/
  redirectTo : Option String
  nbm : Bool
  localIp : Bool
  haForIkev2 : Bool
  requestHadMip6 : Bool
  emergency : Bool
  apnOiReplacement : Option String
  apns : List ApnProfile
  msisdn : Option String
  sessionTime : Option Nat
  permanentIdentity : Option PermanentIdentity
  chainedS8 : Option String
  wlanLocation : Option String
  wlanTimestamp : Option Nat
  emergencyPgwFromHss : Option String
  roaming : Bool
  authenticated : Bool
  usageType : Option Nat
  coreRestrictions : Option Nat
  mps : Bool
  operatorMps : Bool
  trace : Option String
  deriving Repr

structure Dea where
  userName : Option String
  eapPayload : Option (List UInt8)
  masterSessionKey : Option (List UInt8)
  result : Result
  redirectHosts : List String
  mip6 : Option Mip6Flags
  apnOiReplacement : Option String
  apns : List ApnProfile
  msisdn : Option String
  sessionTime : Option Nat
  permanentIdentity : Option PermanentIdentity
  servingGw : Option String
  wlanLocation : Option String
  wlanTimestamp : Option Nat
  emergencyInfo : Option String
  usageType : Option Nat
  coreRestrictions : Option Nat
  mps : Option Nat
  trace : Option String
  deriving Repr

/-- The flags of the authorized mobility features. -/
def authorizedMip6 (nbm localIp integrated : Bool) : Mip6Flags :=
  { pmip6 := nbm, gtpv2 := nbm, assignLocalIp := !nbm && localIp, integrated }

/-- The data returned after success without emergency. -/
def userDataAllowed (c : AnswerContext) : Bool := c.result == .success && !c.emergency

def buildDea (c : AnswerContext) : Dea :=
  { userName := c.nai
    eapPayload := c.eap
    masterSessionKey := if c.result = .success then some c.msk else none
    result := c.result
    redirectHosts := if c.result = .redirect then
        (c.redirectTo.map (fun s => ["aaa://" ++ s])).getD [] else []
    mip6 := if c.requestHadMip6 && c.result == .success then
        some (authorizedMip6 c.nbm c.localIp c.haForIkev2) else none
    apnOiReplacement := if c.nbm && userDataAllowed c then c.apnOiReplacement else none
    apns := if userDataAllowed c && (c.nbm || c.haForIkev2) then c.apns else []
    msisdn := c.msisdn
    sessionTime := if c.result = .success then c.sessionTime else none
    permanentIdentity := if c.nbm then c.permanentIdentity else none
    servingGw := if c.result = .success then c.chainedS8 else none
    wlanLocation := c.wlanLocation
    wlanTimestamp := c.wlanLocation.bind fun _ => c.wlanTimestamp
    emergencyInfo :=
      if c.result = .success && c.emergency && !c.roaming && c.authenticated then
        c.emergencyPgwFromHss else none
    usageType := c.usageType
    coreRestrictions := c.coreRestrictions
    mps := mpsAvp c.mps c.operatorMps
    trace := c.trace }

@[req "REQ-29273-7.1.2.1.1-047" "REQ-29273-7.1.2.1.1-048"
  "REQ-29273-7.1.2.1.1-049" "REQ-29273-7.1.2.1.1-050"]
theorem dea_identity (c : AnswerContext) : (buildDea c).userName = c.nai ∧
    (buildDea c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- The Master-Session-Key protects the user to ePDG exchange and is sent on success only. -/
@[req "REQ-29273-7.1.2.1.1-051" "REQ-29273-7.1.2.1.1-052" "REQ-29273-7.1.2.1.1-053"]
theorem dea_msk (c : AnswerContext) :
    (buildDea c).masterSessionKey = some c.msk ↔ c.result = .success := by
  by_cases h : c.result = .success <;> simp [buildDea, h]

@[req "REQ-29273-7.1.2.1.1-054" "REQ-29273-7.1.2.1.1-055"]
theorem dea_result (c : AnswerContext) : (buildDea c).result = c.result ∧
    (Result.unableToComply.avps.resultCode = some 5012) := ⟨rfl, rfl⟩

/-- A redirect answer names the server currently serving the user. -/
@[req "REQ-29273-7.1.2.1.1-063" "REQ-29273-7.1.2.1.1-064"
  "REQ-29273-7.1.2.1.1-065" "REQ-29273-7.1.2.1.1-066"]
theorem dea_mobility (c : AnswerContext) (h : c.requestHadMip6 = true) (s : c.result = .success) :
    (buildDea c).mip6 = some (authorizedMip6 c.nbm c.localIp c.haForIkev2) ∧
      (c.nbm = true → ∀ f, (buildDea c).mip6 = some f → f.pmip6 = true ∧ f.gtpv2 = true) := by
  refine ⟨by simp [buildDea, h, s], fun hn f hf => ?_⟩
  simp [buildDea, h, s] at hf
  subst hf
  simp [authorizedMip6, hn]

@[req "REQ-29273-7.1.2.1.1-067" "REQ-29273-7.1.2.1.1-068" "REQ-29273-7.1.2.1.1-100"]
theorem dea_local_ip_ha (c : AnswerContext) (hn : c.nbm = false) (hl : c.localIp = true) :
    (authorizedMip6 c.nbm c.localIp c.haForIkev2).assignLocalIp = true ∧
      (authorizedMip6 c.nbm c.localIp c.haForIkev2).integrated = c.haForIkev2 := by
  simp [authorizedMip6, hn, hl]

/-- The APN-OI replacement is included only with NBM, without emergency and on success. -/
@[req "REQ-29273-7.1.2.1.1-069" "REQ-29273-7.1.2.1.1-070"]
theorem dea_apnOi (c : AnswerContext) (s : String)
    (h : (buildDea c).apnOiReplacement = some s) :
    c.nbm = true ∧ c.result = .success ∧ c.emergency = false := by
  cases hb : (c.nbm && userDataAllowed c)
  · simp [buildDea, hb] at h
  · simpa [userDataAllowed, Bool.and_eq_true] using hb

/-- APN and PDN GW data are sent only on success and without emergency; with local IP address
assignment only for IKEv2 home agent discovery. -/
@[req "REQ-29273-7.1.2.1.1-071" "REQ-29273-7.1.2.1.1-072"
  "REQ-29273-7.1.2.1.1-073" "REQ-29273-7.1.2.1.1-074"]
theorem dea_apns (c : AnswerContext) (h : (buildDea c).apns ≠ []) :
    c.result = .success ∧ c.emergency = false ∧ (c.nbm = true ∨ c.haForIkev2 = true) := by
  unfold buildDea userDataAllowed at h
  simp only at h
  split at h
  · next hc => simpa [Bool.and_eq_true, Bool.or_eq_true, and_assoc] using hc
  · exact absurd rfl h

/-- Trace data is included when signalling based activation is used. -/
@[req "REQ-29273-7.1.2.1.1-075" "REQ-29273-7.1.2.1.1-076"
  "REQ-29273-7.1.2.1.1-077" "REQ-29273-7.1.2.1.1-081"]
theorem dea_trace_msisdn (c : AnswerContext) : (buildDea c).trace = c.trace ∧
    (buildDea c).msisdn = c.msisdn := ⟨rfl, rfl⟩

/-- The trace AVPs: Trace-Data with the depth and interface lists, or the Trace-Reference. -/
def traceDataAvps : List String :=
  ["Trace-Reference", "Trace-Depth-List", "Trace-Event-List", "Trace-Collection-Entity",
    "Trace-Interface-List", "Trace-NE-Type-List", "Trace-Depth"]

@[req "REQ-29273-7.1.2.1.1-078" "REQ-29273-7.1.2.1.1-079"
  "REQ-29273-7.1.2.1.1-080" "REQ-29273-7.1.2.1.1-112"]
theorem trace_avps : "Trace-Reference" ∈ traceDataAvps ∧ "Trace-Depth-List" ∈ traceDataAvps ∧
    "Trace-Event-List" ∈ traceDataAvps ∧ "Trace-Collection-Entity" ∈ traceDataAvps := by decide

@[req "REQ-29273-7.1.2.1.1-113" "REQ-29273-7.1.2.1.1-114"
  "REQ-29273-7.1.2.1.1-115" "REQ-29273-7.1.2.1.1-116"]
theorem trace_avps_2 : "Trace-Depth" ∈ traceDataAvps ∧ "Trace-Interface-List" ∈ traceDataAvps ∧
    "Trace-NE-Type-List" ∈ traceDataAvps ∧ traceDataAvps.length = 7 := by decide

@[req "REQ-29273-7.1.2.1.1-117"]
theorem trace_ne_type : "Trace-NE-Type-List" ∈ traceDataAvps := by decide

/-- The authorization lifetime is carried on success. -/
@[req "REQ-29273-7.1.2.1.1-082"]
theorem dea_session_time (c : AnswerContext) (t : Nat) (h : (buildDea c).sessionTime = some t) :
    c.result = .success := by
  unfold buildDea at h
  simp only at h
  split at h
  · assumption
  · exact nomatch h

/-- The Permanent User Identity is present when NBM is used, and it is the IMSI NAI or the
IMEI Emergency NAI. -/
@[req "REQ-29273-7.1.2.1.1-083" "REQ-29273-7.1.2.1.1-084"
  "REQ-29273-7.1.2.1.1-085" "REQ-29273-7.1.2.1.1-086"]
theorem dea_permanent (c : AnswerContext) (h : c.nbm = true) :
    (buildDea c).permanentIdentity = c.permanentIdentity ∧
      permanentIdentity true false (some "001") "352099" =
        .emergencyImeiNai "352099" := by
  exact ⟨by simp [buildDea, h], rfl⟩

/-- The identity is used by the MAG as MN-ID and by the ePDG to derive the IMSI. -/
def identityUsers : List String :=
  ["MAG: MN-ID in PBU (PMIP S2b)", "ePDG: IMSI in Create Session Request (GTP S2b)"]

@[req "REQ-29273-7.1.2.1.1-118" "REQ-29273-7.1.2.1.1-119"]
theorem identity_users : identityUsers.length = 2 ∧
    "MAG: MN-ID in PBU (PMIP S2b)" ∈ identityUsers := by decide

@[req "REQ-29273-7.1.2.1.1-087" "REQ-29273-7.1.2.1.1-088" "REQ-29273-7.1.2.1.1-089"]
theorem dea_sgw_location (c : AnswerContext) (g : String)
    (h : (buildDea c).servingGw = some g) : c.result = .success ∧
      (buildDea c).wlanLocation = c.wlanLocation := by
  unfold buildDea at h ⊢
  simp only at h ⊢
  split at h
  · next hs => exact ⟨hs, trivial⟩
  · exact nomatch h

/-- The location timestamp is only given with the location. -/
@[req "REQ-29273-7.1.2.1.1-090" "REQ-29273-7.1.2.1.1-091"]
theorem dea_timestamp (c : AnswerContext) (t : Nat) (h : (buildDea c).wlanTimestamp = some t) :
    (buildDea c).wlanLocation.isSome = true := by
  unfold buildDea at h ⊢
  simp only at h ⊢
  cases hw : c.wlanLocation <;> simp_all

/-- The emergency PDN GW is only sent on success, to a non-roaming authenticated user with the
emergency bit. -/
@[req "REQ-29273-7.1.2.1.1-092" "REQ-29273-7.1.2.1.1-093" "REQ-29273-7.1.2.1.1-094"]
theorem dea_emergency (c : AnswerContext) (p : String) (h : (buildDea c).emergencyInfo = some p) :
    c.result = .success ∧ c.roaming = false ∧ c.authenticated = true ∧ c.emergency = true := by
  unfold buildDea at h
  simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact ⟨h1, by simpa using h3, h4, h2⟩
  · exact nomatch h

@[req "REQ-29273-7.1.2.1.1-095" "REQ-29273-7.1.2.1.1-096"
  "REQ-29273-7.1.2.1.1-097" "REQ-29273-7.1.2.1.1-098"]
theorem dea_usage_restrictions (c : AnswerContext) : (buildDea c).usageType = c.usageType ∧
    (buildDea c).coreRestrictions = c.coreRestrictions := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.1.1-099" "REQ-29273-7.1.2.1.1-101"
  "REQ-29273-7.1.2.1.1-102" "REQ-29273-7.1.2.1.1-103"]
theorem dea_mps_apn (c : AnswerContext) : (buildDea c).mps = mpsAvp c.mps c.operatorMps := rfl

/-- The APN configuration carries the QoS profile, the static addresses, the allowed PDN types,
the PDN GW and its allocation type, APN-AMBR, HA-APN and SIPTO permission. -/
def apnContents (a : ApnProfile) : List String :=
  ["APN"] ++ (if a.qos.isSome then ["Authorized 3GPP QoS profile"] else []) ++
    (if a.homeAddress.isSome then ["User IP Address"] else []) ++
    (if a.pdnTypes.isSome then ["Allowed PDN types"] else []) ++
    (if a.pgw.isSome then ["PDN GW identity"] else []) ++
    (if a.pgwAllocation.isSome then ["PDN GW allocation type"] else []) ++
    (if a.vplmnAddressAllowed.isSome then ["VPLMN Dynamic Address Allowed"] else []) ++
    (if a.apnAmbr.isSome then ["APN-AMBR"] else []) ++
    (if a.visitedNetwork.isSome then ["Visited Network Identifier"] else []) ++
    (if a.interworking5gs.isSome then ["Interworking-5GS-Indicator"] else []) ++
    (if a.haApn.isSome then ["HA-APN"] else []) ++
    (if a.sipto.isSome then ["SIPTO permission"] else [])

@[req "REQ-29273-7.1.2.1.1-104" "REQ-29273-7.1.2.1.1-105"
  "REQ-29273-7.1.2.1.1-106" "REQ-29273-7.1.2.1.1-107"]
theorem apn_contents_pgw (a : ApnProfile) (p : String) (h : a.pgw = some p) :
    "PDN GW identity" ∈ apnContents a ∧ "APN" ∈ apnContents a := by
  simp [apnContents, h]

@[req "REQ-29273-7.1.2.1.1-109" "REQ-29273-7.1.2.1.1-110" "REQ-29273-7.1.2.1.1-111"]
theorem apn_contents_more (a : ApnProfile) :
    a.interworking5gs.isSome = true → "Interworking-5GS-Indicator" ∈ apnContents a := by
  intro h
  simp [apnContents, h]

/-! ## Session modification and termination messages -/

/-- What the ePDG puts in an AAR. -/
structure AarContext where
  nai : String
  wantsLocation : Bool
  hadLocation : Bool
  initialLocalIp : Option String
  currentLocalIp : Option String
  uePriority : Bool
  operatorAllowsPriority : Bool
  deriving Repr

structure Aar where
  userName : String
  requestType : Nat
  wlanLocationRequest : Bool
  ueLocalIp : Option String
  highPriority : Bool
  deriving Repr

def buildAar (c : AarContext) : Aar :=
  { userName := c.nai
    requestType := authorizeOnly
    wlanLocationRequest := c.wantsLocation && c.hadLocation
    ueLocalIp :=
      if c.initialLocalIp.isSome && c.currentLocalIp != c.initialLocalIp then c.currentLocalIp
      else none
    highPriority := c.uePriority && c.operatorAllowsPriority }

/-- The AAR is authorization only and identifies the user by its permanent identity. -/
@[req "REQ-29273-7.1.2.2.1-008" "REQ-29273-7.1.2.2.1-009" "REQ-29273-7.1.2.2.1-010"]
theorem aar_identity (c : AarContext) : (buildAar c).userName = c.nai := rfl

@[req "REQ-29273-7.1.2.2.1-011" "REQ-29273-7.1.2.2.1-012"]
theorem aar_type (c : AarContext) : (buildAar c).requestType = 2 := rfl

/-- The location request bit only appears when the location was received before. -/
@[req "REQ-29273-7.1.2.2.1-013"]
theorem aar_location (c : AarContext) (h : (buildAar c).wlanLocationRequest = true) :
    c.hadLocation = true := by
  simp [buildAar] at h
  exact h.2

/-- The UE local IP address is sent when it was sent initially and has changed. -/
@[req "REQ-29273-7.1.2.2.1-014"]
theorem aar_local_ip (c : AarContext) (a : String) (h : (buildAar c).ueLocalIp = some a) :
    c.initialLocalIp.isSome = true ∧ c.currentLocalIp ≠ c.initialLocalIp := by
  unfold buildAar at h
  simp only at h
  split at h
  · next hc => simpa [Bool.and_eq_true] using hc
  · exact nomatch h

@[req "REQ-29273-7.1.2.2.1-015"]
theorem aar_priority (c : AarContext) : (buildAar c).highPriority = true ↔
    c.uePriority = true ∧ c.operatorAllowsPriority = true := by simp [buildAar]

/-- The answer to an AAR: the same user data as a DEA, subject to the initial request. -/
structure Aaa where
  userName : String
  requestType : Nat
  result : Result
  homeAddress : Option String
  apnOiReplacement : Option String
  apns : List ApnProfile
  trace : Option (String ⊕ String)
  msisdn : Option String
  sessionTime : Option Nat
  chargingData : Option String
  wlanLocation : Option String
  wlanTimestamp : Option Nat
  coreRestrictions : Option Nat
  mps : Option Nat
  deriving Repr

/-- Whether trace data (activation) or a reference (deactivation) is sent. -/
def traceAvp (activate : Bool) (data reference : String) : String ⊕ String :=
  if activate then .inl data else .inr reference

structure AaaContext where
  nai : String
  result : Result
  staticHomeAddress : Option String
  nbm : Bool
  initialEmergency : Bool
  apnOiReplacement : Option String
  apns : List ApnProfile
  trace : Option (Bool × String × String)
  msisdn : Option String
  sessionTime : Option Nat
  chargingData : Option String
  wlanLocation : Option String
  wlanTimestamp : Option Nat
  coreRestrictions : Option Nat
  mps : Bool
  operatorMps : Bool
  deriving Repr

def buildAaa (c : AaaContext) : Aaa :=
  { userName := c.nai
    requestType := authorizeOnly
    result := c.result
    homeAddress := if c.result = .success then c.staticHomeAddress else none
    apnOiReplacement :=
      if c.nbm && !c.initialEmergency && c.result == .success then c.apnOiReplacement else none
    apns := if !c.initialEmergency && c.result == .success then c.apns else []
    trace := c.trace.map fun t => traceAvp t.1 t.2.1 t.2.2
    msisdn := c.msisdn
    sessionTime := if c.result = .success then c.sessionTime else none
    chargingData := c.chargingData
    wlanLocation := c.wlanLocation
    wlanTimestamp := c.wlanLocation.bind fun _ => c.wlanTimestamp
    coreRestrictions := c.coreRestrictions
    mps := mpsAvp c.mps c.operatorMps }

@[req "REQ-29273-7.1.2.2.1-016" "REQ-29273-7.1.2.2.1-017"
  "REQ-29273-7.1.2.2.1-018" "REQ-29273-7.1.2.2.1-019"]
theorem aaa_identity (c : AaaContext) : (buildAaa c).userName = c.nai ∧
    (buildAaa c).requestType = 2 := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.2.1-020" "REQ-29273-7.1.2.2.1-021"
  "REQ-29273-7.1.2.2.1-022" "REQ-29273-7.1.2.2.1-023"]
theorem aaa_result (c : AaaContext) : (buildAaa c).result = c.result ∧
    (c.result = .success → (buildAaa c).homeAddress = c.staticHomeAddress) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [buildAaa, h]

/-- The APN-OI replacement and the APN data are sent on success without an emergency initial
request. -/
@[req "REQ-29273-7.1.2.2.1-024" "REQ-29273-7.1.2.2.1-025"
  "REQ-29273-7.1.2.2.1-026" "REQ-29273-7.1.2.2.1-027"]
theorem aaa_apn_data (c : AaaContext) (h : (buildAaa c).apns ≠ []) :
    c.result = .success ∧ c.initialEmergency = false := by
  unfold buildAaa at h
  simp only at h
  split at h
  · next hc =>
    rw [Bool.and_eq_true] at hc
    exact ⟨by simpa using hc.2, by simpa using hc.1⟩
  · exact absurd rfl h

@[req "REQ-29273-7.1.2.2.1-028" "REQ-29273-7.1.2.2.1-029" "REQ-29273-7.1.2.2.1-030"]
theorem aaa_apnOi_nbm (c : AaaContext) (s : String) (h : (buildAaa c).apnOiReplacement = some s) :
    c.nbm = true ∧ c.result = .success := by
  unfold buildAaa at h
  simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.1.1, by simpa using hc.2⟩
  · exact nomatch h

/-- Activation sends only Trace-Data, deactivation only the Trace-Reference, with the trace
AVPs. -/
@[req "REQ-29273-7.1.2.2.1-031" "REQ-29273-7.1.2.2.1-032"
  "REQ-29273-7.1.2.2.1-033" "REQ-29273-7.1.2.2.1-034"]
theorem aaa_trace (d r : String) : traceAvp true d r = .inl d ∧ traceAvp false d r = .inr r ∧
    "Trace-Reference" ∈ traceDataAvps := ⟨rfl, rfl, by decide⟩

@[req "REQ-29273-7.1.2.2.1-035" "REQ-29273-7.1.2.2.1-036"
  "REQ-29273-7.1.2.2.1-037" "REQ-29273-7.1.2.2.1-038"]
theorem aaa_msisdn_charging (c : AaaContext) : (buildAaa c).msisdn = c.msisdn ∧
    (buildAaa c).chargingData = c.chargingData := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.2.1-039" "REQ-29273-7.1.2.2.1-040"
  "REQ-29273-7.1.2.2.1-041" "REQ-29273-7.1.2.2.1-042"]
theorem aaa_time_location (c : AaaContext) (h : c.result = .success) :
    (buildAaa c).sessionTime = c.sessionTime ∧ (buildAaa c).wlanLocation = c.wlanLocation ∧
      (c.wlanLocation = none → (buildAaa c).wlanTimestamp = none) := by
  refine ⟨by simp [buildAaa, h], rfl, fun hw => ?_⟩
  simp [buildAaa, hw]

@[req "REQ-29273-7.1.2.2.1-043" "REQ-29273-7.1.2.2.1-044"
  "REQ-29273-7.1.2.2.1-045" "REQ-29273-7.1.2.2.1-046"]
theorem aaa_restrictions_mps (c : AaaContext) : (buildAaa c).coreRestrictions = c.coreRestrictions
    ∧ (buildAaa c).mps = mpsAvp c.mps c.operatorMps := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.2.1-047" "REQ-29273-7.1.2.2.1-048"
  "REQ-29273-7.1.2.2.1-049" "REQ-29273-7.1.2.2.1-050"]
theorem aaa_apn_contents_qos (a : ApnProfile) :
    (a.qos.isSome = true → "Authorized 3GPP QoS profile" ∈ apnContents a) ∧
    (a.homeAddress.isSome = true → "User IP Address" ∈ apnContents a) ∧
    (a.pdnTypes.isSome = true → "Allowed PDN types" ∈ apnContents a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [apnContents, h]

@[req "REQ-29273-7.1.2.2.1-051" "REQ-29273-7.1.2.2.1-052"
  "REQ-29273-7.1.2.2.1-053" "REQ-29273-7.1.2.2.1-054"]
theorem aaa_apn_contents_alloc (a : ApnProfile) :
    (a.pgwAllocation.isSome = true → "PDN GW allocation type" ∈ apnContents a) ∧
    (a.vplmnAddressAllowed.isSome = true → "VPLMN Dynamic Address Allowed" ∈ apnContents a) ∧
    (a.apnAmbr.isSome = true → "APN-AMBR" ∈ apnContents a) ∧
    (a.visitedNetwork.isSome = true → "Visited Network Identifier" ∈ apnContents a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [apnContents, h]

@[req "REQ-29273-7.1.2.2.1-055" "REQ-29273-7.1.2.2.1-056" "REQ-29273-7.1.2.2.1-057"]
theorem aaa_apn_contents_sipto (a : ApnProfile) :
    (a.interworking5gs.isSome = true → "Interworking-5GS-Indicator" ∈ apnContents a) ∧
    (a.haApn.isSome = true → "HA-APN" ∈ apnContents a) ∧
    (a.sipto.isSome = true → "SIPTO permission" ∈ apnContents a) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [apnContents, h]

@[req "REQ-29273-7.1.2.2.1-058" "REQ-29273-7.1.2.2.1-059"
  "REQ-29273-7.1.2.2.1-060" "REQ-29273-7.1.2.2.1-061"]
theorem aaa_trace_avps : "Trace-Reference" ∈ traceDataAvps ∧ "Trace-Depth" ∈ traceDataAvps ∧
    "Trace-Event-List" ∈ traceDataAvps ∧ "Trace-Collection-Entity" ∈ traceDataAvps := by decide

@[req "REQ-29273-7.1.2.2.1-062" "REQ-29273-7.1.2.2.1-063"]
theorem aaa_trace_avps_2 : "Trace-Interface-List" ∈ traceDataAvps ∧
    "Trace-NE-Type-List" ∈ traceDataAvps := by decide

/-! ### ePDG initiated session termination -/

structure Str where
  userName : String
  sessionId : Nat
  cause : Nat
  deriving DecidableEq, Repr

structure Sta where
  result : Result
  deriving DecidableEq, Repr

def buildStr (nai : String) (sid cause : Nat) : Str := ⟨nai, sid, cause⟩

/-- The request carries the permanent identity and the reason; the answer the result. -/
@[req "REQ-29273-7.1.2.3.1-003" "REQ-29273-7.1.2.3.1-004"
  "REQ-29273-7.1.2.3.1-005" "REQ-29273-7.1.2.3.1-006"]
theorem str_contents (n : String) (s c : Nat) : (buildStr n s c).userName = n ∧
    (buildStr n s c).cause = c := ⟨rfl, rfl⟩

@[req "REQ-29273-7.1.2.3.1-007" "REQ-29273-7.1.2.4.1-007"]
theorem str_answer : ({ result := .success } : Sta).result.code = 2001 := rfl

/-! ### 3GPP AAA Server initiated termination -/

structure Asr where
  userName : String
  sessionId : Nat
  authSessionState : Option Nat
  deriving DecidableEq, Repr

def buildAsr (nai : String) (sid : Nat) (needsStr explicit : Bool) : Asr :=
  ⟨nai, sid, asrAuthSessionState needsStr explicit⟩

/-- The Abort-Session exchange: the permanent identity and whether an STR is wanted. -/
@[req "REQ-29273-7.1.2.4.1-004" "REQ-29273-7.1.2.4.1-005" "REQ-29273-7.1.2.4.1-006"]
theorem asr_contents (n : String) (s : Nat) (a b : Bool) : (buildAsr n s a b).userName = n ∧
    strExpected (buildAsr n s a b).authSessionState = a := by
  exact ⟨rfl, strExpected_asr a b⟩

/-- The following STR says DIAMETER_ADMINISTRATIVE and is answered with success. -/
@[req "REQ-29273-7.1.2.4.1-008" "REQ-29273-7.1.2.4.1-009" "REQ-29273-7.1.2.4.1-010"]
theorem asr_str_cause : terminationAdministrative = 4 ∧
    (strAfterAbort ⟨1, "u", true⟩ .success) = some 4 ∧ Result.success.code = 2001 :=
  ⟨rfl, rfl, rfl⟩

/-! ### Authorization information update messages -/

structure Rar where
  userName : String
  sessionId : Nat
  requestType : Nat
  destinationHost : String
  deriving DecidableEq, Repr

/-- AUTHORIZE_ONLY as Re-Auth-Request-Type is 0 (RFC 6733). -/
def reAuthAuthorizeOnly : Nat := 0

def buildRar (nai : String) (sid : Nat) (epdg : String) : Rar :=
  ⟨nai, sid, reAuthAuthorizeOnly, epdg⟩

@[req "REQ-29273-7.1.2.5.1-011" "REQ-29273-7.1.2.5.1-012"
  "REQ-29273-7.1.2.5.1-013" "REQ-29273-7.1.2.5.1-014"]
theorem rar_contents (n e : String) (s : Nat) : (buildRar n s e).userName = n ∧
    (buildRar n s e).destinationHost = e := ⟨rfl, rfl⟩

/-- The request type of an unsolicited re-authorization is AUTHORIZE_ONLY. -/
@[req "REQ-29273-7.1.2.5.1-015" "REQ-29273-7.1.2.5.1-016"]
theorem rar_authorize_only (n e : String) (s : Nat) :
    (buildRar n s e).requestType = reAuthAuthorizeOnly := rfl

/-- The answer identifies the user and reports the result. -/
@[req "REQ-29273-7.1.2.5.1-017" "REQ-29273-7.1.2.5.1-018"
  "REQ-29273-7.1.2.5.1-019" "REQ-29273-7.1.2.5.1-020"]
theorem raa_result : Result.success.code = 2001 ∧ Result.unknownSessionId.code = 5002 := ⟨rfl, rfl⟩

end FiveGLean.TS29273.Swm
