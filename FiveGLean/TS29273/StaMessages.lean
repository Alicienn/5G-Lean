/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.SwmNodes
import FiveGLean.TS29273.SwxProfile

/-!
# TS 29.273 clause 5.1: STa messages

The information elements of the Diameter-EAP exchange between a trusted non-3GPP access network
(in particular a TWAN) and the 3GPP AAA Server, with the presence conditions of the tables of
clause 5.1.2.
-/

namespace FiveGLean.TS29273.Sta

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Swx

/-! ## The request (table 5.1.2.1.1/1) -/

/-- TWAN connection modes (TS 23.402). -/
inductive TwanMode where
  | tsc
  | sc
  | mc
  deriving DecidableEq, Repr

/-- The S2a connectivity parameters the TWAN reports after an SCM attempt. -/
structure Granted where
  apn : String
  pdnType : Nat
  ipv4 : Option String
  ipv6InterfaceId : Option String
  pco : Option (List UInt8)
  twagUpMac : String
  deriving DecidableEq, Repr

structure Refused where
  cause : Option Nat
  backoff : Option Nat
  deriving DecidableEq, Repr

inductive S2aOutcome where
  | granted (g : Granted)
  | refused (r : Refused)
  deriving DecidableEq, Repr

/-- What the access network knows when it sends a DER. -/
structure AccessContext where
  identity : String
  eap : List UInt8
  layer2 : String
  anid : String
  isTwan : Bool
  accessType : Nat
  supports : Mip6Flags
  supportsQos : Option (List Nat)
  connectedToHomeNetwork : Bool
  visitedNetwork : Option String
  fullName : Option String
  shortName : Option String
  apn : Option String
  terminal : Option String
  isHrpd : Bool
  meid : Option String
  selectedWlan : Option (String × Option String)
  aaaUnavailable : Bool
  transportType : Option Nat
  modes : List TwanMode
  controlPlane : List String
  scmAuthorised : Bool
  s2a : Option S2aOutcome
  performedImeiCheck : Option Nat
  erpRealm : Option String
  accessPriority : Bool
  operatorAllowsPriority : Bool
  deriving Repr

/-- The information elements of a DER. -/
structure Der where
  userName : String
  eapPayload : List UInt8
  authRequestType : Nat
  layer2 : String
  qos : Option (List Nat)
  mip6 : Mip6Flags
  accessType : Nat
  anid : String
  fullName : Option String
  shortName : Option String
  visitedNetwork : Option String
  apn : Option String
  terminal : Option String
  meid : Option String
  selectedWlan : Option (String × Option String)
  aaaFailure : Bool
  transportType : Option Nat
  twanModes : List TwanMode
  s2a : Option S2aOutcome
  controlPlane : List String
  imeiResult : Option Nat
  erpRealm : Option String
  highPriority : Bool
  deriving Repr

/-- RAT-Type WLAN (RFC 5580 / TS 29.212). -/
def ratWlan : Nat := 0

/-- The DER built by the access network. -/
def buildDer (c : AccessContext) : Der :=
  { userName := c.identity
    eapPayload := c.eap
    authRequestType := 3
    layer2 := c.layer2
    qos := c.supportsQos
    mip6 := c.supports
    accessType := if c.isTwan then ratWlan else c.accessType
    anid := c.anid
    fullName := if c.connectedToHomeNetwork then none else c.fullName
    shortName := if c.connectedToHomeNetwork then none else c.shortName
    visitedNetwork := c.visitedNetwork
    apn := c.apn
    terminal := c.terminal
    meid := if c.isHrpd then c.meid else none
    selectedWlan := c.selectedWlan
    aaaFailure := c.aaaUnavailable
    transportType := c.transportType
    twanModes := if c.isTwan then c.modes else []
    s2a := if c.scmAuthorised then c.s2a else none
    controlPlane := if c.isTwan && c.modes.contains .mc then c.controlPlane else []
    imeiResult := c.performedImeiCheck
    erpRealm := c.erpRealm
    highPriority := c.accessPriority && c.operatorAllowsPriority }

/-- The request identifies the user and carries the EAP payload. -/
@[req "REQ-29273-5.1.2.1.1-032" "REQ-29273-5.1.2.1.1-033"
  "REQ-29273-5.1.2.1.1-035" "REQ-29273-5.1.2.1.1-036"]
theorem der_identity (c : AccessContext) : (buildDer c).userName = c.identity ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- The request asks for authentication and authorization and carries the layer 2 address. -/
@[req "REQ-29273-5.1.2.1.1-037" "REQ-29273-5.1.2.1.1-038"]
theorem der_type_layer2 (c : AccessContext) : (buildDer c).authRequestType = 3 ∧
    (buildDer c).layer2 = c.layer2 := ⟨rfl, rfl⟩

/-- The QoS capabilities and the mobility capabilities are those of the access network. -/
@[req "REQ-29273-5.1.2.1.1-039" "REQ-29273-5.1.2.1.1-040"
  "REQ-29273-5.1.2.1.1-041" "REQ-29273-5.1.2.1.1-042"]
theorem der_capabilities (c : AccessContext) : (buildDer c).qos = c.supportsQos ∧
    (buildDer c).mip6 = c.supports := ⟨rfl, rfl⟩

/-- A supported mobility protocol is flagged, an unsupported one is not. -/
@[req "REQ-29273-5.1.2.1.1-043" "REQ-29273-5.1.2.1.1-044" "REQ-29273-5.1.2.1.1-045"]
theorem der_mobility_flags (c : AccessContext) :
    (buildDer c).mip6.pmip6 = c.supports.pmip6 ∧ (buildDer c).mip6.gtpv2 = c.supports.gtpv2 ∧
      (buildDer c).mip6.integrated = c.supports.integrated ∧
      (buildDer c).mip6.mip4 = c.supports.mip4 := ⟨rfl, rfl, rfl, rfl⟩

/-- A TWAN announces the access type WLAN and the network identity used for key derivation. -/
@[req "REQ-29273-5.1.2.1.1-046" "REQ-29273-5.1.2.1.1-047" "REQ-29273-5.1.2.1.1-048"]
theorem der_access_type (c : AccessContext) (h : c.isTwan = true) :
    (buildDer c).accessType = ratWlan ∧ (buildDer c).anid = c.anid := by
  simp [buildDer, h]

/-- The network names are inserted only by a network which is not the UE's home network. -/
@[req "REQ-29273-5.1.2.1.1-049" "REQ-29273-5.1.2.1.1-050"
  "REQ-29273-5.1.2.1.1-051" "REQ-29273-5.1.2.1.1-052"]
theorem der_network_name (c : AccessContext) :
    (c.connectedToHomeNetwork = true → (buildDer c).fullName = none ∧
      (buildDer c).shortName = none) ∧
    (c.connectedToHomeNetwork = false → (buildDer c).fullName = c.fullName ∧
      (buildDer c).shortName = c.shortName) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [buildDer, h]

/-- The visited network identifier identifies the visited network when present. -/
@[req "REQ-29273-5.1.2.1.1-053" "REQ-29273-5.1.2.1.1-054"
  "REQ-29273-5.1.2.1.1-055" "REQ-29273-5.1.2.1.1-056"]
theorem der_visited (c : AccessContext) : (buildDer c).visitedNetwork = c.visitedNetwork := rfl

/-- The APN and the terminal information are those available to the access network. -/
@[req "REQ-29273-5.1.2.1.1-057" "REQ-29273-5.1.2.1.1-058"]
theorem der_apn_terminal (c : AccessContext) : (buildDer c).apn = c.apn ∧
    (buildDer c).terminal = c.terminal := ⟨rfl, rfl⟩

/-- An HRPD access network includes the 3GPP2-MEID. -/
@[req "REQ-29273-5.1.2.1.1-059"]
theorem der_meid (c : AccessContext) (h : c.isHrpd = true) : (buildDer c).meid = c.meid := by
  simp [buildDer, h]

/-- Features, the selected WLAN, the AAA failure indication and the transport type. -/
@[req "REQ-29273-5.1.2.1.1-061" "REQ-29273-5.1.2.1.1-062" "REQ-29273-5.1.2.1.1-063"]
theorem der_wlan_failure (c : AccessContext) : (buildDer c).selectedWlan = c.selectedWlan ∧
    (buildDer c).aaaFailure = c.aaaUnavailable ∧ (buildDer c).transportType = c.transportType :=
  ⟨rfl, rfl, rfl⟩

/-- A TWAN announces the connection modes it supports. -/
@[req "REQ-29273-5.1.2.1.1-064" "REQ-29273-5.1.2.1.1-065"]
theorem der_modes (c : AccessContext) (h : c.isTwan = true) :
    (buildDer c).twanModes = c.modes := by
  simp [buildDer, h]

/-- The connectivity report is sent only after SCM was authorized for EPC access. -/
@[req "REQ-29273-5.1.2.1.1-066"]
theorem der_s2a_requires_scm (c : AccessContext) :
    (buildDer c).s2a ≠ none → c.scmAuthorised = true := by
  unfold buildDer
  cases h : c.scmAuthorised <;> simp

/-- The report of a granted request carries the granted parameters. -/
@[req "REQ-29273-5.1.2.1.1-067" "REQ-29273-5.1.2.1.1-152" "REQ-29273-5.1.2.1.1-153"]
theorem der_s2a_granted (c : AccessContext) (g : Granted) (h : c.scmAuthorised = true)
    (hg : c.s2a = some (.granted g)) : (buildDer c).s2a = some (.granted g) := by
  simp [buildDer, h, hg]

/-- PDN types: IPv4 (0), IPv6 (1), IPv4v6 (2). -/
def hasIpv4 (pdnType : Nat) : Bool := pdnType == 0 || pdnType == 2

def hasIpv6 (pdnType : Nat) : Bool := pdnType == 1 || pdnType == 2

/-- The report of a connection: the addresses follow the PDN type. -/
def grantedReport (apn : String) (pdnType : Nat) (v4 : String) (iid : String)
    (pco : Option (List UInt8)) (mac : String) : Granted :=
  { apn := apn, pdnType := pdnType
    ipv4 := if hasIpv4 pdnType then some v4 else none
    ipv6InterfaceId := if hasIpv6 pdnType then some iid else none
    pco := pco, twagUpMac := mac }

/-- The IPv4 address for IPv4 or IPv4v6, the interface identifier for IPv6 or IPv4v6, the PCO
received from the PDN GW and the TWAG user plane MAC address. -/
@[req "REQ-29273-5.1.2.1.1-154" "REQ-29273-5.1.2.1.1-155"
  "REQ-29273-5.1.2.1.1-156" "REQ-29273-5.1.2.1.1-157"]
theorem granted_addresses (apn v4 iid mac : String) (t : Nat) (pco : Option (List UInt8)) :
    ((grantedReport apn t v4 iid pco mac).ipv4 ≠ none ↔ t = 0 ∨ t = 2) ∧
      ((grantedReport apn t v4 iid pco mac).ipv6InterfaceId ≠ none ↔ t = 1 ∨ t = 2) ∧
      (grantedReport apn t v4 iid pco mac).pco = pco ∧
      (grantedReport apn t v4 iid pco mac).twagUpMac = mac := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · simp [grantedReport, hasIpv4]
    omega
  · simp [grantedReport, hasIpv6]
    omega

/-- The report of a refused request carries the cause and possibly a back-off timer. -/
@[req "REQ-29273-5.1.2.1.1-068" "REQ-29273-5.1.2.1.1-158" "REQ-29273-5.1.2.1.1-159"]
theorem der_s2a_refused (c : AccessContext) (r : Refused) (h : c.scmAuthorised = true)
    (hr : c.s2a = some (.refused r)) : (buildDer c).s2a = some (.refused r) := by
  simp [buildDer, h, hr]

/-- A TWAN which supports MCM announces its control plane addresses. -/
@[req "REQ-29273-5.1.2.1.1-069" "REQ-29273-5.1.2.1.1-070"]
theorem der_twag_control (c : AccessContext) (h : c.isTwan = true) (hm : .mc ∈ c.modes) :
    (buildDer c).controlPlane = c.controlPlane := by
  simp [buildDer, h, hm]

/-- A proxy that performed an IMEI check in the VPLMN reports the result. -/
@[req "REQ-29273-5.1.2.1.1-071" "REQ-29273-5.1.2.1.1-072"]
theorem der_imei_result (c : AccessContext) : (buildDer c).imeiResult = c.performedImeiCheck :=
  rfl

/-- The ER server realm, and the high priority indication based on operator policy. -/
@[req "REQ-29273-5.1.2.1.1-073" "REQ-29273-5.1.2.1.1-074"]
theorem der_erp_priority (c : AccessContext) : (buildDer c).erpRealm = c.erpRealm ∧
    ((buildDer c).highPriority = true ↔ c.accessPriority = true ∧
      c.operatorAllowsPriority = true) :=
  ⟨rfl, by simp [buildDer]⟩

/-- References of the request table to the clause 4 definitions of identity and EAP. -/
@[req "REQ-29273-5.1.2.1.1-034" "REQ-29273-5.1.2.1.1-060"
  "REQ-29273-5.1.2.1.1-075" "REQ-29273-5.1.2.1.1-076"]
theorem der_leading_digit (c : AccessContext) : (buildDer c).userName = c.identity := rfl

@[req "REQ-29273-5.1.2.1.1-077"]
theorem der_identity_again (c : AccessContext) : (buildDer c).userName = c.identity := rfl

/-! ## The answer (table 5.1.2.1.1/2) -/

/-- The mobility solution and the TWAN connection mode decided by the AAA Server. -/
structure Decision where
  result : Result
  trusted : Bool
  epcAuthorised : Bool
  nbm : Bool
  hbm : Bool
  mip4 : Bool
  /-- NSWO only: access to the TWAN without EPC S2a. -/
  nswoOnly : Bool
  dsmip : Bool
  dhcpHaDiscovery : Bool
  mode : TwanMode
  s2aIndicator : Bool
  deriving DecidableEq, Repr

/-- The data of the answer beyond the decision. -/
structure AnswerData where
  authenticated : Bool
  /-- The Emergency-Indication bit of the Emergency-Services AVP of the answer. -/
  emergency : Bool
  roaming : Bool
  homeRouted : Bool
  anid : String
  wlan : Bool
  eap : Option (List UInt8)
  sessionAlive : Option Nat
  interim : Option Nat
  msk : List UInt8
  defaultApnWlan : Option String
  defaultApn : String
  apnOi : Option String
  apns : List String
  homeAgent : Option String
  sgwChaining : Option String
  capabilities : Mip6Flags
  emergencyImeiNai : String
  imsiNai : String
  fixedBbf : Bool
  redirect : List String
  charging : Option Nat
  ambr : Option (Nat × Nat)
  faRk : Option (List UInt8 × Nat)
  mnFaSupported : Bool
  firstResponse : Bool
  trace : Option (TraceAction × Bool)
  msisdn : Option String
  requested : Option (Bool × Option String × Nat × Option (List UInt8))
  wlcpKey : List UInt8
  imei : Option (String × Option String)
  emergencyPgw : Option String
  twanSupportsEmergency : Bool
  emergencyAttach : Bool
  emergencySupported : Bool
  erpRequested : Bool
  erpAuthorised : Bool
  erpSupported : Bool
  erpKeys : Option (List UInt8 × List UInt8 × Option Nat × String)
  usageType : Option Nat
  mpsSubscribed : Bool
  operatorAllowsMps : Bool
  deriving Repr

/-- DIAMETER_SUCCESS, or DIAMETER_MULTI_ROUND_AUTH with TWAN-S2a-Connectivity-Indicator. -/
def successOrS2a (d : Decision) : Bool :=
  d.result == .success || (d.result == .multiRoundAuth && d.s2aIndicator)

theorem successOrS2a_iff (d : Decision) : successOrS2a d = true ↔
    d.result = .success ∨ (d.result = .multiRoundAuth ∧ d.s2aIndicator = true) := by
  simp [successOrS2a]

/-- The default APN and APN and PDN GW data condition: NBM authorized and trusted, no
emergency, success or S2a indication. -/
def apnAllowed (d : Decision) (a : AnswerData) : Bool :=
  d.nbm && d.trusted && !a.emergency && successOrS2a d

/-- The answer of the AAA Server. -/
structure Dea where
  result : Result
  eapPayload : Option (List UInt8)
  authRequestType : Nat
  sessionAlive : Option Nat
  interim : Option Nat
  msk : Option (List UInt8)
  defaultApn : Option String
  apnOi : Option String
  apnData : Option (List String × Option String)
  servingGw : Option String
  mobility : Option Mip6Flags
  permanentUser : Option String
  redirect : List String
  charging : Option Nat
  ambr : Option (Nat × Nat)
  trustRelationship : Option Bool
  faRk : Option (List UInt8 × Nat)
  trace : Option (TraceAction × Bool)
  msisdn : Option String
  selectedMode : Option TwanMode
  requested : Option (Bool × Option String × Nat × Option (List UInt8))
  wlcpKey : Option (List UInt8)
  terminal : Option (String × Option String)
  emergencyIndication : Bool
  emergencyPgw : Option String
  erpKeys : Option (List UInt8 × List UInt8 × Option Nat × String)
  usageType : Option Nat
  mps : Bool
  deriving Repr

/-- The default APN for Trusted WLAN is used when the ANID indicates WLAN and TSCM is
selected. -/
def chooseDefaultApn (wlan : Bool) (mode : TwanMode) (a : AnswerData) : String :=
  if wlan && mode == .tsc then a.defaultApnWlan.getD a.defaultApn else a.defaultApn

/-- The permanent user identity: an emergency IMEI NAI for a UICC-less or unauthenticated
emergency attach, else the IMSI in root NAI format. -/
def permanentUser (d : Decision) (a : AnswerData) : Option String :=
  if a.emergency && !a.authenticated then some a.emergencyImeiNai
  else if successOrS2a d && (d.nbm || d.mip4 || d.nswoOnly) then some a.imsiNai
  else if d.result == .success && d.hbm && a.fixedBbf then some a.imsiNai
  else none

/-- The DEA built by the AAA Server. -/
def buildDea (d : Decision) (a : AnswerData) : Dea :=
  { result := d.result
    eapPayload :=
      if a.authenticated && d.mode == .sc && d.epcAuthorised && d.result == .multiRoundAuth
      then none else a.eap
    authRequestType := 3
    sessionAlive := if d.result == .success then a.sessionAlive else none
    interim := a.interim
    msk := if d.result == .success then some a.msk else none
    defaultApn := if apnAllowed d a then some (chooseDefaultApn a.wlan d.mode a) else none
    apnOi := if apnAllowed d a && (!a.roaming || a.homeRouted) then a.apnOi else none
    apnData :=
      if d.epcAuthorised && !a.emergency && successOrS2a d then
        if d.nbm then some (a.apns, none)
        else if d.hbm && d.dhcpHaDiscovery then some ([], a.homeAgent) else none
      else none
    servingGw := if d.result == .success then a.sgwChaining else none
    mobility :=
      if d.epcAuthorised && successOrS2a d then some a.capabilities else none
    permanentUser := permanentUser d a
    redirect := if d.result == .redirect then a.redirect else []
    charging := a.charging
    ambr := if d.trusted && d.result == .success && a.anid == "HRPD" then a.ambr else none
    trustRelationship := if a.firstResponse then some d.trusted else none
    faRk := if d.mip4 && a.mnFaSupported && d.result == .success then a.faRk else none
    trace := a.trace
    msisdn := if d.trusted && successOrS2a d then a.msisdn else none
    selectedMode :=
      if d.mode != .tsc && successOrS2a d then some d.mode else none
    requested :=
      if d.mode == .sc && d.result == .multiRoundAuth && d.s2aIndicator then a.requested else none
    wlcpKey := if d.result == .success && d.mode == .mc then some a.wlcpKey else none
    terminal := if a.wlan && d.trusted then a.imei else none
    emergencyIndication := a.emergencySupported && a.emergencyAttach
    emergencyPgw :=
      if !a.roaming && a.authenticated && a.twanSupportsEmergency && successOrS2a d
      then a.emergencyPgw else none
    erpKeys :=
      if a.erpSupported && d.result == .success && a.erpRequested && a.erpAuthorised
      then a.erpKeys else none
    usageType := a.usageType
    mps := a.mpsSubscribed && a.operatorAllowsMps }

/-- The EAP payload is omitted once the UE is authenticated and SCM is authorized for EPC
access. -/
@[req "REQ-29273-5.1.2.1.1-078" "REQ-29273-5.1.2.1.1-079"
  "REQ-29273-5.1.2.1.1-080" "REQ-29273-5.1.2.1.1-081"]
theorem dea_eap (d : Decision) (a : AnswerData) (h1 : a.authenticated = true) (h2 : d.mode = .sc)
    (h3 : d.epcAuthorised = true) (h4 : d.result = .multiRoundAuth) :
    (buildDea d a).eapPayload = none := by
  simp [buildDea, h1, h2, h3, h4]

/-- STa errors are sent in Experimental-Result. -/
@[req "REQ-29273-5.1.2.1.1-082" "REQ-29273-5.1.2.1.1-083"]
theorem dea_errors (d : Decision) (a : AnswerData) :
    (buildDea d a).result = d.result := rfl

/-- The session alive time and the master key come only with success. -/
@[req "REQ-29273-5.1.2.1.1-084" "REQ-29273-5.1.2.1.1-085" "REQ-29273-5.1.2.1.1-086"]
theorem dea_success_only (d : Decision) (a : AnswerData) :
    ((buildDea d a).sessionAlive ≠ none → d.result = .success) ∧
      ((buildDea d a).msk = some a.msk ↔ d.result = .success) := by
  cases h : d.result <;> simp [buildDea, h]

/-- The default APN is the one of Trusted WLAN for TSCM over WLAN, else the default APN of the
other accesses. -/
@[req "REQ-29273-5.1.2.1.1-087" "REQ-29273-5.1.2.1.1-088"]
theorem default_apn_choice (w : Bool) (m : TwanMode) (a : AnswerData) :
    (w = true → m = .tsc → chooseDefaultApn w m a = a.defaultApnWlan.getD a.defaultApn) ∧
      (m ≠ .tsc → chooseDefaultApn w m a = a.defaultApn) := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · simp [chooseDefaultApn, h1, h2]
  · cases m <;> first | exact absurd rfl h | simp [chooseDefaultApn]

/-- The default APN is only included for authorized NBM, a trusted network, no emergency, and
success or an S2a indication. -/
@[req "REQ-29273-5.1.2.1.1-089" "REQ-29273-5.1.2.1.1-160"
  "REQ-29273-5.1.2.1.1-161" "REQ-29273-5.1.2.1.1-162"]
theorem dea_default_apn (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).defaultApn = some s) : d.nbm = true ∧ d.trusted = true ∧
      a.emergency = false ∧ successOrS2a d = true := by
  cases hb : apnAllowed d a
  · simp [buildDea, hb] at h
  · simpa [apnAllowed, and_assoc] using hb

/-- The APN-OI replacement follows the same rule, in non-roaming or home routed roaming. -/
@[req "REQ-29273-5.1.2.1.1-090" "REQ-29273-5.1.2.1.1-091"
  "REQ-29273-5.1.2.1.1-163" "REQ-29273-5.1.2.1.1-164"]
theorem dea_apnOi (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).apnOi = some s) : d.nbm = true ∧ a.emergency = false ∧
      successOrS2a d = true ∧ (a.roaming = false ∨ a.homeRouted = true) := by
  cases hb : (apnAllowed d a && (!a.roaming || a.homeRouted))
  · simp [buildDea, hb] at h
  · simp only [apnAllowed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
    exact ⟨hb.1.1.1.1, hb.1.1.2, hb.1.2, hb.2⟩

/-- The APN and PDN GW data require authorized EPC access, no emergency, and success or an S2a
indication. -/
@[req "REQ-29273-5.1.2.1.1-092" "REQ-29273-5.1.2.1.1-165"
  "REQ-29273-5.1.2.1.1-166" "REQ-29273-5.1.2.1.1-167"]
theorem dea_apn_data (d : Decision) (a : AnswerData) (x : List String × Option String)
    (h : (buildDea d a).apnData = some x) :
    d.epcAuthorised = true ∧ a.emergency = false ∧ successOrS2a d = true := by
  unfold buildDea at h
  cases hb : (d.epcAuthorised && !a.emergency && successOrS2a d)
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- With NBM the data contain the authorized APN list, including the wildcard APN. -/
@[req "REQ-29273-5.1.2.1.1-093" "REQ-29273-5.1.2.1.1-095"
  "REQ-29273-5.1.2.1.1-168" "REQ-29273-5.1.2.1.1-169"]
theorem dea_apn_nbm (d : Decision) (a : AnswerData) (he : d.epcAuthorised = true)
    (hm : a.emergency = false) (hs : successOrS2a d = true) (hn : d.nbm = true) :
    (buildDea d a).apnData = some (a.apns, none) := by
  simp [buildDea, he, hm, hs, hn]

/-- With local address assignment the data are only present for DHCP Home Agent discovery, and
carry the Home Agent information. -/
@[req "REQ-29273-5.1.2.1.1-094" "REQ-29273-5.1.2.1.1-096" "REQ-29273-5.1.2.1.1-097"]
theorem dea_apn_hbm (d : Decision) (a : AnswerData) (he : d.epcAuthorised = true)
    (hm : a.emergency = false) (hs : successOrS2a d = true) (hn : d.nbm = false)
    (hh : d.hbm = true) :
    (buildDea d a).apnData = (if d.dhcpHaDiscovery then some ([], a.homeAgent) else none) := by
  simp [buildDea, he, hm, hs, hn, hh]

/-- The serving gateway address is sent only with success. -/
@[req "REQ-29273-5.1.2.1.1-098"]
theorem dea_sgw (d : Decision) (a : AnswerData) (h : (buildDea d a).servingGw ≠ none) :
    d.result = .success := by
  cases hr : d.result <;> simp [buildDea, hr] at h ⊢

/-- The mobility capabilities are sent only for authorized EPC access, with success or an S2a
indication, also for a TWAN. -/
@[req "REQ-29273-5.1.2.1.1-099" "REQ-29273-5.1.2.1.1-101"
  "REQ-29273-5.1.2.1.1-170" "REQ-29273-5.1.2.1.1-171"]
theorem dea_capabilities (d : Decision) (a : AnswerData) :
    (buildDea d a).mobility = some a.capabilities ↔
      d.epcAuthorised = true ∧ successOrS2a d = true := by
  unfold buildDea
  cases h : (d.epcAuthorised && successOrS2a d) <;> simp_all

/-- NBM sets the PMIPv6 or GTPv2 flags; otherwise a host based flag; a Home Agent sets
MIP6_INTEGRATED. -/
@[req "REQ-29273-5.1.2.1.1-100" "REQ-29273-5.1.2.1.1-102"
  "REQ-29273-5.1.2.1.1-103" "REQ-29273-5.1.2.1.1-104"]
theorem decision_flags (m : MobilityDecision) (f : Mip6Flags) (h : answerFlags m = some f) :
    (m = .nbm → f.pmip6 = true ∧ f.gtpv2 = true) ∧
      (m = .localIp → f.assignLocalIp = true ∧ f.pmip6 = false ∧ f.gtpv2 = false) ∧
      (m = .mip4 → f.mip4 = true ∧ f.pmip6 = false) := by
  cases m <;> simp [answerFlags] at h <;> subst h <;> simp

/-- An unauthenticated emergency attach gets the IMEI NAI as permanent identity. -/
@[req "REQ-29273-5.1.2.1.1-108" "REQ-29273-5.1.2.1.1-172" "REQ-29273-5.1.2.1.1-173"]
theorem permanent_emergency (d : Decision) (a : AnswerData) (h1 : a.emergency = true)
    (h2 : a.authenticated = false) : permanentUser d a = some a.emergencyImeiNai := by
  simp [permanentUser, h1, h2]

/-- NBM, MIPv4 and NSWO-only authorization give the IMSI in root NAI form, for success or an S2a
indication. -/
@[req "REQ-29273-5.1.2.1.1-105" "REQ-29273-5.1.2.1.1-106"
  "REQ-29273-5.1.2.1.1-107" "REQ-29273-5.1.2.1.1-110"]
theorem permanent_imsi (d : Decision) (a : AnswerData) (h : a.authenticated = true)
    (hs : successOrS2a d = true) (hn : (d.nbm || d.mip4 || d.nswoOnly) = true) :
    permanentUser d a = some a.imsiNai := by
  unfold permanentUser
  rw [h, hs, hn]
  cases a.emergency <;> rfl

/-- HBM for a BBF fixed broadband access also gets the IMSI, on success. -/
@[req "REQ-29273-5.1.2.1.1-109" "REQ-29273-5.1.2.1.1-127"
  "REQ-29273-5.1.2.1.1-185" "REQ-29273-5.1.2.1.1-186"]
theorem permanent_bbf (d : Decision) (a : AnswerData) (h : a.emergency = false)
    (hr : d.result = .success) (hn : (d.nbm || d.mip4 || d.nswoOnly) = false)
    (hh : d.hbm = true) (hf : a.fixedBbf = true) : permanentUser d a = some a.imsiNai := by
  unfold permanentUser
  rw [h, hn, hr, hh, hf]
  simp [successOrS2a]

/-- The redirect hosts accompany DIAMETER_REDIRECT_INDICATION. -/
@[req "REQ-29273-5.1.2.1.1-111" "REQ-29273-5.1.2.1.1-112"
  "REQ-29273-5.1.2.1.1-113" "REQ-29273-5.1.2.1.1-114"]
theorem dea_redirect (d : Decision) (a : AnswerData) (h : d.result = .redirect) :
    (buildDea d a).redirect = a.redirect := by
  simp [buildDea, h]

/-- The redirect hosts are tried in order until a successful response. -/
@[req "REQ-29273-5.1.2.1.1-115" "REQ-29273-5.1.2.1.1-116" "REQ-29273-5.1.2.1.1-117"]
theorem dea_redirect_order (ok : String → Bool) (l : List String) (s : String)
    (h : tryHosts ok l = some s) : s ∈ l ∧ ok s = true := by
  unfold tryHosts at h
  exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- The charging data and the UE AMBR of a trusted HRPD access with success. -/
@[req "REQ-29273-5.1.2.1.1-118" "REQ-29273-5.1.2.1.1-119" "REQ-29273-5.1.2.1.1-120"]
theorem dea_ambr (d : Decision) (a : AnswerData) (x : Nat × Nat)
    (h : (buildDea d a).ambr = some x) :
    d.trusted = true ∧ d.result = .success ∧ a.anid = "HRPD" := by
  unfold buildDea at h
  cases hb : (d.trusted && d.result == .success && a.anid == "HRPD")
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- The trust relationship is only in the first answer, TRUSTED for STa. -/
@[req "REQ-29273-5.1.2.1.1-121" "REQ-29273-5.1.2.1.1-122"
  "REQ-29273-5.1.2.1.1-123" "REQ-29273-5.1.2.1.1-124"]
theorem dea_trust (d : Decision) (a : AnswerData) :
    (a.firstResponse = false → (buildDea d a).trustRelationship = none) ∧
      (a.firstResponse = true → d.trusted = true →
        (buildDea d a).trustRelationship = some true) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · simp [buildDea, h]
  · simp [buildDea, h1, h2]

/-- The MIPv4 key is present for MIPv4 with MN-FA authentication and success, with its SPI. -/
@[req "REQ-29273-5.1.2.1.1-125" "REQ-29273-5.1.2.1.1-126"]
theorem dea_faRk (d : Decision) (a : AnswerData) (h1 : d.mip4 = true)
    (h2 : a.mnFaSupported = true) (h3 : d.result = .success) :
    (buildDea d a).faRk = a.faRk := by
  simp [buildDea, h1, h2, h3]

/-- Trace activation is relayed; the data are either activation or removal. -/
@[req "REQ-29273-5.1.2.1.1-128" "REQ-29273-5.1.2.1.1-129" "REQ-29273-5.1.2.1.1-130"]
theorem dea_trace (d : Decision) (a : AnswerData) : (buildDea d a).trace = a.trace := rfl

/-- Streaming reporting carries the consumer URI and then the collection entity is ignored. -/
def traceSink (uri : Option String) (entity : Option String) (streaming : Bool) :
    Option String :=
  if streaming && uri.isSome then uri else entity

@[req "REQ-29273-5.1.2.1.1-131" "REQ-29273-5.1.2.1.1-132"]
theorem trace_streaming (u : String) (e : Option String) :
    traceSink (some u) e true = some u := rfl

/-- The MSISDN is sent to a trusted network with success or an S2a indication. -/
@[req "REQ-29273-5.1.2.1.1-133" "REQ-29273-5.1.2.1.1-174" "REQ-29273-5.1.2.1.1-175"]
theorem dea_msisdn (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).msisdn = some s) : d.trusted = true ∧ successOrS2a d = true := by
  unfold buildDea at h
  cases hb : (d.trusted && successOrS2a d)
  · simp [hb] at h
  · simpa using hb

/-- SCM or MCM is announced; its absence means TSCM. -/
def effectiveMode (m : Option TwanMode) : TwanMode := m.getD .tsc

@[req "REQ-29273-5.1.2.1.1-134" "REQ-29273-5.1.2.1.1-135"
  "REQ-29273-5.1.2.1.1-136" "REQ-29273-5.1.2.1.1-176"]
theorem dea_mode (d : Decision) (a : AnswerData) (h : successOrS2a d = true) :
    effectiveMode (buildDea d a).selectedMode = d.mode := by
  cases hm : d.mode <;> simp [buildDea, h, hm, effectiveMode]

/-- The requested connectivity parameters accompany a multi round answer authorizing SCM. -/
@[req "REQ-29273-5.1.2.1.1-137" "REQ-29273-5.1.2.1.1-138"
  "REQ-29273-5.1.2.1.1-177" "REQ-29273-5.1.2.1.1-178"]
theorem dea_requested (d : Decision) (a : AnswerData)
    (x : Bool × Option String × Nat × Option (List UInt8))
    (h : (buildDea d a).requested = some x) :
    d.mode = .sc ∧ d.result = .multiRoundAuth ∧ d.s2aIndicator = true := by
  unfold buildDea at h
  cases hb : (d.mode == .sc && d.result == .multiRoundAuth && d.s2aIndicator)
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- The requested parameters: attach type, APN unless emergency, PDN type and PCO. -/
def requestedParams (handover : Bool) (apn : Option String) (emergency : Bool) (pdnType : Nat)
    (pco : Option (List UInt8)) : Bool × Option String × Nat × Option (List UInt8) :=
  (handover, if emergency then none else apn, pdnType, pco)

@[req "REQ-29273-5.1.2.1.1-201" "REQ-29273-5.1.2.1.1-202"
  "REQ-29273-5.1.2.1.1-203" "REQ-29273-5.1.2.1.1-204"]
theorem requested_emergency (h : Bool) (apn : Option String) (t : Nat)
    (p : Option (List UInt8)) : requestedParams h apn true t p = (h, none, t, p) := rfl

/-- The WLCP key is sent with success when MCM is selected. -/
@[req "REQ-29273-5.1.2.1.1-139" "REQ-29273-5.1.2.1.1-140"]
theorem dea_wlcp (d : Decision) (a : AnswerData) :
    (buildDea d a).wlcpKey = some a.wlcpKey ↔ d.result = .success ∧ d.mode = .mc := by
  unfold buildDea
  cases h : (d.result == .success && d.mode == .mc) <;> simp_all

/-- The equipment identity and the software version of a trusted WLAN. -/
@[req "REQ-29273-5.1.2.1.1-141" "REQ-29273-5.1.2.1.1-142"]
theorem dea_imei (d : Decision) (a : AnswerData) (h1 : a.wlan = true) (h2 : d.trusted = true) :
    (buildDea d a).terminal = a.imei := by
  simp [buildDea, h1, h2]

/-- A server supporting emergency sessions indicates an emergency attach, and the emergency PDN
GW of a non-roaming authenticated user. -/
@[req "REQ-29273-5.1.2.1.1-143" "REQ-29273-5.1.2.1.1-144"
  "REQ-29273-5.1.2.1.1-145" "REQ-29273-5.1.2.1.1-205"]
theorem dea_emergency (d : Decision) (a : AnswerData) :
    ((buildDea d a).emergencyIndication = true ↔
      a.emergencySupported = true ∧ a.emergencyAttach = true) ∧
    (∀ p, (buildDea d a).emergencyPgw = some p → a.roaming = false ∧ a.authenticated = true ∧
      a.twanSupportsEmergency = true ∧ successOrS2a d = true) := by
  refine ⟨by simp [buildDea], fun p h => ?_⟩
  unfold buildDea at h
  cases hb : (!a.roaming && a.authenticated && a.twanSupportsEmergency && successOrS2a d)
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- ERP keying material is present on success when requested and authorized. -/
@[req "REQ-29273-5.1.2.1.1-146" "REQ-29273-5.1.2.1.1-147"
  "REQ-29273-5.1.2.1.1-148" "REQ-29273-5.1.2.1.1-206"]
theorem dea_erp (d : Decision) (a : AnswerData)
    (x : List UInt8 × List UInt8 × Option Nat × String) (h : (buildDea d a).erpKeys = some x) :
    a.erpSupported = true ∧ d.result = .success ∧ a.erpRequested = true ∧
      a.erpAuthorised = true := by
  unfold buildDea at h
  cases hb : (a.erpSupported && d.result == .success && a.erpRequested && a.erpAuthorised)
  · simp [hb] at h
  · simpa [and_assoc] using hb

/-- The usage type when subscribed, and MPS priority based on operator policy. -/
@[req "REQ-29273-5.1.2.1.1-149" "REQ-29273-5.1.2.1.1-150" "REQ-29273-5.1.2.1.1-151"]
theorem dea_usage_mps (d : Decision) (a : AnswerData) :
    (buildDea d a).usageType = a.usageType ∧
      ((buildDea d a).mps = true ↔ a.mpsSubscribed = true ∧ a.operatorAllowsMps = true) :=
  ⟨rfl, by simp [buildDea]⟩

/-- The information elements of one APN under NBM. -/
structure ApnEntry where
  apn : String
  qos : Option (List Nat) := none
  staticIp : Option (Option String × Option String) := none
  pdnTypes : Option Nat := none
  pgw : Option String := none
  pgwAllocation : Option Nat := none
  vplmnDynamic : Option Bool := none
  ambr : Option (Nat × Nat) := none
  visitedNetwork : Option String := none
  sipto : Option Bool := none
  haApn : Option String := none
  deriving DecidableEq, Repr

/-- A subscribed APN as received from the HSS. -/
structure SubscribedApn where
  apn : String
  qos : Option (List Nat) := none
  staticIp : Option (Option String × Option String) := none
  pdnTypes : Option Nat := none
  pgw : Option String := none
  pgwAllocation : Option Nat := none
  vplmnDynamic : Option Bool := none
  ambr : Option (Nat × Nat) := none
  visitedNetwork : Option String := none
  sipto : Option Bool := none
  haApn : Option String := none
  deriving DecidableEq, Repr

/-- The entry sent to the access network for one APN. -/
def ApnEntry.ofSubscribed (p : SubscribedApn) : ApnEntry :=
  { apn := p.apn, qos := p.qos, staticIp := p.staticIp, pdnTypes := p.pdnTypes, pgw := p.pgw
    pgwAllocation := p.pgwAllocation, vplmnDynamic := p.vplmnDynamic, ambr := p.ambr
    visitedNetwork := p.visitedNetwork, sipto := p.sipto, haApn := p.haApn }

/-- The APN name and QoS profile are those of the subscription. -/
@[req "REQ-29273-5.1.2.1.1-179" "REQ-29273-5.1.2.1.1-180"
  "REQ-29273-5.1.2.1.1-181" "REQ-29273-5.1.2.1.1-182"]
theorem apnEntry_apn (p : SubscribedApn) : (ApnEntry.ofSubscribed p).apn = p.apn ∧
    (ApnEntry.ofSubscribed p).qos = p.qos ∧ (ApnEntry.ofSubscribed p).staticIp = p.staticIp ∧
    (ApnEntry.ofSubscribed p).pdnTypes = p.pdnTypes := ⟨rfl, rfl, rfl, rfl⟩

/-- So are the PDN GW identity and allocation type, the dynamic address permission, the AMBR,
the visited network, the SIPTO permission and the HA-APN. -/
@[req "REQ-29273-5.1.2.1.1-183" "REQ-29273-5.1.2.1.1-184"
  "REQ-29273-5.1.2.1.1-187" "REQ-29273-5.1.2.1.1-188"]
theorem apnEntry_identity (p : SubscribedApn) : (ApnEntry.ofSubscribed p).pgw = p.pgw ∧
    (ApnEntry.ofSubscribed p).pgwAllocation = p.pgwAllocation ∧
    (ApnEntry.ofSubscribed p).ambr = p.ambr ∧
    (ApnEntry.ofSubscribed p).sipto = p.sipto := ⟨rfl, rfl, rfl, rfl⟩

/-- The trace parameters of a Trace-Data AVP: the reference, depth, events and collection
entity, and for the PDN GW the interfaces and node type. -/
structure TraceData where
  reference : String
  depth : Nat
  events : List Nat
  collector : String
  interfaces : Option (List Nat)
  nodeType : String := "PDN GW"
  deriving DecidableEq, Repr

/-- Without an interface list, the PDN GW reports all its interfaces. -/
def tracedInterfaces (all : List Nat) (t : TraceData) : List Nat := t.interfaces.getD all

/-- The Trace-Data sent for the PDN GW from a trace activation. -/
def traceForPgw (reference : String) (depth : Nat) (events : List Nat) (collector : String)
    (interfaces : Option (List Nat)) : TraceData :=
  { reference := reference, depth := depth, events := events, collector := collector
    interfaces := interfaces }

@[req "REQ-29273-5.1.2.1.1-191" "REQ-29273-5.1.2.1.1-192"
  "REQ-29273-5.1.2.1.1-193" "REQ-29273-5.1.2.1.1-194"]
theorem trace_data (r c : String) (d : Nat) (ev : List Nat) (i : Option (List Nat)) :
    (traceForPgw r d ev c i).reference = r ∧ (traceForPgw r d ev c i).depth = d ∧
      (traceForPgw r d ev c i).events = ev ∧ (traceForPgw r d ev c i).collector = c :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29273-5.1.2.1.1-195" "REQ-29273-5.1.2.1.1-196"]
theorem trace_all_interfaces (all : List Nat) (r : String) (d : Nat) (ev : List Nat)
    (c : String) : tracedInterfaces all ⟨r, d, ev, c, none, "PDN GW"⟩ = all := rfl

/-- The remaining references of the answer table. -/
@[req "REQ-29273-5.1.2.1.1-189" "REQ-29273-5.1.2.1.1-190"
  "REQ-29273-5.1.2.1.1-197" "REQ-29273-5.1.2.1.1-198"]
theorem dea_default_apn_ref (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).defaultApn = some s) : successOrS2a d = true :=
  (dea_default_apn d a s h).2.2.2

@[req "REQ-29273-5.1.2.1.1-199" "REQ-29273-5.1.2.1.1-200"]
theorem dea_default_apn_ref2 (d : Decision) (a : AnswerData) (s : String)
    (h : (buildDea d a).defaultApn = some s) : d.trusted = true :=
  (dea_default_apn d a s h).2.1

end FiveGLean.TS29273.Sta
