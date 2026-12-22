/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.BearerProc

/-!
# TS 23.401 clause 5.3.2: E-UTRAN Initial Attach, request and admission

Cell admission conditions, content of the Attach Request built by the UE, admission
decisions of the MME, identity handling, security and ME identity check, and the
Update Location step.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Purpose of the attach -/

/-- Kind of attach. -/
inductive AttachType where
  | eps | emergency | rlos | handover | disasterRoaming | withoutPdn
  deriving DecidableEq, Repr

/-- The default bearer established at attach gives always-on connectivity; dedicated
bearers may follow, and the UE may ask for an IP address. -/
structure AttachOutcome where
  defaultBearer : Bool
  dedicated : List Nat := []
  ipRequested : Bool := false
  deriving DecidableEq, Repr

/-- The result of an attach that has a PDN connection. -/
@[req "REQ-23401-5.3.2.1-001" "REQ-23401-5.3.2.1-003" "REQ-23401-5.3.2.1-004"]
def attachWithDefault (dedicated : List Nat) (ip : Bool) : AttachOutcome := ⟨true, dedicated, ip⟩

/-- PCC rules of the default bearer may be predefined in the P-GW and activated by the
P-GW itself. -/
@[req "REQ-23401-5.3.2.1-002"]
def defaultBearerRules (predefined pcrf : Option (List Nat)) : List Nat :=
  predefined.getD (pcrf.getD [])

/-- What the MME may ask the EIR. -/
@[req "REQ-23401-5.3.2.1-005"]
def mmeChecksEir (operatorConfigured : Bool) : Bool := operatorConfigured

/-- Service state of the UE when it needs emergency services. -/
structure CampState where
  attached : Bool
  emergencyBearers : Bool
  limitedService : Bool
  deriving DecidableEq, Repr

/-- How a UE obtains emergency services. -/
inductive EmergencyAccess where
  | emergencyAttach | pdnConnectivityRequest | normalAttachThenPdn | useExisting
  deriving DecidableEq, Repr

/-- UEs in limited service state do an emergency attach (also when attached without
emergency bearers); UEs camped normally attach normally, then request the emergency PDN
connection. -/
@[req "REQ-23401-5.3.2.1-006" "REQ-23401-5.3.2.1-007"]
def emergencyAccess (s : CampState) : EmergencyAccess :=
  if s.emergencyBearers then .useExisting
  else if s.limitedService then .emergencyAttach
  else if s.attached then .pdnConnectivityRequest
  else .normalAttachThenPdn

theorem limited_service_emergency_attaches (s : CampState) (h : s.limitedService = true)
    (h' : s.emergencyBearers = false) : emergencyAccess s = .emergencyAttach := by
  simp [emergencyAccess, h, h']

/-! ## Cell support information -/

/-- Capabilities broadcast by a cell (CIoT enhancements and Restricted Local Operator
Services). -/
structure CellSupport where
  attachWithoutPdn : Bool := false
  cpCiot : Bool := false
  rlos : Bool := false
  deriving DecidableEq, Repr

/-- What the UE can do. -/
structure UeCiotCaps where
  needsAttachWithoutPdn : Bool := false
  cpCiotOnly : Bool := false
  canAttachOtherwise : Bool := true
  deriving DecidableEq, Repr

/-- A CIoT cell broadcasts its attach related support, an RLOS cell its RLOS support. -/
@[req "REQ-23401-5.3.2.1-010" "REQ-23401-5.3.2.1-013" "REQ-23401-5.3.2.1-014"]
def broadcastInfo (c : CellSupport) : List (String × Bool) :=
  [("attachWithoutPdn", c.attachWithoutPdn), ("cpCiot", c.cpCiot), ("rlos", c.rlos)]

/-- The UE does not attach to a cell that cannot serve it and follows PLMN selection
(TS 23.122). -/
@[req "REQ-23401-5.3.2.1-011" "REQ-23401-5.3.2.1-012" "REQ-23401-5.3.2.1-015"]
def ueMayAttach (wbEutran : Bool) (c : CellSupport) (u : UeCiotCaps) (t : AttachType) : Bool :=
  !(u.needsAttachWithoutPdn && !c.attachWithoutPdn) &&
  !(wbEutran && u.cpCiotOnly && !c.cpCiot && !u.canAttachOtherwise) &&
  !(t == .rlos && !c.rlos)

theorem no_rlos_without_support (w : Bool) (c : CellSupport) (u) (h : c.rlos = false) :
    ueMayAttach w c u .rlos = false := by simp [ueMayAttach, h]

/-! ## Gating of the Attach Request -/

/-- While a Service Gap timer runs, only emergency attach and attach without PDN
connectivity may be sent. -/
@[req "REQ-23401-5.3.2.1-016"]
def serviceGapAllows (timerRunning : Bool) (t : AttachType) : Bool :=
  !timerRunning || t == .emergency || t == .withoutPdn

/-- Emergency and RLOS attach are not indicated over NB-IoT. -/
@[req "REQ-23401-5.3.2.1-033"]
def attachTypeAllowed (r : RatType) (t : AttachType) : Bool :=
  !(r == .nbIot && (t == .emergency || t == .rlos))

/-- An IAB node includes the IAB indication in the RRC connection establishment. -/
@[req "REQ-23401-5.3.2.1-017"]
def rrcIabIndication (isIabNode : Bool) : Option Unit := if isIabNode then some () else none

/-! ## Identity in the Attach Request -/

/-- Identities available to the UE. `guti` is flagged when mapped from a P-TMSI/RAI. -/
structure UeIds where
  imsi : Option Nat
  guti : Option (Nat × Bool) := none
  ptmsi : Option Nat := none
  ptmsiSignature : Option Nat := none
  imei : Nat := 0
  deriving DecidableEq, Repr

/-- Type of the old GUTI. -/
inductive GutiType where
  | native | mapped
  deriving DecidableEq, Repr

/-- Identity fields of the Attach Request. -/
structure AttachIdentity where
  oldGuti : Option Nat
  oldGutiType : Option GutiType
  ptmsiSignature : Option Nat
  imsi : Option Nat
  imei : Option Nat
  deriving DecidableEq, Repr

/-- A UE configured to attach with IMSI on PLMN change does so only on a new PLMN
(neither registered nor equivalent), and then uses no temporary identifier. -/
@[req "REQ-23401-5.3.2.1-008"]
def forceImsi (configured newPlmn : Bool) : Bool := configured && newPlmn

/-- Old GUTI (native or mapped from P-TMSI and RAI) with its type and P-TMSI signature. -/
@[req "REQ-23401-5.3.2.1-018" "REQ-23401-5.3.2.1-019" "REQ-23401-5.3.2.1-021"]
def oldGutiFields (u : UeIds) : Option Nat × Option GutiType × Option Nat :=
  match u.guti with
  | some (g, false) => (some g, some .native, none)
  | some (g, true) => (some g, some .mapped, u.ptmsiSignature)
  | none => (none, none, none)

/-- IMSI is included without a valid GUTI or P-TMSI, or when forced; the IMEI is used
when the UE has no identity at all. -/
@[req "REQ-23401-5.3.2.1-020" "REQ-23401-5.3.2.1-037" "REQ-23401-5.3.2.1-038"
  "REQ-23401-5.3.2.1-039"]
def mkIdentity (force : Bool) (u : UeIds) : AttachIdentity :=
  let noTemp := force || (u.guti.isNone && u.ptmsi.isNone)
  let (g, t, s) := if force then (none, none, none) else oldGutiFields u
  { oldGuti := g, oldGutiType := t, ptmsiSignature := s
    imsi := if noTemp then u.imsi else none
    imei := if noTemp && u.imsi.isNone then some u.imei else none }

theorem mkIdentity_forced_no_guti (u : UeIds) : (mkIdentity true u).oldGuti = none := rfl

/-- Without IMSI and temporary identity, the IMEI identifies an emergency or RLOS UE. -/
@[req "REQ-23401-5.3.2.1-040" "REQ-23401-5.3.2.1-063"]
def imeiOfAnonymous (u : UeIds) : Option Nat := (mkIdentity false u).imei

#guard imeiOfAnonymous { imsi := none, imei := 7 } = some 7

/-! ## Other contents of the Attach Request -/

/-- PDN type requested or granted. -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving DecidableEq, Repr

/-- Non-IP (for CIoT) and Ethernet are PDN types in addition to the IP ones. -/
@[req "REQ-23401-5.3.2.1-025" "REQ-23401-5.3.2.1-026"]
def pdnTypeRequestable (ciot : Bool) : PdnType → Bool
  | .nonIp => ciot
  | _ => true

/-- Optional and conditional parameters chosen by the UE. -/
structure AttachOptions where
  lastVisitedTai : Option Nat := none
  pagingProbability : Option Nat := none
  requestedImsiOffset : Option Nat := none
  pco : List String := []
  cipheredOptions : Bool := false
  esmContainer : Bool := true
  smsTransferWithoutCombined : Bool := false
  headerCompression : Option (Option Nat) := none
  disasterPlmn : Option Nat := none
  integrityProtected : Bool := false
  deriving DecidableEq, Repr

/-- State of the UE deciding the optional content. -/
structure UeAttachState where
  lastTai : Option Nat := none
  securityContext : Bool := false
  wusAssistance : Bool := false
  pagingProbability : Nat := 0
  multiUsimOffset : Option Nat := none
  wantsDhcpv4After : Bool := false
  sensitivePco : Bool := false
  sendsApn : Bool := false
  psDataOffSupport : Bool := false
  psDataOffActive : Bool := false
  utranGeran : Bool := false
  deriving DecidableEq, Repr

/-- The UE includes the last visited TAI, integrity protects with valid security
parameters and adds optional paging related elements. -/
@[req "REQ-23401-5.3.2.1-023" "REQ-23401-5.3.2.1-024" "REQ-23401-5.3.2.1-022"
  "REQ-23401-5.3.2.1-009"]
def baseOptions (s : UeAttachState) : AttachOptions :=
  { lastVisitedTai := s.lastTai, integrityProtected := s.securityContext
    pagingProbability := if s.wusAssistance then some s.pagingProbability else none
    requestedImsiOffset := s.multiUsimOffset }

/-- PCO content: DHCPv4 preference, 3GPP PS Data Off status (if supported) and the NRSU
indication for UTRAN/GERAN capable UEs. -/
@[req "REQ-23401-5.3.2.1-027" "REQ-23401-5.3.2.1-029" "REQ-23401-5.3.2.1-030"]
def requestPco (s : UeAttachState) : List String :=
  (if s.wantsDhcpv4After then ["AddressAllocationPreference"] else []) ++
  (if s.psDataOffSupport then
      [if s.psDataOffActive then "PsDataOffActive" else "PsDataOffInactive"] else []) ++
  (if s.utranGeran then ["NRSU"] else [])

/-- Ciphered Options Transfer Flag: sensitive PCO or an APN wait for NAS security. -/
@[req "REQ-23401-5.3.2.1-028" "REQ-23401-5.3.2.1-070"]
def cipheredOptionsFlag (s : UeAttachState) : Bool := s.sensitivePco || s.sendsApn

theorem credentials_imply_apn_protected (s : UeAttachState) (h : s.sensitivePco = true) :
    cipheredOptionsFlag s = true := by simp [cipheredOptionsFlag, h]

/-- A CIoT UE may omit the ESM container; it may ask for SMS without combined attach. -/
@[req "REQ-23401-5.3.2.1-031" "REQ-23401-5.3.2.1-034"]
def ciotOptions (omitEsm smsOnly : Bool) (o : AttachOptions) : AttachOptions :=
  { o with esmContainer := !omitEsm, smsTransferWithoutCombined := smsOnly }

/-- Header Compression Configuration of a CP CIoT UE sending an IP PDN request, optionally
with context setup parameters. -/
@[req "REQ-23401-5.3.2.1-035" "REQ-23401-5.3.2.1-036"]
def headerCompressionConfig (cpCiot esm supported : Bool) (t : PdnType) (target : Option Nat) :
    Option (Option Nat) :=
  if cpCiot && esm && supported && (t == .ipv4 || t == .ipv6 || t == .ipv4v6) then some target
  else none

/-- A Disaster Roaming attach may indicate the PLMN with disaster condition. -/
@[req "REQ-23401-5.3.2.1-041"]
def disasterPlmnField (t : AttachType) (p : Option Nat) : Option Nat :=
  if t == .disasterRoaming then p else none

/-! ## MME admission (step 2) -/

/-- MME configuration relevant to admission. -/
structure MmeConfig where
  emergencySupported : Bool := false
  rlosSupported : Bool := false
  cpCiotSupported : Bool := true
  upCiotSupported : Bool := true
  attachWithoutPdn : Bool := false
  storeAndForwardMode : Bool := false
  disasterRoaming : Bool := false
  deriving DecidableEq, Repr

/-- CIoT optimisations preferred by the UE. -/
structure PreferredBehaviour where
  cp : Bool := false
  up : Bool := false
  deriving DecidableEq, Repr

/-- Reasons for rejecting the attach. -/
inductive RejectReason where
  | emergencyUnsupported | rlosUnsupported | ciotIncompatible | notAllowedAtLocation
  | storeAndForward | disasterNotProvided | csgNotAllowed | apnNotSubscribed
  deriving DecidableEq, Repr

/-- Result of the MME admission step. -/
inductive Admission where
  | accept
  | reject (r : RejectReason) (sfInfo : Bool)
  deriving DecidableEq, Repr

/-- The CIoT preference is incompatible when the UE supports only optimisations the network
lacks. -/
def ciotCompatible (c : MmeConfig) : Option PreferredBehaviour → Bool
  | none => true
  | some p => (p.cp && c.cpCiotSupported) || (p.up && c.upCiotSupported) || (!p.cp && !p.up)

/-- Admission: unsupported emergency or RLOS attach and incompatible CIoT preference are
rejected. -/
@[req "REQ-23401-5.3.2.1-043" "REQ-23401-5.3.2.1-044" "REQ-23401-5.3.2.1-045"]
def admitBasic (c : MmeConfig) (t : AttachType) (pref : Option PreferredBehaviour) : Admission :=
  if t == .emergency && !c.emergencySupported then .reject .emergencyUnsupported false
  else if t == .rlos && !c.rlosSupported then .reject .rlosUnsupported false
  else if !ciotCompatible c pref then .reject .ciotIncompatible false
  else .accept

theorem emergency_needs_support (c : MmeConfig) (p) (h : c.emergencySupported = false) :
    admitBasic c .emergency p = .reject .emergencyUnsupported false := by
  simp [admitBasic, h]

/-- A store and forward MME may reject, with wait timer and monitoring list for UEs that
support the operation; an unavailable disaster roaming location should be rejected. -/
@[req "REQ-23401-5.3.2.1-050" "REQ-23401-5.3.2.1-051"]
def admitSpecial (c : MmeConfig) (sfReject ueSupportsSf : Bool) (t : AttachType)
    (disasterLocationServed : Bool) : Admission :=
  if c.storeAndForwardMode && sfReject then .reject .storeAndForward ueSupportsSf
  else if t == .disasterRoaming && !(c.disasterRoaming && disasterLocationServed) then
    .reject .disasterNotProvided false
  else .accept

/-- With satellite access the MME may verify the UE location and reject where the PLMN
may not operate; the UE then selects a PLMN. -/
@[req "REQ-23401-5.3.2.1-047" "REQ-23401-5.3.2.1-048"]
def admitSatellite (verify : Bool) (operatesAt : Nat → Bool) (loc : Nat) : Admission :=
  if verify && !operatesAt loc then .reject .notAllowedAtLocation false else .accept

/-- A CSG ID without access mode means a CSG cell. -/
@[req "REQ-23401-5.3.2.1-042"]
def isCsgCell (csgId : Option Nat) (accessMode : Option Bool) : Bool :=
  csgId.isSome && accessMode.getD true

/-- The MME keeps the MT-EDT capability of the UE for the S-GW and data notifications. -/
@[req "REQ-23401-5.3.2.1-046"]
def mtEdtIndication (ueSupports sgwSupports : Bool) : Bool := ueSupports && sgwSupports

/-- Coarse location over satellite NB-IoT: the eNodeB may ask the MME, the MME may ask the
UE in the Security Mode Command, and the eNodeB may use it. -/
@[req "REQ-23401-5.3.2.1-049" "REQ-23401-5.3.2.1-055" "REQ-23401-5.3.2.1-056"]
def coarseLocation (satNbIot ueSupports mmeAsks : Bool) (location : Nat) : Option Nat :=
  if satNbIot && ueSupports && mmeAsks then some location else none

/-! ## Identity request, UE radio capability, security (steps 4 to 5b) -/

/-- The IMSI request is skipped for a UE identified by IMEI. -/
@[req "REQ-23401-5.3.2.1-052"]
def needImsiRequest (identifiedByImei hasImsi : Bool) : Bool := !identifiedByImei && !hasImsi

/-- At inter PLMN mobility the new MME drops the old UE Radio Capability ID unless policy
says old PLMN IDs remain valid. -/
@[req "REQ-23401-5.3.2.1-053"]
def radioCapIdAfterMove (interPlmn policyKeeps : Bool) (old : Option Nat) : Option Nat :=
  if interPlmn && !policyKeeps then none else old

/-- With RACS and an assigned capability ID, authentication and NAS security are mandatory
and the ID is requested in the Security Mode Command. -/
@[req "REQ-23401-5.3.2.1-054"]
def racsNeedsSecurity (ueRacs hasAssignedId : Bool) : Bool := ueRacs && hasAssignedId

/-- Security handling of an attach. -/
inductive AuthOutcome where
  | skipped | authenticated | failed
  deriving DecidableEq, Repr

/-- Whether the attach continues after the authentication step. -/
@[req "REQ-23401-5.3.2.1-057" "REQ-23401-5.3.2.1-058"]
def continuesAfterAuth (c : MmeConfig) (t : AttachType) (unauthEmergency : Bool)
    (a : AuthOutcome) : Bool :=
  match a with
  | .authenticated => true
  | .skipped | .failed =>
    (t == .emergency && c.emergencySupported && unauthEmergency) ||
    (t == .rlos && c.rlosSupported)

theorem normal_attach_needs_authentication (c u a) (h : a ≠ AuthOutcome.authenticated) :
    continuesAfterAuth c .eps u a = false := by
  cases a <;> simp_all [continuesAfterAuth]

/-- After step 5a all NAS messages are protected, except for emergency or RLOS UEs that
were not authenticated. -/
@[req "REQ-23401-5.3.2.1-060"]
def nasProtectedAfter5a (t : AttachType) (authenticated : Bool) : Bool :=
  authenticated || !(t == .emergency || t == .rlos)

/-- The ME identity (IMEISV) is retrieved, possibly with NAS security setup, encrypted
unless the UE cannot be authenticated. -/
structure MeIdentityTransfer where
  encrypted : Bool
  combinedWithSecurity : Bool
  deriving DecidableEq, Repr

/-- Retrieve the ME identity. -/
@[req "REQ-23401-5.3.2.1-061" "REQ-23401-5.3.2.1-062" "REQ-23401-5.3.2.1-064"]
def meIdentityTransfer (t : AttachType) (authenticated combine : Bool) : MeIdentityTransfer :=
  ⟨nasProtectedAfter5a t authenticated, combine⟩

/-- EIR result. -/
inductive EirResult where
  | permitted | prohibited | unknown
  deriving DecidableEq, Repr

/-- The MME may check the ME identity, also for emergency or RLOS; the EIR must answer. -/
@[req "REQ-23401-5.3.2.1-065" "REQ-23401-5.3.2.1-066" "REQ-23401-5.3.2.1-067"]
def eirCheck (mmeChecks : Bool) (db : Nat → Nat → EirResult) (imei imsi : Nat) :
    Option EirResult := if mmeChecks then some (db imei imsi) else none

/-- With RACS the MME uses the IMEI for the IMEI/TAC. -/
@[req "REQ-23401-5.3.2.1-068"]
def tacForRacs (ueRacs : Bool) (imei : Nat) : Option Nat :=
  if ueRacs then some (imei / 1000000) else none

/-- Ciphered Options are retrieved from the UE after security setup. -/
@[req "REQ-23401-5.3.2.1-069"]
def retrieveCipheredOptions (flag secured : Bool) : Bool := flag && secured

/-! ## Indications from MME to UE and RAN during admission -/

/-- The homogeneous IMS voice over PS indication waits until the MME has evaluated it. -/
@[req "REQ-23401-5.3.2.1-071"]
def homogeneousImsIndication (evaluated : Bool) (homogeneous : Bool) : Option Bool :=
  if evaluated then some homogeneous else none

/-- A back-off timer set to the remaining Service Gap timer may be given. -/
@[req "REQ-23401-5.3.2.1-072"]
def mmeBackoff (serviceGapRemaining : Option Nat) : Option Nat := serviceGapRemaining

/-! ## Update Location and subscription data (steps 8 to 11) -/

/-- Kind of Update Location Request sent to the HSS. -/
structure UpdateLocation where
  provisional : Bool := false
  disasterRoaming : Bool := false
  timestamp : Option Nat := none
  deriving DecidableEq, Repr

/-- No Update Location for unauthenticated emergency attach nor for RLOS attach; the
Disaster Roaming indication is carried for disaster attach; store and forward MMEs may
send a provisional request with timestamp for a rejected UE, and a timestamped one for an
accepted UE. -/
@[req "REQ-23401-5.3.2.1-073" "REQ-23401-5.3.2.1-074" "REQ-23401-5.3.2.1-059"
  "REQ-23401-5.3.2.1-075"]
def updateLocation (t : AttachType) (authenticated : Bool) (timestamp : Option Nat) :
    Option UpdateLocation :=
  if t == .rlos || (t == .emergency && !authenticated) then none
  else some { disasterRoaming := t == .disasterRoaming, timestamp := timestamp }

/-- Provisional Update Location of a store and forward rejection. -/
@[req "REQ-23401-5.3.2.1-076" "REQ-23401-5.3.2.1-077"]
def sfUpdateLocation (rejected configured : Bool) (timestamp : Option Nat) :
    Option UpdateLocation :=
  if rejected && !configured then none
  else some { provisional := rejected, timestamp := timestamp }

theorem no_update_location_rlos (a : Bool) (ts) : updateLocation .rlos a ts = none := rfl

/-- Subscription data relevant to attach. -/
structure Subscription where
  allowedApns : List Nat := []
  csg : List (Nat × Option Nat) := []
  iabAllowed : Option Bool := none
  enhancedCoverageRestricted : Option Bool := none
  serviceGapTime : Option Nat := none
  pagingTimeWindow : Option Nat := none
  timeReference : Option Bool := none
  storeAndForwardAllowed : Option Bool := none
  pdnConnectionRestriction : Bool := false
  deriving DecidableEq, Repr

/-- Optional subscription parameters that the HSS may deliver. -/
@[req "REQ-23401-5.3.2.1-079" "REQ-23401-5.3.2.1-080" "REQ-23401-5.3.2.1-082"
  "REQ-23401-5.3.2.1-083"]
def optionalSubscriptionFields (s : Subscription) : List String :=
  (if s.csg.isEmpty then [] else ["CSG"]) ++
  (if s.iabAllowed.isSome then ["IAB"] else []) ++
  (if s.enhancedCoverageRestricted.isSome then ["EnhancedCoverage"] else []) ++
  (if s.serviceGapTime.isSome then ["ServiceGap"] else [])

/-- Further optional parameters. -/
@[req "REQ-23401-5.3.2.1-084" "REQ-23401-5.3.2.1-085" "REQ-23401-5.3.2.1-086"]
def extraSubscriptionFields (s : Subscription) : List String :=
  (if s.pagingTimeWindow.isSome then ["PagingTimeWindow"] else []) ++
  (if s.timeReference.isSome then ["TimeReference"] else []) ++
  (if s.storeAndForwardAllowed.isSome then ["StoreAndForward"] else [])

/-- The MME authorises IAB operation from the subscription indication. -/
@[req "REQ-23401-5.3.2.1-081"]
def iabAuthorised (ueIab : Bool) (s : Subscription) : Bool := ueIab && s.iabAllowed.getD false

/-- A CSG subscription is valid if present and not expired (`none` = no expiry). -/
def csgValid (s : Subscription) (now csg : Nat) : Bool :=
  s.csg.any fun (c, e) => c == csg && (e.map fun x => decide (now < x)).getD true

/-- At a CSG cell the MME rejects a UE without a valid CSG subscription (not for emergency
or RLOS). -/
@[req "REQ-23401-5.3.2.1-088" "REQ-23401-5.3.2.1-091"]
def csgAdmission (t : AttachType) (s : Subscription) (now : Nat) (cell : Option Nat) :
    Admission :=
  match cell with
  | some c =>
    if (t == .emergency || t == .rlos) || csgValid s now c then .accept
    else .reject .csgNotAllowed false
  | none => .accept

/-- The UE drops the CSG from its Allowed CSG list on that rejection. -/
@[req "REQ-23401-5.3.2.1-092"]
def ueRemoveCsg (allowed : List (Nat × Nat)) (csg plmn : Nat) : List (Nat × Nat) :=
  allowed.filter (· != (csg, plmn))

theorem ueRemoveCsg_gone (a) (c p : Nat) : (c, p) ∉ ueRemoveCsg a c p := by simp [ueRemoveCsg]

/-- LIPA connections are authorised with the CSG subscription data. -/
@[req "REQ-23401-5.3.2.1-087"]
def lipaAuthorised (apnLipaAllowed : Bool) (s : Subscription) (now csg : Nat) : Bool :=
  apnLipaAllowed && csgValid s now csg

/-- A failed Update Location is ignored for emergency attach. -/
@[req "REQ-23401-5.3.2.1-089"]
def attachContinuesAfterUla (t : AttachType) (ulaOk : Bool) : Bool := ulaOk || t == .emergency

/-- Whether the new MME skips PDN connection establishment (steps 12 to 16). -/
@[req "REQ-23401-5.3.2.1-090" "REQ-23401-5.3.2.1-154" "REQ-23401-5.3.2.1-032"]
def skipPdnSetup (t : AttachType) (esm ueSupport : Bool) (c : MmeConfig) (s : Subscription) :
    Bool :=
  !esm || (t != .emergency && t != .rlos && ueSupport && c.attachWithoutPdn &&
    s.pdnConnectionRestriction)

theorem no_container_no_pdn (t u c s) : skipPdnSetup t false u c s = true := rfl

/-- A UE APN not allowed by subscription is rejected or replaced by a supported APN. -/
@[req "REQ-23401-5.3.2.1-078"]
def apnDecision (s : Subscription) (replacement : Option Nat) (requested : Nat) :
    Option Nat :=
  if s.allowedApns.contains requested then some requested else replacement

end FiveGLean.TS23401
