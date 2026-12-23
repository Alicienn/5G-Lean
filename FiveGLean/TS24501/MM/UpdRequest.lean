/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.UpdCore
import FiveGLean.TS24501.MM.RegRequest

/-!
# TS 24.501 clause 5.5.1.3.2: initiation of the registration procedure for mobility and periodic registration update (UE side)

The UE in 5GMM-REGISTERED starts the update for one or more of the triggers a)
to zq of clause 5.5.1.3.2. This module gives

* the triggers as a function of the UE situation (`Situation.triggers`) and the
  resulting `Upd.Req` of `UpdCore` with the flags that the abnormal cases of
  clause 5.5.1.3.7 depend on (`Config.toReq`: `forcesAttempting` for the triggers
  c, g, n and v, `t3511Stoppable`, `periodic`, ...);
* the REGISTRATION REQUEST (`UpdateRequest`, `requestOf`), which reuses the
  building blocks of the initial registration (`Reg.Request`: 5G-GUTI order,
  5GMM capability bits, requested NSSAI, `disasterIe`) and adds what differs:
  the registration type, the "except case b" rule, the uplink data status, PDU
  session status and allowed PDU session status IEs, the 5GS update type with
  NG-RAN-RCU, the unavailability information, the UE request type and the NAS
  message container rules;
* the hooks `hook` and `identityHook` for `Upd.Hooks.request` and
  `Upd.Hooks.identity`.

Every "may" or "should" choice and every fact the UE only knows from other
clauses is a field of `Situation` (or of the shared `Reg.Request.Config`).
-/

namespace FiveGLean.TS24501.MM.Upd.Request

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM
open FiveGLean.TS24501.MM.Reg.Request (Capability MobileIdentity Snssai S1UeNetworkCapability
  MicoIndication ServiceLevelAa IdentitySel)

/-! ## The triggers -/

/-- The triggers of clause 5.5.1.3.2, named after their letters (`p` and `zm2` are
void). -/
inductive Trigger where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | q | r | s | t | u | v | w | x | y | z
  | za | zb | zc | zd | ze | zf | zg | zh | zi | zj | zk | zl | zm1 | zn | zo | zp | zq
  deriving DecidableEq, Repr

/-- A PDU session of the UE, with the facts that decide whether it is indicated in
the Uplink data status IE. -/
structure PduSession where
  id : Nat
  /-- Associated with the control plane only indication. -/
  controlPlaneOnly : Bool := false
  /-- Associated with the access type the REGISTRATION REQUEST is sent over. -/
  sameAccess : Bool := true
  /-- Pending user data to be sent over the user plane, or active multicast MBS
  sessions. -/
  pendingData : Bool := false
  /-- An active always-on PDU session whose user-plane resources are not
  established. -/
  alwaysOnNotEstablished : Bool := false
  /-- A PDU session for LADN. -/
  ladn : Bool := false
  /-- The S-NSSAI is in the partially allowed NSSAI and the current TA is not in
  the list of allowed TAs, or the UE is outside the NS-AoS of the S-NSSAI. -/
  snssaiNotUsableHere : Bool := false
  /-- User-plane resources were active before the fallback indication or the "RRC
  Connection failure" indication (cases o and f). -/
  activeBeforeIndication : Bool := false
  /-- The UE has joined multicast MBS sessions associated with the PDU session and
  was in 5GMM-CONNECTED mode with RRC inactive indication before the fallback
  indication or the "RRC Connection failure" indication (cases o and f). -/
  multicastRrcInactive : Bool := false
  emergency : Bool := false
  /-- The PDU session is active (it is taken into account for the requested NSSAI). -/
  active : Bool := true
  /-- The S-NSSAI of the PDU session applicable in the current PLMN or SNPN. -/
  snssai : Option Bytes := none
  /-- The HPLMN S-NSSAI of the PDU session (mapped S-NSSAI), if available. -/
  hplmnSnssai : Option Bytes := none
  deriving DecidableEq, Repr

/-- A PDN connection established in S1 mode, to transfer at an inter-system change
from S1 mode to N1 mode in single-registration mode. -/
structure PdnConnection where
  /-- The associated S-NSSAI applicable in the current PLMN or SNPN. -/
  snssai : Option Bytes := none
  /-- The associated HPLMN S-NSSAI (mapped S-NSSAI), if available. -/
  hplmnSnssai : Option Bytes := none
  deriving DecidableEq, Repr

/-- A PDU session over non-3GPP access, for the Allowed PDU session status IE. -/
structure AllowedSession where
  id : Nat
  /-- The associated S-NSSAI is allowed (or partially allowed with the current TAI
  in the allowed TAs) for 3GPP access, and the UE is inside the NS-AoS of the
  S-NSSAI if its location validity information is available. -/
  allowedOver3gpp : Bool := true
  /-- The 3GPP PS data off UE status is "activated" for the PDU session. -/
  psDataOff : Bool := false
  /-- The PDU session is used for uplink IP packets of a 3GPP PS data off exempt
  service. -/
  usedForExemptService : Bool := false
  deriving DecidableEq, Repr

/-- The UE situation: the facts behind the triggers a) to zq and the facts the
content of the REGISTRATION REQUEST depends on. -/
structure Situation where
  -- The conditions of the triggers
  taiNotInList : Bool := false
  t3512Expired : Bool := false
  configurationUpdateRegistrationRequested : Bool := false
  /-- The UE is in 5GMM-REGISTERED.ATTEMPTING-REGISTRATION-UPDATE. -/
  attemptingUpdate : Bool := false
  /-- A paging, or a NOTIFICATION over non-3GPP access for PDU sessions associated
  with 3GPP access (case d). -/
  pagedOrNotified : Bool := false
  s1ToN1 : Bool := false
  /-- The UE previously initiated an attach or a tracking area updating in S1
  mode. -/
  previousAttachOrTau : Bool := false
  rrcConnectionFailure : Bool := false
  signallingPending : Bool := false
  capabilityChanged : Bool := false
  usageSettingChanged : Bool := false
  sliceChange : Bool := false
  drxChanged : Bool := false
  emergencyPduRequest : Bool := false
  esFallbackRequest : Bool := false
  smsChange : Bool := false
  pduStatusNeedsIndication : Bool := false
  radioCapabilityChanged : Bool := false
  /-- The UE is in 5GMM-CONNECTED mode, changes the radio capability and chooses to
  release the N1 NAS signalling connection locally (clause 5.5.1.3.2, "may"). -/
  releaseLocallyAfterRadioChange : Bool := false
  fallbackIndication : Bool := false
  ladnInformationNeeded : Bool := false
  micoChange : Bool := false
  rrcInactiveEquivalentPlmnCell : Bool := false
  restrictedServiceArea : Bool := false
  edrxChange : Bool := false
  supportsSrvccNgranUtran : Bool := false
  classmarkOrCodecsChanged : Bool := false
  newSlicesAfterRejection : Bool := false
  radioCapabilityIdDeletion : Bool := false
  /-- The UE is in NB-N1 mode (case x does not apply). -/
  inNbN1Mode : Bool := false
  rejectWithoutIntegrityOtherAccess : Bool := false
  newCipherKeysNeeded : Bool := false
  manualCagSelection : Bool := false
  pagingAssistanceChange : Bool := false
  nbN1DrxChanged : Bool := false
  rrcInactiveNewCellDifferentRat : Bool := false
  normalServiceAfterNotificationResponse : Bool := false
  uasRegistrationNeeded : Bool := false
  mintDisasterRoaming : Bool := false
  musimNewGutiNeeded : Bool := false
  networkSupportsPagingRestriction : Bool := false
  musimRemovePagingRestriction : Bool := false
  nonAllowedService : Bool := false
  cIotBehaviourChanged : Bool := false
  noCellAvailableWithPendingNssai : Bool := false
  suitableCellFound : Bool := false
  registeredDisaster : Bool := false
  unavailabilityInformationNeeded : Bool := false
  /-- The UE can determine that there is enough time to complete the procedure
  before the start of the unavailability period (case zm1, "should"). -/
  enoughTimeBeforeUnavailability : Bool := true
  /-- The UE initiates case zm1 although it cannot determine that there is enough
  time (the "should" is not a hard guard). -/
  initiateZm1Anyway : Bool := false
  comeOutOfUnavailability : Bool := false
  ranTimingChangeIndicated : Bool := false
  supportsRanTimingReconnection : Bool := false
  reconnectionRequested : Bool := false
  pathSwitchingNeeded : Bool := false
  partiallyRejectedMove : Bool := false
  -- The facts for the content of the request
  idle : Bool := true
  /-- Inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode. -/
  s1ToN1Connected : Bool := false
  singleRegistration : Bool := false
  registeredEmergency : Bool := false
  activeEmergencyPdu : Bool := false
  registeredOnboarding : Bool := false
  prolongConnection : Bool := false
  nonAllowedArea : Bool := false
  highPriority : Bool := false
  musimRelease : Bool := false
  networkSupportsRelease : Bool := false
  pagingRestrictionPreference : Option Bytes := none
  /-- The UE in 5GMM-IDLE mode and the network supporting the release chooses to
  request the release to remove the paging restriction. -/
  releaseToRemoveRestriction : Bool := false
  lastSmsRequested : Bool := false
  interworkingWithoutN26NotSupported : Bool := false
  interworkingWithN26Supported : Bool := false
  includeTauWhenN26 : Bool := false
  tauRequest : Bytes := []
  localDeactivatedEpsBearers : Option Bytes := none
  includeMappedPduStatus : Bool := false
  mappedPduStatus : Bytes := []
  includePduSessionStatus : Bool := false
  pduSessionStatus : Bytes := []
  indicatePendingData : Bool := true
  pduSessions : List PduSession := []
  /-- The PDN connections established in S1 mode (used for the requested NSSAI only
  at an inter-system change from S1 mode to N1 mode in single-registration mode). -/
  pdnConnections : List PdnConnection := []
  /-- The UE is entering a visited PLMN, or the current PLMN is a visited PLMN. -/
  visitedPlmn : Bool := false
  /-- The UE is entering a visited PLMN or an EHPLMN whose PLMN code is not derived
  from the IMSI, and intends to register to slices for which it has only HPLMN
  S-NSSAI(s) available. -/
  enteringPlmnWithHplmnOnly : Bool := false
  /-- Those HPLMN S-NSSAI(s). -/
  hplmnOnlySnssais : List Bytes := []
  /-- The UE has no S-NSSAI applicable in the current PLMN or SNPN. -/
  noApplicableSnssai : Bool := false
  /-- The UE is outside the LADN service area and inside the registration area. -/
  outsideLadnArea : Bool := false
  switchSessions : List Nat := []
  keepOldNon3gppResources : Bool := false
  pagedNon3gpp : Bool := false
  allowedSessions : List AllowedSession := []
  /-- The Allowed PDU session status as specified in clause 5.3.5.2, in a non-allowed
  area. -/
  allowedStatusNonAllowedArea : List Nat := []
  enteredNewRegistrationArea : Bool := false
  networkSupportsUnavailability : Bool := false
  unavailabilityStartIncluded : Bool := false
  unavailabilityDiscontinuousCoverage : Bool := false
  newRadioCapabilityId : Option Bytes := none
  keysNotApplicableInTai : Bool := false
  /-- The UE chooses to request keys for case a ("should"). -/
  requestKeysCaseA : Bool := true
  keysExpireBeforeT3512 : Bool := false
  requestKeysCaseB : Bool := true
  accessCategory : Nat := 0
  deriving DecidableEq, Repr

/-- The triggers that apply in a situation. -/
@[req "REQ-24501-5.5.1.3.2-001" "REQ-24501-5.5.1.3.2-029" "REQ-24501-5.5.1.3.2-122"
  "REQ-24501-5.5.1.3.2-129" "REQ-24501-5.5.1.3.2-130" "REQ-24501-5.5.1.3.2-210"]
def Situation.triggers (s : Situation) : List Trigger :=
  let radio := s.radioCapabilityChanged && (s.idle || s.releaseLocallyAfterRadioChange)
  ([ (s.taiNotInList, .a)
   , (s.t3512Expired && s.idle && !s.registeredEmergency, .b)
   , (s.configurationUpdateRegistrationRequested, .c)
   , (s.attemptingUpdate && s.pagedOrNotified, .d)
   , (s.s1ToN1 && s.previousAttachOrTau, .e)
   , (s.rrcConnectionFailure && !s.signallingPending, .f)
   , (s.capabilityChanged, .g)
   , (s.usageSettingChanged, .h)
   , (s.sliceChange, .i)
   , (s.drxChanged, .j)
   , (s.attemptingUpdate && (s.emergencyPduRequest || s.esFallbackRequest), .k)
   , (s.smsChange, .l)
   , (s.pduStatusNeedsIndication, .m)
   , (radio, .n)
   , (s.fallbackIndication && !s.signallingPending, .o)
   , (s.ladnInformationNeeded, .q)
   , (s.micoChange, .r)
   , (s.rrcInactiveEquivalentPlmnCell, .s)
   , (s.restrictedServiceArea, .t)
   , (s.edrxChange, .u)
   , (s.supportsSrvccNgranUtran && s.classmarkOrCodecsChanged, .v)
   , (s.attemptingUpdate && s.newSlicesAfterRejection, .w)
   , (s.radioCapabilityIdDeletion && !s.inNbN1Mode, .x)
   , (s.rejectWithoutIntegrityOtherAccess, .y)
   , (s.newCipherKeysNeeded, .z)
   , (s.manualCagSelection, .za)
   , (s.pagingAssistanceChange, .zb)
   , (s.nbN1DrxChanged, .zc)
   , (s.rrcInactiveNewCellDifferentRat, .zd)
   , (s.normalServiceAfterNotificationResponse, .ze)
   , (s.uasRegistrationNeeded, .zf)
   , (s.mintDisasterRoaming, .zg)
   , (s.musimNewGutiNeeded && !s.registeredEmergency, .zh)
   , (s.networkSupportsPagingRestriction && s.nonAllowedService && s.musimRemovePagingRestriction, .zi)
   , (s.cIotBehaviourChanged, .zj)
   , (s.noCellAvailableWithPendingNssai && s.suitableCellFound, .zk)
   , (s.registeredDisaster && (s.emergencyPduRequest || s.esFallbackRequest), .zl)
   , (s.unavailabilityInformationNeeded && (s.enoughTimeBeforeUnavailability || s.initiateZm1Anyway), .zm1)
   , (s.comeOutOfUnavailability, .zn)
   , (s.attemptingUpdate && s.supportsRanTimingReconnection && s.reconnectionRequested && s.ranTimingChangeIndicated, .zo)
   , (s.pathSwitchingNeeded, .zp)
   , (s.partiallyRejectedMove, .zq) ] : List (Bool × Trigger)).filterMap fun p => if p.1 then some p.2 else none

/-- The 5GS registration types of the REGISTRATION REQUEST of a mobility and
periodic registration update. -/
inductive RegType where
  | periodic
  | mobility
  | disasterRoamingMobility
  deriving DecidableEq, Repr

/-- The 5GS registration type: "periodic registration updating" if case b is the
only reason; "disaster roaming mobility registration updating" for case zg;
"mobility registration updating" otherwise (including case zh). -/
@[req "REQ-24501-5.5.1.3.2-002" "REQ-24501-5.5.1.3.2-209"]
def regType (ts : List Trigger) : RegType :=
  if ts == [.b] then .periodic else if ts.contains .zg then .disasterRoamingMobility else .mobility

/-- Case b is the only reason ("all cases except case b" does not apply). -/
def onlyB (ts : List Trigger) : Bool := ts == [.b]

/-! ## The inputs of the builder -/

/-- The shared inputs of the REGISTRATION REQUEST builder (`Reg.Request.Config`: the
UE's capabilities, NSSAI information, DRX, MICO, ...) and the UE situation. -/
structure Config where
  base : Reg.Request.Config
  sit : Situation

/-- The triggers of the configuration. -/
def Config.triggers (cfg : Config) : List Trigger := cfg.sit.triggers

/-- The access over which the REGISTRATION REQUEST is sent: for case zp the new
non-3GPP access. -/
@[req "REQ-24501-5.5.1.3.2-210"]
def requestAccess (cfg : Config) : Access :=
  if cfg.sit.triggers.contains .zp then .nonThreeGpp else cfg.base.access

/-! ## The 5GMM capability IE -/

/-- The S1 mode bit and the S1 UE network capability IE are set for case zl and for
"mobility registration updating" when the UE is not registered for disaster
roaming, if the UE supports S1 mode and has not disabled E-UTRA. -/
@[req "REQ-24501-5.5.1.3.2-003" "REQ-24501-5.5.1.3.2-004" "REQ-24501-5.5.1.3.2-005"
  "REQ-24501-5.5.1.3.2-006" "REQ-24501-5.5.1.3.2-007"]
def s1Active (cfg : Config) (ts : List Trigger) : Bool :=
  cfg.base.sup.s1mode && !cfg.base.eutraDisabled
    && ((regType ts == .mobility && !cfg.sit.registeredDisaster) || ts.contains .zl)

/-- The S1 UE network capability IE with the EPS-UPIP bit and the control plane
CIoT EPS optimization bit (not for case b alone). -/
@[req "REQ-24501-5.5.1.3.2-005" "REQ-24501-5.5.1.3.2-008" "REQ-24501-5.5.1.3.2-170"]
def s1NetworkCapability (cfg : Config) (ts : List Trigger) : Option S1UeNetworkCapability :=
  let cp := cfg.base.nbS1Capable && !onlyB ts
  if s1Active cfg ts then some ⟨cfg.base.epsUpip, cp⟩
  else if cp then some ⟨false, true⟩ else none

/-- The 5GMM capability IE: the bits of the initial registration (`capabilityOf`),
with the S1 mode and HO attach bits and the V2X bits for "mobility registration
updating" only, the NR-PSSI bit only without registration or active PDU session for
emergency services, and, when case b is the only reason, no bit: every bit of this
builder (including the ProSe, UAS, A2X and ranging bits) is set "for all cases except
case b". -/
@[req "REQ-24501-5.5.1.3.2-003" "REQ-24501-5.5.1.3.2-004" "REQ-24501-5.5.1.3.2-006"
  "REQ-24501-5.5.1.3.2-007" "REQ-24501-5.5.1.3.2-009" "REQ-24501-5.5.1.3.2-010"
  "REQ-24501-5.5.1.3.2-011" "REQ-24501-5.5.1.3.2-012" "REQ-24501-5.5.1.3.2-013"
  "REQ-24501-5.5.1.3.2-014" "REQ-24501-5.5.1.3.2-015" "REQ-24501-5.5.1.3.2-016"
  "REQ-24501-5.5.1.3.2-017" "REQ-24501-5.5.1.3.2-018" "REQ-24501-5.5.1.3.2-019"
  "REQ-24501-5.5.1.3.2-020" "REQ-24501-5.5.1.3.2-021" "REQ-24501-5.5.1.3.2-022"
  "REQ-24501-5.5.1.3.2-023" "REQ-24501-5.5.1.3.2-024" "REQ-24501-5.5.1.3.2-025"
  "REQ-24501-5.5.1.3.2-026" "REQ-24501-5.5.1.3.2-115" "REQ-24501-5.5.1.3.2-116"
  "REQ-24501-5.5.1.3.2-117" "REQ-24501-5.5.1.3.2-118" "REQ-24501-5.5.1.3.2-137"
  "REQ-24501-5.5.1.3.2-145" "REQ-24501-5.5.1.3.2-147" "REQ-24501-5.5.1.3.2-149"
  "REQ-24501-5.5.1.3.2-151" "REQ-24501-5.5.1.3.2-159" "REQ-24501-5.5.1.3.2-160"
  "REQ-24501-5.5.1.3.2-161" "REQ-24501-5.5.1.3.2-169" "REQ-24501-5.5.1.3.2-172"
  "REQ-24501-5.5.1.3.2-173" "REQ-24501-5.5.1.3.2-174" "REQ-24501-5.5.1.3.2-178"
  "REQ-24501-5.5.1.3.2-179" "REQ-24501-5.5.1.3.2-180" "REQ-24501-5.5.1.3.2-181"
  "REQ-24501-5.5.1.3.2-182" "REQ-24501-5.5.1.3.2-183" "REQ-24501-5.5.1.3.2-184"
  "REQ-24501-5.5.1.3.2-185" "REQ-24501-5.5.1.3.2-186" "REQ-24501-5.5.1.3.2-187"
  "REQ-24501-5.5.1.3.2-188" "REQ-24501-5.5.1.3.2-189" "REQ-24501-5.5.1.3.2-190"
  "REQ-24501-5.5.1.3.2-191" "REQ-24501-5.5.1.3.2-192" "REQ-24501-5.5.1.3.2-193"
  "REQ-24501-5.5.1.3.2-194" "REQ-24501-5.5.1.3.2-195" "REQ-24501-5.5.1.3.2-196"
  "REQ-24501-5.5.1.3.2-197" "REQ-24501-5.5.1.3.2-198" "REQ-24501-5.5.1.3.2-199"
  "REQ-24501-5.5.1.3.2-200" "REQ-24501-5.5.1.3.2-201" "REQ-24501-5.5.1.3.2-202"
  "REQ-24501-5.5.1.3.2-203" "REQ-24501-5.5.1.3.2-204" "REQ-24501-5.5.1.3.2-205"
  "REQ-24501-5.5.1.3.2-206" "REQ-24501-5.5.1.3.2-207" "REQ-24501-5.5.1.3.2-213"
  "REQ-24501-5.5.1.3.2-214" "REQ-24501-5.5.1.3.2-215" "REQ-24501-5.5.1.3.2-216"
  "REQ-24501-5.5.1.3.2-217" "REQ-24501-5.5.1.3.2-218" "REQ-24501-5.5.1.3.2-219"
  "REQ-24501-5.5.1.3.2-220" "REQ-24501-5.5.1.3.2-221" "REQ-24501-5.5.1.3.2-222"
  "REQ-24501-5.5.1.3.2-223" "REQ-24501-5.5.1.3.2-224" "REQ-24501-5.5.1.3.2-225"
  "REQ-24501-5.5.1.3.2-226" "REQ-24501-5.5.1.3.2-227" "REQ-24501-5.5.1.3.2-228"
  "REQ-24501-5.5.1.3.2-229" "REQ-24501-5.5.1.3.2-196" "REQ-24501-5.5.1.3.2-197"
  "REQ-24501-5.5.1.3.2-198" "REQ-24501-5.5.1.3.2-199"]
def capabilityUpd (cfg : Config) (ts : List Trigger) : Capability :=
  let b := cfg.base
  let s1 := s1Active cfg ts
  let mob := regType ts == .mobility
  let c0 := Reg.Request.capabilityOf { b with sup := { b.sup with s1mode := s1 }, eutraDisabled := false } .initial
  let c1 : Capability := { c0 with hoAttach := b.sup.hoAttach && s1 && mob && !cfg.sit.registeredDisaster, nrPssi := b.sup.nrPssi && !cfg.sit.registeredEmergency && !cfg.sit.activeEmergencyPdu }
  let c2 : Capability := { c1 with v2xUu := b.sup.v2xUu && mob, v2xcepc5 := b.sup.v2xcepc5 && mob, v2xcnpc5 := b.sup.v2xcnpc5 && mob }
  if onlyB ts then {} else c2

/-! ## The 5GS mobile identity -/

/-- The inputs of the identity selection of the initial registration, with the
mapped 5G-GUTI for the inter-system change from S1 mode to N1 mode in
single-registration mode. The stored SUCI is not used (no T3519). -/
def identityConfig (cfg : Config) : Reg.Request.Config :=
  { cfg.base with s1RegisteredNoN26 := cfg.sit.singleRegistration && cfg.sit.s1ToN1, epsSecurityContext := true, storedSuciPreempts := false }

/-- The 5GS mobile identity IE, the NID IE and the Additional GUTI IE: the mapped
5G-GUTI after an inter-system change in single-registration mode if a valid native
4G-GUTI is held (with the Additional GUTI in the order same PLMN, equivalent PLMN,
other PLMN); otherwise the valid 5G-GUTI (same PLMN, equivalent PLMN, any other;
with the NID of another SNPN), with the other valid native 5G-GUTI in the
Additional GUTI IE when two are held and one of them was assigned by the serving PLMN;
when none of two native 5G-GUTIs was assigned by the serving PLMN, the one assigned over
the access of the request is indicated (not in SNPN access operation mode). -/
@[req "REQ-24501-5.5.1.3.2-037" "REQ-24501-5.5.1.3.2-038" "REQ-24501-5.5.1.3.2-039"
  "REQ-24501-5.5.1.3.2-040" "REQ-24501-5.5.1.3.2-041" "REQ-24501-5.5.1.3.2-042"
  "REQ-24501-5.5.1.3.2-043" "REQ-24501-5.5.1.3.2-044" "REQ-24501-5.5.1.3.2-045"
  "REQ-24501-5.5.1.3.2-046" "REQ-24501-5.5.1.3.2-047"]
def selectIdentityUpd (cfg : Config) (u : UeMm) : IdentitySel :=
  let base := Reg.Request.selectIdentity (identityConfig cfg) u .initial
  match base.identity, u.tg.guti, u.ntg.guti with
  | .mappedGuti _, _, _ => base
  | _, some g3, some gn =>
    if Reg.Request.isSnpn u then base else
    let same : Bytes := if cfg.base.access == .nonThreeGpp then gn else g3
    let other : Bytes := if cfg.base.access == .nonThreeGpp then g3 else gn
    if Reg.Request.sameNet cfg.base u same then ⟨.guti same, none, some other⟩
    else if Reg.Request.sameNet cfg.base u other then ⟨.guti other, none, some same⟩
    else ⟨.guti same, none, none⟩
  | _, _, _ => base

/-! ## The follow-on request indicator and the 5GS update type -/

/-- No unavailability start is included in the Unavailability information IE while
the case zm1 is the reason (the UE then does not request follow-on). -/
def unavailabilityWithoutStart (cfg : Config) (ts : List Trigger) : Bool :=
  ts.contains .zm1 && cfg.sit.networkSupportsUnavailability && !cfg.sit.unavailabilityStartIncluded

/-- The UE requests the release of the NAS signalling connection: the MUSIM UE
requests the network to release it, or the UE in 5GMM-IDLE mode requests the release
to remove the paging restriction. -/
@[req "REQ-24501-5.5.1.3.2-152" "REQ-24501-5.5.1.3.2-155"]
def releaseRequested (cfg : Config) : Bool :=
  cfg.sit.networkSupportsRelease && (cfg.sit.musimRelease || (cfg.sit.idle && cfg.sit.releaseToRemoveRestriction))

/-- The MUSIM UE requests the release of the NAS signalling connection (the
Follow-on request indicator is then "No follow-on request pending" and neither the
Uplink data status IE nor the Allowed PDU session status IE is included). The release
to remove the paging restriction (case zi) only excludes the Uplink data status IE. -/
@[req "REQ-24501-5.5.1.3.2-152" "REQ-24501-5.5.1.3.2-153"]
def musimReleaseRequested (cfg : Config) : Bool :=
  cfg.sit.networkSupportsRelease && cfg.sit.musimRelease

/-- The Follow-on request indicator: "Follow-on request pending" for an emergency PDU
session request, an emergency services fallback request or a prolongation of the
NAS signalling connection; "No follow-on request pending" for the release of the
NAS signalling connection and for the unavailability information without start. -/
@[req "REQ-24501-5.5.1.3.2-120" "REQ-24501-5.5.1.3.2-123" "REQ-24501-5.5.1.3.2-124"
  "REQ-24501-5.5.1.3.2-125" "REQ-24501-5.5.1.3.2-126" "REQ-24501-5.5.1.3.2-152"]
def followOnIndicator (cfg : Config) : Bool :=
  let ts := cfg.sit.triggers
  if musimReleaseRequested cfg || unavailabilityWithoutStart cfg ts then false
  else cfg.sit.emergencyPduRequest || cfg.sit.esFallbackRequest || cfg.sit.prolongConnection

/-- The 5GS update type IE: the SMS requested bit and the NG-RAN-RCU bit. -/
structure UpdateTypeIe where
  smsRequested : Bool
  ngRanRcu : Bool
  deriving DecidableEq, Repr

/-- The 5GS update type IE: included for the SMS over NAS cases, for case n (with
NG-RAN-RCU "UE radio capability update needed") and for other reasons; the SMS
requested bit follows the need for SMS over NAS in case l (also when no longer
required: bit not set) and is otherwise the value of the last request. -/
@[req "REQ-24501-5.5.1.3.2-030" "REQ-24501-5.5.1.3.2-031" "REQ-24501-5.5.1.3.2-032"
  "REQ-24501-5.5.1.3.2-127" "REQ-24501-5.5.1.3.2-130" "REQ-24501-8.2.6.20-003"]
def updateTypeIe (cfg : Config) : Option UpdateTypeIe :=
  let ts := cfg.sit.triggers
  let rcu := ts.contains .n
  let sms := ts.contains .l
  if sms || rcu || cfg.base.otherUpdateTypeReason then
    some ⟨if sms then cfg.base.requestSmsOverNas else cfg.sit.lastSmsRequested, rcu⟩
  else none

/-! ## The PDU session IEs -/

/-- The Uplink data status IE is excluded: case b alone, the release of the NAS
signalling connection (MUSIM or paging restriction removal), a pending emergency
services fallback, and the unavailability information without start. -/
@[req "REQ-24501-5.5.1.3.2-067" "REQ-24501-5.5.1.3.2-120" "REQ-24501-5.5.1.3.2-153"
  "REQ-24501-5.5.1.3.2-156" "REQ-24501-5.5.1.3.2-171"]
def uplinkExcluded (cfg : Config) (ts : List Trigger) : Bool :=
  onlyB ts || cfg.sit.musimRelease || releaseRequested cfg
    || cfg.sit.esFallbackRequest || unavailabilityWithoutStart cfg ts

/-- A PDU session is indicated in the Uplink data status IE. -/
def indicated (cfg : Config) (ts : List Trigger) (p : PduSession) : Bool :=
  let s := cfg.sit
  let fb := (ts.contains .o || ts.contains .f) && (p.activeBeforeIndication || p.pendingData || p.multicastRrcInactive)
  !p.controlPlaneOnly && p.sameAccess && !(p.ladn && s.outsideLadnArea) && !p.snssaiNotUsableHere
    && ((p.pendingData && s.indicatePendingData) || p.alwaysOnNotEstablished || fb)
    && (!s.nonAllowedArea || s.highPriority || p.emergency)

/-- The Uplink data status IE: the PDU sessions with pending user data (a choice),
the active always-on PDU sessions without user-plane resources, and for the cases o
and f those whose user-plane resources were active; for case zp the sessions to
switch. Not for control plane only sessions, other accesses, sessions that are not
usable here, in a non-allowed area (except for emergency services or high priority
access), nor in the excluded situations. -/
@[req "REQ-24501-5.5.1.3.2-059" "REQ-24501-5.5.1.3.2-060" "REQ-24501-5.5.1.3.2-061"
  "REQ-24501-5.5.1.3.2-062" "REQ-24501-5.5.1.3.2-063" "REQ-24501-5.5.1.3.2-064"
  "REQ-24501-5.5.1.3.2-065" "REQ-24501-5.5.1.3.2-066" "REQ-24501-5.5.1.3.2-068"
  "REQ-24501-5.5.1.3.2-131" "REQ-24501-5.5.1.3.2-132" "REQ-24501-5.5.1.3.2-133"
  "REQ-24501-5.5.1.3.2-134" "REQ-24501-5.5.1.3.2-135" "REQ-24501-5.5.1.3.2-136"
  "REQ-24501-5.5.1.3.2-211"]
def uplinkDataStatus (cfg : Config) : Option (List Nat) :=
  let ts := cfg.sit.triggers
  if uplinkExcluded cfg ts then none else
    let ids := (cfg.sit.pduSessions.filter (indicated cfg ts)).map (·.id) ++ (if ts.contains .zp then cfg.sit.switchSessions else [])
    if ids.isEmpty then none else some ids.eraseDups

/-- The PDU session status IE: in 5GMM-IDLE mode (a choice, or case m), or the
mapped PDU sessions after an inter-system change (a choice). -/
@[req "REQ-24501-5.5.1.3.2-069" "REQ-24501-5.5.1.3.2-070" "REQ-24501-5.5.1.3.2-071"
  "REQ-24501-5.5.1.3.2-077"]
def pduSessionStatusIe (cfg : Config) : Option Bytes :=
  let ts := cfg.sit.triggers
  if cfg.sit.idle && (cfg.sit.includePduSessionStatus || ts.contains .m) then some cfg.sit.pduSessionStatus
  else if cfg.sit.s1ToN1 && cfg.sit.singleRegistration && cfg.sit.includeMappedPduStatus then some cfg.sit.mappedPduStatus
  else none

/-- The Allowed PDU session status IE: included on a paging with access type
non-3GPP; the sessions that are allowed over 3GPP access and not blocked by the
3GPP PS data off status; as in clause 5.3.5.2 in a non-allowed area. -/
@[req "REQ-24501-5.5.1.3.2-072" "REQ-24501-5.5.1.3.2-073" "REQ-24501-5.5.1.3.2-074"
  "REQ-24501-5.5.1.3.2-075" "REQ-24501-5.5.1.3.2-120" "REQ-24501-5.5.1.3.2-153"
  "REQ-24501-5.5.1.3.2-156" "REQ-24501-8.2.6.13-001"]
def allowedPduSessionStatus (cfg : Config) : Option (List Nat) :=
  let ts := cfg.sit.triggers
  if !cfg.sit.pagedNon3gpp || musimOrUnavail cfg ts then none
  else if cfg.sit.nonAllowedArea then some cfg.sit.allowedStatusNonAllowedArea
  else some ((cfg.sit.allowedSessions.filter fun p => p.allowedOver3gpp && !(p.psDataOff && !p.usedForExemptService)).map (·.id))
where
  musimOrUnavail (cfg : Config) (ts : List Trigger) : Bool :=
    cfg.sit.musimRelease || musimReleaseRequested cfg || unavailabilityWithoutStart cfg ts

/-- The request that the update starts with, with the flags of `UpdCore.Req`:
`forcesAttempting` for the triggers c, g, n and v; `emergencyPdu` and
`esFallback` for the upper layer requests of the cases k and zl; `afterS1ToN1`
for the inter-system change; `followOn` when the request carries "Follow-on
request pending" or the Uplink data status IE (cases m and n of clause
5.5.1.3.7: computed by `followOnIndicator` and `uplinkDataStatus`);
`t3511Stoppable` when the request has no MICO indication and no Extended DRX IE
and the only reason is case b (periodic), f (recovery), o (fallback) or s. -/
@[req "REQ-24501-5.5.1.3.2-001"]
def Config.toReq (cfg : Config) (followOn : Bool) : Option Req :=
  let ts := cfg.sit.triggers
  if ts.isEmpty then none else
    let ul := ts.contains .k || ts.contains .zl
    some { periodic := onlyB ts
           emergencyPdu := ul && cfg.sit.emergencyPduRequest
           esFallback := ul && cfg.sit.esFallbackRequest
           followOnPending := followOnIndicator cfg
           taiNotInList := ts.contains .a
           forcesAttempting := ts.contains .c || ts.contains .g || ts.contains .n || ts.contains .v
           afterS1ToN1 := cfg.sit.s1ToN1
           followOn := followOn || followOnIndicator cfg || (uplinkDataStatus cfg).isSome
           accessCategory := cfg.sit.accessCategory
           t3511Stoppable :=
             !(cfg.base.micoSupported && cfg.base.requestMico) && cfg.base.extendedDrx.isNone
               && (ts == [.b] || ts == [.f] || ts == [.o] || ts == [.s]) }

/-! ## The requested NSSAI -/

/-- Cases for which the REGISTRATION REQUEST of a UE in NB-N1 mode may include the
Requested NSSAI IE. -/
def nbN1NssaiCases : List Trigger := [.a, .c, .e, .i, .s, .t, .w, .x]

/-- The S-NSSAIs applicable in the current PLMN or SNPN of each active PDU session and,
at an inter-system change from S1 mode to N1 mode in single-registration mode, of each
PDN connection to transfer. -/
def transferSnssais (s : Situation) : List Bytes :=
  (s.pduSessions.filter (·.active)).filterMap (·.snssai)
    ++ (if s.singleRegistration && s.s1ToN1 then s.pdnConnections.filterMap (·.snssai) else [])

/-- The HPLMN (mapped) S-NSSAIs of the same active PDU sessions and PDN connections. -/
def transferHplmnSnssais (s : Situation) : List Bytes :=
  (s.pduSessions.filter (·.active)).filterMap (·.hplmnSnssai)
    ++ (if s.singleRegistration && s.s1ToN1 then s.pdnConnections.filterMap (·.hplmnSnssai) else [])

/-- The requested NSSAI and the Network slicing indication IE: for "mobility
registration updating" (not for case b), not when registered for onboarding
services in SNPN, and in NB-N1 mode only for the cases a, c, e, i, s, t, w, x when
the UE needs to change slices or has entered a new registration area. The choice of
the sets and the filters are those of the initial registration
(`Reg.Request.requestedNssai`); in addition the S-NSSAIs of the active PDU sessions and
of the PDN connections to transfer are included, the default configured NSSAI is used
only when there are neither sets nor such sessions, and no S-NSSAI of the pending NSSAI
is included. -/
@[req "REQ-24501-5.5.1.3.2-081" "REQ-24501-5.5.1.3.2-082" "REQ-24501-5.5.1.3.2-083"
  "REQ-24501-5.5.1.3.2-084" "REQ-24501-5.5.1.3.2-085" "REQ-24501-5.5.1.3.2-086"
  "REQ-24501-5.5.1.3.2-087" "REQ-24501-5.5.1.3.2-088" "REQ-24501-5.5.1.3.2-089"
  "REQ-24501-5.5.1.3.2-090" "REQ-24501-5.5.1.3.2-091" "REQ-24501-5.5.1.3.2-092"
  "REQ-24501-5.5.1.3.2-093" "REQ-24501-5.5.1.3.2-094" "REQ-24501-5.5.1.3.2-095"
  "REQ-24501-5.5.1.3.2-096" "REQ-24501-5.5.1.3.2-097" "REQ-24501-5.5.1.3.2-098"
  "REQ-24501-5.5.1.3.2-099" "REQ-24501-5.5.1.3.2-100" "REQ-24501-5.5.1.3.2-101"
  "REQ-24501-5.5.1.3.2-102" "REQ-24501-5.5.1.3.2-103" "REQ-24501-5.5.1.3.2-104"
  "REQ-24501-5.5.1.3.2-105" "REQ-24501-5.5.1.3.2-106" "REQ-24501-5.5.1.3.2-107"
  "REQ-24501-5.5.1.3.2-108" "REQ-24501-5.5.1.3.2-109" "REQ-24501-5.5.1.3.2-110"
  "REQ-24501-5.5.1.3.2-111" "REQ-24501-5.5.1.3.2-112" "REQ-24501-5.5.1.3.2-113"
  "REQ-24501-5.5.1.3.2-114"]
def requestedNssaiUpd (cfg : Config) (ts : List Trigger) : Option (List Snssai) × Option Bool :=
  let n := cfg.base.nssai
  let sit := cfg.sit
  let nbOk := !cfg.base.nbN1Mode ||
    (ts.any nbN1NssaiCases.contains && (sit.sliceChange || sit.enteredNewRegistrationArea))
  if regType ts == .periodic || sit.registeredOnboarding || !nbOk then (none, none)
  else if !n.intended.isEmpty && n.intended.all n.pending.contains then (none, none)
  else
    let sess := transferSnssais sit
    let noSets := (n.allowed ++ n.partiallyAllowed ++ n.configured).isEmpty
    let noTransfer := sess.isEmpty && (transferHplmnSnssais sit).isEmpty
    -- The default configured NSSAI is used only without sets and without sessions
    let n' := { n with defaultConfigured := if noTransfer then n.defaultConfigured else [] }
    let r := Reg.Request.requestedNssai { cfg.base with nssai := n' } .initial
    let notPending (s : Snssai) : Bool := !n.pending.contains s.1
    let tag (l : List Bytes) : List Snssai := l.map fun x => (x, n.mapped x)
    let l := (((r.1.getD []) ++ tag sess).filter notPending).eraseDups.take Reg.Request.maxRequestedNssai
    let fromDefault := noSets && noTransfer && r.2.isSome
    if l.isEmpty then (none, none) else (some l, if fromDefault then r.2 else none)

/-- The Requested mapped NSSAI IE (HPLMN S-NSSAIs): for the slices for which the UE has
only HPLMN S-NSSAI(s) when it enters a visited PLMN or an EHPLMN whose PLMN code is not
derived from the IMSI, and, without S-NSSAI applicable in the current PLMN or SNPN, the
HPLMN S-NSSAIs of each PDN connection (inter-system change to a visited PLMN) or active
PDU session (N1 mode to N1 mode in a visited PLMN). The sum with the requested NSSAI is
at most eight. -/
@[req "REQ-24501-5.5.1.3.2-082" "REQ-24501-5.5.1.3.2-083" "REQ-24501-5.5.1.3.2-084"
  "REQ-24501-5.5.1.3.2-094" "REQ-24501-5.5.1.3.2-095" "REQ-24501-5.5.1.3.2-096"
  "REQ-24501-8.2.6.28-001"]
def requestedMappedNssaiUpd (cfg : Config) (ts : List Trigger) : Option (List Bytes) :=
  let sit := cfg.sit
  let n := cfg.base.nssai
  let nbOk := !cfg.base.nbN1Mode ||
    (ts.any nbN1NssaiCases.contains && (sit.sliceChange || sit.enteredNewRegistrationArea))
  if regType ts == .periodic || sit.registeredOnboarding || !nbOk then none
  else if !n.intended.isEmpty && n.intended.all n.pending.contains then none
  else
    let own := if sit.enteringPlmnWithHplmnOnly then sit.hplmnOnlySnssais else []
    let viaSessions := if sit.noApplicableSnssai && sit.visitedPlmn then transferHplmnSnssais sit else []
    let room := Reg.Request.maxRequestedNssai - ((requestedNssaiUpd cfg ts).1.getD []).length
    let l := ((own ++ viaSessions).filter fun x => !n.pending.contains x).eraseDups.take room
    if l.isEmpty then none else some l

/-! ## The REGISTRATION REQUEST -/

/-- How the NAS message container IE is sent (clause 4.4.6). -/
inductive NasContainer where
  /-- Not included. -/
  | absent
  /-- Included, with the current 5G NAS security context. -/
  | included
  /-- Included, ciphered with the mapped 5G NAS security context (after an
  inter-system change in 5GMM-CONNECTED mode). -/
  | ciphered
  deriving DecidableEq, Repr

/-- The NAS message container IE: not included when the UE does not need to send
non-cleartext IEs, and, without a valid 5G NAS security context, not included (the
entire message is then in the SECURITY MODE COMPLETE message); after an
inter-system change in 5GMM-CONNECTED mode with non-cleartext IEs it is ciphered
with the mapped context. -/
@[req "REQ-24501-5.5.1.3.2-157" "REQ-24501-5.5.1.3.2-162" "REQ-24501-5.5.1.3.2-163"
  "REQ-24501-5.5.1.3.2-164" "REQ-24501-5.5.1.3.2-165" "REQ-24501-5.5.1.3.2-166"
  "REQ-24501-5.5.1.3.2-167"]
def nasContainer (cfg : Config) (u : UeMm) : NasContainer :=
  let ctx := (u.acc cfg.base.access).store.current.isSome
  if !cfg.base.needsNonCleartextIes then .absent
  else if cfg.sit.s1ToN1 && cfg.sit.s1ToN1Connected then .ciphered
  else if ctx then .included else .absent

/-- The NAS message container IE of the SECURITY MODE COMPLETE message: the entire
REGISTRATION REQUEST (`request` is its encoding) when no valid 5G NAS security
context exists. -/
@[req "REQ-24501-5.5.1.3.2-157" "REQ-24501-5.5.1.3.2-158"]
def smCompleteContainer (cfg : Config) (u : UeMm) (request : Bytes) : Option Bytes :=
  Reg.Request.smCompleteContainer cfg.base u request

/-- The unavailability information IE: for case zm1 if the network indicated
support of the unavailability period; with the type "unavailability due to
discontinuous coverage" when applicable. -/
structure UnavailabilityInfo where
  startIncluded : Bool
  discontinuousCoverage : Bool
  deriving DecidableEq, Repr

/-- The UE request type IE: "NAS signalling connection release". -/
structure UeRequestType where
  release : Bool
  deriving DecidableEq, Repr

/-- The IEs of the REGISTRATION REQUEST for mobility and periodic registration
update. `none` means that the IE is not included. The IEs shared with clause
5.5.1.2.2 have the types of `Reg.Request`. -/
structure UpdateRequest where
  registrationType : RegType
  /-- Follow-on request indicator: `true` is "follow-on request pending". -/
  followOnRequest : Bool
  mobileIdentity : MobileIdentity
  nid : Option Bytes
  additionalGuti : Option Bytes
  ueStatus : Option Bool
  epsNasMessageContainer : Option Bytes
  epsBearerContextStatus : Option Bytes
  lastVisitedTai : Option Bytes
  updateType : Option UpdateTypeIe
  micoIndication : Option MicoIndication
  t3324 : Option Bytes
  requestedT3512 : Option Bytes
  requestedDrxParameters : Option Bytes
  requestedNbN1DrxParameters : Option Bytes
  requestedExtendedDrxParameters : Option Bytes
  ladnIndication : Option (List Bytes)
  uplinkDataStatus : Option (List Nat)
  pduSessionStatus : Option Bytes
  allowedPduSessionStatus : Option (List Nat)
  requestedNssai : Option (List Snssai)
  /-- The Requested mapped NSSAI IE: HPLMN S-NSSAIs. -/
  requestedMappedNssai : Option (List Bytes)
  defaultConfiguredNssaiIndication : Option Bool
  mmCapability : Capability
  s1UeNetworkCapability : Option S1UeNetworkCapability
  mobileStationClassmark2 : Option Bytes
  supportedCodecs : Option Bytes
  ueRadioCapabilityId : Option Bytes
  uePolicyContainer : Option Bytes
  nasMessageContainer : NasContainer
  cipherKeyRequested : Option Bool
  requestedWusAssistance : Option Bytes
  requestedPeipsAssistance : Option Bytes
  requestedLpWuspsAssistance : Option Bytes
  serviceLevelAaContainer : Option ServiceLevelAa
  uePlmnWithDisasterCondition : Option Bytes
  unavailabilityInformation : Option UnavailabilityInfo
  ueRequestType : Option UeRequestType
  pagingRestriction : Option Bytes
  /-- Non-3GPP path switching information IE: the NSONR bit. -/
  non3gppPathSwitching : Option Bool
  deriving DecidableEq, Repr

/-- The Additional information requested IE (CipherKey bit): not for case b; for case
z always; for case a and case b when the keys are not applicable in the current TAI or
expire before T3512 (a choice, "should"). -/
@[req "REQ-24501-5.5.1.3.2-141" "REQ-24501-5.5.1.3.2-142" "REQ-24501-5.5.1.3.2-143"
  "REQ-24501-5.5.1.3.2-144"]
def cipherKeyRequestedUpd (cfg : Config) (ts : List Trigger) : Option Bool :=
  if !cfg.base.supportsCipheredBroadcast then none
  else if ts.contains .z then some true
  else if onlyB ts then
    (if cfg.sit.keysExpireBeforeT3512 && cfg.sit.requestKeysCaseB then some true else none)
  else if (cfg.base.needsNewCipherKeys && !ts.contains .z)
      || (ts.contains .a && cfg.sit.keysNotApplicableInTai && cfg.sit.requestKeysCaseA) then some true
  else none

/-- The UE radio capability ID: for cases a and x and after an inter-system change in
single-registration mode, the network-assigned one, or the manufacturer-assigned
one if none is network-assigned; for case n the applicable one for the new
configuration. Only if RACS is supported and not in NB-N1 mode. -/
@[req "REQ-24501-5.5.1.3.2-017" "REQ-24501-5.5.1.3.2-128" "REQ-24501-5.5.1.3.2-138"
  "REQ-24501-5.5.1.3.2-139" "REQ-24501-5.5.1.3.2-140"]
def radioCapabilityId (cfg : Config) (ts : List Trigger) (cap : Capability) : Option Bytes :=
  if !cap.racs then none
  else if ts.contains .n then cfg.sit.newRadioCapabilityId
  else if ts.contains .a || ts.contains .x || (cfg.sit.singleRegistration && cfg.sit.s1ToN1) then
    (match cfg.base.networkAssignedRadioCapId with | some x => some x | none => cfg.base.manufacturerRadioCapId)
  else none

/-- The unavailability information (case zm1). -/
@[req "REQ-24501-5.5.1.3.2-119" "REQ-24501-5.5.1.3.2-120" "REQ-24501-5.5.1.3.2-121"]
def unavailabilityIe (cfg : Config) (ts : List Trigger) : Option UnavailabilityInfo :=
  if ts.contains .zm1 && cfg.sit.networkSupportsUnavailability then
    some ⟨cfg.sit.unavailabilityStartIncluded, cfg.sit.unavailabilityDiscontinuousCoverage⟩
  else none

/-- The REGISTRATION REQUEST of clause 5.5.1.3.2. -/
@[req "REQ-24501-5.5.1.3.2-036" "REQ-24501-5.5.1.3.2-048" "REQ-24501-5.5.1.3.2-049"
  "REQ-24501-5.5.1.3.2-050" "REQ-24501-5.5.1.3.2-051" "REQ-24501-5.5.1.3.2-052"
  "REQ-24501-5.5.1.3.2-053" "REQ-24501-5.5.1.3.2-054" "REQ-24501-5.5.1.3.2-055"
  "REQ-24501-5.5.1.3.2-056" "REQ-24501-5.5.1.3.2-057" "REQ-24501-5.5.1.3.2-058"
  "REQ-24501-5.5.1.3.2-076" "REQ-24501-5.5.1.3.2-078" "REQ-24501-5.5.1.3.2-079"
  "REQ-24501-5.5.1.3.2-080" "REQ-24501-5.5.1.3.2-027" "REQ-24501-5.5.1.3.2-028"
  "REQ-24501-5.5.1.3.2-146" "REQ-24501-5.5.1.3.2-148" "REQ-24501-5.5.1.3.2-150"
  "REQ-24501-5.5.1.3.2-152" "REQ-24501-5.5.1.3.2-154" "REQ-24501-5.5.1.3.2-155"
  "REQ-24501-5.5.1.3.2-175" "REQ-24501-5.5.1.3.2-176" "REQ-24501-5.5.1.3.2-177"
  "REQ-24501-5.5.1.3.2-208" "REQ-24501-5.5.1.3.2-212" "REQ-24501-5.5.1.3.2-018"
  "REQ-24501-5.5.1.3.2-019" "REQ-24501-5.5.1.3.2-020" "REQ-24501-5.5.1.3.2-170"
  "REQ-24501-5.5.1.3.2-171" "REQ-24501-8.2.6.16-001" "REQ-24501-8.2.6.23-001"
  "REQ-24501-8.2.6.34-001" "REQ-24501-8.2.6.41-001"]
def requestOf (cfg : Config) (u : UeMm) : UpdateRequest :=
  let ts := cfg.sit.triggers
  let sel := selectIdentityUpd cfg u
  let cap := capabilityUpd cfg ts
  let ns := requestedNssaiUpd cfg ts
  let b := cfg.base
  let s := cfg.sit
  let nb := onlyB ts
  let s1n1 := s.singleRegistration && s.s1ToN1
  let rel := releaseRequested cfg
  { registrationType := regType ts
    followOnRequest := followOnIndicator cfg
    mobileIdentity := sel.identity
    nid := sel.nid
    additionalGuti := sel.additionalGuti
    ueStatus := if s1n1 then some true else none
    epsNasMessageContainer :=
      if s1n1 && s.idle && ((s.interworkingWithoutN26NotSupported) || (s.interworkingWithN26Supported && s.includeTauWhenN26)) then some s.tauRequest else none
    epsBearerContextStatus := if s1n1 then s.localDeactivatedEpsBearers else none
    lastVisitedTai := (u.acc b.access).lastVisitedTai
    updateType := updateTypeIe cfg
    micoIndication := if b.micoSupported && b.requestMico then some ⟨b.supportsSprt⟩ else none
    t3324 := b.activeTime
    requestedT3512 := if b.activeTime.isSome then b.requestT3512 else none
    requestedDrxParameters := if nb then none else b.drx
    requestedNbN1DrxParameters := if b.nbN1Mode && !nb then b.nbN1Drx else none
    requestedExtendedDrxParameters := b.extendedDrx
    ladnIndication := if nb then none else b.ladn
    uplinkDataStatus := uplinkDataStatus cfg
    pduSessionStatus := pduSessionStatusIe cfg
    allowedPduSessionStatus := allowedPduSessionStatus cfg
    requestedNssai := ns.1
    requestedMappedNssai := requestedMappedNssaiUpd cfg ts
    defaultConfiguredNssaiIndication := ns.2
    mmCapability := cap
    s1UeNetworkCapability := s1NetworkCapability cfg ts
    mobileStationClassmark2 := if cap.srvccNgranUtran then some b.classmark2 else none
    supportedCodecs := if cap.srvccNgranUtran then some b.supportedCodecs else none
    ueRadioCapabilityId := radioCapabilityId cfg ts cap
    uePolicyContainer := if s1n1 && (b.hasPolicySections || b.needsPolicyContainer) then some b.policyContainer else none
    nasMessageContainer := nasContainer cfg u
    cipherKeyRequested := cipherKeyRequestedUpd cfg ts
    requestedWusAssistance := if cap.wusa && !s.activeEmergencyPdu then b.wusPaging else none
    requestedPeipsAssistance := if cap.nrPssi then b.peipsPaging else none
    requestedLpWuspsAssistance := if cap.lpWuspsaiSi then b.lpWuspsPaging else none
    serviceLevelAaContainer := if ts.contains .zf && cap.uas then some ⟨b.caaLevelUavId, b.ussAddress, b.aaPayload⟩ else none
    uePlmnWithDisasterCondition :=
      if ts.contains .zg then Reg.Request.disasterIe b sel .disasterRoaming else none
    unavailabilityInformation := unavailabilityIe cfg ts
    ueRequestType := if rel then some ⟨true⟩ else none
    pagingRestriction :=
      if s.musimRelease && s.networkSupportsRelease && s.networkSupportsPagingRestriction && !ts.contains .zi
      then s.pagingRestrictionPreference else none
    non3gppPathSwitching := if ts.contains .zp && s.keepOldNon3gppResources then some true else none }

/-- The `Upd.Hooks.request` hook: `enc` is the encoding of the message (clause 8.2.6,
given by the message layer). The timers are started and stopped by `Upd.send`. -/
@[req "REQ-24501-5.5.1.3.2-001"]
def hook (cfg : Config) (enc : UpdateRequest → Bytes) (u : UeMm) (_ : Req) :
    Bytes × UeMm × List (TimerCmd UeTimer) :=
  (enc (requestOf cfg u), u, [])

/-- The `Upd.Hooks.identity` hook: the 5GS mobile identity IE of the encoded
REGISTRATION REQUEST. `dec` decodes the message (clause 8.2.6), `encId` encodes the
5GS mobile identity IE (clause 9.11.3.4). Bytes that do not decode are returned
unchanged. -/
@[req "REQ-24501-5.5.1.3.2-037"]
def identityHook (dec : Bytes → Option UpdateRequest) (encId : MobileIdentity → Bytes)
    (b : Bytes) : Bytes :=
  match dec b with
  | some r => encId r.mobileIdentity
  | none => b

/-- The hooks of `Upd.Config`: the request and identity hooks of this module and the
handling of the REGISTRATION ACCEPT and REJECT given by other modules. -/
def hooks (cfg : Config) (enc : UpdateRequest → Bytes) (dec : Bytes → Option UpdateRequest)
    (encId : MobileIdentity → Bytes) (accept : UeMm → Reg.AcceptView → Bytes → UeMm)
    (reject : UeMm → Nat → Bytes → UeMm × Reg.RejectOutcome) : Hooks :=
  { request := hook cfg enc, accept := accept, reject := reject, identity := identityHook dec encId }

end FiveGLean.TS24501.MM.Upd.Request
