/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.RegCore

/-!
# TS 24.501 clause 5.5.1.2.4: initial registration accepted by the network

This module formalizes both sides of the REGISTRATION ACCEPT of an initial
registration.

* The REGISTRATION ACCEPT message is a record `RegistrationAccept` of the
  information elements used by the clause. IEs whose content is defined by
  other clauses (clause 9.11, TS 23.003, TS 23.122, annex C) are abstract octet
  strings (`Bytes`); timer values are decoded GPRS timer values (`Gt`).
* The AMF side: `build` constructs the message from an AMF configuration and
  subscription record (`AmfConfig`) and the facts of the received request
  (`ReqFacts`). Each "the AMF shall include/set" rule is a function of its own
  (`taiListIe`, `micoIe`, `ladnDnns`, `nssaiIes`, `networkFeatures`, ...). The
  AMF's choices ("may", "should") are fields of `AmfConfig`. The AMF's timer
  T3550 and the effect of REGISTRATION COMPLETE are `startsT3550` and
  `amfOnComplete`.
* The UE side: `ueHandle` maps the UE's configuration (`UeConfig`), its 5GMM
  context and the message to the new context and to a list of actions
  (`UeAction`). The context part (`ueState`) stores the 5G-GUTI, the TAI list,
  the lists of equivalent PLMNs or SNPNs, resets the counters, sets the 5GMM
  state and the 5GS update status; the parts of the UE's state that `UeMm` does
  not hold (NSSAI storage, timers other than the ones of the registration
  procedure core, SOR, CAG information list, ...) and the behaviour that other
  clauses define (5.3.5, 4.6.2.2, 23.122 annex C, 5.5.1.3, ...) are output as
  `UeAction`s whose docstrings say where they are defined.
* `view` computes the `Reg.AcceptView` that `Reg.ueHandle` needs (T3502 in ticks,
  whether a REGISTRATION COMPLETE is needed) and `hook` is a `Reg.Hooks.accept`.

Theorems: `MM/RegAcceptProofs.lean`. Tests: `MM/RegAcceptTests.lean`.
-/

namespace FiveGLean.TS24501.MM.Reg.Accept

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.MM

/-! ## Information elements -/

/-- A decoded timer value (GPRS timer 2 or 3): a number of ticks, or
"deactivated". The codecs are with the IE definitions of clause 9.11. -/
inductive Gt where
  | ticks (n : Nat)
  | deactivated
  deriving DecidableEq, Repr

/-- The timer is zero or deactivated. -/
def Gt.zeroOrDeactivated : Gt → Bool
  | .ticks 0 => true
  | .ticks _ => false
  | .deactivated => true

/-- The number of ticks of a timer value, `none` if deactivated. -/
def Gt.toTicks : Gt → Option Nat
  | .ticks n => some n
  | .deactivated => none

/-- The access type(s) of the 5GS registration result value. -/
inductive RegAccessResult where
  | threeGpp
  | nonThreeGpp
  | both
  deriving DecidableEq, Repr

/-- The disaster roaming registration result value. -/
inductive DisasterResult where
  | noAdditionalInformation
  | acceptedAsNormalRegistration
  deriving DecidableEq, Repr

/-- The 5GS registration result IE (clause 9.11.3.6). -/
structure RegistrationResult where
  access : RegAccessResult
  smsAllowed : Bool := false
  nssaaToBePerformed : Bool := false
  emergencyRegistered : Bool := false
  disaster : Option DisasterResult := none
  deriving DecidableEq, Repr

/-- The EMF field of the 5GS network feature support IE. -/
inductive EmfValue where
  | notSupported
  | nrAndEutra
  | nrOnly
  | eutraOnly
  deriving DecidableEq, Repr

/-- The RestrictEC field of the 5GS network feature support IE. -/
inductive RestrictEc where
  | unrestricted
  | ceModeB
  | bothCeModes
  | enhancedCoverage
  deriving DecidableEq, Repr

/-- The 5GS network feature support IE (clause 9.11.3.5), the fields used by
the clause. `iwkN26` is true for "interworking without N26 interface supported". -/
structure NetworkFeatureSupport where
  imsVoPs : Bool := false
  emc : Nat := 0
  emf : EmfValue := .notSupported
  iwkN26 : Bool := false
  mpsi : Bool := false
  mcsi : Bool := false
  atsss : Bool := false
  lcs : Bool := false
  lcsUpp : Bool := false
  supl : Bool := false
  mlcsup : Bool := false
  ef5l : Bool := false
  cpCiot : Bool := false
  naps : Bool := false
  n1Release : Bool := false
  pagingIndication : Bool := false
  rejectPaging : Bool := false
  pagingRestriction : Bool := false
  ranging : Bool := false
  unPer : Bool := false
  restrictEc : RestrictEc := .unrestricted
  deriving DecidableEq, Repr

/-- The MICO indication IE. -/
structure MicoIndication where
  allPlmnRegistrationArea : Bool := false
  strictlyPeriodic : Bool := false
  deriving DecidableEq, Repr

/-- The rejection causes of a rejected S-NSSAI (clause 9.11.3.46A). -/
inductive RejCause where
  /-- S-NSSAI not available in the current PLMN or SNPN. -/
  | currentPlmn
  /-- S-NSSAI not available in the current registration area. -/
  | currentRegistrationArea
  /-- S-NSSAI not available due to failed or revoked NSSAA. -/
  | nssaaFailed
  /-- S-NSSAI not available due to maximum number of UEs reached. -/
  | maxUes
  deriving DecidableEq, Repr

/-- An S-NSSAI of a rejected NSSAI, with its cause and (for the maximum number
of UEs) the back-off timer value. -/
structure RejectedSnssai where
  snssai : Bytes
  cause : RejCause
  backoff : Option Gt := none
  deriving DecidableEq, Repr

/-- A LADN: its DNN and its service area (a list of TAIs). -/
structure LadnEntry where
  dnn : Bytes
  serviceArea : List Bytes
  deriving DecidableEq, Repr

/-- The extended LADN information: LADN DNN, S-NSSAI and service area. -/
structure ExtLadnEntry where
  dnn : Bytes
  snssai : Bytes
  serviceArea : List Bytes
  deriving DecidableEq, Repr

/-- An entry of the CAG information list: the PLMN, the "only via CAG cells"
indication and the allowed CAG list. -/
structure CagEntry where
  plmn : Bytes
  onlyViaCag : Bool
  allowedCagIds : List Bytes
  deriving DecidableEq, Repr

/-- The Registration accept type 6 IE container (clause 9.11.3.9B). -/
structure Type6Container where
  partiallyRejectedNssai : Option (List Bytes) := none
  partiallyAllowedNssai : Option (List Bytes) := none
  snssaiLocationValidity : Option Bytes := none
  extendedLadn : Option (List ExtLadnEntry) := none
  deriving DecidableEq, Repr

/-- The SOR list type. -/
inductive SorListType where
  | plmnIdAndAct
  | securedPacket
  deriving DecidableEq, Repr

/-- The SOR transparent container IE (the fields used by the clause). The
integrity check and the SOR counter check (TS 33.501) are inputs of the UE
(`UeConfig.sorIntegrityOk`, `UeConfig.sorCounterOk`). -/
structure SorContainer where
  listType : SorListType
  /-- A list of preferred PLMN/access technology combinations is provided. -/
  listProvided : Bool := true
  counter : Nat := 0
  payload : Bytes := []
  snpnSi : Option Bytes := none
  snpnSiLs : Option Bytes := none
  /-- An acknowledgement is requested in the SOR transparent container IE. -/
  ackRequested : Bool := false
  cmci : Option Bytes := none
  storeCmciInMe : Bool := false
  deriving DecidableEq, Repr

/-- The Service-level-AA container IE: the pending indication and a response. -/
structure ServiceLevelAa where
  pending : Bool := false
  response : Option Bytes := none
  deriving DecidableEq, Repr

/-- The Unavailability configuration IE. -/
structure UnavailabilityConfig where
  duration : Option Nat := none
  start : Option Nat := none
  deriving DecidableEq, Repr

/-- The Feature authorization indication IE. -/
structure FeatureAuthorization where
  mbsrai : Option Bool := none
  hpase : Bool := false
  deriving DecidableEq, Repr

/-- The Access technology utilization control IE: the restricted access
technologies and whether it applies to the current PLMN and its equivalent
PLMNs. -/
structure AtuControl where
  restrictedRats : List Nat
  currentAndEquivalent : Bool := false
  deriving DecidableEq, Repr

/-- The CAG information list IE or the Extended CAG information list IE. -/
structure CagInfo where
  extended : Bool
  entries : List CagEntry
  deriving DecidableEq, Repr

/-- The NSSAI inclusion mode IE. -/
inductive InclusionMode where
  | a | b | c | d
  deriving DecidableEq, Repr

/-- The REGISTRATION ACCEPT message (clause 8.2.7): the IEs used by clause
5.5.1.2.4. Absent IEs are `none`. Rejected NSSAI is carried in `rejectedNssai`
or, when the UE supports extended rejected NSSAI, in `extendedRejectedNssai`. -/
structure RegistrationAccept where
  registrationResult : RegistrationResult
  guti : Option Bytes := none
  equivalentPlmns : Option (List Bytes) := none
  equivalentSnpns : Option (List Bytes) := none
  taiList : Option (List Bytes) := none
  serviceAreaList : Option Bytes := none
  allowedNssai : Option (List Bytes) := none
  rejectedNssai : Option (List RejectedSnssai) := none
  extendedRejectedNssai : Option (List RejectedSnssai) := none
  configuredNssai : Option (List Bytes) := none
  pendingNssai : Option (List Bytes) := none
  alternativeNssai : Option (List (Bytes × Bytes)) := none
  nssrgInformation : Option Bytes := none
  snssaiTimeValidity : Option Bytes := none
  onDemandNssai : Option Bytes := none
  nsagInformation : Option Bytes := none
  type6 : Option Type6Container := none
  /-- Some = the Network slicing indication IE, with the value of the network
  slicing subscription change indication (true = changed). -/
  networkSlicingSubscriptionChanged : Option Bool := none
  nssaiInclusionMode : Option InclusionMode := none
  networkFeatureSupport : Option NetworkFeatureSupport := none
  t3502 : Option Gt := none
  t3512 : Option Gt := none
  t3324 : Option Gt := none
  t3447 : Option Gt := none
  t3448 : Option Gt := none
  nonThreeGppDeregistrationTimer : Option Gt := none
  micoIndication : Option MicoIndication := none
  ladnInformation : Option (List LadnEntry) := none
  sorTransparentContainer : Option SorContainer := none
  cagInformation : Option CagInfo := none
  operatorDefinedAccessCategories : Option (List Bytes) := none
  extendedEmergencyNumberList : Option Bytes := none
  negotiatedDrx : Option Bytes := none
  negotiatedNbN1Drx : Option Bytes := none
  negotiatedExtendedDrx : Option Bytes := none
  negotiatedWusAssistance : Option Bytes := none
  negotiatedPeipsAssistance : Option Bytes := none
  negotiatedLpWuspsAssistance : Option Bytes := none
  /-- LP-WUS status: `some true` = "LP-WUS disabled". -/
  lpWusStatus : Option Bool := none
  ueRadioCapabilityId : Option Bytes := none
  ueRadioCapabilityIdDeletion : Bool := false
  truncated5gStmsiConfiguration : Option Bytes := none
  serviceLevelAa : Option ServiceLevelAa := none
  listOfPlmnsDisaster : Option (List Bytes) := none
  disasterRoamingWaitRange : Option Bytes := none
  disasterReturnWaitRange : Option Bytes := none
  forbiddenTaisRoaming : Option (List Bytes) := none
  forbiddenTaisRegional : Option (List Bytes) := none
  /-- RAN timing synchronization IE: `some true` = "Reconnection requested". -/
  ranTimingSynchronization : Option Bool := none
  discontinuousCoverageMaxTimeOffset : Option Nat := none
  unavailabilityConfiguration : Option UnavailabilityConfig := none
  featureAuthorization : Option FeatureAuthorization := none
  accessTechnologyUtilizationControl : Option AtuControl := none
  cipheringKeyData : Option Bytes := none
  deriving DecidableEq, Repr

/-! ## The AMF side -/

/-- The bits of the 5GMM capability IE (and other capability indications of the
request) that clause 5.5.1.2.4 refers to. -/
structure Caps where
  esi : Bool := false
  cag : Bool := false
  extendedCag : Bool := false
  rcmap : Bool := false
  rcman : Bool := false
  racs : Bool := false
  erNssai : Bool := false
  nssrg : Bool := false
  nsag : Bool := false
  s1Mode : Bool := false
  cpCiot : Bool := false
  serviceGap : Bool := false
  nrPssi : Bool := false
  lpWuspsaiSi : Bool := false
  lwd : Bool := false
  unPer : Bool := false
  ladnDs : Bool := false
  sliceReplacement : Bool := false
  partialNssai : Bool := false
  nssaa : Bool := false
  sliceUsageControl : Bool := false
  timeValidity : Bool := false
  locationValidity : Bool := false
  ranTiming : Bool := false
  /-- The UE supports MINT, MINT-EPS or both. -/
  mint : Bool := false
  restrictEc : Bool := false
  n1Release : Bool := false
  pagingIndication : Bool := false
  rejectPaging : Bool := false
  pagingRestriction : Bool := false
  ranging : Bool := false
  accessTechUtilization : Bool := false
  discontinuousCoverage : Bool := false
  ef5l : Bool := false
  lcsUpp : Bool := false
  supl : Bool := false
  mlcsup : Bool := false
  wusAssistance : Bool := false
  /-- The UE supports operator policy for high priority access exemptions for
  service area restrictions. -/
  hpase : Bool := false
  deriving DecidableEq, Repr

/-- The facts of the REGISTRATION REQUEST (and its N2 context) that determine
the REGISTRATION ACCEPT. `kind` is the 5GS registration type. -/
structure ReqFacts where
  access : Access
  kind : Kind
  caps : Caps := {}
  /-- The UE is in NB-N1 mode / the request is over satellite NG-RAN. -/
  nbN1Mode : Bool := false
  satellite : Bool := false
  requestedNssai : Option (List Bytes) := none
  /-- The Requested T3512 value IE, in ticks. -/
  requestedT3512 : Option Nat := none
  requestedActiveTime : Option Gt := none
  micoRequested : Option MicoIndication := none
  requestedDrx : Option Bytes := none
  requestedNbN1Drx : Option Bytes := none
  requestedExtendedDrx : Option Bytes := none
  requestedWus : Option Bytes := none
  requestedPeips : Option Bytes := none
  requestedLpWusps : Option Bytes := none
  /-- The LADN indication IE: the requested LADN DNNs (empty = IE without DNNs). -/
  ladnIndication : Option (List Bytes) := none
  /-- The Network slicing indication IE: "Requested NSSAI created from default
  configured NSSAI". -/
  defaultConfiguredIndication : Bool := false
  followOnPending : Bool := false
  /-- The SMS requested bit of the 5GS update type IE (`none`: IE absent). -/
  smsRequested : Option Bool := none
  /-- The UE requests "control plane CIoT 5GS optimization" in the 5GS update type. -/
  cpCiotRequested : Bool := false
  mobileIab : Bool := false
  hasCaaUavId : Bool := false
  requestsCipheringKeys : Bool := false
  deriving DecidableEq, Repr

/-- The S-NSSAI related decisions and subscription data of the AMF. -/
structure SliceCfg where
  allowedOfRequested : List Bytes := []
  subscribedAllowed : List Bytes := []
  /-- The AMF may include allowed subscribed S-NSSAIs. -/
  addSubscribed : Bool := false
  defaultSnssais : List Bytes := []
  /-- Default S-NSSAIs subject to network slice admission control. -/
  nsac : List Bytes := []
  nssaaSubject : List Bytes := []
  nssaaSucceeded : List Bytes := []
  /-- The AMF's selection of S-NSSAIs sharing a common NSSRG value (identity if
  the subscription has no NSSRG information). -/
  nssrgSelect : List Bytes → List Bytes := id
  /-- The S-NSSAIs of the list are associated with at least one common NSSRG value
  (true if the subscription has no NSSRG information). A selection that fails this
  check is not sent. -/
  nssrgCommon : List Bytes → Bool := fun _ => true
  rejected : List RejectedSnssai := []
  /-- S-NSSAIs associated with multiple mapped S-NSSAIs of which only some are
  allowed. -/
  partiallyMapped : List Bytes := []
  partiallyRejected : List Bytes := []
  partiallyAllowed : List Bytes := []
  previousPending : List Bytes := []
  /-- S-NSSAIs of the requested NSSAI of the other access subject to NSSAA. -/
  otherAccessPending : List Bytes := []
  /-- S-NSSAIs of the requested NSSAI for which the maximum number of UEs is
  reached, with the AMF's back-off timer value. -/
  maxUesReached : List (Bytes × Option Gt) := []
  /-- The network includes these S-NSSAIs (maximum number of UEs reached) in the
  rejected NSSAI also when the UE does not support extended rejected NSSAI
  ("should"). -/
  rejectMaxUesWithoutExtension : Bool := true
  hasNewConfigured : Bool := false
  configured : List Bytes := []
  /-- Configured NSSAI without the NSSRG requirement, for UEs not supporting
  NSSRG. -/
  configuredWithoutNssrg : List Bytes := []
  includeConfiguredOnTrigger : Bool := false
  /-- The requested NSSAI contains an S-NSSAI not valid in the serving network, or
  with incorrect mapped S-NSSAI(s), or the S-NSSAIs have no common NSSRG. -/
  requestedInvalid : Bool := false
  hasNssrg : Bool := false
  nssrgUpdate : Option Bytes := none
  /-- The current NSSRG information, sent with a new configured NSSAI. -/
  nssrgCurrent : Bytes := []
  timeValidityUpdate : Option Bytes := none
  /-- The current S-NSSAI time validity information, sent when a requested S-NSSAI
  will become available again. -/
  timeValidityCurrent : Bytes := []
  locationValidityUpdate : Option Bytes := none
  /-- S-NSSAIs that are not available now but will be (time validity). -/
  timeUnavailable : List Bytes := []
  /-- S-NSSAIs that will not become available again (time validity). -/
  neverAvailable : List Bytes := []
  nsag : Option Bytes := none
  onDemand : Option Bytes := none
  alternative : List (Bytes × Bytes) := []
  replacedAvailable : List Bytes := []
  replacedOutsideAos : List Bytes := []
  subscriptionChanged : Bool := false
  inclusionMode : Option InclusionMode := none

/-- The AMF's configuration, subscription data and decisions. -/
structure AmfConfig where
  /-- The AMF belongs to an SNPN (otherwise to a PLMN). -/
  isSnpn : Bool := false
  /-- Local regulations restrict the omission of the restriction checks for
  emergency registration. -/
  localRegulationRestricts : Bool := false
  /-- The maximum lengths of the capability IEs the AMF stores. -/
  maxLen5gmmCap : Nat := 13
  maxLenS1Cap : Nat := 13
  maxLenSecCap : Nat := 8
  candidateTais : List Bytes := []
  isNbN1Tai : Bytes → Bool := fun _ => false
  newGuti : Option Bytes := none
  includeEquivalents : Bool := true
  equivalentPlmns : List Bytes := []
  equivalentSnpns : List Bytes := []
  serviceAreaList : Option Bytes := none
  ladnConfigured : List LadnEntry := []
  subscribedDnns : List Bytes := []
  subscribedWildcard : Bool := false
  extendedLadn : List ExtLadnEntry := []
  /-- The AMF provides the LADN service area of an extended LADN DNN as LADN
  information ("may"). -/
  provideLadnInfoForExtended : Bool := false
  wusAccepted : Bool := false
  wusPaging : Option Bytes := none
  peipsAccepted : Bool := false
  peipsAssistance : Option Bytes := none
  lpWuspsAccepted : Bool := false
  lpWuspsAssistance : Option Bytes := none
  lpWusDisabling : Bool := false
  lpWusDisable : Bool := false
  lpWusDisabledInContext : Bool := false
  unPerAccepted : Bool := false
  unavailabilityDuration : Option Nat := none
  unavailabilityStart : Option Nat := none
  discontinuousCoverageOffset : Option Nat := none
  cagUpdate : Option (List CagEntry) := none
  micoAccepted : Bool := false
  allPlmnRegistrationArea : Bool := false
  strictlyPeriodicAccepted : Bool := false
  activeTimeAccepted : Bool := false
  t3512Default : Gt := .ticks 0
  /-- The T3512 value from the requested value (and local policy, subscription,
  expected behaviour). -/
  t3512Policy : Option Nat → Gt := fun r => r.elim (.ticks 0) .ticks
  t3502 : Option Gt := none
  nonThreeGppDeregistrationTimer : Gt := .ticks 0
  cpCiotAccepted : Bool := false
  serviceGapTime : Option Gt := none
  congestionControlT3448 : Option Gt := none
  truncatedConfiguration : Option Bytes := none
  uuaaNeeded : Bool := false
  uuaaValidResult : Bool := false
  uuaaDuringRegistration : Bool := false
  listOfPlmnsDisaster : Option (List Bytes) := none
  disasterRoamingWaitRange : Option Bytes := none
  disasterReturnWaitRange : Option Bytes := none
  satelliteTais : List Bytes := []
  forbiddenForRoaming : Bytes → Bool := fun _ => false
  forbiddenRegional : Bytes → Bool := fun _ => false
  includeRanTimingReconnect : Bool := false
  mbsrAuthorized : Bool := false
  canOperateAsUe : Bool := false
  hpase : Bool := false
  slice : SliceCfg := {}
  features : NetworkFeatureSupport := {}
  /-- The AMF supports the N26 interface (for the IWK N26 bit). -/
  supportsN26 : Bool := true
  /-- The AMF supports interworking with EPS. -/
  interworkingEps : Bool := true
  t3550 : Nat := 6
  atuDecision : Option AtuControl := none
  operatorAccessCategories : Option (List Bytes) := none
  extendedEmergencyNumbers : Option Bytes := none
  sorContainer : Option SorContainer := none
  negotiatedDrx : Option Bytes := none
  negotiatedNbN1Drx : Option Bytes := none
  negotiatedExtendedDrx : Option Bytes := none
  eDrxAccepted : Bool := false
  ueRadioCapabilityId : Option Bytes := none
  ueRadioCapabilityIdDeletion : Bool := false
  cipheringKeyData : Option Bytes := none
  smsfConfirmed : Bool := false
  smsAllowedByNetwork : Bool := false
  ranTimingAllowed : Bool := false
  /-- The disaster condition applies and the UE may register for disaster
  roaming. -/
  disasterRoamingAllowed : Bool := false
  dlSignallingPending : Bool := false
  /-- The subscription only allows configuring SNPN subscription parameters in the
  PLMN via the user plane. -/
  onlyUserPlaneConfiguration : Bool := false
  v2xOrA2xOrProSeAuthorized : Bool := false
  /-- "Should": keep the connection for a UE authorized for V2X, A2X or 5G ProSe. -/
  keepConnectionForProSe : Bool := true
  /-- T3447 is running in the AMF. -/
  t3447Running : Bool := false
  /-- The UE is configured for high priority access in the selected PLMN. -/
  highPriorityAccess : Bool := false
  /-- LADN DNNs for which the UE is subscribed to multiple S-NSSAIs. -/
  multiSnssaiSubscribedLadn : List Bytes := []
  /-- The UE has a valid aerial UE subscription. -/
  aerialSubscriptionValid : Bool := false
  /-- The AMF decides to accept the UE for services other than UAS services. -/
  acceptWithoutUas : Bool := false
  /-- The SMSF selection was successful / the SMS activation via the SMSF failed
  (`smsfConfirmed`: it was confirmed). -/
  smsfSelectionOk : Bool := false
  smsfActivationFailed : Bool := false
  /-- A new 5G-GUTI was already allocated by the generic UE configuration update. -/
  gutiAllocatedByConfigUpdate : Bool := false
  /-- The S-NSSAI is available in the tracking area. -/
  taiSupportsSnssai : Bytes → Bytes → Bool := fun _ _ => true

/-- The AMF checks the mobility and access restrictions, regional restrictions,
subscription restrictions and CAG restrictions when processing the request: not
for an emergency registration, unless local regulations restrict this. -/
@[req "REQ-24501-5.5.1.2.4-001"]
def checksRestrictions (c : AmfConfig) (f : ReqFacts) : Bool :=
  !(f.kind = .emergency) || c.localRegulationRestricts

/-- The AMF stores all octets received of the 5GMM capability, S1 UE network
capability and UE security capability IEs, up to the maximum length of each IE. -/
@[req "REQ-24501-5.5.1.2.4-003" "REQ-24501-5.5.1.3.4-004"]
def storeCapabilityOctets (c : AmfConfig) (cap s1 sec : Bytes) : Bytes × Bytes × Bytes :=
  (cap.take c.maxLen5gmmCap, s1.take c.maxLenS1Cap, sec.take c.maxLenSecCap)

/-- The TAI list assigned as registration area: the candidate TAIs of one kind
only (NB-N1 mode or not, according to the UE's mode) in which all S-NSSAIs of the
allowed NSSAI (`allowed`) are available, and a single TAI for a request over
non-3GPP access. -/
@[req "REQ-24501-5.5.1.2.4-005" "REQ-24501-5.5.1.2.4-007" "REQ-24501-5.5.1.2.4-236"]
def assignTaiList (c : AmfConfig) (f : ReqFacts) (allowed : List Bytes) : List Bytes :=
  let l := c.candidateTais.filter fun t => c.isNbN1Tai t == f.nbN1Mode && allowed.all (c.taiSupportsSnssai t)
  match f.access with
  | .threeGpp => l
  | .nonThreeGpp => l.take 1

/-- The TAI list IE: included unless "all PLMN registration area allocated" is
indicated in the MICO indication IE. -/
@[req "REQ-24501-5.5.1.2.4-004" "REQ-24501-5.5.1.2.4-063"]
def taiListIe (c : AmfConfig) (f : ReqFacts) (allowed : List Bytes) (mico : Option MicoIndication) :
    Option (List Bytes) :=
  match mico with
  | some m => if m.allPlmnRegistrationArea then none else some (assignTaiList c f allowed)
  | none => some (assignTaiList c f allowed)

/-- The service area list IE ("may"; the content is a parameter). -/
def serviceAreaIe (c : AmfConfig) : Option Bytes := c.serviceAreaList

/-- The list of equivalent PLMNs ("may"): never in an SNPN. -/
@[req "REQ-24501-5.5.1.2.4-010" "REQ-24501-5.5.1.2.4-026" "REQ-24501-5.5.1.3.4-031"
  "REQ-24501-5.5.1.3.4-049"]
def equivalentPlmnsIe (c : AmfConfig) : Option (List Bytes) :=
  if c.isSnpn || !c.includeEquivalents then none else some c.equivalentPlmns

/-- The list of equivalent SNPNs: never in a PLMN, never for onboarding services
in SNPN, and in an SNPN only if the ESI bit of the 5GMM capability IE is set. -/
@[req "REQ-24501-5.5.1.2.4-016" "REQ-24501-5.5.1.2.4-017" "REQ-24501-5.5.1.2.4-018"
  "REQ-24501-8.2.7.52-001" "REQ-24501-5.5.1.3.4-038" "REQ-24501-5.5.1.3.4-039"
  "REQ-24501-5.5.1.3.4-040"]
def equivalentSnpnsIe (c : AmfConfig) (f : ReqFacts) : Option (List Bytes) :=
  if c.isSnpn && f.caps.esi && f.kind != .snpnOnboarding && c.includeEquivalents then
    some c.equivalentSnpns
  else none

/-- The LADN DNNs for the UE among the candidate LADNs `cands`: the requested LADN
DNNs that are in the UE subscribed DNN list (any requested DNN when the wildcard
DNN is subscribed) when the LADN service area intersects the registration area;
the candidate LADNs for the wildcard subscription when no DNN is requested; the
subscribed LADN DNNs otherwise (no wildcard, or none of the requested DNNs is
subscribed); without a LADN indication, the subscribed LADN DNNs except for the
wildcard DNN. Only entries whose service area intersects the registration area are
kept, and each carries only the part of its service area inside the registration area. -/
@[req "REQ-24501-5.5.1.2.4-028" "REQ-24501-5.5.1.2.4-029" "REQ-24501-5.5.1.2.4-030"
  "REQ-24501-5.5.1.2.4-031"]
def ladnDnnsOver (cands : List LadnEntry) (c : AmfConfig) (f : ReqFacts) (area : List Bytes) :
    List LadnEntry :=
  let inArea (e : LadnEntry) := e.serviceArea.any (· ∈ area)
  let subscribed := cands.filter fun e => e.dnn ∈ c.subscribedDnns && inArea e
  let determined := match f.ladnIndication with
  | none => subscribed
  | some req =>
    if req.isEmpty then
      if c.subscribedWildcard then cands.filter inArea else subscribed
    else if c.subscribedWildcard then
      cands.filter fun e => e.dnn ∈ req && inArea e
    else if req.any (· ∈ c.subscribedDnns) then
      cands.filter fun e => e.dnn ∈ req && e.dnn ∈ c.subscribedDnns && inArea e
    else subscribed
  determined.map fun e => { e with serviceArea := e.serviceArea.filter (· ∈ area) }

/-- The LADN DNNs for the UE among the LADNs configured in the AMF. -/
def ladnDnns (c : AmfConfig) (f : ReqFacts) (area : List Bytes) : List LadnEntry :=
  ladnDnnsOver c.ladnConfigured c f area

/-- The extended LADN information: the entries for the determined LADN DNNs (among
the configured LADNs and the LADN DNNs of the extended LADN information), the
S-NSSAI of which is in the allowed or partially allowed NSSAI, with the LADN service
areas available in the current registration area. -/
def extendedLadnInfo (c : AmfConfig) (f : ReqFacts) (area nssai : List Bytes) : List ExtLadnEntry :=
  let asEntry (e : ExtLadnEntry) : LadnEntry := { dnn := e.dnn, serviceArea := e.serviceArea }
  let determined := (ladnDnnsOver (c.ladnConfigured ++ c.extendedLadn.map asEntry) c f area).map (·.dnn)
  (c.extendedLadn.filter fun e => e.dnn ∈ determined && e.snssai ∈ nssai).filterMap fun e =>
    let sa := e.serviceArea.filter (· ∈ area)
    if sa.isEmpty then none else some { e with serviceArea := sa }

/-- The LADN information IE: the determined LADNs with their service areas in the
current registration area. The extended LADN information goes in the type 6
container if the UE supports LADN per DNN and S-NSSAI (`nssai`: the allowed and
partially allowed NSSAI). For a UE that does not support it, the AMF that has the
extended LADN information but no LADN information may (`provideLadnInfoForExtended`)
provide the service area of a LADN DNN of the extended LADN information, if the UE
is subscribed to it for a single S-NSSAI only, as LADN information. -/
@[req "REQ-24501-5.5.1.2.4-044" "REQ-24501-5.5.1.2.4-045" "REQ-24501-5.5.1.2.4-046"
  "REQ-24501-5.5.1.2.4-047" "REQ-24501-5.5.1.3.4-330" "REQ-24501-5.5.1.3.4-332"
  "REQ-24501-5.5.1.3.4-334" "REQ-24501-5.5.1.3.4-335"]
def ladnIes (c : AmfConfig) (f : ReqFacts) (area nssai : List Bytes) :
    Option (List LadnEntry) × Option (List ExtLadnEntry) :=
  let info := ladnDnns c f area
  let extInfo := extendedLadnInfo c f area nssai
  let ext := if f.caps.ladnDs && !extInfo.isEmpty then some extInfo else none
  let single (d : Bytes) : Bool :=
    (((c.extendedLadn.filter (·.dnn = d)).map (·.snssai)).eraseDups.length == 1) && d ∉ c.multiSnssaiSubscribedLadn
  let extAsInfo : List LadnEntry :=
    if c.provideLadnInfoForExtended && !f.caps.ladnDs && c.ladnConfigured.isEmpty then
      (extInfo.filter fun e => single e.dnn).map fun e => { dnn := e.dnn, serviceArea := e.serviceArea }
    else []
  let all := info ++ extAsInfo
  (if all.isEmpty then none else some all, ext)

/-- The negotiated UE paging probability information determined by the AMF (and
stored in the 5GMM context) when the UE supports WUS assistance information and the
AMF accepts its use, also for an emergency registration. -/
@[req "REQ-24501-8.2.7.39-002" "REQ-24501-8.2.7.39-003"]
def wusDetermined (c : AmfConfig) (f : ReqFacts) : Option Bytes :=
  if f.caps.wusAssistance && c.wusAccepted then c.wusPaging else none

/-- The negotiated paging assistance information IEs: WUS assistance (not for an
emergency registration), PEIPS assistance (UE supports NR paging subgrouping) and
LP-WUSPS assistance. -/
def pagingAssistance (c : AmfConfig) (f : ReqFacts) : Option Bytes × Option Bytes × Option Bytes :=
  ((if f.kind != .emergency then wusDetermined c f else none),
   (if f.caps.nrPssi && c.peipsAccepted then c.peipsAssistance else none),
   (if f.caps.lpWuspsaiSi && c.lpWuspsAccepted then c.lpWuspsAssistance else none))

/-- The LP-WUS status IE: "LP-WUS disabled" when the AMF disables LP-WUS for a UE
that supports LP-WUS disabling; "LP-WUS enabled" when the context holds the
disabled indication and the AMF decides not to disable it. -/
@[req "REQ-24501-5.5.1.2.4-038" "REQ-24501-5.5.1.2.4-039"]
def lpWusStatusIe (c : AmfConfig) (f : ReqFacts) : Option Bool :=
  if f.caps.lwd && c.lpWusDisabling then
    if c.lpWusDisable then some true
    else if c.lpWusDisabledInContext then some false else none
  else none

/-- The Unavailability configuration IE (satellite NG-RAN access only) and the
UN-PER bit. -/
@[req "REQ-24501-8.2.7.59-001"]
def unavailabilityIe (c : AmfConfig) (f : ReqFacts) : Option UnavailabilityConfig :=
  if f.caps.unPer && c.unPerAccepted && f.satellite then
    match c.unavailabilityDuration, c.unavailabilityStart with
    | none, none => none
    | d, s => some { duration := d, start := s }
  else none

/-- The 5G-GUTI: the newly assigned 5G-GUTI (`newGuti`), included together with the
TAI list unless a new 5G-GUTI was already allocated by the generic UE configuration
update. -/
def gutiIe (c : AmfConfig) : Option Bytes :=
  if c.gutiAllocatedByConfigUpdate then none else c.newGuti

/-- The CAG information list IE or Extended CAG information list IE when the UE
supports CAG and the list in the UE needs updating; the extended IE only for a UE
supporting it. -/
@[req "REQ-24501-5.5.1.2.4-052" "REQ-24501-5.5.1.2.4-053" "REQ-24501-8.2.7.36-001"
  "REQ-24501-8.2.7.50-001" "REQ-24501-5.5.1.3.4-008" "REQ-24501-5.5.1.3.4-009"]
def cagIe (c : AmfConfig) (f : ReqFacts) : Option CagInfo :=
  if f.caps.cag then c.cagUpdate.map fun l => { extended := f.caps.extendedCag, entries := l } else none

/-- The MICO indication IE: only if requested and the AMF accepts MICO mode;
"all PLMN registration area" and "strictly periodic registration timer" at the
AMF's choice (the latter only if requested). -/
@[req "REQ-24501-5.5.1.2.4-061" "REQ-24501-5.5.1.2.4-062" "REQ-24501-5.5.1.2.4-065"
  "REQ-24501-8.2.7.13-001" "REQ-24501-5.5.1.3.4-053" "REQ-24501-5.5.1.3.4-054"]
def micoIe (c : AmfConfig) (f : ReqFacts) : Option MicoIndication :=
  match f.micoRequested with
  | none => none
  | some r =>
    if c.micoAccepted then
      some { allPlmnRegistrationArea := c.allPlmnRegistrationArea,
             strictlyPeriodic := r.strictlyPeriodic && c.strictlyPeriodicAccepted }
    else none

/-- The T3324 value IE: an active time if requested and the AMF accepts MICO mode
and the active time. -/
@[req "REQ-24501-5.5.1.2.4-066" "REQ-24501-8.2.7.30-001" "REQ-24501-5.5.1.3.4-059"]
def t3324Ie (c : AmfConfig) (f : ReqFacts) : Option Gt :=
  match f.requestedActiveTime with
  | some v => if c.micoAccepted && c.activeTimeAccepted then some v else none
  | none => none

/-- The T3512 value IE: only over 3GPP access; takes the requested value into
account when MICO is accepted. -/
@[req "REQ-24501-5.5.1.2.4-067" "REQ-24501-5.5.1.2.4-068" "REQ-24501-5.5.1.3.4-061"
  "REQ-24501-5.5.1.3.4-062"]
def t3512Ie (c : AmfConfig) (f : ReqFacts) : Option Gt :=
  match f.access with
  | .threeGpp =>
    if c.micoAccepted then some (c.t3512Policy f.requestedT3512) else some c.t3512Default
  | .nonThreeGpp => none

/-- The non-3GPP de-registration timer value IE: only over non-3GPP access. -/
@[req "REQ-24501-5.5.1.2.4-069" "REQ-24501-5.5.1.3.4-063"]
def nonThreeGppTimerIe (c : AmfConfig) (f : ReqFacts) : Option Gt :=
  match f.access with
  | .nonThreeGpp => some c.nonThreeGppDeregistrationTimer
  | .threeGpp => none

/-- The T3447 value IE (service gap time): only for a UE supporting service gap
control, when the value is available. -/
@[req "REQ-24501-5.5.1.2.4-071" "REQ-24501-5.5.1.2.4-072" "REQ-24501-5.5.1.2.4-073"
  "REQ-24501-8.2.7.28-001" "REQ-24501-8.2.7.28-002" "REQ-24501-8.2.7.28-003"
  "REQ-24501-5.5.1.3.4-399"]
def t3447Ie (c : AmfConfig) (f : ReqFacts) : Option Gt :=
  if f.caps.serviceGap then c.serviceGapTime else none

/-- The Follow-on request indicator is ignored while T3447 runs, except for a UE
configured for high priority access or an emergency registration. -/
@[req "REQ-24501-5.5.1.2.4-074" "REQ-24501-5.5.1.2.4-075" "REQ-24501-5.5.1.2.4-076"]
def effectiveFollowOn (t3447Running highPriority : Bool) (f : ReqFacts) : Bool :=
  if t3447Running && !highPriority && f.kind != .emergency then false else f.followOnPending

/-- The T3448 value IE: when the UE supports control plane CIoT optimization and
the AMF activates congestion control for user data over the control plane. -/
@[req "REQ-24501-5.5.1.2.4-077" "REQ-24501-5.5.1.3.4-075"]
def t3448Ie (c : AmfConfig) (f : ReqFacts) : Option Gt :=
  if f.caps.cpCiot then c.congestionControlT3448 else none

/-- The Truncated 5G-S-TMSI configuration IE: for a UE in NB-N1 mode that requests control
plane CIoT 5GS optimization, when the AMF accepts it and is configured to provide the
configuration. -/
@[req "REQ-24501-5.5.1.2.4-078" "REQ-24501-8.2.7.37-002" "REQ-24501-8.2.7.37-004"
  "REQ-24501-8.2.7.37-005" "REQ-24501-8.2.7.37-001" "REQ-24501-8.2.7.37-003"
  "REQ-24501-5.5.1.3.4-077"]
def truncatedIe (c : AmfConfig) (f : ReqFacts) : Option Bytes :=
  if f.nbN1Mode && f.cpCiotRequested && f.caps.cpCiot && c.cpCiotAccepted then c.truncatedConfiguration
  else none

/-- The Service-level-AA container IE, for a UE that included the CAA-level UAV ID,
has a valid aerial UE subscription, and for which the UUAA procedure is to be
performed during the registration procedure according to operator policy: with a
valid successful UUAA result in the context the response is "successful"; without
one, over 3GPP access only, a UUAA-MM procedure is initiated and the pending
indication is included (stored as pending in the UE context). -/
@[req "REQ-24501-5.5.1.2.4-083" "REQ-24501-5.5.1.2.4-084" "REQ-24501-8.2.7.41-001"
  "REQ-24501-8.2.7.41-002"]
def serviceLevelAaIe (c : AmfConfig) (f : ReqFacts) : Option ServiceLevelAa :=
  if f.hasCaaUavId && c.aerialSubscriptionValid && c.uuaaDuringRegistration then
    if c.uuaaValidResult then some { pending := false, response := some [1] }
    else if f.access = .threeGpp then some { pending := true }
    else none
  else none

/-- The AMF marks in the UE 5GMM context that the UE is not allowed to request UAS
services: the UUAA-MM procedure needs to be performed, no CAA-level UAV ID was
received and the AMF decides to accept the UE for services other than UAS. -/
@[req "REQ-24501-5.5.1.2.4-085"]
def uasNotAllowedMark (c : AmfConfig) (f : ReqFacts) : Bool :=
  c.uuaaNeeded && !f.hasCaaUavId && c.acceptWithoutUas

/-- The disaster roaming IEs, for a UE supporting MINT or MINT-EPS ("may"). -/
@[req "REQ-24501-5.5.1.2.4-086" "REQ-24501-5.5.1.2.4-087" "REQ-24501-5.5.1.2.4-088"
  "REQ-24501-5.5.1.3.4-095" "REQ-24501-5.5.1.3.4-096" "REQ-24501-5.5.1.3.4-097"]
def disasterIes (c : AmfConfig) (f : ReqFacts) : Option (List Bytes) × Option Bytes × Option Bytes :=
  if f.caps.mint then (c.listOfPlmnsDisaster, c.disasterRoamingWaitRange, c.disasterReturnWaitRange)
  else (none, none, none)

/-- The forbidden TAIs of a received satellite TAI list: those forbidden for
roaming and those forbidden for regional provision of service, if some but not
all of the TAIs are forbidden. -/
@[req "REQ-24501-5.5.1.2.4-089" "REQ-24501-5.5.1.2.4-090" "REQ-24501-5.5.1.2.4-091"
  "REQ-24501-5.5.1.2.4-092" "REQ-24501-5.5.1.3.4-098" "REQ-24501-5.5.1.3.4-099"
  "REQ-24501-5.5.1.3.4-100" "REQ-24501-5.5.1.3.4-101"]
def forbiddenTaiIes (c : AmfConfig) : Option (List Bytes) × Option (List Bytes) :=
  let r := c.satelliteTais.filter c.forbiddenForRoaming
  let g := c.satelliteTais.filter c.forbiddenRegional
  let some_forbidden := c.satelliteTais.any fun t => c.forbiddenForRoaming t || c.forbiddenRegional t
  let all_forbidden := c.satelliteTais.all fun t => c.forbiddenForRoaming t || c.forbiddenRegional t
  if some_forbidden && !all_forbidden then
    ((if r.isEmpty then none else some r), (if g.isEmpty then none else some g))
  else (none, none)

/-- The RAN timing synchronization IE with "Reconnection requested" ("may"). -/
@[req "REQ-24501-5.5.1.2.4-093" "REQ-24501-8.2.7.55-001" "REQ-24501-5.5.1.3.4-102"]
def ranTimingIe (c : AmfConfig) (f : ReqFacts) : Option Bool :=
  if f.caps.ranTiming && c.includeRanTimingReconnect then some true else none

/-- The Feature authorization indication IE: MBSRAI for a mobile IAB indication,
and the HPASE bit for a UE supporting operator policy for high priority access
exemptions (`Caps.hpase`; "may"). -/
@[req "REQ-24501-5.5.1.2.4-094" "REQ-24501-5.5.1.2.4-095" "REQ-24501-5.5.1.2.4-374"
  "REQ-24501-5.5.1.3.4-103" "REQ-24501-5.5.1.3.4-104" "REQ-24501-5.5.1.3.4-387"]
def featureAuthorizationIe (c : AmfConfig) (f : ReqFacts) : Option FeatureAuthorization :=
  let h := c.hpase && f.caps.hpase
  if f.mobileIab then
    if c.mbsrAuthorized then some { mbsrai := some true, hpase := h }
    else if c.canOperateAsUe then some { mbsrai := some false, hpase := h }
    else none
  else if h then some { hpase := true } else none

/-- The RestrictEC value valid for the UE's mode: "CE mode B restricted" and "both CE
modes restricted" in WB-N1 mode, "use of enhanced coverage restricted" in NB-N1 mode.
Applied only when the UE indicated support for restriction on use of enhanced
coverage (checked by `networkFeatures`). -/
@[req "REQ-24501-5.5.1.2.4-281" "REQ-24501-5.5.1.2.4-282" "REQ-24501-5.5.1.2.4-283"
  "REQ-24501-5.5.1.3.4-367" "REQ-24501-5.5.1.3.4-368" "REQ-24501-5.5.1.3.4-369"]
def restrictEcFor (nbN1 : Bool) : RestrictEc → RestrictEc
  | .unrestricted => .unrestricted
  | .enhancedCoverage => if nbN1 then .enhancedCoverage else .unrestricted
  | .ceModeB => if nbN1 then .unrestricted else .ceModeB
  | .bothCeModes => if nbN1 then .unrestricted else .bothCeModes

/-- The 5GS network feature support IE: each bit the AMF sets in response to a UE
capability, together with the AMF's own decision (the fields of `AmfConfig.features`
give what the network supports and accepts). The IWK N26 bit is set only if the
UE indicated S1 mode; the EMF bit as configured; the restriction of enhanced
coverage, N1 NAS signalling connection release, paging indication, reject paging
request, paging restriction and ranging only if the UE indicates support. The
four MUSIM features (N1 NAS signalling connection release, paging indication for
voice services, reject paging request, paging restriction) are never indicated
in response to an "emergency registration" (clause 5.5.1.2.1). -/
@[req "REQ-24501-5.5.1.2.1-005" "REQ-24501-5.5.1.2.1-006" "REQ-24501-5.5.1.2.1-007"
  "REQ-24501-5.5.1.2.1-008" "REQ-24501-5.5.1.2.1-009" "REQ-24501-5.5.1.2.4-040"
  "REQ-24501-5.5.1.2.4-070" "REQ-24501-5.5.1.2.4-096" "REQ-24501-5.5.1.2.4-097"
  "REQ-24501-5.5.1.2.4-098" "REQ-24501-5.5.1.2.4-254" "REQ-24501-5.5.1.2.4-255"
  "REQ-24501-5.5.1.2.4-256" "REQ-24501-5.5.1.2.4-284" "REQ-24501-5.5.1.2.4-285"
  "REQ-24501-5.5.1.2.4-286" "REQ-24501-5.5.1.2.4-287" "REQ-24501-5.5.1.2.4-288"
  "REQ-24501-5.5.1.3.4-064" "REQ-24501-5.5.1.3.4-065" "REQ-24501-5.5.1.3.4-066"
  "REQ-24501-5.5.1.3.4-067" "REQ-24501-5.5.1.3.4-074" "REQ-24501-5.5.1.3.4-105"
  "REQ-24501-5.5.1.3.4-106" "REQ-24501-5.5.1.3.4-107" "REQ-24501-5.5.1.3.4-345"
  "REQ-24501-5.5.1.3.4-346" "REQ-24501-5.5.1.3.4-347" "REQ-24501-5.5.1.3.4-386"
  "REQ-24501-5.5.1.3.4-403"]
def networkFeatures (c : AmfConfig) (f : ReqFacts) : NetworkFeatureSupport :=
  let n := c.features
  let musimOk := f.kind != .emergency
  let rej := musimOk && f.caps.rejectPaging && n.rejectPaging
  let rel := musimOk && f.caps.n1Release && n.n1Release
  { n with
    cpCiot := f.cpCiotRequested && f.caps.cpCiot && c.cpCiotAccepted,
    unPer := f.caps.unPer && c.unPerAccepted,
    iwkN26 := f.caps.s1Mode && c.interworkingEps && !c.supportsN26,
    lcsUpp := (f.caps.lcsUpp && n.lcsUpp) || (f.caps.mlcsup && n.mlcsup),
    supl := f.caps.supl && n.supl,
    mlcsup := f.caps.mlcsup && n.mlcsup,
    ef5l := f.caps.ef5l && n.ef5l,
    restrictEc := if f.caps.restrictEc then restrictEcFor f.nbN1Mode n.restrictEc else .unrestricted,
    n1Release := rel,
    pagingIndication := musimOk && f.caps.pagingIndication && n.pagingIndication,
    rejectPaging := rej,
    pagingRestriction := f.caps.pagingRestriction && n.pagingRestriction && (rej || rel),
    ranging := f.caps.ranging && n.ranging }

/-- Does the AMF immediately release the NAS signalling connection after the
registration procedure? No if the (effective) follow-on request is pending, i.e. not
ignored because of a running T3447, or downlink signalling is pending, and (should
not: `keepConnectionForProSe`) if the UE is authorized for V2X, A2X or 5G ProSe. -/
@[req "REQ-24501-5.5.1.2.4-289" "REQ-24501-5.5.1.2.4-290" "REQ-24501-5.5.1.2.4-291"
  "REQ-24501-5.5.1.2.4-292"]
def releasesImmediately (c : AmfConfig) (f : ReqFacts) : Bool :=
  !(effectiveFollowOn c.t3447Running c.highPriorityAccess f || c.dlSignallingPending ||
    (c.v2xOrA2xOrProSeAuthorized && c.keepConnectionForProSe))

/-- The negotiated DRX parameter IEs: each included if the corresponding requested
IE was in the request (the extended DRX IE only if the AMF accepts eDRX). -/
@[req "REQ-24501-5.5.1.2.4-294" "REQ-24501-5.5.1.2.4-296" "REQ-24501-5.5.1.2.4-297"
  "REQ-24501-5.5.1.2.4-298" "REQ-24501-8.2.7.27-001" "REQ-24501-8.2.7.27-002"
  "REQ-24501-8.2.7.27-003" "REQ-24501-8.2.7.38-001" "REQ-24501-5.5.1.3.4-392"
  "REQ-24501-5.5.1.3.4-394" "REQ-24501-5.5.1.3.4-395" "REQ-24501-5.5.1.3.4-396"]
def drxIes (c : AmfConfig) (f : ReqFacts) : Option Bytes × Option Bytes × Option Bytes :=
  ((f.requestedDrx.bind fun r => some (c.negotiatedDrx.getD r)),
   (f.requestedNbN1Drx.bind fun r => some (c.negotiatedNbN1Drx.getD r)),
   (if c.eDrxAccepted then f.requestedExtendedDrx.bind fun r => some (c.negotiatedExtendedDrx.getD r) else none))

/-- The access technology utilization control IE: for a UE supporting it, over
3GPP access, when the network applies it; the access technology of the cell on
which the request was received (`cellRat`) is never indicated as restricted. -/
@[req "REQ-24501-5.5.1.2.4-370" "REQ-24501-5.5.1.2.4-371" "REQ-24501-5.5.1.3.4-501"
  "REQ-24501-5.5.1.3.4-502"]
def atuIe (c : AmfConfig) (f : ReqFacts) (cellRat : Nat) : Option AtuControl :=
  match f.access, c.atuDecision with
  | .threeGpp, some a =>
    if f.caps.accessTechUtilization then some { a with restrictedRats := a.restrictedRats.filter (· ≠ cellRat) } else none
  | _, _ => none

/-- The Discontinuous coverage maximum time offset IE ("may"; UE supporting
discontinuous coverage, registered over satellite NG-RAN access). -/
@[req "REQ-24501-5.5.1.2.4-360"]
def discontinuousOffsetIe (c : AmfConfig) (f : ReqFacts) : Option Nat :=
  if f.caps.discontinuousCoverage && f.satellite then c.discontinuousCoverageOffset else none

/-- The Operator-defined access category definitions IE ("may"). -/
def operatorCategoriesIe (c : AmfConfig) : Option (List Bytes) := c.operatorAccessCategories

/-- The NSSAI inclusion mode IE, if required by operator policy. -/
def inclusionModeIe (c : AmfConfig) : Option InclusionMode := c.slice.inclusionMode

/-- The ciphering key data IE when requested and available. -/
@[req "REQ-24501-5.5.1.2.4-210" "REQ-24501-5.5.1.3.4-400"]
def cipheringIe (c : AmfConfig) (f : ReqFacts) : Option Bytes :=
  if f.requestsCipheringKeys then c.cipheringKeyData else none

/-- The Network slicing indication IE with the subscription change indication. -/
@[req "REQ-24501-5.5.1.2.4-211" "REQ-24501-5.5.1.3.4-229"]
def slicingIndicationIe (c : AmfConfig) : Option Bool :=
  if c.slice.subscriptionChanged then some true else none

/-- The UE radio capability ID IE or deletion indication IE ("may"; for a UE that
is not in NB-N1 mode and supports RACS; never both). -/
@[req "REQ-24501-5.5.1.2.4-059" "REQ-24501-5.5.1.3.4-015"]
def radioCapabilityIe (c : AmfConfig) (f : ReqFacts) : Option Bytes × Bool :=
  if !f.nbN1Mode && f.caps.racs then
    match c.ueRadioCapabilityId with
    | some i => (some i, false)
    | none => (none, c.ueRadioCapabilityIdDeletion)
  else (none, false)

/-- The disaster roaming registration result value of the 5GS registration result
IE: "no additional information" when a disaster condition applies and the UE may
register for disaster roaming; "accepted as registration not for disaster roaming"
when the UE can be registered for normal service. -/
@[req "REQ-24501-5.5.1.2.4-351" "REQ-24501-5.5.1.3.4-486"]
def disasterResultValue (c : AmfConfig) (f : ReqFacts) : Option DisasterResult :=
  if f.kind = .disasterRoaming then
    if c.disasterRoamingAllowed then some .noAdditionalInformation
    else some .acceptedAsNormalRegistration
  else none

/-- The PLMN with disaster condition determined from the request's identities
(first of: the UE determined PLMN with disaster condition IE, the PLMN of the
additional GUTI, the PLMN of the mobile identity if of the same country); the
disaster roaming agreement arrangement otherwise (parameter). -/
@[req "REQ-24501-5.5.1.2.4-346" "REQ-24501-5.5.1.2.4-347" "REQ-24501-5.5.1.2.4-348"
  "REQ-24501-5.5.1.2.4-349" "REQ-24501-5.5.1.2.4-350" "REQ-24501-5.5.1.3.4-481"
  "REQ-24501-5.5.1.3.4-482" "REQ-24501-5.5.1.3.4-483" "REQ-24501-5.5.1.3.4-484"
  "REQ-24501-5.5.1.3.4-485"]
def disasterPlmn (ueDetermined additionalGutiPlmn mobileIdentityPlmn : Option Bytes)
    (sameCountry : Bytes → Bool) (byAgreement : Bytes) : Bytes :=
  match ueDetermined with
  | some p => p
  | none =>
    match additionalGutiPlmn with
    | some p => if sameCountry p then p else byAgreement
    | none =>
      match mobileIdentityPlmn with
      | some p => if sameCountry p then p else byAgreement
      | none => byAgreement

/-- The 5GS registration result IE: always included; the SMS allowed bit is set
iff the UE requested SMS over NAS, the SMSF selection and activation succeeded and
the network allows SMS over NAS (the message is sent only once `readyToSend`). -/
@[req "REQ-24501-5.5.1.2.4-137" "REQ-24501-5.5.1.2.4-139" "REQ-24501-5.5.1.3.4-160"]
def registrationResultIe (c : AmfConfig) (f : ReqFacts) (nssaaToBePerformed : Bool) : RegistrationResult :=
  { access := match f.access with | .threeGpp => .threeGpp | .nonThreeGpp => .nonThreeGpp,
    smsAllowed := (f.smsRequested = some true) && c.smsfConfirmed && !c.smsfActivationFailed && c.smsAllowedByNetwork,
    nssaaToBePerformed := nssaaToBePerformed,
    emergencyRegistered := f.kind = .emergency,
    disaster := disasterResultValue c f }

/-- The AMF waits with sending the REGISTRATION ACCEPT while the SMS was requested,
the SMSF selection was successful and the SMSF has neither confirmed nor failed the
activation of the SMS service. -/
@[req "REQ-24501-5.5.1.2.4-135"]
def readyToSend (c : AmfConfig) (f : ReqFacts) : Bool :=
  !(f.smsRequested = some true && c.smsfSelectionOk && !c.smsfConfirmed && !c.smsfActivationFailed)

/-- The AMF stores the SMSF address and the SMS allowed bit in the UE context and
considers the UE available for SMS over NAS iff the SMS allowed bit is set. -/
def smsAvailable (r : RegistrationResult) : Bool := r.smsAllowed

/-- The AMF may start the implementation specific timer for onboarding services
when it considers the UE in 5GMM-REGISTERED: for an SNPN onboarding registration,
or if the subscription only allows configuration of SNPN subscription parameters
in the PLMN via the user plane (and the AMF so chooses, `choose`). -/
def mayStartOnboardingTimer (c : AmfConfig) (f : ReqFacts) (choose : Bool) : Bool :=
  (f.kind = .snpnOnboarding || c.onlyUserPlaneConfiguration) && choose

/-! ### Network slicing IEs (clauses 5.5.1.2.4 and 4.6) -/

/-- The S-NSSAIs not subject to network slice-specific authentication and
authorization, or for which it has succeeded. -/
def nonNssaa (s : SliceCfg) (xs : List Bytes) : List Bytes :=
  xs.filter fun x => x ∉ s.nssaaSubject || x ∈ s.nssaaSucceeded

/-- The S-NSSAIs of the requested NSSAI that are subject to NSSAA. -/
def requestedSubjectToNssaa (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  (f.requestedNssai.getD []).filter (· ∈ s.nssaaSubject)

/-- The S-NSSAIs of the requested NSSAI that the AMF allows (not those subject to
NSSAA without a successful procedure, not those for which the maximum number of UEs
is reached). -/
@[req "REQ-24501-5.5.1.2.4-156" "REQ-24501-5.5.1.2.4-230" "REQ-24501-5.5.1.3.4-182"]
def allowedFromRequested (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  let maxUe := s.maxUesReached.map (·.1)
  if f.requestedNssai.isSome then (nonNssaa s s.allowedOfRequested).filter (· ∉ maxUe) else []

/-- The default S-NSSAIs used when no S-NSSAI of the requested NSSAI is allowed (or
none was requested): not for onboarding services in SNPN. -/
def defaultFallback (s : SliceCfg) (f : ReqFacts) : Bool :=
  (allowedFromRequested s f).isEmpty && f.kind != .snpnOnboarding

/-- The alternative S-NSSAIs the AMF provides (UE supporting network slice
replacement; the replaced S-NSSAIs that are available again are excluded). -/
def alternativeSnssais (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  if f.caps.sliceReplacement then
    (s.alternative.filter fun p => p.1 ∉ s.replacedAvailable).map (·.2)
  else []

/-- The allowed NSSAI: the S-NSSAIs of the requested NSSAI that the AMF allows
(not those subject to NSSAA, not those for which the maximum number of UEs is
reached), plus optionally allowed subscribed S-NSSAIs; if none, and the request is
not for onboarding services in SNPN, the default S-NSSAIs not subject to NSSAA, and
without those subject to network slice admission control; restricted to a set with a
common NSSRG value, and without the replaced S-NSSAIs outside their area of service;
with the alternative S-NSSAIs not otherwise in the allowed or partially allowed
NSSAI, unless adding them would leave no common NSSRG value. -/
@[req "REQ-24501-5.5.1.2.4-147" "REQ-24501-5.5.1.2.4-169" "REQ-24501-5.5.1.2.4-172"
  "REQ-24501-5.5.1.2.4-173" "REQ-24501-5.5.1.2.4-226" "REQ-24501-5.5.1.2.4-234"
  "REQ-24501-8.2.7.5-003" "REQ-24501-8.2.7.5-006" "REQ-24501-5.5.1.3.4-172"
  "REQ-24501-5.5.1.3.4-194" "REQ-24501-5.5.1.3.4-198" "REQ-24501-5.5.1.3.4-199"
  "REQ-24501-5.5.1.3.4-245" "REQ-24501-5.5.1.3.4-249" "REQ-24501-5.5.1.3.4-253"]
def allowedList (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  let fromReq := allowedFromRequested s f
  let base :=
    if fromReq.isEmpty then
      (if f.kind = .snpnOnboarding then [] else (nonNssaa s s.defaultSnssais).filter (· ∉ s.nsac))
    else fromReq ++ (if s.addSubscribed then s.subscribedAllowed.filter (· ∉ fromReq) else [])
  let sel := (s.nssrgSelect base).filter (· ∈ base)
  let sel := (if s.nssrgCommon sel then sel else []).filter (· ∉ s.replacedOutsideAos)
  let alt := (alternativeSnssais s f).filter fun x => x ∉ sel && x ∉ s.partiallyAllowed
  if s.nssrgCommon (sel ++ alt) then sel ++ alt else sel

/-- The default S-NSSAIs subject to NSSAA for which the procedure has not succeeded
and that go into the pending NSSAI: when the default S-NSSAIs replace the requested
ones (no requested NSSAI, or none allowed; not for onboarding in SNPN). -/
def pendingDefaults (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  if defaultFallback s f then s.defaultSnssais.filter fun x => x ∈ s.nssaaSubject && x ∉ s.nssaaSucceeded else []

/-- The pending NSSAI: all S-NSSAIs of the requested NSSAI (of this access) subject
to NSSAA whose procedure will be performed, the default S-NSSAIs subject to NSSAA
when the default S-NSSAIs are used, and those provided earlier (and of the other
access) that are still pending. Only for a UE supporting NSSAA. -/
@[req "REQ-24501-5.5.1.2.4-160" "REQ-24501-5.5.1.2.4-164" "REQ-24501-5.5.1.2.4-168"
  "REQ-24501-5.5.1.2.4-174" "REQ-24501-5.5.1.3.4-186" "REQ-24501-5.5.1.3.4-190"
  "REQ-24501-5.5.1.3.4-193" "REQ-24501-5.5.1.3.4-201" "REQ-24501-5.5.1.3.4-257"]
def pendingList (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  if f.caps.nssaa then
    ((requestedSubjectToNssaa s f).filter (· ∉ s.nssaaSucceeded) ++ pendingDefaults s f ++
      s.previousPending ++ s.otherAccessPending).eraseDups
  else []

/-- The S-NSSAIs of the requested NSSAI that are not available now according to the
S-NSSAI time validity information (those that become available again, then those
that do not). -/
def timeUnavailableRequested (s : SliceCfg) (f : ReqFacts) : List Bytes :=
  (s.timeUnavailable ++ s.neverAvailable).filter (· ∈ f.requestedNssai.getD [])

/-- The rejected NSSAI: none for onboarding services in SNPN; with a UE that does
not support extended rejected NSSAI only the causes of the Rejected NSSAI IE, no
back-off timer, and no S-NSSAI associated with multiple mapped S-NSSAIs of which
only some are allowed; NSSAA-subject S-NSSAIs are rejected with "not available in
the current PLMN or SNPN" for a UE not supporting NSSAA; the S-NSSAIs with the
maximum number of UEs reached with their back-off timer (extended IE) or as "not
available in the current registration area". -/
@[req "REQ-24501-5.5.1.2.4-148" "REQ-24501-5.5.1.2.4-150" "REQ-24501-5.5.1.2.4-153"
  "REQ-24501-5.5.1.2.4-154" "REQ-24501-5.5.1.2.4-158" "REQ-24501-5.5.1.2.4-165"
  "REQ-24501-5.5.1.2.4-171" "REQ-24501-5.5.1.2.4-175" "REQ-24501-5.5.1.2.4-176"
  "REQ-24501-5.5.1.2.4-190" "REQ-24501-5.5.1.2.4-228" "REQ-24501-5.5.1.2.4-231"
  "REQ-24501-5.5.1.2.4-232" "REQ-24501-5.5.1.3.4-174" "REQ-24501-5.5.1.3.4-176"
  "REQ-24501-5.5.1.3.4-179" "REQ-24501-5.5.1.3.4-180" "REQ-24501-5.5.1.3.4-202"
  "REQ-24501-5.5.1.3.4-203" "REQ-24501-5.5.1.3.4-218" "REQ-24501-5.5.1.3.4-247"
  "REQ-24501-5.5.1.3.4-250" "REQ-24501-5.5.1.3.4-251"]
def rejectedList (s : SliceCfg) (f : ReqFacts) : List RejectedSnssai :=
  if f.kind = .snpnOnboarding then [] else
  let ext := f.caps.erNssai
  let ok (r : RejectedSnssai) := ext || (r.snssai ∉ s.partiallyMapped &&
    (r.cause = .currentPlmn || r.cause = .currentRegistrationArea))
  let strip (r : RejectedSnssai) : RejectedSnssai := if ext then r else { r with backoff := none }
  let nssaaRej : List RejectedSnssai :=
    if f.caps.nssaa then [] else
    (requestedSubjectToNssaa s f).map fun x => { snssai := x, cause := .currentPlmn }
  let maxUe : List RejectedSnssai :=
    s.maxUesReached.filterMap fun p =>
      if ext then some { snssai := p.1, cause := .maxUes, backoff := p.2 }
      else if s.rejectMaxUesWithoutExtension then some { snssai := p.1, cause := .currentRegistrationArea }
      else none
  let timeRej : List RejectedSnssai :=
    if f.caps.timeValidity then [] else
    (timeUnavailableRequested s f).map fun x => { snssai := x, cause := .currentRegistrationArea }
  ((s.rejected ++ nssaaRej ++ maxUe ++ timeRej).filter ok).map strip

/-- The conditions of the "may include a new configured NSSAI" rule: no requested
NSSAI (not for onboarding), an invalid requested NSSAI, or the requested NSSAI
created from the default configured NSSAI. -/
@[req "REQ-24501-5.5.1.2.4-183" "REQ-24501-5.5.1.2.4-184" "REQ-24501-5.5.1.2.4-185"
  "REQ-24501-5.5.1.2.4-186" "REQ-24501-5.5.1.3.4-210" "REQ-24501-5.5.1.3.4-211"
  "REQ-24501-5.5.1.3.4-212" "REQ-24501-5.5.1.3.4-213"]
def configuredTrigger (s : SliceCfg) (f : ReqFacts) : Bool :=
  (f.requestedNssai.isNone && f.kind != .snpnOnboarding) || s.requestedInvalid || f.defaultConfiguredIndication

/-- The configured NSSAI IE: a new configured NSSAI is always included; for a UE
without NSSRG support the configured NSSAI is the one without the NSSRG requirement
when the subscription has NSSRG information. The IE is also sent, without the
S-NSSAIs that will not become available again, when a requested S-NSSAI is not
available now according to the time validity information and the UE supports time
validity information, and with the alternative S-NSSAIs that it lacks. -/
@[req "REQ-24501-5.5.1.2.4-181" "REQ-24501-5.5.1.2.4-182" "REQ-24501-5.5.1.2.4-189"
  "REQ-24501-5.5.1.3.4-208" "REQ-24501-5.5.1.3.4-217"]
def configuredIe (s : SliceCfg) (f : ReqFacts) : Option (List Bytes) :=
  let l0 := if s.hasNssrg && !f.caps.nssrg then s.configuredWithoutNssrg else s.configured
  let l1 := l0.filter (· ∉ s.neverAvailable)
  let missingAlt := (alternativeSnssais s f).filter (· ∉ l1)
  let l := l1 ++ missingAlt
  if s.hasNewConfigured || !missingAlt.isEmpty then some l
  else if f.caps.timeValidity && !(timeUnavailableRequested s f).isEmpty then some l
  else if s.includeConfiguredOnTrigger && configuredTrigger s f then some l else none

/-- The alternative NSSAI IE: for a UE supporting network slice replacement; the
replaced S-NSSAIs that are available again are excluded, and the IE is empty if
all are available. The alternative S-NSSAIs themselves are added to the allowed
NSSAI (`allowedList`) and the configured NSSAI (`configuredIe`). -/
@[req "REQ-24501-5.5.1.2.4-203" "REQ-24501-5.5.1.2.4-204" "REQ-24501-5.5.1.3.4-283"
  "REQ-24501-5.5.1.3.4-284"]
def alternativeIe (s : SliceCfg) (f : ReqFacts) : Option (List (Bytes × Bytes)) :=
  if f.caps.sliceReplacement && !s.alternative.isEmpty then
    some (s.alternative.filter fun p => p.1 ∉ s.replacedAvailable)
  else none

/-- The NSSAI IEs of the REGISTRATION ACCEPT. -/
structure NssaiIes where
  allowed : Option (List Bytes)
  rejected : Option (List RejectedSnssai)
  extendedRejected : Option (List RejectedSnssai)
  configured : Option (List Bytes)
  pending : Option (List Bytes)
  alternative : Option (List (Bytes × Bytes))
  nssrg : Option Bytes
  timeValidity : Option Bytes
  onDemand : Option Bytes
  nsag : Option Bytes
  partiallyRejected : Option (List Bytes)
  partiallyAllowed : Option (List Bytes)
  locationValidity : Option Bytes
  subscriptionChanged : Option Bool
  inclusionMode : Option InclusionMode
  nssaaToBePerformed : Bool

/-- A list as an IE: absent when empty. -/
def someIfNonempty {α : Type} (l : List α) : Option (List α) := if l.isEmpty then none else some l

/-- All S-NSSAI related IEs (also the rule of clause 5.5.1.3.4). The NSSAA indicator of the registration result is
set when a pending NSSAI is included and no allowed NSSAI is. The NSSRG
information, time validity, location validity, NSAG information and the on-demand
NSSAI are provided only to UEs that support them; the partially rejected and
partially allowed NSSAIs only to UEs supporting partial network slices. -/
@[req "REQ-24501-5.5.1.2.4-149" "REQ-24501-5.5.1.2.4-151" "REQ-24501-5.5.1.2.4-159"
  "REQ-24501-5.5.1.2.4-161" "REQ-24501-5.5.1.2.4-166" "REQ-24501-5.5.1.2.4-179"
  "REQ-24501-5.5.1.2.4-191" "REQ-24501-5.5.1.2.4-193" "REQ-24501-5.5.1.2.4-195"
  "REQ-24501-5.5.1.2.4-197" "REQ-24501-5.5.1.2.4-199" "REQ-24501-5.5.1.2.4-208"
  "REQ-24501-8.2.7.40-001" "REQ-24501-8.2.7.51-001" "REQ-24501-8.2.7.54.3-001"
  "REQ-24501-8.2.7.54.5-001" "REQ-24501-8.2.7.54.6-001" "REQ-24501-8.2.7.58-001"
  "REQ-24501-8.2.7.6-001" "REQ-24501-5.5.1.3.4-175" "REQ-24501-5.5.1.3.4-177"
  "REQ-24501-5.5.1.3.4-184" "REQ-24501-5.5.1.3.4-185" "REQ-24501-5.5.1.3.4-187"
  "REQ-24501-5.5.1.3.4-191" "REQ-24501-5.5.1.3.4-196" "REQ-24501-5.5.1.3.4-197"
  "REQ-24501-5.5.1.3.4-206" "REQ-24501-5.5.1.3.4-221" "REQ-24501-5.5.1.3.4-223"
  "REQ-24501-5.5.1.3.4-225" "REQ-24501-5.5.1.3.4-227" "REQ-24501-5.5.1.3.4-259"
  "REQ-24501-5.5.1.3.4-279" "REQ-24501-5.5.1.3.4-288"]
def nssaiIes (c : AmfConfig) (f : ReqFacts) : NssaiIes :=
  let s := c.slice
  let allowed := allowedList s f
  let pending := pendingList s f
  let rej := rejectedList s f
  { allowed := someIfNonempty allowed,
    rejected := if f.caps.erNssai then none else someIfNonempty rej,
    extendedRejected := if f.caps.erNssai then someIfNonempty rej else none,
    configured := configuredIe s f,
    pending := someIfNonempty pending,
    alternative := alternativeIe s f,
    nssrg := if f.caps.nssrg then
      (if s.hasNssrg && (configuredIe s f).isSome then some (s.nssrgUpdate.getD s.nssrgCurrent) else s.nssrgUpdate)
      else none,
    timeValidity := if f.caps.timeValidity then
      (if s.timeUnavailable.any (· ∈ f.requestedNssai.getD []) then some (s.timeValidityUpdate.getD s.timeValidityCurrent)
       else s.timeValidityUpdate)
      else none,
    onDemand := if f.caps.sliceUsageControl then s.onDemand else none,
    nsag := if f.caps.nsag && f.access = .threeGpp then s.nsag else none,
    partiallyRejected := if f.caps.partialNssai then someIfNonempty s.partiallyRejected else none,
    partiallyAllowed := if f.caps.partialNssai then someIfNonempty (s.partiallyAllowed.filter (· ∉ s.replacedOutsideAos)) else none,
    locationValidity := if f.caps.locationValidity then s.locationValidityUpdate else none,
    subscriptionChanged := slicingIndicationIe c,
    inclusionMode := inclusionModeIe c,
    nssaaToBePerformed := !pending.isEmpty && allowed.isEmpty }

/-! ### The message -/

/-- The AMF's REGISTRATION ACCEPT for an accepted initial registration request:
every IE as determined by the rule functions above. The REGISTRATION ACCEPT is
sent (rather than a reject) when the AMF accepts the request. -/
@[req "REQ-24501-5.5.1.2.4-051" "REQ-24501-5.5.1.2.4-140"]
def build (c : AmfConfig) (f : ReqFacts) (cellRat : Nat := 0) : RegistrationAccept :=
  let n := nssaiIes c f
  let mico := micoIe c f
  let tai := taiListIe c f (n.allowed.getD []) mico
  let area := tai.getD c.candidateTais
  let ladn := ladnIes c f area ((n.allowed.getD []) ++ (n.partiallyAllowed.getD []))
  let pa := pagingAssistance c f
  let drx := drxIes c f
  let dis := disasterIes c f
  let forb := forbiddenTaiIes c
  let rc := radioCapabilityIe c f
  let t6 : Option Type6Container :=
    if n.partiallyRejected.isSome || n.partiallyAllowed.isSome || n.locationValidity.isSome || ladn.2.isSome then
      some { partiallyRejectedNssai := n.partiallyRejected, partiallyAllowedNssai := n.partiallyAllowed,
             snssaiLocationValidity := n.locationValidity, extendedLadn := ladn.2 }
    else none
  { registrationResult := registrationResultIe c f n.nssaaToBePerformed,
    guti := gutiIe c,
    equivalentPlmns := equivalentPlmnsIe c,
    equivalentSnpns := equivalentSnpnsIe c f,
    taiList := tai,
    serviceAreaList := serviceAreaIe c,
    allowedNssai := n.allowed,
    rejectedNssai := n.rejected,
    extendedRejectedNssai := n.extendedRejected,
    configuredNssai := n.configured,
    pendingNssai := n.pending,
    alternativeNssai := n.alternative,
    nssrgInformation := n.nssrg,
    snssaiTimeValidity := n.timeValidity,
    onDemandNssai := n.onDemand,
    nsagInformation := n.nsag,
    type6 := t6,
    networkSlicingSubscriptionChanged := n.subscriptionChanged,
    nssaiInclusionMode := n.inclusionMode,
    networkFeatureSupport := some (networkFeatures c f),
    t3502 := c.t3502,
    t3512 := t3512Ie c f,
    t3324 := t3324Ie c f,
    t3447 := t3447Ie c f,
    t3448 := t3448Ie c f,
    nonThreeGppDeregistrationTimer := nonThreeGppTimerIe c f,
    micoIndication := mico,
    ladnInformation := ladn.1,
    sorTransparentContainer := c.sorContainer,
    cagInformation := cagIe c f,
    operatorDefinedAccessCategories := operatorCategoriesIe c,
    extendedEmergencyNumberList := c.extendedEmergencyNumbers,
    negotiatedDrx := drx.1,
    negotiatedNbN1Drx := drx.2.1,
    negotiatedExtendedDrx := drx.2.2,
    negotiatedWusAssistance := pa.1,
    negotiatedPeipsAssistance := pa.2.1,
    negotiatedLpWuspsAssistance := pa.2.2,
    lpWusStatus := lpWusStatusIe c f,
    ueRadioCapabilityId := rc.1,
    ueRadioCapabilityIdDeletion := rc.2,
    truncated5gStmsiConfiguration := truncatedIe c f,
    serviceLevelAa := serviceLevelAaIe c f,
    listOfPlmnsDisaster := dis.1,
    disasterRoamingWaitRange := dis.2.1,
    disasterReturnWaitRange := dis.2.2,
    forbiddenTaisRoaming := forb.1,
    forbiddenTaisRegional := forb.2,
    ranTimingSynchronization := ranTimingIe c f,
    discontinuousCoverageMaxTimeOffset := discontinuousOffsetIe c f,
    unavailabilityConfiguration := unavailabilityIe c f,
    featureAuthorization := featureAuthorizationIe c f,
    accessTechnologyUtilizationControl := atuIe c f cellRat,
    cipheringKeyData := cipheringIe c f }

/-- The REGISTRATION ACCEPT, sent only when the AMF is not waiting for the SMSF's
confirmation of the SMS activation (`readyToSend`). -/
def acceptWhenReady (c : AmfConfig) (f : ReqFacts) (cellRat : Nat := 0) : Option RegistrationAccept :=
  if readyToSend c f then some (build c f cellRat) else none

/-! ### The AMF's timer T3550 and the REGISTRATION COMPLETE -/

/-- The AMF starts T3550 and enters 5GMM-COMMON-PROCEDURE-INITIATED when the
message contains an IE that must be acknowledged: a 5G-GUTI, the SOR transparent
container, the operator-defined access category definitions, the extended
emergency number list, the CAG information, the negotiated PEIPS assistance
(UE set RCMAP), LP-WUSPS assistance, LP-WUS status, UE radio capability ID or its
deletion, the truncated 5G-S-TMSI configuration, the service-level-AA pending
indication, a new configured NSSAI, the NSSRG information, time or location
validity information, NSAG information (UE set RCMAN), the alternative NSSAI,
on-demand NSSAI, or the network slicing subscription change indication. -/
@[req "REQ-24501-5.5.1.2.4-054" "REQ-24501-5.5.1.2.4-055" "REQ-24501-5.5.1.2.4-056"
  "REQ-24501-5.5.1.2.4-057" "REQ-24501-5.5.1.2.4-058" "REQ-24501-5.5.1.2.4-060"
  "REQ-24501-5.5.1.2.4-079" "REQ-24501-5.5.1.2.4-082" "REQ-24501-5.5.1.2.4-180"
  "REQ-24501-5.5.1.2.4-194" "REQ-24501-5.5.1.2.4-196" "REQ-24501-5.5.1.2.4-198"
  "REQ-24501-5.5.1.2.4-200" "REQ-24501-5.5.1.2.4-205" "REQ-24501-5.5.1.2.4-212"]
def startsT3550 (f : ReqFacts) (m : RegistrationAccept) : Bool :=
  m.guti.isSome || m.sorTransparentContainer.isSome || m.operatorDefinedAccessCategories.isSome ||
  m.extendedEmergencyNumberList.isSome || m.cagInformation.isSome ||
  (f.caps.rcmap && m.negotiatedPeipsAssistance.isSome) || m.negotiatedLpWuspsAssistance.isSome ||
  m.lpWusStatus.isSome || m.ueRadioCapabilityId.isSome || m.ueRadioCapabilityIdDeletion ||
  m.truncated5gStmsiConfiguration.isSome || (m.serviceLevelAa.map (·.pending)).getD false ||
  m.configuredNssai.isSome || m.nssrgInformation.isSome || m.snssaiTimeValidity.isSome ||
  (m.type6.bind (·.snssaiLocationValidity)).isSome || (f.caps.rcman && m.nsagInformation.isSome) ||
  m.alternativeNssai.isSome || m.onDemandNssai.isSome || m.networkSlicingSubscriptionChanged.isSome

/-- The AMF's context after sending the message (relevant parts). -/
structure AmfCtx where
  state : AmfState
  lpWusDisabled : Bool := false
  validGuti : Option Bytes := none
  validPeips : Option Bytes := none
  validLpWusps : Option Bytes := none
  validRadioCapabilityId : Option Bytes := none
  smsAvailable : Bool := false
  uuaaPending : Bool := false
  /-- The UE is not allowed to request UAS services. -/
  uasNotAllowed : Bool := false
  /-- The negotiated WUS assistance information (UE paging probability), the
  unavailability period duration and start, and the negotiated DRX and NB-N1 mode DRX
  parameters stored in the 5GMM context. -/
  wusAssistance : Option Bytes := none
  unavailabilityDuration : Option Nat := none
  unavailabilityStart : Option Nat := none
  negotiatedDrx : Option Bytes := none
  negotiatedNbN1Drx : Option Bytes := none
  deriving DecidableEq, Repr

/-- The AMF after sending the REGISTRATION ACCEPT: T3550 is started and
5GMM-COMMON-PROCEDURE-INITIATED entered if the message needs acknowledging
(`startsT3550`), otherwise the AMF is in 5GMM-REGISTERED. The SMS availability, the
pending UUAA procedure, the UAS restriction, the negotiated WUS assistance
information, the unavailability period and start, and the negotiated DRX parameters
(replacing the stored ones) are stored in the context. -/
@[req "REQ-24501-5.5.1.2.4-054" "REQ-24501-5.5.1.2.4-081" "REQ-24501-5.5.1.2.4-085"]
def amfAfterSend (c : AmfConfig) (f : ReqFacts) (a : AmfCtx) (m : RegistrationAccept) :
    AmfCtx × List (TimerCmd AmfTimer) :=
  let a1 : AmfCtx := { a with smsAvailable := m.registrationResult.smsAllowed, uuaaPending := (m.serviceLevelAa.map (·.pending)).getD a.uuaaPending, uasNotAllowed := a.uasNotAllowed || uasNotAllowedMark c f, wusAssistance := (wusDetermined c f).orElse fun _ => a.wusAssistance, unavailabilityDuration := (m.unavailabilityConfiguration.bind (·.duration)).orElse fun _ => a.unavailabilityDuration, unavailabilityStart := (m.unavailabilityConfiguration.bind (·.start)).orElse fun _ => a.unavailabilityStart, negotiatedDrx := m.negotiatedDrx.orElse fun _ => a.negotiatedDrx, negotiatedNbN1Drx := m.negotiatedNbN1Drx.orElse fun _ => a.negotiatedNbN1Drx }
  if startsT3550 f m then
    ({ a1 with state := .commonProcedureInitiated }, [.start .t3550 c.t3550])
  else ({ a1 with state := .registered }, [])

/-- Upon the REGISTRATION COMPLETE the AMF stops T3550 and enters
5GMM-REGISTERED. The 5G-GUTI, PEIPS and LP-WUSPS assistance information and UE
radio capability ID sent in the ACCEPT become valid; a valid LP-WUS status
"disabled" is stored in the context, "enabled" deletes it. -/
@[req "REQ-24501-5.5.1.2.4-131" "REQ-24501-5.5.1.2.4-132" "REQ-24501-5.5.1.2.4-133"
  "REQ-24501-5.5.1.2.4-134" "REQ-24501-5.5.1.3.4-152" "REQ-24501-5.5.1.3.4-153"
  "REQ-24501-5.5.1.3.4-154" "REQ-24501-5.5.1.3.4-155"]
def amfOnComplete (a : AmfCtx) (m : RegistrationAccept) : AmfCtx × List (TimerCmd AmfTimer) :=
  ({ a with state := .registered,
            lpWusDisabled := match m.lpWusStatus with | some d => d | none => a.lpWusDisabled,
            validGuti := m.guti.orElse fun _ => a.validGuti,
            validPeips := m.negotiatedPeipsAssistance.orElse fun _ => a.validPeips,
            validLpWusps := m.negotiatedLpWuspsAssistance.orElse fun _ => a.validLpWusps,
            validRadioCapabilityId := m.ueRadioCapabilityId.orElse fun _ => a.validRadioCapabilityId },
   [.stop .t3550])

/-! ## The UE side -/

/-- Where an access identity configured for MPS or MCS applies. -/
inductive AidScope where
  | allNgRan
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- The mode for interworking with EPS (clause 5.5.1.2.4). -/
inductive InterworkMode where
  | singleRegistration
  | dualRegistrationAllowed
  deriving DecidableEq, Repr

/-- The kinds of rejected NSSAI the UE stores (clause 4.6.2.2). -/
inductive RejectedKind where
  /-- For the current PLMN or SNPN (over any access). -/
  | currentPlmn
  /-- For the current registration area. -/
  | currentRegistrationArea
  /-- For the failed or revoked NSSAA. -/
  | nssaaFailed
  /-- For the maximum number of UEs reached. -/
  | maxUes
  deriving DecidableEq, Repr

/-- Outputs of the UE's handling that other clauses or layers define. -/
inductive UeAction where
  /-- Send REGISTRATION COMPLETE (clause 5.5.1.2.4; the SOR acknowledgement
  carries the ME support indicators). -/
  | sendRegistrationComplete (sorAck : Option (Bool × Bool × Bool))
  | stopTimer (t : UeTimer)
  /-- Use the value as the periodic registration update timer T3512 (`.deactivated`
  stops it), or as the non-3GPP de-registration timer. -/
  | useTimerValue (t : UeTimer) (v : Gt)
  /-- Use the value as active timer T3324. -/
  | useActiveTimer (v : Gt)
  /-- Store the new T3447 value, erase the previous one. -/
  | storeT3447 (v : Gt)
  /-- Erase any stored T3447 value and stop T3447 if running. -/
  | eraseT3447
  | stopT3448
  | startT3448 (v : Gt)
  /-- Reset the PLMN-specific attempt counter of the PLMN for the access
  (TS 23.122), or of the PLMN with disaster condition. -/
  | resetPlmnAttemptCounter (plmn : Bytes) (a : Access)
  | resetPlmnN1AttemptCounter (plmn : Bytes) (a : Access)
  | resetSnpnAttemptCounter (snpn : Bytes) (a : Access)
  /-- Act as described in clause 5.3.5 (service area restrictions). -/
  | applyServiceAreaRestrictions (ie : Bytes)
  | storeLadnInformation (l : List LadnEntry)
  | storeExtendedLadn (l : List ExtLadnEntry)
  /-- Treat all TAIs of the current PLMN as the registration area. -/
  | allTaisOfPlmnAreRegistrationArea
  | provideGutiToLowerLayer3gpp (guti : Bytes)
  /-- Consider itself registered to the access type(s). -/
  | registeredOver (r : RegAccessResult)
  | smsAllowedForBothAccesses (allowed : Bool)
  /-- Remove the PLMN from the forbidden PLMN list(s) (clause 5.3.13A). -/
  | removeFromForbiddenPlmnLists (plmn : Bytes)
  | storeCagInformation (ie : CagInfo) (replaceAll : Bool)
  | removeVplmnCagEntry (plmn : Bytes)
  /-- Search for a suitable cell (TS 38.304 / 36.304) with the updated CAG
  information list. -/
  | searchSuitableCell
  /-- Apply the PLMN selection process of TS 23.122. -/
  | plmnSelection
  | indicateLpWusStatus (disabled : Bool)
  /-- Indicate to the lower layers that paging indication for voice services is
  supported or not. -/
  | pagingIndicationToLowerLayers (supported : Bool)
  /-- Operate in the mode for interworking with EPS. -/
  | interworkMode (m : InterworkMode)
  /-- Store the interworking without N26 indicator (annex C.1), valid in the entire
  PLMN and its equivalent PLMNs. -/
  | storeIwkN26 (supported : Bool)
  /-- Provide the network features to the upper layers (IMS voice over PS
  session, emergency services support, emergency services fallback, location
  services, ATSSS, non-3GPP access path switching). -/
  | provideToUpperLayers (n : NetworkFeatureSupport)
  /-- Locally release the MA PDU session, if any (ATSSS not supported). -/
  | releaseMaPduSession
  /-- Do not perform the registration for mobility registration update for
  non-3GPP access path switching. -/
  | noMobilityRegistrationForNaps
  | actAsAccessIdentity (id : Nat) (scope : AidScope) (snpn : Bool)
  /-- Store the NSSAI of the kind in the 5GMM storage of clause 4.6.2.2, for each
  of the PLMNs/SNPN identities. -/
  | storeAllowedNssai (nets : List Bytes) (area : List Bytes) (l : List Bytes)
  | deleteAllowedNssai
  | storeConfiguredNssai (l : List Bytes)
  | storePendingNssai (nets : List Bytes) (l : List Bytes)
  | deletePendingNssai (nets : List Bytes)
  | storeRejectedNssai (k : RejectedKind) (l : List RejectedSnssai)
  | storePartiallyRejectedNssai (l : List Bytes)
  | storePartiallyAllowedNssai (l : List Bytes)
  | storeAlternativeNssai (l : List (Bytes × Bytes))
  | storeNsag (ie : Bytes)
  | storeNssrg (ie : Bytes)
  | deleteNssrg
  | storeLocationValidity (ie : Bytes)
  | deleteLocationValidity
  | storeTimeValidity (ie : Bytes)
  | deleteTimeValidity
  | storeOnDemandNssai (ie : Bytes)
  | deleteOnDemandNssai
  /-- Stop the slice deregistration inactivity timer, if running, for each of the
  S-NSSAIs deleted from the on-demand NSSAI. -/
  | stopSliceDeregistrationInactivityTimers (l : List Bytes)
  /-- Delete the network slicing information and the NSSAI inclusion mode of every
  PLMN or SNPN except the current one. -/
  | deleteNetworkSlicingInformationExceptCurrent
  /-- Remove all tracking areas from the list of "5GS forbidden tracking areas for
  roaming" that were added because of the rejection of an S-NSSAI as "not available
  in the current registration area". -/
  | removeForbiddenTaisAddedForRejectedSnssai
  | setNssaiInclusionMode (m : InclusionMode)
  /-- Back-off timer T3526 for an S-NSSAI of the "maximum number of UEs" rejected
  NSSAI: stop it, start it with the value, or remove the S-NSSAI on expiry. -/
  | stopT3526 (snssai : Bytes)
  | startT3526 (snssai : Bytes) (ticks : Nat)
  /-- Remove the S-NSSAI from the rejected NSSAI for the maximum number of UEs
  reached (upon expiry of T3526). -/
  | removeRejectedMaxUes (snssai : Bytes)
  /-- Do not initiate 5GSM procedures (except emergency services), service
  requests (except cases f, i, m, o of 5.6.1.1) and NAS transport procedures
  (except the listed payload types) until an allowed or partially allowed NSSAI is
  received. -/
  | restrictProceduresUntilAllowedNssai
  | storeOperatorAccessCategories (l : List Bytes)
  | deleteOperatorAccessCategories
  | storeTruncated5gStmsiConfiguration (ie : Bytes)
  | storeUeRadioCapabilityId (ie : Bytes)
  /-- Delete the network-assigned UE radio capability IDs of the RPLMN or RSNPN
  (`net`) and, if the UE supports access to an SNPN using credentials from a
  credentials holder, of the equivalent SNPNs or both, of the selected entry of the
  "list of subscriber data" or the selected PLMN subscription. -/
  | deleteNetworkAssignedRadioCapabilityIds (net : Bytes) (equivalentAndSubscriberData : Bool)
  /-- After the completion of the ongoing registration procedure, initiate a
  registration procedure for mobility and periodic registration update (clause
  5.5.1.3.2) over the existing N1 NAS signalling connection. -/
  | initiateMobilityRegistrationOverExistingConnection
  | uuaaPending
  /-- Do not attempt another registration procedure for UAS services until the
  UUAA-MM procedure is completed. -/
  | noRegistrationForUasUntilUuaaCompleted
  /-- Do not establish a PDU session for USS or C2 communication until the UUAA-MM
  procedure is completed successfully. -/
  | noUssOrC2PduSessionUntilUuaaSuccess
  | uuaaNotTriggered
  /-- Locally release the established N1 NAS signalling connection. -/
  | releaseN1Locally
  /-- SOR (TS 23.122 annex C, TS 33.501, annex C of TS 24.501). -/
  | sorStoreCounter (n : Nat)
  | sorProceedAnnexC
  | sorReplaceOperatorControlledPlmnSelector (payload : Bytes)
  | sorSecuredPacketToUicc (payload : Bytes)
  | sorReplaceSnpnSi (ie : Bytes)
  | sorReplaceSnpnSiLs (ie : Bytes)
  | sorStoreCmci (ie : Option Bytes)
  | sorDiscard
  | disasterStorePlmnList (l : List Bytes) (rplmn : Bytes) (store : Bool)
  | disasterDeletePlmnList (rplmn : Bytes)
  | disasterStoreWaitRange (ie : Bytes)
  | disasterStoreReturnWaitRange (ie : Bytes)
  | considerRegisteredForNormalService
  | considerRegisteredForDisasterRoaming
  /-- Initiate the registration procedure for mobility and periodic registration
  update indicating S1 mode support (clause 5.5.1.3.2). -/
  | initiateMobilityRegistrationS1
  | storeForbiddenTaisRoaming (l : List Bytes)
  | storeForbiddenTaisRegional (l : List Bytes)
  /-- Operate as specified in clauses 5.3.1.4, 5.5.1.3.2 and 5.6.1.1. -/
  | reconnectRanTiming
  | replaceDiscontinuousCoverageOffset (v : Nat)
  | unavailabilityDueToDiscontinuousCoverage
  | useUnavailabilityDuration (v : Nat) (replaceUeValue : Bool)
  | useUnavailabilityStart (v : Nat) (replaceUeValue : Bool)
  | informLowerLayersMbsrAuthorization (authorized : Bool)
  | storeAtuControl (plmn : Bytes) (ie : AtuControl)
  | deleteAtuControl (plmn : Bytes)
  deriving DecidableEq, Repr

/-- The access class of the registration, for the default NSSAI inclusion mode. -/
inductive AccessClass where
  | threeGpp
  | untrustedNonThreeGpp
  | trustedNonThreeGpp
  | wireline5gRg
  deriving DecidableEq, Repr

/-- The UE's configuration and the facts of its own REGISTRATION REQUEST that the
handling of the ACCEPT depends on. Implementation choices ("may") are fields. -/
structure UeConfig where
  /-- The access over which the message was received. -/
  access : Access
  /-- The registration type of the procedure. -/
  kind : Kind
  /-- The capabilities the UE indicated in its request. -/
  caps : Caps := {}
  /-- The PLMN or SNPN identity of the registered network that sent the message. -/
  registeredNet : Bytes
  /-- The forbidden PLMN list (clause 5.3.13A); the permanently and temporarily
  forbidden SNPN lists, and those for localized services in SNPN. -/
  forbiddenPlmns : List Bytes := []
  forbiddenSnpns : List Bytes := []
  forbiddenSnpnsLs : List Bytes := []
  /-- The SNPN is one selected for localized services in SNPN. -/
  isLsSnpn : Bytes → Bool := fun _ => false
  /-- The UE is registered over the other access on the same PLMN or SNPN. -/
  otherAccessSameNet : Bool := false
  /-- The UE is in 5GMM-REGISTERED over both accesses in the same PLMN. -/
  bothAccessesRegisteredSamePlmn : Bool := false
  snpnAccessMode : Bool := false
  usingCpCiot : Bool := false
  nbN1Mode : Bool := false
  dualRegistrationSupported : Bool := false
  /-- "May": the UE operates in dual-registration mode when it supports it and the
  network allows it. -/
  chooseDualRegistration : Bool := true
  /-- The UE supports access to an SNPN using credentials from a credentials
  holder. -/
  supportsCredentialsHolderSnpn : Bool := false
  /-- The S-NSSAIs of the stored on-demand NSSAI, and the S-NSSAIs of an On-demand
  NSSAI IE. -/
  storedOnDemandSnssais : List Bytes := []
  onDemandSnssaisOf : Bytes → List Bytes := fun _ => []
  supportsMint : Bool := false
  hasCaaUavId : Bool := false
  isHplmnOrEhplmn : Bool := true
  viaCagCell : Bool := false
  /-- One of the CAG-IDs supported by the current CAG cell is authorized. -/
  currentCellCagAuthorized : Bool := true
  emergencyHandoverRegistration : Bool := false
  /-- The UE is capable of the feature (for the indications to the upper layers). -/
  imsVoicePsCapable : Bool := false
  lcsCapable : Bool := false
  atsssCapable : Bool := false
  napsCapable : Bool := false
  /-- The UE's USIM (or the ME for SNPN) is configured to receive the SOR
  transparent container. -/
  sorExpected : Bool := false
  sorIntegrityOk : Bool := true
  sorCounterOk : Bool := true
  /-- The UE attempts obtaining service on another PLMN or SNPN (TS 23.122
  annex C). -/
  seeksOtherNet : Bool := false
  supportsSorSnpnSi : Bool := false
  supportsSorSnpnSiLs : Bool := false
  /-- "May" choices. -/
  setSorSnpnSi : Bool := false
  storeDisasterPlmnList : Bool := false
  acceptNetworkUnavailabilityValues : Bool := true
  implementsDiscontinuousUnavailability : Bool := true
  supportsUnavailabilityType : Bool := true
  /-- The implementation specific T3526 value, in ticks. -/
  implementationBackoff : Nat := 0
  /-- The PLMN with disaster condition determined by the UE (disaster roaming). -/
  disasterPlmn : Bytes := []
  storedInclusionMode : Option InclusionMode := none
  accessClass : AccessClass := .threeGpp
  /-- "May": release the N1 NAS signalling connection after the REGISTRATION
  COMPLETE when attempting service on another PLMN or SNPN after a valid SOR. -/
  releaseN1OnSor : Bool := false
  isMbsr : Bool := false
  /-- The PLMN identity of a TAI. -/
  taiPlmn : Bytes → Bytes := fun t => t.take 3

/-- Is the state a 5GMM-REGISTERED state? -/
def isRegisteredState : UeState → Bool
  | .registered _ => true
  | _ => false

/-- The registered PLMN/SNPN and its equivalent ones in the message. -/
def netsOf (cfg : UeConfig) (m : RegistrationAccept) : List Bytes :=
  (cfg.registeredNet :: (m.equivalentPlmns.getD [] ++ m.equivalentSnpns.getD [])).eraseDups

/-- The PLMNs/SNPN for which the UE stores network slicing information: the
registered one and the equivalent PLMNs to which TAIs of the registration area of the
message belong. -/
def nssaiNetsOf (cfg : UeConfig) (m : RegistrationAccept) : List Bytes :=
  (cfg.registeredNet :: (m.equivalentPlmns.getD []).filter fun p => (m.taiList.getD []).any fun t => cfg.taiPlmn t == p).eraseDups

/-- The registered network and all its equivalent PLMNs. -/
def equivalentNetsOf (cfg : UeConfig) (m : RegistrationAccept) : List Bytes :=
  (cfg.registeredNet :: m.equivalentPlmns.getD []).eraseDups

/-- The 5GMM substate entered because of the CAG information list: 5GMM-REGISTERED
.LIMITED-SERVICE or .PLMN-SEARCH, if the UE supports CAG and the message contains
a CAG information list. -/
def cagOutcome (cfg : UeConfig) (m : RegistrationAccept) : Option RegSub :=
  match m.cagInformation with
  | none => none
  | some info =>
    if !cfg.caps.cag then none else
    let exempt := cfg.kind = .emergency || cfg.emergencyHandoverRegistration
    match info.entries.find? (·.plmn = cfg.registeredNet) with
    | some e =>
      let authorized := !e.allowedCagIds.isEmpty
      let strict :=
        if !e.onlyViaCag then some RegSub.limitedService
        else if authorized then some RegSub.limitedService
        else if exempt then none else some RegSub.plmnSearch
      if cfg.viaCagCell then
        if cfg.currentCellCagAuthorized then none else strict
      else if e.onlyViaCag then strict else none
    | none => if cfg.viaCagCell then some RegSub.limitedService else none

/-- The new list of equivalent PLMNs: the received list without the PLMNs of the
forbidden PLMN list (unless emergency or disaster roaming), with the registered
PLMN added; empty if the message has no list. -/
@[req "REQ-24501-5.5.1.2.4-011" "REQ-24501-5.5.1.2.4-012" "REQ-24501-5.5.1.2.4-013"
  "REQ-24501-5.5.1.2.4-014" "REQ-24501-5.5.1.2.4-015"]
def newEquivalentPlmns (cfg : UeConfig) (m : RegistrationAccept) : List Bytes :=
  match m.equivalentPlmns with
  | none => []
  | some l =>
    let l1 := if cfg.kind != .emergency && cfg.kind != .disasterRoaming then l.filter (· ∉ cfg.forbiddenPlmns) else l
    l1 ++ (if cfg.registeredNet ∈ l1 then [] else [cfg.registeredNet])

/-- The new list of equivalent SNPNs: the received list without the SNPNs of the
applicable forbidden SNPN lists (unless emergency or onboarding), with the
registered SNPN added; empty if the message has no list. -/
@[req "REQ-24501-5.5.1.2.4-019" "REQ-24501-5.5.1.2.4-020" "REQ-24501-5.5.1.2.4-021"
  "REQ-24501-5.5.1.2.4-022" "REQ-24501-5.5.1.2.4-023" "REQ-24501-5.5.1.2.4-024"
  "REQ-24501-5.5.1.2.4-025"]
def newEquivalentSnpns (cfg : UeConfig) (m : RegistrationAccept) : List Bytes :=
  match m.equivalentSnpns with
  | none => []
  | some l =>
    let bad (s : Bytes) : Bool := if cfg.isLsSnpn s then s ∈ cfg.forbiddenSnpnsLs else s ∈ cfg.forbiddenSnpns
    let l1 := if cfg.kind != .emergency && cfg.kind != .snpnOnboarding then l.filter fun s => !bad s else l
    l1 ++ (if cfg.registeredNet ∈ l1 then [] else [cfg.registeredNet])

/-- The new TAI list: the received one, replacing the old one; "all PLMN
registration area allocated" deletes it (all TAIs of the current PLMN are the
registration area); unchanged if the message has neither. -/
@[req "REQ-24501-5.5.1.2.4-006" "REQ-24501-5.5.1.3.4-024"]
def newTaiList (old : List Bytes) (m : RegistrationAccept) : List Bytes :=
  if (m.micoIndication.map (·.allPlmnRegistrationArea)).getD false then []
  else m.taiList.getD old

/-- The access data after the message: the 5G-GUTI and TAI list stored, 5U1
UPDATED, 5GMM-REGISTERED (with the substate of the CAG handling). -/
def newAccessData (cfg : UeConfig) (m : RegistrationAccept) (d : AccessData) : AccessData :=
  { d with state := .registered ((cagOutcome cfg m).getD .normalService), updateStatus := .updated, guti := m.guti.orElse fun _ => d.guti, taiList := newTaiList d.taiList m }

/-- The other access when the result indicates a single access: if the UE is in
5GMM-REGISTERED over the other access on the same PLMN or SNPN, it enters
5GMM-DEREGISTERED.ATTEMPTING-REGISTRATION there with 5U2 NOT UPDATED. -/
@[req "REQ-24501-5.5.1.2.4-142" "REQ-24501-5.5.1.2.4-144" "REQ-24501-5.5.1.3.4-166"
  "REQ-24501-5.5.1.3.4-168"]
def otherAccessUpdate (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) : UeMm :=
  let dereg (d : AccessData) : AccessData :=
    if isRegisteredState d.state && cfg.otherAccessSameNet then
      { d with state := .deregistered .attemptingRegistration, updateStatus := .notUpdated }
    else d
  match m.registrationResult.access with
  | .threeGpp => u.modAcc .nonThreeGpp dereg
  | .nonThreeGpp => u.modAcc .threeGpp dereg
  | .both => u

/-- The counters reset upon the message: the registration attempt counter (in
`UeMm`), the "invalid for GPRS and non-GPRS services" counters for 3GPP access,
the "USIM invalid for 5GS over non-3GPP" counter for non-3GPP access, and, for an
SNPN, the "entry for the current SNPN considered invalid" counter of the access. -/
@[req "REQ-24501-5.5.1.2.4-102" "REQ-24501-5.5.1.2.4-103" "REQ-24501-5.5.1.2.4-106"
  "REQ-24501-5.5.1.2.4-107" "REQ-24501-5.5.1.3.4-111" "REQ-24501-5.5.1.3.4-112"
  "REQ-24501-5.5.1.3.4-115" "REQ-24501-5.5.1.3.4-116"]
def resetCounters (cfg : UeConfig) (net : NetKind) (c : Counters) : Counters :=
  let c1 : Counters :=
    match cfg.access with
    | .threeGpp => { c with gprs := 0, nonGprs := 0 }
    | .nonThreeGpp => { c with nonThreeGpp := 0 }
  match net, cfg.access with
  | .plmn, _ => c1
  | .snpn _ _, .threeGpp => { c1 with snpnThreeGpp := 0 }
  | .snpn _ _, .nonThreeGpp => { c1 with snpnNonThreeGpp := 0 }

/-- The lists of equivalent PLMNs (PLMN) or SNPNs (SNPN) replaced. -/
@[req "REQ-24501-5.5.1.2.4-011" "REQ-24501-5.5.1.2.4-019"]
def setLists (cfg : UeConfig) (m : RegistrationAccept) (u : UeMm) : UeMm :=
  match u.net with
  | .plmn => { u with ePlmns := newEquivalentPlmns cfg m }
  | .snpn _ _ => { u with eSnpns := newEquivalentSnpns cfg m }

/-- The counters reset, the registration attempt counter reset to zero, the SUCI
deleted if a 5G-GUTI was received. -/
def finish (cfg : UeConfig) (m : RegistrationAccept) (u : UeMm) : UeMm :=
  { u with counters := resetCounters cfg u.net u.counters, registrationAttempts := 0, suci := if m.guti.isSome then none else u.suci }

/-- The UE's 5GMM context after handling the REGISTRATION ACCEPT: the registration
attempt counter and the counters are reset, the lists of equivalent PLMNs or SNPNs
are replaced, the 5G-GUTI and TAI list stored, the SUCI deleted if a 5G-GUTI was
received, and the state is 5GMM-REGISTERED with 5U1 UPDATED. -/
def ueState (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) : UeMm :=
  finish cfg m (setLists cfg m ((otherAccessUpdate cfg u m).modAcc cfg.access (newAccessData cfg m)))

/-! ### The UE's actions -/

/-- Reset of the PLMN-specific attempt counter and the PLMN-specific N1 mode
attempt counter of the PLMN for the access, or (disaster roaming) of the PLMN with
disaster condition; the SNPN-specific attempt counter for an SNPN. -/
@[req "REQ-24501-5.5.1.2.4-100" "REQ-24501-5.5.1.2.4-101" "REQ-24501-5.5.1.2.4-104"
  "REQ-24501-5.5.1.2.4-105" "REQ-24501-5.5.1.3.4-109" "REQ-24501-5.5.1.3.4-110"
  "REQ-24501-5.5.1.3.4-113" "REQ-24501-5.5.1.3.4-114"]
def counterActions (cfg : UeConfig) (net : NetKind) : List UeAction :=
  match net with
  | .plmn =>
    if cfg.kind = .disasterRoaming then [.resetPlmnAttemptCounter cfg.disasterPlmn cfg.access]
    else [.resetPlmnAttemptCounter cfg.registeredNet cfg.access, .resetPlmnN1AttemptCounter cfg.registeredNet cfg.access]
  | .snpn _ _ => [.resetSnpnAttemptCounter cfg.registeredNet cfg.access]

/-- The timers set from the IEs: T3512, T3324 and the non-3GPP de-registration
timer. -/
@[req "REQ-24501-5.5.1.2.4-108" "REQ-24501-5.5.1.2.4-109" "REQ-24501-5.5.1.2.4-110"
  "REQ-24501-5.5.1.3.4-117" "REQ-24501-5.5.1.3.4-119" "REQ-24501-5.5.1.3.4-121"]
def timerActions (m : RegistrationAccept) : List UeAction :=
  (match m.t3512 with | some v => [.useTimerValue .t3512 v] | none => []) ++
  (match m.t3324 with | some v => [.useActiveTimer v] | none => []) ++
  (match m.nonThreeGppDeregistrationTimer with | some v => [.useTimerValue .nonThreeGppDeregistration v] | none => [])

/-- A received 5G-GUTI: stop T3519, and provide the 5G-GUTI to the lower layer of
3GPP access if the message was received over non-3GPP access and the UE is
registered in both accesses in the same PLMN. -/
@[req "REQ-24501-5.5.1.2.4-112" "REQ-24501-5.5.1.3.4-125"]
def gutiActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  match m.guti with
  | none => []
  | some g =>
    .stopTimer .t3519 ::
      (if cfg.access = .nonThreeGpp && cfg.bothAccessesRegisteredSamePlmn then [.provideGutiToLowerLayer3gpp g] else [])

/-- Service area restrictions, LADN information and extended LADN information. -/
@[req "REQ-24501-5.5.1.2.4-009" "REQ-24501-5.5.1.2.4-048" "REQ-24501-5.5.1.2.4-049"
  "REQ-24501-5.5.1.3.4-052" "REQ-24501-5.5.1.3.4-331" "REQ-24501-5.5.1.3.4-333"]
def areaActions (m : RegistrationAccept) : List UeAction :=
  (match m.serviceAreaList with | some ie => [.applyServiceAreaRestrictions ie] | none => []) ++
  (match m.ladnInformation with | some l => [.storeLadnInformation l] | none => []) ++
  (match m.type6.bind (·.extendedLadn) with | some l => [.storeExtendedLadn l] | none => [])

/-- "All PLMN registration area allocated". -/
def micoActions (m : RegistrationAccept) : List UeAction :=
  if (m.micoIndication.map (·.allPlmnRegistrationArea)).getD false then [.allTaisOfPlmnAreRegistrationArea] else []

/-- The registered PLMN is removed from the forbidden PLMN list(s) (not for an
emergency registration, not for disaster roaming unless accepted as a
registration for normal service). -/
@[req "REQ-24501-5.5.1.2.4-027" "REQ-24501-5.5.1.2.4-354" "REQ-24501-5.5.1.3.4-489"]
def forbiddenActions (cfg : UeConfig) (net : NetKind) (m : RegistrationAccept) : List UeAction :=
  let normal := (cfg.kind != .emergency && cfg.kind != .disasterRoaming) ||
    m.registrationResult.disaster = some .acceptedAsNormalRegistration
  match net with
  | .plmn => if normal then [.removeFromForbiddenPlmnLists cfg.registeredNet] else []
  | .snpn _ _ => []

/-- The access type(s) the UE considers itself registered to, the SMS allowed bit
for both accesses, and the outcome of a disaster roaming registration. -/
@[req "REQ-24501-5.5.1.2.4-141" "REQ-24501-5.5.1.2.4-143" "REQ-24501-5.5.1.2.4-145"
  "REQ-24501-5.5.1.2.4-353" "REQ-24501-5.5.1.2.4-355" "REQ-24501-5.5.1.2.4-356"]
def resultActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  [.registeredOver m.registrationResult.access, .smsAllowedForBothAccesses m.registrationResult.smsAllowed] ++
  (if cfg.kind = .disasterRoaming then
    match m.registrationResult.disaster with
    | some .acceptedAsNormalRegistration =>
      .considerRegisteredForNormalService :: (if cfg.caps.s1Mode then [.initiateMobilityRegistrationS1] else [])
    | some .noAdditionalInformation => [.considerRegisteredForDisasterRoaming]
    | none => []
  else [])

/-- The NSSAI inclusion mode: the one in the IE; else the stored one; else the
default of the access (D for 3GPP and trusted non-3GPP access, B for untrusted
non-3GPP access and for a 5G-RG over wireline access). -/
@[req "REQ-24501-5.5.1.2.4-321" "REQ-24501-5.5.1.2.4-322" "REQ-24501-5.5.1.2.4-323"
  "REQ-24501-5.5.1.2.4-324" "REQ-24501-5.5.1.2.4-325" "REQ-24501-5.5.1.2.4-326"]
def inclusionModeOf (cfg : UeConfig) (m : RegistrationAccept) : InclusionMode :=
  match m.nssaiInclusionMode with
  | some x => x
  | none =>
    match cfg.storedInclusionMode with
    | some x => x
    | none =>
      match cfg.accessClass with
      | .threeGpp => .d
      | .trustedNonThreeGpp => .d
      | .untrustedNonThreeGpp => .b
      | .wireline5gRg => .b

/-- The back-off handling of the S-NSSAIs rejected for the maximum number of UEs:
unless the back-off value is zero the S-NSSAI is stored in the rejected NSSAI for
the maximum number of UEs; T3526 for the S-NSSAI is stopped and started with the
received value (neither zero nor deactivated) or an implementation specific value
if none is received. -/
@[req "REQ-24501-5.5.1.2.4-221" "REQ-24501-5.5.1.2.4-222" "REQ-24501-5.5.1.2.4-223"
  "REQ-24501-5.5.1.3.4-240" "REQ-24501-5.5.1.3.4-241" "REQ-24501-5.5.1.3.4-242"]
def maxUesActions (cfg : UeConfig) (l : List RejectedSnssai) : List UeAction :=
  let one (r : RejectedSnssai) : List UeAction :=
    match r.backoff with
    | some (.ticks 0) => []
    | some .deactivated => [.storeRejectedNssai .maxUes [r], .stopT3526 r.snssai]
    | some (.ticks n) => [.storeRejectedNssai .maxUes [r], .stopT3526 r.snssai, .startT3526 r.snssai n]
    | none => [.storeRejectedNssai .maxUes [r], .stopT3526 r.snssai, .startT3526 r.snssai cfg.implementationBackoff]
  (l.filter (·.cause = .maxUes)).flatMap one

/-- Upon expiry of the timer T3526 associated with an S-NSSAI, the UE removes the
S-NSSAI from the rejected NSSAI for the maximum number of UEs reached. -/
@[req "REQ-24501-5.5.1.2.4-224" "REQ-24501-5.5.1.3.4-243"]
def t3526Expiry (snssai : Bytes) : List UeAction := [.removeRejectedMaxUes snssai]

/-- The rejected NSSAI of the message (in either IE) stored by kind. -/
def rejectedActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  let l := m.rejectedNssai.getD [] ++ m.extendedRejectedNssai.getD []
  let of_ (c : RejCause) := l.filter (·.cause = c)
  let st (k : RejectedKind) (c : RejCause) : List UeAction := if (of_ c).isEmpty then [] else [.storeRejectedNssai k (of_ c)]
  st .currentPlmn .currentPlmn ++ st .currentRegistrationArea .currentRegistrationArea ++
    st .nssaaFailed .nssaaFailed ++ maxUesActions cfg l

/-- The network slicing information (also the rule of clause 5.5.1.3.4): stored with
the PLMN identity of the registered PLMN (and each equivalent PLMN with a TAI in the
registration area) and the registration area; deleted when absent where the clause
says so, the pending NSSAI for all equivalent PLMNs. -/
@[req "REQ-24501-5.5.1.2.4-152" "REQ-24501-5.5.1.2.4-201" "REQ-24501-5.5.1.2.4-207"
  "REQ-24501-5.5.1.2.4-209" "REQ-24501-5.5.1.2.4-213" "REQ-24501-5.5.1.2.4-238"
  "REQ-24501-5.5.1.2.4-240" "REQ-24501-5.5.1.2.4-241" "REQ-24501-5.5.1.2.4-242"
  "REQ-24501-5.5.1.2.4-243" "REQ-24501-5.5.1.2.4-244" "REQ-24501-5.5.1.2.4-245"
  "REQ-24501-5.5.1.2.4-246" "REQ-24501-5.5.1.2.4-247" "REQ-24501-5.5.1.2.4-248"
  "REQ-24501-5.5.1.2.4-249" "REQ-24501-5.5.1.3.4-178" "REQ-24501-5.5.1.3.4-232"
  "REQ-24501-5.5.1.3.4-261" "REQ-24501-5.5.1.3.4-269" "REQ-24501-5.5.1.3.4-270"
  "REQ-24501-5.5.1.3.4-271" "REQ-24501-5.5.1.3.4-272" "REQ-24501-5.5.1.3.4-273"
  "REQ-24501-5.5.1.3.4-274" "REQ-24501-5.5.1.3.4-275" "REQ-24501-5.5.1.3.4-276"
  "REQ-24501-5.5.1.3.4-277" "REQ-24501-5.5.1.3.4-278" "REQ-24501-5.5.1.3.4-281"
  "REQ-24501-5.5.1.3.4-287" "REQ-24501-5.5.1.3.4-289"]
def nssaiActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  let nets := nssaiNetsOf cfg m
  let conf := m.configuredNssai.isSome
  let loc := m.type6.bind (·.snssaiLocationValidity)
  (if m.networkSlicingSubscriptionChanged = some true then
    [.deleteNetworkSlicingInformationExceptCurrent, .removeForbiddenTaisAddedForRejectedSnssai] else []) ++
  (match m.allowedNssai with | some l => [.storeAllowedNssai nets (m.taiList.getD []) l] | none => []) ++
  (match m.configuredNssai with | some l => [.storeConfiguredNssai l] | none => []) ++
  (match m.nssrgInformation with | some i => [.storeNssrg i] | none => if conf then [.deleteNssrg] else []) ++
  (match loc with | some i => [.storeLocationValidity i] | none => if conf then [.deleteLocationValidity] else []) ++
  (match m.snssaiTimeValidity with | some i => [.storeTimeValidity i] | none => if conf then [.deleteTimeValidity] else []) ++
  (match m.onDemandNssai with
   | some i => [.storeOnDemandNssai i, .stopSliceDeregistrationInactivityTimers (cfg.storedOnDemandSnssais.filter (· ∉ cfg.onDemandSnssaisOf i))]
   | none => if conf then [.deleteOnDemandNssai, .stopSliceDeregistrationInactivityTimers cfg.storedOnDemandSnssais] else []) ++
  (match m.type6.bind (·.partiallyRejectedNssai) with | some l => [.storePartiallyRejectedNssai l] | none => []) ++
  (match m.type6.bind (·.partiallyAllowedNssai) with | some l => [.storePartiallyAllowedNssai l] | none => []) ++
  (match m.alternativeNssai with | some l => [.storeAlternativeNssai l] | none => []) ++
  (match m.nsagInformation with | some i => [.storeNsag i] | none => []) ++
  (match m.pendingNssai with
   | some l => [.storePendingNssai nets l]
   | none => if m.registrationResult.nssaaToBePerformed then []
             else [.deletePendingNssai (equivalentNetsOf cfg m)])

/-- When the message has "NSSAA to be performed" and a pending NSSAI but neither an
allowed nor a partially allowed NSSAI: the stored allowed NSSAI is deleted and
procedures are restricted until an allowed or partially allowed NSSAI is received. -/
@[req "REQ-24501-5.5.1.2.4-250"]
def restrictActions (m : RegistrationAccept) : List UeAction :=
  if m.registrationResult.nssaaToBePerformed && m.pendingNssai.isSome && m.allowedNssai.isNone &&
      (m.type6.bind (·.partiallyAllowedNssai)).isNone then
    [.deleteAllowedNssai, .restrictProceduresUntilAllowedNssai]
  else []

/-- Where the access identities 1 (MPS) and 2 (MCS) apply: in all NG-RAN of the
registered network and its equivalents when the message is received over 3GPP
access (or over non-3GPP access when registered to the same network over both
accesses); in non-3GPP access when received over non-3GPP access (or over 3GPP
access when registered over both). -/
@[req "REQ-24501-5.5.1.2.4-273" "REQ-24501-5.5.1.2.4-274" "REQ-24501-5.5.1.2.4-275"
  "REQ-24501-5.5.1.2.4-276" "REQ-24501-5.5.1.2.4-277" "REQ-24501-5.5.1.2.4-278"
  "REQ-24501-5.5.1.2.4-279" "REQ-24501-5.5.1.2.4-280" "REQ-24501-5.5.1.3.4-370"
  "REQ-24501-5.5.1.3.4-371" "REQ-24501-5.5.1.3.4-373" "REQ-24501-5.5.1.3.4-374"
  "REQ-24501-5.5.1.3.4-376" "REQ-24501-5.5.1.3.4-377" "REQ-24501-5.5.1.3.4-379"
  "REQ-24501-5.5.1.3.4-380"]
def accessIdActions (cfg : UeConfig) (n : NetworkFeatureSupport) : List UeAction :=
  let all := cfg.access = .threeGpp || cfg.bothAccessesRegisteredSamePlmn
  let non3 := cfg.access = .nonThreeGpp || cfg.bothAccessesRegisteredSamePlmn
  let one (id : Nat) (v : Bool) : List UeAction :=
    if v then
      (if all then [.actAsAccessIdentity id .allNgRan cfg.snpnAccessMode] else []) ++
      (if non3 then [.actAsAccessIdentity id .nonThreeGpp cfg.snpnAccessMode] else [])
    else []
  one 1 n.mpsi ++ one 2 n.mcsi

/-- The network features provided to the upper layers: only those for which the UE
has the capability (IMS voice over PS session, emergency services support and
fallback, location services, ATSSS, non-3GPP access path switching). -/
@[req "REQ-24501-5.5.1.2.4-262" "REQ-24501-5.5.1.2.4-263" "REQ-24501-5.5.1.2.4-264"
  "REQ-24501-5.5.1.2.4-266" "REQ-24501-5.5.1.3.4-353" "REQ-24501-5.5.1.3.4-356"
  "REQ-24501-5.5.1.3.4-357" "REQ-24501-5.5.1.3.4-360"]
def upperLayerFeatures (cfg : UeConfig) (n : NetworkFeatureSupport) : NetworkFeatureSupport :=
  { n with imsVoPs := cfg.imsVoicePsCapable && n.imsVoPs, emc := if cfg.imsVoicePsCapable then n.emc else 0, emf := if cfg.imsVoicePsCapable then n.emf else .notSupported, lcs := cfg.lcsCapable && n.lcs, atsss := cfg.atsssCapable && n.atsss, naps := cfg.napsCapable && n.naps }

/-- The 5GS network feature support IE: operation mode for interworking with EPS
(single-registration mode if the IWK N26 bit says "not supported" or the UE only
supports it; the UE may choose dual-registration mode otherwise), the stored IWK
N26 indicator, the indications to the upper layers and lower layers, local release
of the MA PDU session, access identities. -/
@[req "REQ-24501-5.5.1.2.4-258" "REQ-24501-5.5.1.2.4-259" "REQ-24501-5.5.1.2.4-260"
  "REQ-24501-5.5.1.2.4-265" "REQ-24501-5.5.1.2.4-267" "REQ-24501-5.5.1.3.4-349"
  "REQ-24501-5.5.1.3.4-350" "REQ-24501-5.5.1.3.4-351" "REQ-24501-5.5.1.3.4-358"
  "REQ-24501-5.5.1.3.4-361"]
def featureActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  match m.networkFeatureSupport with
  | none => []
  | some n =>
    (if cfg.caps.s1Mode then
      [.interworkMode (if n.iwkN26 && cfg.dualRegistrationSupported && cfg.chooseDualRegistration then .dualRegistrationAllowed else .singleRegistration),
       .storeIwkN26 n.iwkN26]
     else []) ++
    [.provideToUpperLayers (upperLayerFeatures cfg n)] ++
    (if cfg.atsssCapable && !n.atsss then [.releaseMaPduSession] else []) ++
    (if cfg.napsCapable && !n.naps then [.noMobilityRegistrationForNaps] else []) ++
    [.pagingIndicationToLowerLayers n.pagingIndication] ++
    accessIdActions cfg n

/-- The CAG information list: replaced (HPLMN or EHPLMN) or the serving VPLMN's
entry replaced or removed (other PLMN), stored as in annex C; then search for a
suitable cell or PLMN selection after entering the substate. -/
@[req "REQ-24501-5.5.1.2.4-116" "REQ-24501-5.5.1.2.4-117" "REQ-24501-5.5.1.3.4-129"
  "REQ-24501-5.5.1.3.4-130" "REQ-24501-5.5.1.3.4-131"]
def cagActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  match m.cagInformation with
  | none => []
  | some info =>
    if !cfg.caps.cag then [] else
    (if cfg.isHplmnOrEhplmn then [.storeCagInformation info true]
     else
       match info.entries.find? (·.plmn = cfg.registeredNet) with
       | some e => [.storeCagInformation { info with entries := [e] } false]
       | none => [.removeVplmnCagEntry cfg.registeredNet]) ++
    (match cagOutcome cfg m with
     | some .limitedService => [.searchSuitableCell]
     | some .plmnSearch => [.plmnSelection]
     | _ => [])

/-- The SOR transparent container: with a successful integrity check and SOR
counter check the counter is stored and the behaviour of TS 23.122 annex C
followed (list replacement, secured packet to the UICC, SOR-CMCI); when no list of
preferred PLMNs is provided, in SNPN access operation mode, SOR-SNPN-SI and
SOR-SNPN-SI-LS are replaced, each if present; the content is
discarded if the integrity check fails (a failed SOR counter check also discards it,
TS 33.501). -/
@[req "REQ-24501-5.5.1.2.4-305" "REQ-24501-5.5.1.2.4-306" "REQ-24501-5.5.1.2.4-312"
  "REQ-24501-5.5.1.2.4-314" "REQ-24501-5.5.1.2.4-315" "REQ-24501-5.5.1.2.4-316"
  "REQ-24501-5.5.1.2.4-317" "REQ-24501-5.5.1.2.4-318" "REQ-24501-5.5.1.2.4-319"
  "REQ-24501-5.5.1.3.4-437" "REQ-24501-5.5.1.3.4-438" "REQ-24501-5.5.1.3.4-444"
  "REQ-24501-5.5.1.3.4-445" "REQ-24501-5.5.1.3.4-447" "REQ-24501-5.5.1.3.4-448"
  "REQ-24501-5.5.1.3.4-449" "REQ-24501-5.5.1.3.4-450" "REQ-24501-5.5.1.3.4-451"]
def sorActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  match m.sorTransparentContainer with
  | none => []
  | some s =>
    if !cfg.sorIntegrityOk then [.sorDiscard]
    else if !cfg.sorCounterOk then [.sorDiscard]
    else
      let noList := s.listType = .plmnIdAndAct && !s.listProvided
      [.sorStoreCounter s.counter] ++
      (match s.listType with
       | .plmnIdAndAct => if s.listProvided then [.sorReplaceOperatorControlledPlmnSelector s.payload] else []
       | .securedPacket => [.sorSecuredPacketToUicc s.payload]) ++
      (match s.snpnSi with
       | some i => if noList && cfg.snpnAccessMode then [.sorReplaceSnpnSi i] else []
       | none => []) ++
      (match s.snpnSiLs with
       | some l => if noList && cfg.snpnAccessMode then [.sorReplaceSnpnSiLs l] else []
       | none => []) ++
      (if s.storeCmciInMe && s.cmci.isSome then [.sorStoreCmci s.cmci] else []) ++
      [.sorProceedAnnexC]

/-- The local release of the N1 NAS signalling connection: after the REGISTRATION
COMPLETE when the SOR container fails the integrity check and the UE attempts
service on another network, or (a choice) when a container passing the integrity and
SOR counter checks is received over 3GPP access and the UE attempts service on another
network; immediately when a
SOR container was expected but is absent and the UE attempts service on another
network. A valid container otherwise never causes a release. -/
@[req "REQ-24501-5.5.1.2.4-299" "REQ-24501-5.5.1.2.4-300" "REQ-24501-5.5.1.2.4-301"
  "REQ-24501-5.5.1.2.4-302" "REQ-24501-5.5.1.2.4-303" "REQ-24501-5.5.1.2.4-304"
  "REQ-24501-5.5.1.2.4-307"]
def releasesAfterSor (cfg : UeConfig) (m : RegistrationAccept) : Bool :=
  match m.sorTransparentContainer with
  | none => cfg.sorExpected && cfg.seeksOtherNet
  | some _ =>
    if !cfg.sorIntegrityOk then cfg.sorExpected && cfg.seeksOtherNet
    else cfg.sorCounterOk && cfg.access = .threeGpp && cfg.seeksOtherNet && cfg.releaseN1OnSor

/-- The acknowledgement of the SOR transparent container in the REGISTRATION
COMPLETE, only if an acknowledgement is requested and the container passed the
checks (otherwise its content is discarded): the ME support of SOR-CMCI is always indicated; SOR-SNPN-SI may be
indicated by a UE that supports it and is not in SNPN access operation mode;
SOR-SNPN-SI-LS is indicated by a UE that supports it. -/
@[req "REQ-24501-5.5.1.2.4-309" "REQ-24501-5.5.1.2.4-310" "REQ-24501-5.5.1.2.4-311"
  "REQ-24501-5.5.1.3.4-441" "REQ-24501-5.5.1.3.4-442" "REQ-24501-5.5.1.3.4-443"]
def sorAck (cfg : UeConfig) (m : RegistrationAccept) : Option (Bool × Bool × Bool) :=
  if (m.sorTransparentContainer.map (·.ackRequested)).getD false && cfg.sorIntegrityOk && cfg.sorCounterOk then
    some (true, cfg.supportsSorSnpnSi && !cfg.snpnAccessMode && cfg.setSorSnpnSi, cfg.supportsSorSnpnSiLs)
  else none

/-- The other timers and parameters: operator-defined access categories, T3447,
T3448, truncated 5G-S-TMSI configuration, UE radio capability ID, UUAA, LP-WUS
status, the disaster roaming IEs, forbidden TAIs, RAN timing synchronization,
discontinuous coverage, unavailability, MBSR authorization and access technology
utilization control. -/
@[req "REQ-24501-5.5.1.2.4-129" "REQ-24501-5.5.1.2.4-330" "REQ-24501-5.5.1.2.4-334"
  "REQ-24501-5.5.1.2.4-335" "REQ-24501-5.5.1.2.4-336" "REQ-24501-5.5.1.2.4-338"
  "REQ-24501-5.5.1.2.4-339" "REQ-24501-5.5.1.2.4-341" "REQ-24501-5.5.1.2.4-343"
  "REQ-24501-5.5.1.2.4-344" "REQ-24501-5.5.1.2.4-345" "REQ-24501-5.5.1.2.4-357"
  "REQ-24501-5.5.1.2.4-358" "REQ-24501-5.5.1.2.4-362" "REQ-24501-5.5.1.2.4-363"
  "REQ-24501-5.5.1.2.4-365" "REQ-24501-5.5.1.2.4-366" "REQ-24501-5.5.1.2.4-368"
  "REQ-24501-5.5.1.2.4-369" "REQ-24501-5.5.1.2.4-372" "REQ-24501-5.5.1.2.4-373"
  "REQ-24501-5.5.1.3.4-145" "REQ-24501-5.5.1.3.4-148" "REQ-24501-5.5.1.3.4-149"
  "REQ-24501-5.5.1.3.4-150" "REQ-24501-5.5.1.3.4-425" "REQ-24501-5.5.1.3.4-426"
  "REQ-24501-5.5.1.3.4-428" "REQ-24501-5.5.1.3.4-429" "REQ-24501-5.5.1.3.4-467"
  "REQ-24501-5.5.1.3.4-471" "REQ-24501-5.5.1.3.4-472" "REQ-24501-5.5.1.3.4-476"
  "REQ-24501-5.5.1.3.4-478" "REQ-24501-5.5.1.3.4-479" "REQ-24501-5.5.1.3.4-480"
  "REQ-24501-5.5.1.3.4-503" "REQ-24501-5.5.1.3.4-504"]
def miscActions (cfg : UeConfig) (m : RegistrationAccept) : List UeAction :=
  let nets := netsOf cfg m
  (match m.operatorDefinedAccessCategories with
   | some l => if l.isEmpty then [.deleteOperatorAccessCategories] else [.deleteOperatorAccessCategories, .storeOperatorAccessCategories l]
   | none => []) ++
  (if cfg.caps.serviceGap then
    (match m.t3447 with | some v => [.storeT3447 v] | none => [.eraseT3447])
   else []) ++
  (match m.t3448 with
   | some v => if v.zeroOrDeactivated then [] else [.stopT3448, .startT3448 v]
   | none => []) ++
  (match m.truncated5gStmsiConfiguration with | some i => [.storeTruncated5gStmsiConfiguration i] | none => []) ++
  (if cfg.caps.racs && !cfg.nbN1Mode then
    (if m.ueRadioCapabilityIdDeletion then
      [.deleteNetworkAssignedRadioCapabilityIds cfg.registeredNet cfg.supportsCredentialsHolderSnpn,
       .initiateMobilityRegistrationOverExistingConnection]
     else []) ++
    (match m.ueRadioCapabilityId with | some i => [.storeUeRadioCapabilityId i] | none => [])
   else []) ++
  (if cfg.hasCaaUavId then
    (if (m.serviceLevelAa.map (·.pending)).getD false then
      [.uuaaPending, .noRegistrationForUasUntilUuaaCompleted, .noUssOrC2PduSessionUntilUuaaSuccess]
     else [.uuaaNotTriggered])
   else []) ++
  (if cfg.caps.lwd then [.indicateLpWusStatus (m.lpWusStatus.getD false)] else []) ++
  (if cfg.supportsMint then
    (match m.listOfPlmnsDisaster with
     | some l => [.disasterDeletePlmnList cfg.registeredNet, .disasterStorePlmnList l cfg.registeredNet cfg.storeDisasterPlmnList]
     | none => []) ++
    (match m.disasterRoamingWaitRange with | some i => [.disasterStoreWaitRange i] | none => []) ++
    (match m.disasterReturnWaitRange with | some i => [.disasterStoreReturnWaitRange i] | none => [])
   else []) ++
  (match m.forbiddenTaisRoaming with
   | some l => [.storeForbiddenTaisRoaming (l.filter fun t => cfg.taiPlmn t ∈ nets)]
   | none => []) ++
  (match m.forbiddenTaisRegional with
   | some l => [.storeForbiddenTaisRegional (l.filter fun t => cfg.taiPlmn t ∈ nets)]
   | none => []) ++
  (if cfg.caps.ranTiming && m.ranTimingSynchronization = some true then [.reconnectRanTiming] else []) ++
  (match m.discontinuousCoverageMaxTimeOffset with
   | some v => if cfg.caps.discontinuousCoverage then [.replaceDiscontinuousCoverageOffset v] else []
   | none => []) ++
  (match m.unavailabilityConfiguration with
   | some u =>
     if cfg.supportsUnavailabilityType then
       .unavailabilityDueToDiscontinuousCoverage ::
         ((match u.duration with | some d => [.useUnavailabilityDuration d cfg.acceptNetworkUnavailabilityValues] | none => []) ++
          (match u.start with | some s => [.useUnavailabilityStart s cfg.acceptNetworkUnavailabilityValues] | none => []))
     else []
   | none => []) ++
  (if cfg.isMbsr then
    (match m.featureAuthorization.bind (·.mbsrai) with | some b => [.informLowerLayersMbsrAuthorization b] | none => [])
   else []) ++
  (match cfg.access, m.accessTechnologyUtilizationControl with
   | .threeGpp, some a => [.storeAtuControl cfg.registeredNet a]
   | _, none => if cfg.caps.accessTechUtilization then [.deleteAtuControl cfg.registeredNet] else []
   | _, _ => [])

/-- Is a REGISTRATION COMPLETE needed? Yes if the message contains a 5G-GUTI; a
new network slicing information (subscription change, configured NSSAI, NSSRG
information, alternative NSSAI, S-NSSAI location or time validity information,
on-demand NSSAI); NSAG information (RCMAN); operator-defined access category
definitions, extended emergency number list or CAG information; negotiated PEIPS
assistance (RCMAP); negotiated LP-WUSPS assistance (UE supports it); the LP-WUS
status (UE supports LP-WUS disabling); UE radio capability ID or its deletion;
truncated 5G-S-TMSI configuration; the service-level-AA pending indication (UE sent
a CAA-level UAV ID); a SOR transparent container. -/
@[req "REQ-24501-5.5.1.2.4-113" "REQ-24501-5.5.1.2.4-114" "REQ-24501-5.5.1.2.4-125"
  "REQ-24501-5.5.1.2.4-126" "REQ-24501-5.5.1.2.4-127" "REQ-24501-5.5.1.2.4-130"
  "REQ-24501-5.5.1.3.4-126" "REQ-24501-5.5.1.3.4-127" "REQ-24501-5.5.1.3.4-141"
  "REQ-24501-5.5.1.3.4-142" "REQ-24501-5.5.1.3.4-143" "REQ-24501-5.5.1.3.4-146"]
def completeNeeded (cfg : UeConfig) (m : RegistrationAccept) : Bool :=
  m.guti.isSome ||
  m.networkSlicingSubscriptionChanged = some true || m.configuredNssai.isSome || m.nssrgInformation.isSome ||
  m.alternativeNssai.isSome || (m.type6.bind (·.snssaiLocationValidity)).isSome ||
  m.snssaiTimeValidity.isSome || m.onDemandNssai.isSome ||
  (cfg.caps.rcman && m.nsagInformation.isSome) ||
  m.operatorDefinedAccessCategories.isSome || m.extendedEmergencyNumberList.isSome || m.cagInformation.isSome ||
  (cfg.caps.rcmap && m.negotiatedPeipsAssistance.isSome) ||
  (cfg.caps.lpWuspsaiSi && m.negotiatedLpWuspsAssistance.isSome) ||
  (cfg.caps.lwd && m.lpWusStatus.isSome) ||
  m.ueRadioCapabilityId.isSome || m.ueRadioCapabilityIdDeletion ||
  m.truncated5gStmsiConfiguration.isSome ||
  (cfg.hasCaaUavId && (m.serviceLevelAa.map (·.pending)).getD false) ||
  m.sorTransparentContainer.isSome

/-- All actions of the UE for a REGISTRATION ACCEPT, in order: the REGISTRATION
COMPLETE first (if needed), the local release of the N1 NAS signalling connection
last. -/
def ueActions (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) : List UeAction :=
  (if completeNeeded cfg m then [.sendRegistrationComplete (sorAck cfg m)] else []) ++
  counterActions cfg u.net ++ timerActions m ++ gutiActions cfg m ++ areaActions m ++ micoActions m ++
  forbiddenActions cfg u.net m ++ resultActions cfg m ++ nssaiActions cfg m ++ rejectedActions cfg m ++
  restrictActions m ++ [.setNssaiInclusionMode (inclusionModeOf cfg m)] ++ featureActions cfg m ++
  cagActions cfg m ++ sorActions cfg m ++ miscActions cfg m ++
  (if releasesAfterSor cfg m then [.releaseN1Locally] else [])

/-- The UE's handling of the REGISTRATION ACCEPT: the new 5GMM context and the
actions. -/
def ueHandle (cfg : UeConfig) (u : UeMm) (m : RegistrationAccept) : UeMm × List UeAction :=
  (ueState cfg u m, ueActions cfg u m)

/-- What the procedure core needs of the message: the T3502 value in ticks (none
if absent or deactivated) and whether a REGISTRATION COMPLETE is needed. -/
def view (cfg : UeConfig) (m : RegistrationAccept) : AcceptView :=
  { t3502 := m.t3502.bind Gt.toTicks, needsComplete := completeNeeded cfg m }

/-- The `Reg.Hooks.accept` hook, given a decoder for the IEs; a message that
cannot be decoded leaves the context unchanged. -/
def hook (cfg : UeConfig) (decode : Bytes → Option RegistrationAccept) :
    UeMm → AcceptView → Bytes → UeMm :=
  fun u _ ies =>
    match decode ies with
    | some m => (ueHandle cfg u m).1
    | none => u

end FiveGLean.TS24501.MM.Reg.Accept
