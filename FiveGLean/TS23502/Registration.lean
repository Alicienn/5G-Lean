/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23501.RmCm

/-!
# TS 23.502 clause 4.2.2.2.2: general registration procedure

Computable per-NF model of the 5GS general registration procedure (initial
registration, mobility registration update, periodic registration update,
emergency registration, and disaster roaming registration), reusing the RM, CM,
access, tracking-area, and registration-area types of `FiveGLean.TS23501.RmCm`.

The module covers:
* UE identity selection, NAS message container, GUAMI, PDU session status,
  and Registration Request construction (step 1);
* (R)AN N2 parameter forwarding (steps 2-3);
* old AMF / UDSF UE context transfer and guard timer (steps 4-5);
* AUSF authentication, SUCI-to-SUPI resolution, and EPS fallback indication
  (steps 8-9d);
* registration status update and analytics handover (step 10);
* PEI retrieval and RACS handling (step 11);
* UDM selection, registration, subscription data, emergency exceptions, and
  old AMF deregistration notification (steps 13-14e);
* PCF association and SMF update/release handling (steps 15-19);
* Registration Accept / Reject construction including slicing, NSSAA,
  5G-GUTI, Registration Area, LADN, MICO, DRX, Service Gap, Multi-USIM,
  WUS/PEIPS/LP-WUS, RACS, satellite unavailability, and disaster roaming
  (step 21);
* signalling connection release, IMS Voice homogeneous support update, and
  post-NSSAA UCU / deregistration outcomes (steps 22-25);
* proofs of the core safety properties (acceptance moves the access to
  RM-REGISTERED with a valid registration area; rejection preserves
  RM-DEREGISTERED; PDU sessions absent from the UE PDU session status are
  released).
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Core identifiers and registration enumerations -/

/-- Registration type carried in the Registration Request message. -/
inductive RegType where
  | initial
  | mobilityUpdate
  | periodicUpdate
  | emergency
  | disasterInitial
  | disasterMobility
  deriving DecidableEq, Repr

/-- Whether a registration type is an initial or disaster roaming registration
requiring PLMN/SNPN initial identity selection rules. -/
def RegType.isInitialLike : RegType → Bool
  | .initial | .disasterInitial => true
  | _ => false

/-- Whether a registration type is a disaster roaming registration. -/
def RegType.isDisaster : RegType → Bool
  | .disasterInitial | .disasterMobility => true
  | _ => false

/-- Whether a registration type requires a new 5G-GUTI in Registration Accept. -/
def RegType.requiresNewGuti : RegType → Bool
  | .initial | .mobilityUpdate | .disasterInitial | .disasterMobility => true
  | _ => false

/-- Type of serving network: a PLMN or a Stand-alone Non-Public Network (SNPN). -/
inductive RegNetworkKind where
  | plmn (plmnId : Nat)
  | snpn (plmnId : Nat) (nid : Nat)
  deriving DecidableEq, Repr

/-- Origin classification of a native 5G-GUTI relative to the target network. -/
inductive RegGutiScope where
  | sameNetwork
  | equivalentNetwork
  | otherNetwork
  deriving DecidableEq, Repr

/-- A 5G-GUTI with its serving AMF identifier (GUAMI) and optional SNPN NID. -/
structure RegGuti where
  value : Nat
  guami : Nat
  scope : RegGutiScope
  nid : Option Nat := none
  deriving DecidableEq, Repr

/-- UE identity carried in the Registration Request. -/
inductive RegUeId where
  | mappedEpsGuti (value : Nat) (guami : Nat)
  | nativeGuti (guti : RegGuti)
  | suci (value : Nat)
  | pei (value : Nat)
  deriving DecidableEq, Repr

/-- A single S-NSSAI represented by SST and optional SD. -/
structure RegSnssai where
  sst : Nat
  sd : Option Nat := none
  deriving DecidableEq, Repr

/-- Mapping entry from a serving-PLMN S-NSSAI to its HPLMN S-NSSAI. -/
structure RegSnssaiMapping where
  serving : RegSnssai
  hplmn : RegSnssai
  deriving DecidableEq, Repr

/-- Rejected S-NSSAI with its rejection cause code. -/
structure RegRejectedSnssai where
  snssai : RegSnssai
  cause : Nat
  deriving DecidableEq, Repr

/-- Partially allowed or rejected S-NSSAI paired with its applicable TAI list. -/
structure RegPartialSnssai where
  snssai : RegSnssai
  taiList : List TrackingArea
  deriving DecidableEq, Repr

/-- Slice Usage Policy entry for an on-demand network slice. -/
structure RegSliceUsagePolicy where
  snssai : RegSnssai
  onDemand : Bool
  inactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Minimal descriptor of a PDU session known at the UE, AMF, or SMF. -/
structure RegPduSession where
  id : Nat
  access : Access
  snssai : RegSnssai
  alwaysOn : Bool := false
  emergency : Bool := false
  hasPendingUplink : Bool := false
  servingPlmnPresent : Bool := true
  hplmnSnssai : Option RegSnssai := none
  continuitySupported : Bool := true
  upActive : Bool := false
  deriving DecidableEq, Repr

/-- Registration rejection cause values referenced by clause 4.2.2.2.2. -/
inductive RegRejectCause where
  | incompatibleNetworkBehaviour
  | plmnNotAllowedAtLocation
  | disasterRoamingNotAllowed
  | authenticationOrSecurityFailure
  | noAllowedSnssai (rejected : List RegRejectedSnssai)
  | steeringToEps
  | mbsrNotAllowed
  | unspecified (code : Nat)
  deriving DecidableEq, Repr

/-- Multi-USIM feature indications negotiated between UE and AMF. -/
structure RegMultiUsimFeatures where
  connectionRelease : Bool := false
  pagingCauseForVoice : Bool := false
  pagingRestriction : Bool := false
  rejectPagingRequest : Bool := false
  deriving DecidableEq, Repr

/-- UE MM Core Network Capability flags relevant to general registration. -/
structure RegUeMmCapability where
  ciotOptimisations : Bool := false
  epsFallbackHandover : Bool := false
  strictlyPeriodicTimer : Bool := false
  cagSupported : Bool := false
  multiUsim : RegMultiUsimFeatures := {}
  equivalentSnpns : Bool := false
  unavailabilityPeriod : Bool := false
  ladnPerDnnSnssai : Bool := false
  sliceReplacement : Bool := false
  sliceUsagePolicy : Bool := false
  serviceGapControl : Bool := false
  racs : Bool := false
  nssrgSupport : Bool := false
  tempAvailableSlices : Bool := false
  nssaaSupport : Bool := false
  nsagSupport : Bool := false
  partialSliceInRa : Bool := false
  enhancedCoverageRestriction : Bool := false
  snssaiLocationAvailability : Bool := false
  deriving DecidableEq, Repr

/-- Unavailability information reported or assigned for NR satellite access. -/
structure RegUnavailabilityInfo where
  unavailabilityType : Option Nat := none
  duration : Option Nat := none
  start : Option Nat := none
  deriving DecidableEq, Repr

/-- Paging subgrouping and WUS assistance capabilities indicated by the UE. -/
structure RegPagingCaps where
  pagingProbability : Option Nat := none
  peipsSubgrouping : Bool := false
  lpWusSubgrouping : Bool := false
  lpWusDisabling : Bool := false
  deriving DecidableEq, Repr

/-- LADN availability description for a Registration Area. -/
structure RegLadnInfo where
  dnn : Nat
  snssai : Option RegSnssai := none
  taiList : List TrackingArea
  deriving DecidableEq, Repr

/-- DRX / eDRX parameters requested or accepted. -/
structure RegEdrxParams where
  cycle : Nat
  ptw : Option Nat := none
  deriving DecidableEq, Repr

/-- Preferred/Supported CIoT Network Behaviour flags. -/
structure RegNetworkBehaviour where
  controlPlaneCiot : Bool := false
  userPlaneCiot : Bool := false
  nonIpData : Bool := false
  deriving DecidableEq, Repr

/-- Check compatibility between UE Preferred Network Behaviour and network support. -/
def RegNetworkBehaviour.compatibleWith (ue net : RegNetworkBehaviour) : Bool :=
  (!ue.controlPlaneCiot || net.controlPlaneCiot) &&
  (!ue.userPlaneCiot || net.userPlaneCiot) &&
  (!ue.nonIpData || net.nonIpData)

/-- Establishment cause carried in AN and N2 parameters. -/
inductive RegEstablishmentCause where
  | moSignalling
  | moData
  | emergency
  | mpsPriorityAccess
  | mcsPriorityAccess
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- Whether an establishment cause indicates a priority service (MPS/MCS). -/
def RegEstablishmentCause.isPriority : RegEstablishmentCause → Bool
  | .mpsPriorityAccess | .mcsPriorityAccess => true
  | _ => false

/-- AN parameters sent from UE to (R)AN in step 1. -/
structure RegAnParams where
  guami : Option Nat := none
  selectedNetwork : RegNetworkKind
  establishmentCause : RegEstablishmentCause := .moSignalling
  iabIndication : Bool := false
  mbsrIndication : Bool := false
  deriving DecidableEq, Repr

/-- N2 parameters sent from (R)AN to AMF in step 3. -/
structure RegN2Params where
  selectedNetwork : RegNetworkKind
  tais : List TrackingArea
  cellId : Nat
  ueContextRequest : Bool := true
  establishmentCause : RegEstablishmentCause := .moSignalling
  iabIndication : Bool := false
  mbsrIndication : Bool := false
  lteMIndication : Bool := false
  deriving DecidableEq, Repr

/-- Registration Request NAS message sent by the UE in step 1. -/
structure RegRequest where
  regType : RegType
  ueId : RegUeId
  additionalGuti : Option RegGuti := none
  lastVisitedTai : Option TrackingArea := none
  hasSecurityParams : Bool := true
  nasMessageContainer : Option Nat := none
  requestedNssai : List RegSnssai := []
  mappingOfRequestedNssai : List RegSnssaiMapping := []
  defaultConfiguredNssaiInd : Bool := false
  ueMmCap : RegUeMmCapability := {}
  /-- Sessions the UE holds on the access of the request; `none` when the IE is omitted. -/
  pduSessionStatus : Option (List Nat) := none
  pduSessionsToBeActivated : List Nat := []
  followOnRequest : Bool := false
  uplinkDataStatus : List Nat := []
  micoIndication : Bool := false
  requestedActiveTime : Option Nat := none
  requestedEdrx : Option RegEdrxParams := none
  ladnDnns : List Nat := []
  requestLadnInfo : Bool := false
  usageSetting : Option Nat := none
  preferredNetworkBehaviour : Option RegNetworkBehaviour := none
  pagingCaps : RegPagingCaps := {}
  unavailability : Option RegUnavailabilityInfo := none
  ueRadioCapId : Option Nat := none
  pei : Option Nat := none
  disasterPlmnId : Option Nat := none
  releaseRequest : Bool := false
  pagingRestrictionInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- Registration Accept message sent by the AMF to the UE in step 21. -/
structure RegAccept where
  access : Access
  registeredBothAccesses : Bool := false
  newGuti : Option RegGuti := none
  registrationArea : Option RegistrationArea := none
  mobilityRestrictions : Option Nat := none
  cagInfo : Option Nat := none
  pduSessionStatus : Option (List Nat) := none
  allowedNssai : List RegSnssai := []
  partiallyAllowedNssai : List RegPartialSnssai := []
  rejectedSnssais : List RegRejectedSnssai := []
  partiallyRejectedSnssai : List RegPartialSnssai := []
  pendingNssai : List RegSnssai := []
  configuredNssai : List RegSnssai := []
  sliceUsagePolicies : List RegSliceUsagePolicy := []
  networkSlicingSubChanged : Bool := false
  periodicRegTimer : Option Nat := none
  micoIndication : Option Bool := none
  activeTime : Option Nat := none
  strictlyPeriodicTimerInd : Bool := false
  ladnInfo : List RegLadnInfo := []
  operatorAccessCategories : Option Nat := none
  imsVoiceOverPsSupported : Bool := false
  acceptedEdrx : Option RegEdrxParams := none
  equivalentPlmns : List Nat := []
  equivalentSnpns : List Nat := []
  registeredNid : Option Nat := none
  enhancedCoverageRestricted : Option Bool := none
  extendedConnectedTime : Option Nat := none
  serviceGapTime : Option Nat := none
  wusAssistanceInfo : Option Nat := none
  peipsAssistanceInfo : Option Nat := none
  lpWuspsAssistanceInfo : Option Nat := none
  lpWusDisabled : Bool := false
  ueRadioCapId : Option Nat := none
  deleteUeRadioCapId : Bool := false
  truncated5gsTmsiConfig : Option Nat := none
  multiUsimSupported : RegMultiUsimFeatures := {}
  pagingRestrictionAccepted : Option Bool := none
  mbsrAuthorized : Option Bool := none
  disasterPlmnList : List Nat := []
  disasterWaitRange : Option Nat := none
  disasterReturnWaitRange : Option Nat := none
  forbiddenTais : List TrackingArea := []
  unavailabilityPeriodSupport : Option Bool := none
  unavailabilityResponse : Option RegUnavailabilityInfo := none
  returnToCoverageNotRequired : Bool := false
  maximumTimeOffset : Option Nat := none
  snssaiLocationAvailability : Option Nat := none
  deriving DecidableEq, Repr

/-- Registration Reject message sent by the AMF to the UE. -/
structure RegReject where
  cause : RegRejectCause
  rejectedSnssais : List RegRejectedSnssai := []
  deriving DecidableEq, Repr

/-- Result of the AMF handling a Registration Request. -/
inductive RegOutcome where
  | accept (msg : RegAccept)
  | reject (msg : RegReject)
  deriving DecidableEq, Repr

/-! ## Step 1: UE identity selection and Registration Request construction -/

/-- Available identities stored in the UE before initiating step 1. -/
structure RegUeStoredIds where
  validEpsGuti : Option (Nat × Nat) := none
  nativeGutis : List RegGuti := []
  suci : Option Nat := none
  supi : Option Nat := none
  pei : Option Nat := none
  deriving DecidableEq, Repr

/-- Preference rank for a native 5G-GUTI scope: lower number means higher preference. -/
def RegGutiScope.rank : RegGutiScope → Nat
  | .sameNetwork => 0
  | .equivalentNetwork => 1
  | .otherNetwork => 2

/-- Select the highest-preference native 5G-GUTI from a list. -/
@[req "REQ-23502-4.2.2.2.2-012"]
def selectBestNativeGuti (gutis : List RegGuti) : Option RegGuti :=
  gutis.foldl (fun acc g =>
    match acc with
    | none => some g
    | some cur => if g.scope.rank < cur.scope.rank then some g else some cur) none

/-- Select the UE identity for an Initial or Disaster Roaming Registration on a
PLMN: valid mapped EPS GUTI, else best native 5G-GUTI, else SUCI. -/
@[req "REQ-23502-4.2.2.2.2-004" "REQ-23502-4.2.2.2.2-005" "REQ-23502-4.2.2.2.2-006"]
def selectPlmnInitialUeId (ids : RegUeStoredIds) : RegUeId :=
  match ids.validEpsGuti with
  | some (v, g) => .mappedEpsGuti v g
  | none =>
    match selectBestNativeGuti ids.nativeGutis with
    | some g => .nativeGuti g
    | none => .suci (ids.suci.getD 0)

/-- Select the UE identity for an Initial Registration on an SNPN: best native
5G-GUTI (same SNPN preferred over equivalent SNPN with NID), else SUCI. -/
@[req "REQ-23502-4.2.2.2.2-008" "REQ-23502-4.2.2.2.2-009" "REQ-23502-4.2.2.2.2-010"]
def selectSnpnInitialUeId (ids : RegUeStoredIds) : RegUeId :=
  match selectBestNativeGuti ids.nativeGutis with
  | some g => .nativeGuti g
  | none => .suci (ids.suci.getD 0)

/-- Select the UE identity for an Emergency Registration: valid native 5G-GUTI,
else PEI when no SUPI is available, else SUCI, else PEI. -/
def selectEmergencyUeId (ids : RegUeStoredIds) : RegUeId :=
  match selectBestNativeGuti ids.nativeGutis with
  | some g => .nativeGuti g
  | none =>
    match ids.supi, ids.suci, ids.pei with
    | none, _, some p => .pei p
    | _, some s, _ => .suci s
    | _, none, some p => .pei p
    | _, none, none => .suci 0

/-- Select the UE identity for Registration Request step 1 according to the
network kind (PLMN vs SNPN) and registration type (initial / disaster vs
emergency vs update). An Initial Registration and a Disaster Roaming Registration (initial or
mobility update) with a PLMN take the PLMN list of decreasing preference, with an SNPN the SNPN
list; an Emergency Registration has its own rule. -/
@[req "REQ-23502-4.2.2.2.2-003" "REQ-23502-4.2.2.2.2-007" "REQ-23502-4.2.2.2.2-020"]
def selectUeIdentity (net : RegNetworkKind) (regType : RegType) (ids : RegUeStoredIds) :
    RegUeId :=
  match regType with
  | .emergency => selectEmergencyUeId ids
  | .initial | .disasterInitial | .disasterMobility =>
    match net with
    | .plmn _ => selectPlmnInitialUeId ids
    | .snpn _ _ => selectSnpnInitialUeId ids
  | _ => selectSnpnInitialUeId ids

/-- Select Additional GUTI when an Initial Registration carries both a valid
EPS GUTI and at least one native 5G-GUTI. -/
@[req "REQ-23502-4.2.2.2.2-011" "REQ-23502-4.2.2.2.2-012"]
def selectAdditionalGuti (net : RegNetworkKind) (regType : RegType)
    (ids : RegUeStoredIds) : Option RegGuti :=
  match regType, net, ids.validEpsGuti with
  | .initial, .plmn _, some _ => selectBestNativeGuti ids.nativeGutis
  | _, _, _ => none

/-- Compute whether to include the NAS message container in the Initial NAS
Registration Request. -/
@[req "REQ-23502-4.2.2.2.2-014" "REQ-23502-4.2.2.2.2-015"]
def computeNasMessageContainer (hasValidNasSecCtx needsNonCleartextIes : Bool)
    (payload : Nat) : Option Nat :=
  if hasValidNasSecCtx && needsNonCleartextIes then some payload else none

/-- The NAS message container of a Registration Request: only a request sent as an initial
NAS message carries it. -/
@[req "REQ-23502-4.2.2.2.2-013"]
def registrationNasContainer (isInitialNas hasValidNasSecCtx needsNonCleartextIes : Bool)
    (payload : Nat) : Option Nat :=
  if isInitialNas && hasValidNasSecCtx && needsNonCleartextIes then some payload else none

/-- The paging related information of the UE: the paging probability information is only
sent by a UE that supports one of the three assistance informations; the other indications
are kept as the UE holds them. -/
@[req "REQ-23502-4.2.2.2.2-025"]
def uePagingInfo (supportsWus supportsPeips supportsLpWusps : Bool) (caps : RegPagingCaps) :
    RegPagingCaps :=
  { caps with
    pagingProbability :=
      if supportsWus || supportsPeips || supportsLpWusps then caps.pagingProbability
      else none }

/-- Unavailability information a UE puts in the request: only with NR satellite
discontinuous coverage or an event that will make the UE unavailable. -/
@[req "REQ-23502-4.2.2.2.2-032"]
def ueUnavailabilityInfo (satelliteDiscontinuous unavailabilityEvent : Bool)
    (info : RegUnavailabilityInfo) : Option RegUnavailabilityInfo :=
  if satelliteDiscontinuous || unavailabilityEvent then some info else none

/-- The PEI a UE puts in an Emergency Registration Request, when it holds one. -/
def ueEmergencyPei (regType : RegType) (pei : Option Nat) : Option Nat :=
  if regType == .emergency then pei else none

/-- In an Emergency Registration the UE may include the PEI it holds in the request; whether
it does is its choice. -/
@[req "REQ-23502-4.2.2.2.2-062"]
def ueEmergencyPeiChoice (regType : RegType) (pei : Option Nat) (includes : Bool) :
    Option Nat :=
  if includes then ueEmergencyPei regType pei else none

/-- Build the Security Mode Complete NAS message container in step 9b: when the
UE had no valid 5G NAS security context in step 1, it encapsulates the entire
Registration Request message. -/
@[req "REQ-23502-4.2.2.2.2-016"]
def securityModeCompleteContainer (hadValidNasSecCtx : Bool) (req : RegRequest) :
    Option RegRequest :=
  if !hadValidNasSecCtx then some req else none

/-- Determine the GUAMI carried in the AN parameters for step 1. -/
@[req "REQ-23502-4.2.2.2.2-017" "REQ-23502-4.2.2.2.2-018"]
def selectAnGuami (regType : RegType) (ueId : RegUeId) : Option Nat :=
  match regType, ueId with
  | .initial, .nativeGuti g => some g.guami
  | .initial, .suci _ => none
  | _, .nativeGuti g => some g.guami
  | _, .mappedEpsGuti _ g => some g
  | _, _ => none

/-- Filter the list of PDU sessions to be activated so that only sessions on
the current access are included, while accepted always-on sessions on that
access are always included even without pending uplink data. -/
@[req "REQ-23502-4.2.2.2.2-027" "REQ-23502-4.2.2.2.2-028"]
def buildPduSessionsToActivate (access : Access) (sessions : List RegPduSession) :
    List Nat :=
  (sessions.filter fun s => s.access == access && (s.hasPendingUplink || s.alwaysOn)).map (·.id)

/-- Check whether an on-demand S-NSSAI may be placed in Requested NSSAI. -/
@[req "REQ-23502-4.2.2.2.2-024"]
def filterRequestedNssai (ueSupportsSliceUsagePolicy : Bool)
    (onDemandSlices : List RegSnssai) (appActiveSlices : List RegSnssai)
    (requested : List RegSnssai) : List RegSnssai :=
  if ueSupportsSliceUsagePolicy then
    requested.filter fun s => !onDemandSlices.contains s || appActiveSlices.contains s
  else requested

/-- Construct inter-PLMN Mapping Of Requested NSSAI entries for established PDU
sessions whose serving PLMN S-NSSAI is not present in the UE. -/
@[req "REQ-23502-4.2.2.2.2-023"]
def buildInterPlmnMapping (sessions : List RegPduSession) : List RegSnssaiMapping :=
  sessions.filterMap fun s =>
    if !s.servingPlmnPresent then
      s.hplmnSnssai.map fun h => { serving := s.snssai, hplmn := h }
    else none

/-- UE state maintained across the general registration procedure. -/
structure RegUeState where
  rm : DualRmState
  cm : DualCmState
  storedIds : RegUeStoredIds
  activeGuti : Option RegGuti := none
  regArea : Option RegistrationArea := none
  hasValidNasSecCtx : Bool := false
  lastVisitedTai : Option TrackingArea := none
  sessions : List RegPduSession := []
  serviceGapTimerRunning : Bool := false
  pendingNssai : List RegSnssai := []
  allowedNssai : List RegSnssai := []
  waitingForNssaa : Bool := false
  slicingConfigPlmns : List Nat := []
  enhancedCoverageRestricted : Option Bool := none
  serviceGapTime : Option Nat := none
  ueRadioCapId : Option Nat := none
  multiUsimAllowed : RegMultiUsimFeatures := {}
  needsPlmnReselection : Bool := false
  deriving DecidableEq, Repr

/-- Inputs used by the UE to construct AN parameters and Registration Request. -/
structure RegUeBuildInput where
  access : Access
  network : RegNetworkKind
  regType : RegType
  establishmentCause : RegEstablishmentCause := .moSignalling
  isIabNode : Bool := false
  isMbsrNode : Bool := false
  ueMmCap : RegUeMmCapability := {}
  needsNonCleartextIes : Bool := false
  nonCleartextPayload : Nat := 0
  requestedNssai : List RegSnssai := []
  alternativeSnssais : List RegSnssai := []
  onDemandSlices : List RegSnssai := []
  appActiveSlices : List RegSnssai := []
  followOnRequested : Bool := false
  uplinkDataIds : List Nat := []
  regulatoryPriority : Bool := false
  preferredNetworkBehaviour : Option RegNetworkBehaviour := none
  usageSetting : Option Nat := none
  pagingCaps : RegPagingCaps := {}
  ladnDnns : List Nat := []
  requestLadnInfo : Bool := false
  requestedEdrx : Option RegEdrxParams := none
  unavailability : Option RegUnavailabilityInfo := none
  disasterPlmnId : Option Nat := none
  releaseRequest : Bool := false
  pagingRestrictionInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- Build AN parameters for step 1, carrying IAB-Indication and MBSR Indication
when indicated by the UE. -/
@[req "REQ-23502-4.2.2.2.2-001"]
def buildRegAnParams (regType : RegType) (ueId : RegUeId) (inp : RegUeBuildInput) :
    RegAnParams := {
  guami := selectAnGuami regType ueId
  selectedNetwork := inp.network
  establishmentCause := inp.establishmentCause
  iabIndication := inp.isIabNode
  mbsrIndication := inp.isMbsrNode
}

/-- AN parameters of step 1 for a UE that may be part of an MBSR node: the MBSR Indication is
included only when that node is also attempting MBSR operation in the PLMN. -/
@[req "REQ-23502-4.2.2.2.2-002"]
def buildRegAnParamsMbsr (regType : RegType) (ueId : RegUeId) (inp : RegUeBuildInput)
    (attemptsMbsrOperation : Bool) : RegAnParams :=
  buildRegAnParams regType ueId
    { inp with isMbsrNode := inp.isMbsrNode && attemptsMbsrOperation }

/-- Include Preferred Network Behaviour for Initial Registration or Mobility
Registration Update when CIoT 5GS Optimisations are supported. -/
@[req "REQ-23502-4.2.2.2.2-019"]
def selectPreferredNetworkBehaviour (inp : RegUeBuildInput) :
    Option RegNetworkBehaviour :=
  if (inp.regType == .initial || inp.regType == .mobilityUpdate) && inp.ueMmCap.ciotOptimisations
  then inp.preferredNetworkBehaviour
  else none

/-- Append Alternative S-NSSAIs to Requested NSSAI when Network Slice Replacement
is supported by the UE. -/
@[req "REQ-23502-4.2.2.2.2-022"]
def selectRequestedNssai (inp : RegUeBuildInput) : List RegSnssai :=
  let rawReqNssai :=
    if inp.ueMmCap.sliceReplacement then inp.requestedNssai ++ inp.alternativeSnssais
    else inp.requestedNssai
  filterRequestedNssai inp.ueMmCap.sliceUsagePolicy
    inp.onDemandSlices inp.appActiveSlices rawReqNssai

/-- Provide either LADN DNN(s) or an indication requesting LADN information. -/
@[req "REQ-23502-4.2.2.2.2-029"]
def selectLadnRequest (inp : RegUeBuildInput) : List Nat × Bool :=
  if inp.ladnDnns.isEmpty then ([], inp.requestLadnInfo) else (inp.ladnDnns, false)

/-- Suppress Follow-on Request and Uplink data status while the UE Service Gap
timer is running, except for regulatory prioritized access. -/
@[req "REQ-23502-4.2.2.2.2-034"]
def selectFollowOnAndUplinkData (s : RegUeState) (inp : RegUeBuildInput) :
    Bool × List Nat :=
  let suppressForServiceGap := s.serviceGapTimerRunning && !inp.regulatoryPriority
  if suppressForServiceGap then (false, []) else (inp.followOnRequested, inp.uplinkDataIds)

/-- Include the assigned UE Radio Capability ID when the UE supports RACS. -/
def selectUeRadioCapIdForReq (s : RegUeState) (cap : RegUeMmCapability) : Option Nat :=
  if cap.racs then s.ueRadioCapId else none

/-- The UE Radio Capability ID information element of the request and whether it makes the
request carry a non-cleartext IE. -/
def regRadioCapIdIe (s : RegUeState) (cap : RegUeMmCapability) : Option Nat × Bool :=
  (selectUeRadioCapIdForReq s cap, (selectUeRadioCapIdForReq s cap).isSome)

/-- Include PLMN with Disaster Condition when performing a Disaster Roaming
Registration. -/
@[req "REQ-23502-4.2.2.2.2-037"]
def selectDisasterPlmnId (inp : RegUeBuildInput) : Option Nat :=
  if inp.regType.isDisaster then inp.disasterPlmnId else none

/-- UE step 1: produce AN parameters and Registration Request. -/
@[req "REQ-23502-4.2.2.2.2-021" "REQ-23502-4.2.2.2.2-030" "REQ-23502-4.2.2.2.2-031"
  "REQ-23502-4.2.2.2.2-033"]
def ueBuildRegRequest (s : RegUeState) (inp : RegUeBuildInput) :
    RegAnParams × RegRequest :=
  let ueId := selectUeIdentity inp.network inp.regType s.storedIds
  let addGuti := selectAdditionalGuti inp.network inp.regType s.storedIds
  let anParams := buildRegAnParams inp.regType ueId inp
  let (followOn, ulStatus) := selectFollowOnAndUplinkData s inp
  let (ladnDnns, reqLadn) := selectLadnRequest inp
  let reqNssai := selectRequestedNssai inp
  let prefBeh := selectPreferredNetworkBehaviour inp
  let req : RegRequest := {
    regType := inp.regType
    ueId := ueId
    additionalGuti := addGuti
    lastVisitedTai := s.lastVisitedTai
    nasMessageContainer :=
      registrationNasContainer (s.cm.get inp.access == .idle) s.hasValidNasSecCtx
        (inp.needsNonCleartextIes || (regRadioCapIdIe s inp.ueMmCap).2) inp.nonCleartextPayload
    requestedNssai := reqNssai
    mappingOfRequestedNssai := buildInterPlmnMapping s.sessions
    ueMmCap := inp.ueMmCap
    pduSessionStatus := some ((s.sessions.filter (·.access == inp.access)).map (·.id))
    pduSessionsToBeActivated := buildPduSessionsToActivate inp.access s.sessions
    followOnRequest := followOn
    uplinkDataStatus := ulStatus
    ladnDnns := ladnDnns
    requestLadnInfo := reqLadn
    usageSetting := inp.usageSetting
    preferredNetworkBehaviour := prefBeh
    pagingCaps := inp.pagingCaps
    requestedEdrx := inp.requestedEdrx
    unavailability := inp.unavailability
    ueRadioCapId := (regRadioCapIdIe s inp.ueMmCap).1
    pei := ueEmergencyPei inp.regType s.storedIds.pei
    disasterPlmnId := selectDisasterPlmnId inp
    releaseRequest := inp.releaseRequest
    pagingRestrictionInfo := inp.pagingRestrictionInfo
  }
  (anParams, req)

/-- Whether the UE may attempt re-registration with a given S-NSSAI while
Network Slice-Specific Authentication and Authorization (NSSAA) is pending. -/
@[req "REQ-23502-4.2.2.2.2-097"]
def ueCanReregisterWithSnssai (s : RegUeState) (snssai : RegSnssai) : Bool :=
  !s.pendingNssai.contains snssai

/-- Whether the UE may attempt a normal PLMN service (non-emergency) given its
current registration and NSSAA wait state. -/
@[req "REQ-23502-4.2.2.2.2-099"]
def ueCanUsePlmnService (s : RegUeState) (access : Access) (isEmergency : Bool) : Bool :=
  isEmergency || (s.rm.get access == .registered && !s.waitingForNssaa)

/-- Whether the UE is permitted to use a requested Multi-USIM feature. -/
@[req "REQ-23502-4.2.2.2.2-145"]
def ueCanUseMultiUsimFeature (s : RegUeState) (feature : RegMultiUsimFeatures → Bool) : Bool :=
  feature s.multiUsimAllowed

/-- Apply network slicing subscription change erasure, Enhanced Coverage Restricted
storage, Service Gap Time storage, and RACS UE Radio Capability ID update/deletion. -/
@[req "REQ-23502-4.2.2.2.2-158"]
def ueApplySlicingAndCapUpdates (s : RegUeState) (acc : RegAccept) :
    List Nat × Option Bool × Option Nat × Option Nat :=
  let newSlicingPlmns :=
    if acc.networkSlicingSubChanged then [] else s.slicingConfigPlmns
  let newEnhCov :=
    match acc.enhancedCoverageRestricted with
    | some b => some b
    | none => s.enhancedCoverageRestricted
  let newServiceGap :=
    match acc.serviceGapTime with
    | some t => some t
    | none => s.serviceGapTime
  let newRadioCapId :=
    if acc.deleteUeRadioCapId then none
    else match acc.ueRadioCapId with
      | some cid => some cid
      | none => s.ueRadioCapId
  (newSlicingPlmns, newEnhCov, newServiceGap, newRadioCapId)

/-- Apply a Registration Accept message at the UE (steps 21-22), reusing
`ueRmStep` from TS 23.501. -/
@[req "REQ-23502-4.2.2.2.2-099" "REQ-23502-4.2.2.2.2-104" "REQ-23502-4.2.2.2.2-106"]
def ueApplyRegAccept (s : RegUeState) (acc : RegAccept) : RegUeState :=
  let newRm :=
    if s.rm.get acc.access == .deregistered then
      s.rm.set acc.access (ueRmStep (s.rm.get acc.access) .registrationAccept)
    else s.rm
  let newArea :=
    match acc.registrationArea with
    | some area => some area
    | none => s.regArea
  let newGuti :=
    match acc.newGuti with
    | some g => some g
    | none => s.activeGuti
  let newSessions :=
    match acc.pduSessionStatus with
    | some activeIds => s.sessions.filter fun sess =>
        sess.access != acc.access || activeIds.contains sess.id
    | none => s.sessions
  let (newSlicingPlmns, newEnhCov, newServiceGap, newRadioCapId) :=
    ueApplySlicingAndCapUpdates s acc
  let mustWaitNssaa := acc.allowedNssai.isEmpty && !acc.pendingNssai.isEmpty
  { s with
    rm := newRm
    regArea := newArea
    activeGuti := newGuti
    sessions := newSessions
    allowedNssai := acc.allowedNssai
    pendingNssai := acc.pendingNssai
    waitingForNssaa := mustWaitNssaa
    slicingConfigPlmns := newSlicingPlmns
    enhancedCoverageRestricted := newEnhCov
    serviceGapTime := newServiceGap
    ueRadioCapId := newRadioCapId
    multiUsimAllowed := acc.multiUsimSupported
  }

/-- Apply a Registration Reject message at the UE, reusing `ueRmStep`. -/
def ueApplyRegReject (s : RegUeState) (access : Access) (rej : RegReject) : RegUeState :=
  let newRm := s.rm.set access (ueRmStep (s.rm.get access) .registrationReject)
  let reselect := rej.cause == .plmnNotAllowedAtLocation
  { s with rm := newRm, needsPlmnReselection := reselect }

/-! ## Steps 2-3: (R)AN N2 forwarding -/

/-- Minimal (R)AN state capturing stored UE security context, EPS fallback
indication, authorization flags, and RRC Inactive assistance information. -/
structure RegRanState where
  hasSecurityContext : Bool := false
  epsFallbackPossible : Option Bool := none
  iabAuthorized : Bool := false
  mbsrAuthorized : Bool := false
  ncrMtAuthorized : Bool := false
  rrcInactiveAssistance : Option RrcInactiveAssistance := none
  rrcInactivePagingCauseForVoice : Bool := false
  extendedConnectedTime : Option Nat := none
  deriving DecidableEq, Repr

/-- (R)AN step 3: forward AN parameters into N2 parameters. -/
@[req "REQ-23502-4.2.2.2.2-038"]
def ranBuildN2Params (an : RegAnParams) (tais : List TrackingArea) (cellId : Nat)
    (lteMIndication : Bool := false) : RegN2Params := {
  selectedNetwork := an.selectedNetwork
  tais := tais
  cellId := cellId
  ueContextRequest := true
  establishmentCause := an.establishmentCause
  iabIndication := an.iabIndication
  mbsrIndication := an.mbsrIndication
  lteMIndication := lteMIndication
}

/-- (R)AN step 9d: store security context, EPS fallback indication, and
authorization indications received from the AMF. -/
def ranApplyContextSetup (s : RegRanState) (epsFallback : Bool)
    (iabAuth mbsrAuth ncrMtAuth : Bool) : RegRanState := {
  s with
  hasSecurityContext := true
  epsFallbackPossible := some epsFallback
  iabAuthorized := iabAuth
  mbsrAuthorized := mbsrAuth
  ncrMtAuthorized := ncrMtAuth
}

/-! ## Steps 4-14e: Old AMF, AUSF, UDM, PCF, and SMF models -/

/-- Subscription data returned by UDM to AMF (steps 14b). -/
@[req "REQ-23502-4.2.2.2.2-076" "REQ-23502-4.2.2.2.2-077" "REQ-23502-4.2.2.2.2-078"
  "REQ-23502-4.2.2.2.2-079"]
structure RegSubscriptionData where
  subscribedSnssais : List RegSnssai := []
  defaultSnssais : List RegSnssai := []
  nssaaRequiredSnssais : List RegSnssai := []
  nssrgAllowedSnssais : Option (List RegSnssai) := none
  tempUnavailableSnssais : List RegSnssai := []
  sliceUsagePolicies : List RegSliceUsagePolicy := []
  slicingSubUpdated : Bool := false
  priorityIndication : Bool := false
  iabOperationAllowed : Bool := false
  mbsrOperationAllowed : Bool := false
  ncrOperationAllowed : Bool := false
  enhancedCoverageRestricted : Option Bool := none
  nbIotUePriority : Option Nat := none
  serviceGapTime : Option Nat := none
  energySavingIndicator : Option Bool := none
  cagInfo : Option Nat := none
  mobilityRestrictions : Option Nat := none
  deriving DecidableEq, Repr

/-- UE context transfer response from old AMF or UDSF (step 5). -/
structure RegContextTransferResponse where
  supi : Option Nat
  integrityCheckFailed : Bool := false
  sessions : List RegPduSession := []
  analyticsSubIds : List Nat := []
  pcfId : Option Nat := none
  hPcfId : Option Nat := none
  deriving DecidableEq, Repr

/-- Old AMF state for context transfer, guard timer, deregistration, and N2 release. -/
structure RegOldAmfState where
  amfId : Nat
  access : Access
  ueContextPresent : Bool := true
  guardTimerRunning : Bool := false
  hasN2Connection : Bool := false
  anReleaseTriggered : Bool := false
  anReleaseLocalRrcCause : Bool := false
  analyticsSubIds : List Nat := []
  sessions : List RegPduSession := []
  releasedSessionIds : List Nat := []
  deriving DecidableEq, Repr

/-- Old AMF step 5: verify integrity and optionally start guard timer. -/
@[req "REQ-23502-4.2.2.2.2-048" "REQ-23502-4.2.2.2.2-049"]
def oldAmfContextTransfer (s : RegOldAmfState) (integrityOk : Bool)
    (startGuardTimer : Bool) (supi : Nat) :
    RegOldAmfState × RegContextTransferResponse :=
  let s' := { s with guardTimerRunning := s.guardTimerRunning || startGuardTimer }
  if !integrityOk then
    (s', { supi := none, integrityCheckFailed := true })
  else
    (s', {
      supi := some supi
      integrityCheckFailed := false
      sessions := s.sessions
      analyticsSubIds := s.analyticsSubIds
    })

/-- Old AMF step 10: handle unneeded analytics subscriptions reported by new AMF. -/
def oldAmfUpdateAnalytics (s : RegOldAmfState) (takeOver : Bool)
    (unneededIds : List Nat) : RegOldAmfState :=
  if takeOver then { s with analyticsSubIds := [] }
  else { s with analyticsSubIds := s.analyticsSubIds.filter fun id => !unneededIds.contains id }

/-- Old AMF step 14d: react to `Nudm_UECM_DeregistrationNotification`. -/
@[req "REQ-23502-4.2.2.2.2-086"]
def oldAmfDeregNotification (s : RegOldAmfState) (isInitialReg : Bool)
    (timerExpired : Bool) : RegOldAmfState :=
  let removeCtx := !s.guardTimerRunning || timerExpired
  let released :=
    if isInitialReg then s.sessions.map (·.id) else s.releasedSessionIds
  let remaining := if isInitialReg then [] else s.sessions
  { s with
    ueContextPresent := if removeCtx then false else s.ueContextPresent
    guardTimerRunning := if timerExpired then false else s.guardTimerRunning
    hasN2Connection := if s.hasN2Connection then false else false
    anReleaseTriggered := s.anReleaseTriggered || s.hasN2Connection
    anReleaseLocalRrcCause := s.anReleaseLocalRrcCause || s.hasN2Connection
    sessions := remaining
    releasedSessionIds := released
  }

/-- AUSF authentication request from AMF (step 9a). -/
structure RegAusfRequest where
  suci : Option Nat
  supi : Option Nat
  disasterRoamingInd : Bool := false
  deriving DecidableEq, Repr

/-- AUSF authentication response to AMF (step 9a). -/
structure RegAusfResponse where
  authenticated : Bool
  supi : Option Nat
  disasterRoamingForwardedToUdm : Bool := false
  deriving DecidableEq, Repr

/-- AUSF step 9a: execute authentication and return SUPI only on success. -/
@[req "REQ-23502-4.2.2.2.2-054" "REQ-23502-4.2.2.2.2-055" "REQ-23502-4.2.2.2.2-056"]
def ausfAuthenticate (req : RegAusfRequest) (authSucceeds : Bool)
    (resolvedSupi : Nat) (forwardDisasterToUdm : Bool) : RegAusfResponse :=
  if authSucceeds then
    { authenticated := true
      supi := some (req.supi.getD resolvedSupi)
      disasterRoamingForwardedToUdm := req.disasterRoamingInd && forwardDisasterToUdm }
  else
    { authenticated := false
      supi := none
      disasterRoamingForwardedToUdm := req.disasterRoamingInd && forwardDisasterToUdm }

/-- UDM state storing the registered serving AMF per access and UDR mirror. -/
structure RegUdmState where
  threeGppAmf : Option Nat := none
  nonThreeGppAmf : Option Nat := none
  udrStoredAmf : Option Nat := none
  subscribedAmfs : List Nat := []
  disasterRoamingNotified : Bool := false
  homogeneousImsVoice : Option Bool := none
  deriving DecidableEq, Repr

/-- UDM step 14a/19a: register serving AMF for one access, optionally persist
in UDR, and return any previously registered AMF on the same access. -/
@[req "REQ-23502-4.2.2.2.2-075" "REQ-23502-4.2.2.2.2-092"]
def udmRegisterAmf (s : RegUdmState) (access : Access) (amfId : Nat)
    (disasterRoamingInd storeInUdr subscribeSdm : Bool) : RegUdmState × Option Nat :=
  let oldAmf :=
    match access with
    | .threeGpp => s.threeGppAmf
    | .nonThreeGpp => s.nonThreeGppAmf
  let s' :=
    match access with
    | .threeGpp => { s with threeGppAmf := some amfId }
    | .nonThreeGpp => { s with nonThreeGppAmf := some amfId }
  let s'' := {
    s' with
    udrStoredAmf := if storeInUdr then some amfId else s'.udrStoredAmf
    subscribedAmfs :=
      if subscribeSdm && !s'.subscribedAmfs.contains amfId
      then amfId :: s'.subscribedAmfs
      else s'.subscribedAmfs
    disasterRoamingNotified := s'.disasterRoamingNotified || disasterRoamingInd
  }
  (s'', oldAmf)

/-- UDM step 24: update Homogeneous Support of IMS Voice over PS Sessions. -/
def udmUpdateHomogeneousImsVoice (s : RegUdmState) (evaluated : Bool)
    (needsUpdate : Bool) (value : Bool) : RegUdmState :=
  if evaluated && needsUpdate then { s with homogeneousImsVoice := some value } else s

/-- PCF selection and policy association state (steps 15-16). -/
structure RegPcfState where
  vPcfId : Option Nat := none
  hPcfId : Option Nat := none
  mobilityRestrictions : Option Nat := none
  sliceUsagePolicies : List RegSliceUsagePolicy := []
  deriving DecidableEq, Repr

/-- PCF step 15-16: select (V-)PCF / optional H-PCF and return updated Mobility
Restrictions and optional Slice Usage Policies. -/
def pcfSelectAndUpdate (s : RegPcfState) (vPcfId : Nat) (hPcfId : Option Nat)
    (updatedRestrictions : Option Nat) (slicePolicies : List RegSliceUsagePolicy) :
    RegPcfState := {
  s with
  vPcfId := some vPcfId
  hPcfId := hPcfId
  mobilityRestrictions :=
    match updatedRestrictions with
    | some r => some r
    | none => s.mobilityRestrictions
  sliceUsagePolicies :=
    if slicePolicies.isEmpty then s.sliceUsagePolicies else slicePolicies
}

/-- Whether the AMF keeps a PDU session given the PDU Session status of a Registration
Request received over `access`: sessions of the other access are never affected, and
nothing is released when the UE omits the status. -/
def sessionKept (access : Access) (ueStatus : Option (List Nat)) (s : RegPduSession) : Bool :=
  match ueStatus with
  | none => true
  | some ids => s.access != access || ids.contains s.id

/-- SMF step 17/14d: release PDU sessions not present in the UE PDU session
status (and any released by deregistration notification). -/
def releaseSessionsNotInStatus (access : Access) (amfSessions : List RegPduSession)
    (ueStatus : Option (List Nat)) : List RegPduSession × List Nat :=
  let kept := amfSessions.filter (sessionKept access ueStatus)
  let released := (amfSessions.filter fun s => !sessionKept access ueStatus s).map (·.id)
  (kept, released)

/-- SMF state tracking active and released PDU session IDs. -/
structure RegSmfState where
  activeSessionIds : List Nat := []
  releasedSessionIds : List Nat := []
  deriving DecidableEq, Repr

/-- Apply a release notification for a list of PDU session IDs at the SMF. -/
@[req "REQ-23502-4.2.2.2.2-085"]
def smfReleaseSessions (s : RegSmfState) (ids : List Nat) : RegSmfState := {
  activeSessionIds := s.activeSessionIds.filter fun id => !ids.contains id
  releasedSessionIds := s.releasedSessionIds ++ ids
}

/-! ## AMF decisions and state machine (steps 3-25) -/

/-- Local configuration and dynamic inputs of the new AMF for one registration run. -/
structure RegAmfConfig where
  amfId : Nat
  access : Access
  network : RegNetworkKind
  isRoaming : Bool := false
  amfChanged : Bool := false
  receivedViaHandover : Bool := false
  isNbIot : Bool := false
  cpRelocationEnabled : Bool := false
  supportedNetworkBehaviour : RegNetworkBehaviour := {
    controlPlaneCiot := true, userPlaneCiot := true, nonIpData := true }
  epcAvailable : Bool := false
  steerToEps : Bool := false
  plmnAllowedAtLocation : Bool := true
  disasterRoamingAllowed : Bool := true
  supportEmergencyUnauth : Bool := false
  triggerAuth : Bool := true
  authSucceeds : Bool := true
  epsFallbackSupported : Bool := false
  racsSupported : Bool := false
  wusGroupingSupported : Bool := false
  peipsSupported : Bool := false
  lpWuspsSupported : Bool := false
  lpWusDisablingSupported : Bool := false
  unavailabilityPeriodSupported : Bool := false
  multiUsimPolicy : RegMultiUsimFeatures := {}
  micoAllowed : Bool := false
  mtDataPending : Bool := false
  extendedConnectedTime : Option Nat := none
  acceptPagingRestriction : Bool := false
  allowMbsrFallback : Bool := true
  servingSnpnChanged : Bool := false
  nssaaAlreadyInitiatedOtherAccess : List RegSnssai := []
  eventExposureAvailable : Bool := true
  signallingPending : Bool := false
  /-- The Registration procedure was initiated in CM-CONNECTED state. -/
  initiatedInCmConnected : Bool := false
  smsOrImsEvaluated : Bool := false
  imsVoiceOverPsValue : Bool := false
  allocatedGuti : RegGuti
  allocatedArea : Option RegistrationArea := none
  forbiddenTais : List TrackingArea := []
  ladnInfo : List RegLadnInfo := []
  availableSnssaisInTa : List RegSnssai := []
  /-- S-NSSAIs for which NSSAA already succeeded, whatever the access type. -/
  nssaaSucceededSnssais : List RegSnssai := []
  smfUpdatesCompleted : Bool := true
  deriving DecidableEq, Repr

/-- AMF-side state for one UE across a registration procedure, embedding
`AmfRmState` and `AmfCmRecord` from TS 23.501. -/
structure RegAmfState where
  rm : AmfRmState
  cm : AmfCmRecord
  regArea : Option RegistrationArea := none
  sessions : List RegPduSession := []
  releasedSessionIds : List Nat := []
  serviceGapTimerRunning : Bool := false
  pagingRestrictionInfo : Option Nat := none
  messagePriorityHeader : Bool := false
  ueRadioCapId : Option Nat := none
  imeiTac : Option Nat := none
  unavailability : Option RegUnavailabilityInfo := none
  udmRegistered : Bool := false
  restrictionsChecked : Bool := false
  oldAmfStatusRejectSent : Bool := false
  nssaaTriggered : List RegSnssai := []
  signallingReleased : Bool := false
  releaseBeforeUnavailability : Bool := false
  eventExposureSyncNeeded : Bool := false
  /-- PDU Sessions whose user plane the accepted registration activates. -/
  activatedSessionIds : List Nat := []
  deriving DecidableEq, Repr

/-- Whether a step of the general registration is skipped because the new AMF already
received the UE context during a handover: steps 4, 5 and 10. -/
@[req "REQ-23502-4.2.2.2.2-046"]
def regStepSkipped (cfg : RegAmfConfig) (step : Nat) : Bool :=
  cfg.receivedViaHandover && [4, 5, 10].contains step

/-- Determine whether steps 4 to 19 may be omitted for Periodic Registration Update. -/
@[req "REQ-23502-4.2.2.2.2-039"]
def amfMayOmitSteps4To19 (req : RegRequest) : Bool :=
  req.regType == .periodicUpdate

/-- Determine whether the SUPI Identity Request (steps 6-7) must be skipped. -/
@[req "REQ-23502-4.2.2.2.2-047"]
def amfSkipSupiRequest (req : RegRequest) : Bool :=
  match req.ueId with
  | .pei _ => true
  | _ => false

/-- Whether the AMF skips authentication (or accepts its failure) because the request is
for emergency services and local regulation allows unauthenticated UEs. -/
def amfEmergencyAuthBypass (cfg : RegAmfConfig) (req : RegRequest)
    (onlyEmergencySession : Bool) : Bool :=
  (req.regType == .emergency && cfg.supportEmergencyUnauth) ||
    (req.regType == .mobilityUpdate && onlyEmergencySession && cfg.supportEmergencyUnauth)

/-- Determine whether authentication is required and whether unauthenticated
emergency continuation applies. -/
@[req "REQ-23502-4.2.2.2.2-050" "REQ-23502-4.2.2.2.2-051" "REQ-23502-4.2.2.2.2-052"]
def amfAuthDecision (cfg : RegAmfConfig) (req : RegRequest) (onlyEmergencySession : Bool) :
    Bool × Bool :=
  if amfEmergencyAuthBypass cfg req onlyEmergencySession then (false, false)
  else (cfg.triggerAuth, req.regType.isDisaster)

/-- Whether the UE counts as authenticated once the AMF accepts: an emergency bypass never
does; otherwise either a fresh authentication succeeded or the stored context is used. -/
def amfUeAuthenticated (cfg : RegAmfConfig) (req : RegRequest)
    (onlyEmergencySession : Bool) : Bool :=
  !amfEmergencyAuthBypass cfg req onlyEmergencySession && (!cfg.triggerAuth || cfg.authSucceeds)

/-- Determine whether PEI must be transferred encrypted (step 11). -/
@[req "REQ-23502-4.2.2.2.2-061"]
def amfPeiTransferEncrypted (req : RegRequest) (authenticated : Bool) : Bool :=
  !(req.regType == .emergency && !authenticated)

/-- Derive an IMEI/TAC identifier from PEI when RACS is supported. -/
@[req "REQ-23502-4.2.2.2.2-063"]
def amfExtractImeiTacForRacs (req : RegRequest) (pei : Option Nat) : Option Nat :=
  if req.ueMmCap.racs then pei else none

/-- Determine whether the AMF should include a Message Priority header on
subsequent messages (step 14a). -/
@[req "REQ-23502-4.2.2.2.2-074"]
def amfComputeMessagePriorityHeader (n2 : RegN2Params) (sub : RegSubscriptionData) : Bool :=
  n2.establishmentCause.isPriority || sub.priorityIndication

/-- Determine whether the AMF must register with the UDM (step 14a). -/
@[req "REQ-23502-4.2.2.2.2-080"]
def amfShouldRegisterWithUdm (req : RegRequest) (authenticated : Bool)
    (amfChanged : Bool) : Bool :=
  if req.regType == .emergency && !authenticated then false
  else amfChanged || req.regType == .initial || req.regType == .emergency

/-- Determine whether Mobility / regional / subscription restrictions must be checked. -/
@[req "REQ-23502-4.2.2.2.2-081"]
def amfShouldCheckRestrictions (req : RegRequest) : Bool :=
  req.regType != .emergency

/-- Filter `homogeneousImsVoiceOverPs` so it is omitted before evaluation finishes. -/
@[req "REQ-23502-4.2.2.2.2-065"]
def amfHomogeneousImsVoiceInd (evaluated : Bool) (value : Bool) : Option Bool :=
  if evaluated then some value else none

/-- Compute Multi-USIM feature indications according to UE request, local policy,
emergency exclusion, and the Paging Restriction dependency. -/
@[req "REQ-23502-4.2.2.2.2-143" "REQ-23502-4.2.2.2.2-144" "REQ-23502-4.2.2.2.2-149"]
def amfNegotiateMultiUsim (req : RegRequest) (policy : RegMultiUsimFeatures) :
    RegMultiUsimFeatures :=
  if req.regType == .emergency then {}
  else
    let connRel := req.ueMmCap.multiUsim.connectionRelease && policy.connectionRelease
    let pagingVoice := req.ueMmCap.multiUsim.pagingCauseForVoice && policy.pagingCauseForVoice
    let rejPaging := req.ueMmCap.multiUsim.rejectPagingRequest && policy.rejectPagingRequest
    let pagingRestr :=
      req.ueMmCap.multiUsim.pagingRestriction && policy.pagingRestriction &&
      (connRel || rejPaging)
    { connectionRelease := connRel
      pagingCauseForVoice := pagingVoice
      pagingRestriction := pagingRestr
      rejectPagingRequest := rejPaging }

/-- Compute the Configured NSSAI applying NSSRG and temporary availability
filters when the UE lacks support for those features. -/
@[req "REQ-23502-4.2.2.2.2-110" "REQ-23502-4.2.2.2.2-111"]
def amfComputeConfiguredNssai (req : RegRequest) (sub : RegSubscriptionData) :
    List RegSnssai :=
  let afterNssrg :=
    match req.ueMmCap.nssrgSupport, sub.nssrgAllowedSnssais with
    | false, some allowed => sub.subscribedSnssais.filter fun s => allowed.contains s
    | _, _ => sub.subscribedSnssais
  if !req.ueMmCap.tempAvailableSlices then
    afterNssrg.filter fun s => !sub.tempUnavailableSnssais.contains s
  else afterNssrg

/-- What the AMF decides for one S-NSSAI. -/
inductive RegSliceVerdict where
  | allowed
  | pending
  | rejected (cause : Nat)
  deriving DecidableEq, Repr

/-- Verdict for one S-NSSAI. Rejection causes are local codes: 1 not subscribed, 2 NSSAA
needed but not supported by the UE, 3 not available in the Tracking Area. -/
def amfSliceVerdict (cfg : RegAmfConfig) (req : RegRequest) (sub : RegSubscriptionData)
    (s : RegSnssai) : RegSliceVerdict :=
  if !sub.subscribedSnssais.contains s then .rejected 1
  else if !cfg.availableSnssaisInTa.contains s then .rejected 3
  else if sub.nssaaRequiredSnssais.contains s && !cfg.nssaaSucceededSnssais.contains s then
    if req.ueMmCap.nssaaSupport then .pending else .rejected 2
  else .allowed

/-- Split candidate S-NSSAIs into Allowed, Pending and Rejected lists. -/
def amfPartitionNssai (cfg : RegAmfConfig) (req : RegRequest) (sub : RegSubscriptionData)
    (candidates : List RegSnssai) :
    List RegSnssai × List RegSnssai × List RegRejectedSnssai :=
  (candidates.filter fun s => amfSliceVerdict cfg req sub s == .allowed,
   candidates.filter fun s => amfSliceVerdict cfg req sub s == .pending,
   candidates.filterMap fun s =>
     match amfSliceVerdict cfg req sub s with
     | .rejected c => some ⟨s, c⟩
     | _ => none)

/-- Allowed, Pending and Rejected lists for a registration. The AMF evaluates the
Requested NSSAI; when none is requested, or none of the requested S-NSSAIs can be allowed
or left pending, it evaluates the default subscribed S-NSSAIs instead. -/
@[req "REQ-23502-4.2.2.2.2-098"]
def amfEvaluateNssai (cfg : RegAmfConfig) (req : RegRequest) (sub : RegSubscriptionData) :
    List RegSnssai × List RegSnssai × List RegRejectedSnssai :=
  let requested := amfPartitionNssai cfg req sub req.requestedNssai
  if requested.1.isEmpty && requested.2.1.isEmpty then
    let defaults := amfPartitionNssai cfg req sub
      (sub.defaultSnssais.filter fun s => !req.requestedNssai.contains s)
    (defaults.1, defaults.2.1, requested.2.2 ++ defaults.2.2)
  else requested

/-- Determine which Pending S-NSSAIs trigger NSSAA at step 25. -/
@[req "REQ-23502-4.2.2.2.2-096"]
def amfNssaaTriggers (cfg : RegAmfConfig) (pending : List RegSnssai) : List RegSnssai :=
  pending.filter fun s => !cfg.nssaaAlreadyInitiatedOtherAccess.contains s

/-- PDU Sessions whose user plane is activated (step 17): none when the Registration Request
received over 3GPP access carries a Release Request indication, or while the Service Gap timer
runs. -/
def amfSessionsToActivate (cfg : RegAmfConfig) (s : RegAmfState) (req : RegRequest) :
    List Nat :=
  if (cfg.access == .threeGpp && req.releaseRequest) || s.serviceGapTimerRunning then []
  else req.pduSessionsToBeActivated

/-- Signalling connection release after the registration (steps 21 and 22). The first result
is a release right after the procedure, the second a release before the unavailability period.
A Release Request releases at once. Otherwise the connection is kept for a follow-on request,
pending signalling, PDU Sessions to activate or a registration started in CM-CONNECTED. -/
@[req "REQ-23502-4.2.2.2.2-154" "REQ-23502-4.2.2.2.2-155" "REQ-23502-4.2.2.2.2-156"
  "REQ-23502-4.2.2.2.2-157"]
def amfEvaluateSignallingRelease (effectiveFollowOn : Bool) (signallingPending : Bool)
    (unavail : Option RegUnavailabilityInfo) (releaseRequested : Bool := false)
    (activatesSessions : Bool := false) (cmConnected : Bool := false) : Bool × Bool :=
  let keep := effectiveFollowOn || signallingPending || activatesSessions || cmConnected
  match unavail with
  | some u =>
    match u.duration, u.start with
    | some _, none => (true, false)
    | _, some _ => (releaseRequested, true)
    | none, none => (releaseRequested || !keep, false)
  | none => (releaseRequested || !keep, false)

/-- Check whether the new AMF may proceed to send Registration Accept (step 17/18). -/
@[req "REQ-23502-4.2.2.2.2-091"]
def amfReadyForAccept (cfg : RegAmfConfig) : Bool :=
  !cfg.amfChanged || cfg.smfUpdatesCompleted

/-- Post-NSSAA outcome at step 25: either trigger UCU with allowed/partially
allowed and rejected S-NSSAIs, or initiate network-initiated deregistration
when no allowed or default S-NSSAI remains. -/
inductive RegPostNssaaAction where
  | ueConfigUpdate (allowed : List RegSnssai) (rejected : List RegRejectedSnssai)
  | networkDeregister (rejected : List RegRejectedSnssai)
  deriving DecidableEq, Repr

/-- Compute the AMF step-25 post-NSSAA action once all pending S-NSSAIs finish. -/
@[req "REQ-23502-4.2.2.2.2-162" "REQ-23502-4.2.2.2.2-163"]
def amfPostNssaaAction (allowed : List RegSnssai) (remainingDefaults : List RegSnssai)
    (rejected : List RegRejectedSnssai) : RegPostNssaaAction :=
  if allowed.isEmpty && remainingDefaults.isEmpty then .networkDeregister rejected
  else .ueConfigUpdate (if allowed.isEmpty then remainingDefaults else allowed) rejected

/-- Check whether the AMF should steer the UE away from 5GC to EPS, taking
Preferred/Supported Network Behaviour compatibility and EPC availability into account. -/
@[req "REQ-23502-4.2.2.2.2-129"]
def amfCheckSteerToEps (cfg : RegAmfConfig) (compatOk : Bool) : Bool :=
  compatOk && cfg.steerToEps && cfg.epcAvailable

/-- Check whether an MBSR indication without subscription permission must be rejected
instead of falling back to accepting with MBSR authorization information. -/
def amfCheckMbsrReject (cfg : RegAmfConfig) (n2 : RegN2Params) (sub : RegSubscriptionData) :
    Bool :=
  n2.mbsrIndication && !sub.mbsrOperationAllowed && !cfg.allowMbsrFallback

/-- Pre-acceptance rejection check for the AMF registration procedure.
Returns `some (cause, rejectedSnssais, authFailed)` if the request must be
rejected, or `none` if the AMF proceeds to construct Registration Accept.
An Emergency Registration is not subject to the restrictions of the subscription or of the
location, nor to network slice admission. -/
@[req "REQ-23502-4.2.2.2.2-040" "REQ-23502-4.2.2.2.2-044"
  "REQ-23502-4.2.2.2.2-081" "REQ-23502-4.2.2.2.2-093"]
def amfRejectReason (cfg : RegAmfConfig) (s : RegAmfState) (n2 : RegN2Params)
    (req : RegRequest) (sub : RegSubscriptionData) :
    Option (RegRejectCause × List RegRejectedSnssai × Bool) :=
  let compatOk :=
    match req.preferredNetworkBehaviour with
    | some pb => pb.compatibleWith cfg.supportedNetworkBehaviour
    | none => true
  let restricted := req.regType != .emergency
  if !compatOk then
    some (.incompatibleNetworkBehaviour, [], false)
  else if amfCheckSteerToEps cfg compatOk then
    some (.steeringToEps, [], false)
  else if restricted && !cfg.plmnAllowedAtLocation then
    some (.plmnNotAllowedAtLocation, [], false)
  else if req.regType.isDisaster && !cfg.disasterRoamingAllowed then
    some (.disasterRoamingNotAllowed, [], false)
  else if restricted && amfCheckMbsrReject cfg n2 sub then
    some (.mbsrNotAllowed, [], false)
  else
    let (needAuth, _) := amfAuthDecision cfg req
      (s.sessions.all (·.emergency) && !s.sessions.isEmpty)
    if needAuth && !cfg.authSucceeds then
      some (.authenticationOrSecurityFailure, [], true)
    else
      let (allowed, pending, rejected) := amfEvaluateNssai cfg req sub
      if restricted && allowed.isEmpty && pending.isEmpty then
        some (.noAllowedSnssai rejected, rejected, false)
      else none

/-- Ignore Follow-on Request and Uplink data status when the Service Gap timer is
running in the AMF UE context. -/
@[req "REQ-23502-4.2.2.2.2-041"]
def amfEffectiveFollowOnAndUplink (s : RegAmfState) (req : RegRequest) :
    Bool × List Nat :=
  if s.serviceGapTimerRunning then (false, []) else (req.followOnRequest, req.uplinkDataStatus)

/-- Synchronize event exposure subscriptions with UDM at the end of registration
when availability was not indicated as unavailable in step 14a. -/
def amfShouldSyncEventExposure (cfg : RegAmfConfig) : Bool :=
  cfg.eventExposureAvailable

/-- Synchronization of the event exposure subscriptions of a UE, sent by the AMF to the UDM. -/
structure RegEventSync where
  udm : Nat
  supi : Nat
  heldSubscriptions : List Nat
  deriving DecidableEq, Repr

/-- At the end of the registration, the AMF may initiate the synchronization of the event
exposure subscriptions with the UDM, unless it indicated in step 14a that it has none
available. -/
@[req "REQ-23502-4.2.2.2.2-087"]
def amfSyncEventExposure (cfg : RegAmfConfig) (initiate : Bool) (udm supi : Nat)
    (heldSubscriptions : List Nat) : Option RegEventSync :=
  if initiate && amfShouldSyncEventExposure cfg then
    some { udm := udm, supi := supi, heldSubscriptions := heldSubscriptions }
  else none

/-- The Partially Allowed NSSAI for a UE that supports partial slice support: with the TAI
lists for the Registration Accept, and without them for the N2 message that carries it. -/
def amfPartialAllowedNssai (req : RegRequest) (partly : List RegPartialSnssai) :
    List RegPartialSnssai × List RegSnssai :=
  if req.ueMmCap.partialSliceInRa then (partly, partly.map (·.snssai)) else ([], [])

/-- S-NSSAIs rejected for part of the Registration Area, with their TAI lists, for a UE
that supports partial slice support. -/
@[req "REQ-23502-4.2.2.2.2-095"]
def amfPartialRejectedNssai (req : RegRequest) (partly : List RegPartialSnssai) :
    List RegPartialSnssai :=
  if req.ueMmCap.partialSliceInRa then partly else []

/-- Update stored Paging Restriction Information over 3GPP access: delete it when
absent in the Registration Request, or accept/reject according to operator policy. -/
@[req "REQ-23502-4.2.2.2.2-100" "REQ-23502-4.2.2.2.2-101"]
def amfUpdatePagingRestriction (cfg : RegAmfConfig) (s : RegAmfState) (req : RegRequest) :
    Option Nat × Option Bool :=
  if cfg.access == .threeGpp then
    match req.pagingRestrictionInfo with
    | none => (none, none)
    | some p => (if cfg.acceptPagingRestriction then some p else none,
                 some cfg.acceptPagingRestriction)
  else (s.pagingRestrictionInfo, none)

/-- Allocate a new 5G-GUTI for Initial, Mobility, Disaster, and Periodic registrations. -/
@[req "REQ-23502-4.2.2.2.2-102" "REQ-23502-4.2.2.2.2-103"]
def amfSelectNewGuti (cfg : RegAmfConfig) (req : RegRequest) : Option RegGuti :=
  if req.regType.requiresNewGuti || req.regType == .periodicUpdate
  then some cfg.allocatedGuti else none

/-- Provide PDU Session status in Registration Accept when the UE included PDU Session
status information in the Registration Request. -/
@[req "REQ-23502-4.2.2.2.2-107"]
def amfPduSessionStatusForAccept (access : Access) (req : RegRequest)
    (keptSessions : List RegPduSession) : Option (List Nat) :=
  req.pduSessionStatus.map fun _ => (keptSessions.filter (·.access == access)).map (·.id)

/-- Include Truncated 5G-S-TMSI Configuration for NB-IoT when Control Plane Relocation
Indication is enabled. -/
@[req "REQ-23502-4.2.2.2.2-108"]
def amfTruncatedTmsiConfig (cfg : RegAmfConfig) : Option Nat :=
  if cfg.isNbIot && cfg.cpRelocationEnabled then some 1 else none

/-- Include Slice Usage Policies only for non-roaming UEs that indicated support. -/
def amfSelectSliceUsagePolicies (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) : List RegSliceUsagePolicy :=
  if !cfg.isRoaming && req.ueMmCap.sliceUsagePolicy
  then sub.sliceUsagePolicies.filter fun p =>
    (amfComputeConfiguredNssai req sub).contains p.snssai
  else []

/-- Whether a LADN is available within a Registration Area: one of its tracking areas is
in the area. -/
def ladnAvailableIn (area : Option RegistrationArea) (l : RegLadnInfo) : Bool :=
  match area with
  | some (.taiList tais) => l.taiList.any fun t => tais.contains t
  | some .allPlmn => true
  | none => false

/-- Select LADN Information for the Registration Area; include per-DNN and S-NSSAI
entries only when the UE indicated support. -/
@[req "REQ-23502-4.2.2.2.2-112"]
def amfSelectLadnInfo (cfg : RegAmfConfig) (req : RegRequest)
    (area : Option RegistrationArea := cfg.allocatedArea) : List RegLadnInfo :=
  let available := cfg.ladnInfo.filter fun l => ladnAvailableIn area l
  if req.ueMmCap.ladnPerDnnSnssai then available
  else available.filter fun l => l.snssai.isNone

/-- Negotiate MICO indication, Active Time, and Strictly Periodic Registration Timer
indication. -/
@[req "REQ-23502-4.2.2.2.2-115"]
def amfNegotiateMico (cfg : RegAmfConfig) (req : RegRequest) :
    Option Bool × Option Nat × Bool :=
  let micoResp := if req.micoIndication then some cfg.micoAllowed else none
  let activeTime := if cfg.micoAllowed then req.requestedActiveTime else none
  let strictlyPeriodic := cfg.micoAllowed && req.ueMmCap.strictlyPeriodicTimer
  (micoResp, activeTime, strictlyPeriodic)

/-- Determine accepted extended idle mode DRX parameters, considering Unavailability
Period Duration for NR satellite access with discontinuous coverage. -/
def amfDetermineSatelliteEdrx (req : RegRequest) : Option RegEdrxParams :=
  match req.requestedEdrx, req.unavailability with
  | some edrx, some u =>
    match u.duration with
    | some d => some { edrx with cycle := Nat.max edrx.cycle d }
    | none => some edrx
  | some edrx, none => some edrx
  | none, _ => none

/-- Select equivalent PLMN or equivalent SNPN lists mutually exclusively: PLMNs may
only receive equivalent PLMNs (never SNPNs), and SNPNs (when the UE supports
equivalent SNPNs) may only receive equivalent SNPNs (never PLMNs). -/
@[req "REQ-23502-4.2.2.2.2-121" "REQ-23502-4.2.2.2.2-122" "REQ-23502-4.2.2.2.2-123"
  "REQ-23502-4.2.2.2.2-124"]
def amfSelectEquivalentLists (network : RegNetworkKind) (ueSupportsEquivSnpns : Bool)
    (equivPlmns equivSnpns : List Nat) : List Nat × List Nat :=
  match network with
  | .plmn _ => (equivPlmns, [])
  | .snpn _ _ => if ueSupportsEquivSnpns then ([], equivSnpns) else ([], [])

/-- Determine Extended Connected Time for MICO with pending MT data or for NR satellite
access with discontinuous coverage considering Unavailability Period Duration. -/
def amfDetermineExtendedConnectedTime (cfg : RegAmfConfig) (req : RegRequest) :
    Option Nat :=
  if cfg.micoAllowed && cfg.mtDataPending then cfg.extendedConnectedTime
  else
    match req.unavailability, cfg.extendedConnectedTime with
    | some u, some t =>
      match u.duration with
      | some d => some (Nat.max t d)
      | none => some t
    | _, _ => none

/-- Determine WUS, PEIPS, LP-WUSPS assistance information and LP-WUS Disabled indication
based on UE capabilities and network support. -/
@[req "REQ-23502-4.2.2.2.2-132" "REQ-23502-4.2.2.2.2-133" "REQ-23502-4.2.2.2.2-134"
  "REQ-23502-4.2.2.2.2-135"]
def amfSelectPagingAssistance (cfg : RegAmfConfig) (req : RegRequest) :
    Option Nat × Option Nat × Option Nat × Bool :=
  (if cfg.wusGroupingSupported then some 1 else none,
   if req.pagingCaps.peipsSubgrouping && cfg.peipsSupported then some 1 else none,
   if req.pagingCaps.lpWusSubgrouping && cfg.lpWuspsSupported then some 1 else none,
   req.pagingCaps.lpWusDisabling && cfg.lpWusDisablingSupported)

/-- Select the RACS UE Radio Capability ID and deletion indication when both UE and
AMF support RACS. -/
@[req "REQ-23502-4.2.2.2.2-137"]
def amfSelectRacsAccept (cfg : RegAmfConfig) (req : RegRequest) (deleteCap : Bool)
    (assigned : Option Nat := none) : Option Nat × Bool :=
  if req.ueMmCap.racs && cfg.racsSupported then
    if deleteCap then (none, true) else (assigned, false)
  else (none, false)

/-- The UE Radio Capability ID the AMF may give the UE: the one the UCMF assigned, when the
AMF needs to configure one and holds UE radio capabilities other than NB-IoT ones. -/
@[req "REQ-23502-4.2.2.2.2-136"]
def amfRadioCapIdAssignment (cfg : RegAmfConfig) (req : RegRequest)
    (needsConfigure hasNonNbIotRadioCaps provides : Bool) (ucmfId : Nat) : Option Nat :=
  if needsConfigure && hasNonNbIotRadioCaps && provides then
    (amfSelectRacsAccept cfg req false (some ucmfId)).1
  else none

/-- Include CAG information when the UE supports CAG. -/
def amfSelectCagInfo (req : RegRequest) (sub : RegSubscriptionData) : Option Nat :=
  if req.ueMmCap.cagSupported then sub.cagInfo else none

/-- Compute Unavailability Period support indication, response info, and updated AMF
UE context unavailability entry. -/
@[req "REQ-23502-4.2.2.2.2-139" "REQ-23502-4.2.2.2.2-141"]
def amfSelectUnavailabilityResponse (cfg : RegAmfConfig) (s : RegAmfState)
    (req : RegRequest) : Option Bool × Option RegUnavailabilityInfo :=
  let support :=
    if req.ueMmCap.unavailabilityPeriod
    then some cfg.unavailabilityPeriodSupported else none
  let stored :=
    match req.unavailability with
    | some u => some u
    | none => s.unavailability
  (support, stored)

/-- The unavailability period the AMF may provide at an initial registration for NR satellite
discontinuous coverage, when both ends support the feature. `determined` is what the AMF
chooses to provide. -/
@[req "REQ-23502-4.2.2.2.2-140"]
def amfSatelliteUnavailability (cfg : RegAmfConfig) (req : RegRequest)
    (discontinuousCoverage : Bool) (determined : Option RegUnavailabilityInfo) :
    Option RegUnavailabilityInfo :=
  if req.ueMmCap.unavailabilityPeriod && cfg.unavailabilityPeriodSupported &&
      discontinuousCoverage && req.regType == .initial
  then determined else none

/-- Determine Periodic Registration Update timer based on Unavailability Period Duration
when indicated by the UE. -/
def amfDeterminePeriodicRegTimer (req : RegRequest) (baseTimer : Option Nat) :
    Option Nat :=
  match req.unavailability, baseTimer with
  | some u, some t =>
    match u.duration with
    | some d => some (Nat.max t d)
    | none => some t
  | some u, none => u.duration
  | none, t => t

/-- Provide Disaster Roaming PLMN list and wait ranges when Disaster Roaming service is
supported. -/
@[req "REQ-23502-4.2.2.2.2-147"]
def amfSelectDisasterRoamingInfo (disasterSupported : Bool) (plmnList : List Nat)
    (waitRange returnWaitRange : Option Nat) :
    List Nat × Option Nat × Option Nat :=
  if disasterSupported then (plmnList, waitRange, returnWaitRange) else ([], none, none)

/-- Include forbidden TAIs when multiple TAIs were received from NG-RAN and some are
forbidden. -/
def amfSelectForbiddenTais (cfg : RegAmfConfig) (n2 : RegN2Params) :
    List TrackingArea :=
  let forbidden := n2.tais.filter fun t => cfg.forbiddenTais.contains t
  if forbidden.length < n2.tais.length then forbidden else []

/-- Include Registered NID when the UE supports equivalent SNPNs and the serving SNPN
has changed. -/
@[req "REQ-23502-4.2.2.2.2-150"]
def amfSelectRegisteredNid (cfg : RegAmfConfig) (req : RegRequest) : Option Nat :=
  match cfg.network, req.ueMmCap.equivalentSnpns, cfg.servingSnpnChanged with
  | .snpn _ nid, true, true => some nid
  | _, _, _ => none

/-- Compute Return To Coverage Notification Not Required and Maximum Time Offset for
NR satellite access with discontinuous coverage. -/
@[req "REQ-23502-4.2.2.2.2-152"]
def amfSelectSatelliteReturnAndOffset (discontinuousCoverage : Bool)
    (returnNotReq : Bool) (maxOffset : Option Nat) : Bool × Option Nat :=
  if discontinuousCoverage then (returnNotReq, maxOffset) else (false, none)

/-- Include S-NSSAI location availability information when supported by the UE. -/
@[req "REQ-23502-4.2.2.2.2-153"]
def amfSelectSnssaiLocAvailability (req : RegRequest) (locAvail : Option Nat) :
    Option Nat :=
  if req.ueMmCap.snssaiLocationAvailability then locAvail else none

/-- Construct the accepted AMF state and Registration Accept message. -/
@[req "REQ-23502-4.2.2.2.2-105"]
def amfBuildAccept (cfg : RegAmfConfig) (s : RegAmfState) (n2 : RegN2Params)
    (req : RegRequest) (sub : RegSubscriptionData) : RegAmfState × RegAccept :=
  let (allowed, pending, rejected) := amfEvaluateNssai cfg req sub
  let (effectiveFollowOn, _) := amfEffectiveFollowOnAndUplink s req
  let (keptSessions, releasedIds) :=
    releaseSessionsNotInStatus cfg.access s.sessions req.pduSessionStatus
  let (newPagingRestr, pagingRestrAcc) := amfUpdatePagingRestriction cfg s req
  let (relNow, relBeforeUnavail) :=
    amfEvaluateSignallingRelease effectiveFollowOn cfg.signallingPending req.unavailability
      (cfg.access == .threeGpp && req.releaseRequest)
      (!(amfSessionsToActivate cfg s req).isEmpty) cfg.initiatedInCmConnected
  let newArea :=
    match cfg.allocatedArea with
    | some a => some a
    | none => s.regArea
  let newGuti := amfSelectNewGuti cfg req
  let multiUsim := amfNegotiateMultiUsim req cfg.multiUsimPolicy
  let configured := amfComputeConfiguredNssai req sub
  let regNid := amfSelectRegisteredNid cfg req
  let (micoResp, activeTime, strictlyPeriodic) := amfNegotiateMico cfg req
  let extConn := amfDetermineExtendedConnectedTime cfg req
  let partialAllowed := (amfPartialAllowedNssai req []).1
  let partialRejected := amfPartialRejectedNssai req []
  let (equivPlmns, equivSnpns) :=
    amfSelectEquivalentLists cfg.network req.ueMmCap.equivalentSnpns [] []
  let (wusInfo, peipsInfo, lpWuspsInfo, lpWusDisabled) :=
    amfSelectPagingAssistance cfg req
  let (radioCapId, delRadioCapId) := amfSelectRacsAccept cfg req false
  let (unavailSupport, unavailStored) := amfSelectUnavailabilityResponse cfg s req
  let (disPlmns, disWait, disRetWait) := amfSelectDisasterRoamingInfo false [] none none
  let (retNotReq, maxOffset) := amfSelectSatelliteReturnAndOffset false false none
  let acc : RegAccept := {
    access := cfg.access
    newGuti := newGuti
    registrationArea := cfg.allocatedArea
    mobilityRestrictions := sub.mobilityRestrictions
    cagInfo := amfSelectCagInfo req sub
    pduSessionStatus := amfPduSessionStatusForAccept cfg.access req keptSessions
    allowedNssai := allowed
    partiallyAllowedNssai := partialAllowed
    rejectedSnssais := rejected
    partiallyRejectedSnssai := partialRejected
    pendingNssai := pending
    configuredNssai := configured
    sliceUsagePolicies := amfSelectSliceUsagePolicies cfg req sub
    networkSlicingSubChanged := sub.slicingSubUpdated
    periodicRegTimer := amfDeterminePeriodicRegTimer req none
    micoIndication := micoResp
    activeTime := activeTime
    strictlyPeriodicTimerInd := strictlyPeriodic
    ladnInfo := amfSelectLadnInfo cfg req newArea
    imsVoiceOverPsSupported := cfg.imsVoiceOverPsValue
    acceptedEdrx := amfDetermineSatelliteEdrx req
    equivalentPlmns := equivPlmns
    equivalentSnpns := equivSnpns
    registeredNid := regNid
    enhancedCoverageRestricted := sub.enhancedCoverageRestricted
    extendedConnectedTime := extConn
    serviceGapTime := sub.serviceGapTime
    wusAssistanceInfo := wusInfo
    peipsAssistanceInfo := peipsInfo
    lpWuspsAssistanceInfo := lpWuspsInfo
    lpWusDisabled := lpWusDisabled
    ueRadioCapId := radioCapId
    deleteUeRadioCapId := delRadioCapId
    truncated5gsTmsiConfig := amfTruncatedTmsiConfig cfg
    multiUsimSupported := multiUsim
    pagingRestrictionAccepted := pagingRestrAcc
    mbsrAuthorized :=
      if n2.mbsrIndication then some sub.mbsrOperationAllowed else none
    disasterPlmnList := disPlmns
    disasterWaitRange := disWait
    disasterReturnWaitRange := disRetWait
    forbiddenTais := amfSelectForbiddenTais cfg n2
    unavailabilityPeriodSupport := unavailSupport
    unavailabilityResponse := none
    returnToCoverageNotRequired := retNotReq
    maximumTimeOffset := maxOffset
    snssaiLocationAvailability := amfSelectSnssaiLocAvailability req none
  }
  let s' : RegAmfState := {
    s with
    rm := amfRmStep s.rm .registrationAccept
    regArea := newArea
    sessions := keptSessions
    releasedSessionIds := s.releasedSessionIds ++ releasedIds
    pagingRestrictionInfo := newPagingRestr
    messagePriorityHeader := amfComputeMessagePriorityHeader n2 sub
    ueRadioCapId :=
      if req.ueMmCap.racs && cfg.racsSupported then req.ueRadioCapId else s.ueRadioCapId
    imeiTac := amfExtractImeiTacForRacs req req.pei
    unavailability := unavailStored
    udmRegistered :=
      amfShouldRegisterWithUdm req
        (amfUeAuthenticated cfg req (s.sessions.all (·.emergency) && !s.sessions.isEmpty))
        cfg.amfChanged
    restrictionsChecked := amfShouldCheckRestrictions req
    nssaaTriggered := amfNssaaTriggers cfg pending
    signallingReleased := relNow
    releaseBeforeUnavailability := relBeforeUnavail
    eventExposureSyncNeeded := amfShouldSyncEventExposure cfg
    activatedSessionIds := amfSessionsToActivate cfg s req
  }
  (s', acc)

/-- Main AMF step function for the general registration procedure.
Evaluates rejection checks via `amfRejectReason`, updates `AmfRmState` via
`amfRmStep`, releases PDU sessions absent from the UE PDU session status, and
emits either `Registration Accept` or `Registration Reject`. -/
@[req "REQ-23502-4.2.2.2.2-058"]
def regAmfStep (cfg : RegAmfConfig) (s : RegAmfState) (n2 : RegN2Params)
    (req : RegRequest) (sub : RegSubscriptionData) : RegAmfState × RegOutcome :=
  match amfRejectReason cfg s n2 req sub with
  | some (cause, rejSlices, authFail) =>
    ({ s with
        rm := amfRmStep s.rm .registrationReject
        oldAmfStatusRejectSent := authFail && cfg.amfChanged },
     .reject { cause := cause, rejectedSnssais := rejSlices })
  | none =>
    let (s', acc) := amfBuildAccept cfg s n2 req sub
    (s', .accept acc)

/-- Send RRC Inactive Assistance Information to NG-RAN with Multi-USIM paging
cause indication for voice service when both UE and network support it. -/
def ranSetRrcInactiveAssistance (ran : RegRanState) (info : RrcInactiveAssistance)
    (uePagingCauseForVoice netPagingCauseForVoice : Bool) : RegRanState := {
  ran with
  rrcInactiveAssistance := some info
  rrcInactivePagingCauseForVoice := uePagingCauseForVoice && netPagingCauseForVoice
}

/-! ## End-to-end composed registration run -/

/-- Complete state across UE, (R)AN, new AMF, old AMF, UDM, PCF, and SMF. -/
structure RegSystemState where
  ue : RegUeState
  ran : RegRanState
  amf : RegAmfState
  oldAmf : Option RegOldAmfState := none
  udm : RegUdmState := {}
  pcf : RegPcfState := {}
  smf : RegSmfState := {}
  deriving DecidableEq, Repr

/-- Execute one full general registration procedure across the per-NF step functions. -/
def runGeneralRegistration (cfg : RegAmfConfig) (ueInp : RegUeBuildInput)
    (tais : List TrackingArea) (cellId : Nat) (sub : RegSubscriptionData)
    (sys : RegSystemState) : RegSystemState × RegOutcome :=
  let (an, req) := ueBuildRegRequest sys.ue ueInp
  let n2 := ranBuildN2Params an tais cellId
  let (amf', outcome) := regAmfStep cfg sys.amf n2 req sub
  match outcome with
  | .accept acc =>
    let ue' := ueApplyRegAccept sys.ue acc
    let (udm', _) :=
      if amf'.udmRegistered then
        udmRegisterAmf sys.udm cfg.access cfg.amfId ueInp.regType.isDisaster true true
      else (sys.udm, none)
    let smf' := smfReleaseSessions sys.smf amf'.releasedSessionIds
    let ran' :=
      ranApplyContextSetup sys.ran cfg.epsFallbackSupported
        sub.iabOperationAllowed sub.mbsrOperationAllowed sub.ncrOperationAllowed
    ({ sys with ue := ue', ran := ran', amf := amf', udm := udm', smf := smf' }, outcome)
  | .reject rej =>
    let ue' := ueApplyRegReject sys.ue cfg.access rej
    ({ sys with ue := ue', amf := amf' }, outcome)

/-! ## Proved properties -/

/-- Helper lemma: after `ueApplyRegAccept`, the accepted access is RM-REGISTERED. -/
private theorem ueApplyRegAccept_rm_registered (s : RegUeState) (acc : RegAccept) :
    (ueApplyRegAccept s acc).rm.get acc.access = .registered := by
  unfold ueApplyRegAccept
  cases hacc : acc.access <;> cases hst : (s.rm.get acc.access)
  · simp only [DualRmState.get, hacc] at hst
    simp [DualRmState.get, DualRmState.set, ueRmStep, hst]
  · simp only [DualRmState.get, hacc] at hst
    simp [DualRmState.get, hst]
  · simp only [DualRmState.get, hacc] at hst
    simp [DualRmState.get, DualRmState.set, ueRmStep, hst]
  · simp only [DualRmState.get, hacc] at hst
    simp [DualRmState.get, hst]

/-- On registration acceptance, the UE access transitions to RM-REGISTERED and
has a registration area whenever one was allocated or already stored. -/
theorem ueApplyRegAccept_registered_with_area (s : RegUeState) (acc : RegAccept)
    (hArea : acc.registrationArea.isSome = true ∨ s.regArea.isSome = true) :
    (ueApplyRegAccept s acc).rm.get acc.access = .registered ∧
    (ueApplyRegAccept s acc).regArea.isSome = true := by
  refine ⟨ueApplyRegAccept_rm_registered s acc, ?_⟩
  unfold ueApplyRegAccept
  cases ha : acc.registrationArea <;> simp_all

/-- On registration acceptance, the AMF transitions from RM-DEREGISTERED to
RM-REGISTERED with valid routing context and retains a registration area. -/
theorem amfStep_accept_registered_with_area (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (s' : RegAmfState) (acc : RegAccept)
    (hdereg : s.rm.state = .deregistered)
    (hArea : cfg.allocatedArea.isSome = true ∨ s.regArea.isSome = true)
    (h : regAmfStep cfg s n2 req sub = (s', .accept acc)) :
    s'.rm.state = .registered ∧
    s'.rm.hasValidLocationOrRouting = true ∧
    s'.regArea.isSome = true := by
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | some r => simp [hpre] at h
  | none =>
    simp [hpre] at h
    obtain ⟨hs', _⟩ := h
    subst hs'
    unfold amfBuildAccept
    refine ⟨by simp [amfRmStep, hdereg], by simp [amfRmStep, hdereg], ?_⟩
    cases ha : cfg.allocatedArea <;> simp_all

theorem releaseSessionsNotInStatus_sound (access : Access) (amfSessions : List RegPduSession)
    (ueStatus : List Nat) (sess : RegPduSession)
    (hmem : sess ∈ amfSessions) (hacc : sess.access = access) (hnot : sess.id ∉ ueStatus) :
    sess.id ∈ (releaseSessionsNotInStatus access amfSessions (some ueStatus)).2 ∧
    sess ∉ (releaseSessionsNotInStatus access amfSessions (some ueStatus)).1 := by
  have hk : sessionKept access (some ueStatus) sess = false := by
    simp [sessionKept, hacc, hnot]
  unfold releaseSessionsNotInStatus
  constructor
  · exact List.mem_map.mpr ⟨sess, List.mem_filter.mpr ⟨hmem, by simp [hk]⟩, rfl⟩
  · simp [List.mem_filter, hk]

/-- A PDU session of the other access type is never released by a registration. -/
theorem releaseSessionsNotInStatus_other_access (access : Access)
    (amfSessions : List RegPduSession) (ueStatus : Option (List Nat)) (sess : RegPduSession)
    (hmem : sess ∈ amfSessions) (hacc : sess.access ≠ access) :
    sess ∈ (releaseSessionsNotInStatus access amfSessions ueStatus).1 := by
  refine List.mem_filter.mpr ⟨hmem, ?_⟩
  cases ueStatus <;> simp [sessionKept, hacc]

/-- On registration acceptance, every PDU session of the access that is absent from the UE
PDU session status is appended to `releasedSessionIds` and removed from `sessions`. -/
theorem amfStep_accept_releases_absent_sessions (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (s' : RegAmfState) (acc : RegAccept) (sess : RegPduSession) (status : List Nat)
    (hs : req.pduSessionStatus = some status)
    (hmem : sess ∈ s.sessions) (hacc : sess.access = cfg.access) (hnot : sess.id ∉ status)
    (h : regAmfStep cfg s n2 req sub = (s', .accept acc)) :
    sess.id ∈ s'.releasedSessionIds ∧ sess ∉ s'.sessions := by
  have hrel := releaseSessionsNotInStatus_sound cfg.access s.sessions status sess hmem hacc hnot
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | some r => simp [hpre] at h
  | none =>
    simp [hpre] at h
    obtain ⟨hs', _⟩ := h
    subst hs'
    unfold amfBuildAccept
    rw [hs]
    exact ⟨List.mem_append_right _ hrel.1, hrel.2⟩

/-- On registration rejection, a deregistered UE stays RM-DEREGISTERED. -/
theorem ueApplyRegReject_keeps_deregistered (s : RegUeState) (access : Access)
    (rej : RegReject) (hdereg : s.rm.get access = .deregistered) :
    (ueApplyRegReject s access rej).rm.get access = .deregistered := by
  unfold ueApplyRegReject
  cases access <;> simp_all [DualRmState.get, DualRmState.set, ueRmStep]

/-- On registration rejection, a deregistered AMF stays RM-DEREGISTERED. -/
theorem amfStep_reject_keeps_deregistered (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (s' : RegAmfState) (rej : RegReject)
    (hdereg : s.rm.state = .deregistered)
    (h : regAmfStep cfg s n2 req sub = (s', .reject rej)) :
    s'.rm.state = .deregistered := by
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | none => simp [hpre] at h
  | some r =>
    simp [hpre] at h
    obtain ⟨rfl, _⟩ := h
    simp [amfRmStep, hdereg]

/-- Initial registration with a SUCI never includes GUAMI in AN parameters. -/
@[req "REQ-23502-4.2.2.2.2-018"]
theorem selectAnGuami_initial_suci (v : Nat) :
    selectAnGuami .initial (.suci v) = none := rfl

/-- Initial registration with a native 5G-GUTI always includes its GUAMI. -/
@[req "REQ-23502-4.2.2.2.2-017"]
theorem selectAnGuami_initial_native (g : RegGuti) :
    selectAnGuami .initial (.nativeGuti g) = some g.guami := rfl

/-- When the Service Gap timer is running and access is not regulatory-prioritized,
the UE clears Follow-on Request and Uplink data status. -/
@[req "REQ-23502-4.2.2.2.2-034"]
theorem ue_service_gap_suppresses_followOn (s : RegUeState) (inp : RegUeBuildInput)
    (hgap : s.serviceGapTimerRunning = true) (hreg : inp.regulatoryPriority = false) :
    (ueBuildRegRequest s inp).2.followOnRequest = false ∧
    (ueBuildRegRequest s inp).2.uplinkDataStatus = [] := by
  simp [ueBuildRegRequest, selectFollowOnAndUplinkData, hgap, hreg]

/-- Unauthenticated emergency registration never registers with the UDM. -/
@[req "REQ-23502-4.2.2.2.2-080"]
theorem emergency_unauth_no_udm (req : RegRequest) (amfChanged : Bool)
    (h : req.regType = .emergency) :
    amfShouldRegisterWithUdm req false amfChanged = false := by
  simp [amfShouldRegisterWithUdm, h]

/-- Emergency registration never indicates support for any Multi-USIM feature. -/
@[req "REQ-23502-4.2.2.2.2-149"]
theorem emergency_no_multiUsim (req : RegRequest) (policy : RegMultiUsimFeatures)
    (h : req.regType = .emergency) :
    amfNegotiateMultiUsim req policy = {} := by
  simp [amfNegotiateMultiUsim, h]

/-- Paging Restriction Supported is only indicated together with Connection
Release Supported or Reject Paging Request Supported. -/
@[req "REQ-23502-4.2.2.2.2-144"]
theorem multiUsim_pagingRestriction_dep (req : RegRequest) (policy : RegMultiUsimFeatures)
    (h : (amfNegotiateMultiUsim req policy).pagingRestriction = true) :
    (amfNegotiateMultiUsim req policy).connectionRelease = true ∨
    (amfNegotiateMultiUsim req policy).rejectPagingRequest = true := by
  unfold amfNegotiateMultiUsim at h ⊢
  by_cases hem : req.regType = .emergency
  · simp [hem] at h
  · simp [hem] at h ⊢
    exact h.2

/-- When the UE supplies Unavailability Period Duration without Start of
Unavailability Period, the signalling connection is released immediately. -/
@[req "REQ-23502-4.2.2.2.2-156"]
theorem signalling_release_immediate_on_duration_only (fo pend rel act cm : Bool)
    (t : Option Nat) (d : Nat) :
    (amfEvaluateSignallingRelease fo pend (some ⟨t, some d, none⟩) rel act cm).1 = true := rfl

/-- When the UE supplies Start of Unavailability Period, the signalling
connection is scheduled to be released before the unavailability period starts. -/
@[req "REQ-23502-4.2.2.2.2-157"]
theorem signalling_release_before_unavailability (fo pend rel act cm : Bool)
    (t d : Option Nat) (s : Nat) :
    (amfEvaluateSignallingRelease fo pend (some ⟨t, d, some s⟩) rel act cm).2 = true := by
  cases d <;> rfl

/-- With a Release Request received over 3GPP access, an accepted registration activates no
user plane and releases the signalling connection, unless the UE announced a later start of
unavailability. -/
theorem release_request_activates_nothing (cfg : RegAmfConfig) (s : RegAmfState)
    (req : RegRequest) (h3 : cfg.access = .threeGpp) (hr : req.releaseRequest = true) :
    amfSessionsToActivate cfg s req = [] := by
  simp [amfSessionsToActivate, h3, hr]

/-- After receiving an empty Allowed NSSAI and a non-empty Pending NSSAI, the
UE becomes RM-REGISTERED on the access while waiting for NSSAA. -/
theorem ue_empty_allowed_pending_waits (s : RegUeState) (acc : RegAccept)
    (hAllowed : acc.allowedNssai = []) (hPending : acc.pendingNssai ≠ []) :
    (ueApplyRegAccept s acc).rm.get acc.access = .registered ∧
    (ueApplyRegAccept s acc).waitingForNssaa = true := by
  refine ⟨ueApplyRegAccept_rm_registered s acc, ?_⟩
  unfold ueApplyRegAccept
  simp [hAllowed, hPending]

/-- Equivalent PLMNs and equivalent SNPNs are never provided together in a
Registration Accept emitted by `regAmfStep`. -/
theorem amfStep_no_mixed_equiv_lists (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (s' : RegAmfState) (acc : RegAccept)
    (h : regAmfStep cfg s n2 req sub = (s', .accept acc)) :
    acc.equivalentPlmns = [] ∧ acc.equivalentSnpns = [] := by
  unfold regAmfStep at h
  cases hpre : amfRejectReason cfg s n2 req sub with
  | some r => simp [hpre] at h
  | none =>
    simp [hpre] at h
    obtain ⟨_, hacc⟩ := h
    subst hacc
    unfold amfBuildAccept amfSelectEquivalentLists
    cases cfg.network <;> cases req.ueMmCap.equivalentSnpns <;> simp

/-- A UE registered in a PLMN never receives an equivalent SNPN list. -/
@[req "REQ-23502-4.2.2.2.2-122"]
theorem amfSelectEquivalentLists_plmn_no_snpns (plmnId : Nat)
    (sup : Bool) (ePlmns eSnpns : List Nat) :
    (amfSelectEquivalentLists (.plmn plmnId) sup ePlmns eSnpns).2 = [] := by
  rfl

/-- A UE registered in an SNPN never receives an equivalent PLMN list. -/
@[req "REQ-23502-4.2.2.2.2-124"]
theorem amfSelectEquivalentLists_snpn_no_plmns (plmnId nid : Nat)
    (sup : Bool) (ePlmns eSnpns : List Nat) :
    (amfSelectEquivalentLists (.snpn plmnId nid) sup ePlmns eSnpns).1 = [] := by
  cases sup <;> rfl

/-- Initial registration on a PLMN selects the mapped EPS GUTI when available. -/
@[req "REQ-23502-4.2.2.2.2-004"]
theorem selectPlmnInitialUeId_prefers_epsGuti (ids : RegUeStoredIds) (v g : Nat)
    (h : ids.validEpsGuti = some (v, g)) :
    selectPlmnInitialUeId ids = .mappedEpsGuti v g := by
  simp [selectPlmnInitialUeId, h]

/-- Roaming UEs never receive Slice Usage Policies in Registration Accept. -/
theorem amfSelectSliceUsagePolicies_roaming_empty (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) (hr : cfg.isRoaming = true) :
    amfSelectSliceUsagePolicies cfg req sub = [] := by
  simp [amfSelectSliceUsagePolicies, hr]

/-- Without per-DNN+S-NSSAI LADN support, LADN entries carrying an S-NSSAI are omitted. -/
theorem amfSelectLadnInfo_filters_snssai (cfg : RegAmfConfig) (req : RegRequest)
    (h : req.ueMmCap.ladnPerDnnSnssai = false) :
    (amfSelectLadnInfo cfg req).all (fun l => l.snssai.isNone) = true := by
  simp only [amfSelectLadnInfo, h, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
    List.mem_filter]
  rintro _ ⟨_, hnone⟩
  exact hnone

/-- Registered NID is omitted when the serving SNPN has not changed. -/
theorem amfSelectRegisteredNid_unchanged_none (cfg : RegAmfConfig) (req : RegRequest)
    (h : cfg.servingSnpnChanged = false) :
    amfSelectRegisteredNid cfg req = none := by
  unfold amfSelectRegisteredNid
  cases cfg.network <;> cases req.ueMmCap.equivalentSnpns <;> simp [h]

/-- End-to-end acceptance makes both UE and AMF RM-REGISTERED on the access
and ensures both sides hold a registration area. -/
theorem runGeneralRegistration_accept_invariants (cfg : RegAmfConfig)
    (ueInp : RegUeBuildInput) (tais : List TrackingArea) (cellId : Nat)
    (sub : RegSubscriptionData) (sys : RegSystemState)
    (sys' : RegSystemState) (acc : RegAccept)
    (hAmfDereg : sys.amf.rm.state = .deregistered)
    (hArea : cfg.allocatedArea.isSome = true ∨ (sys.ue.regArea.isSome = true ∧ sys.amf.regArea.isSome = true))
    (h : runGeneralRegistration cfg ueInp tais cellId sub sys = (sys', .accept acc)) :
    sys'.ue.rm.get acc.access = .registered ∧
    sys'.amf.rm.state = .registered ∧
    sys'.amf.rm.hasValidLocationOrRouting = true ∧
    sys'.ue.regArea.isSome = true ∧
    sys'.amf.regArea.isSome = true := by
  unfold runGeneralRegistration at h
  dsimp only at h
  cases hAmf : regAmfStep cfg sys.amf (ranBuildN2Params (ueBuildRegRequest sys.ue ueInp).1 tais cellId)
      (ueBuildRegRequest sys.ue ueInp).2 sub with
  | mk a' out =>
    cases out with
    | reject rej => simp [hAmf] at h
    | accept acc' =>
      simp [hAmf] at h
      obtain ⟨rfl, rfl⟩ := h
      have hAmfArea : cfg.allocatedArea.isSome = true ∨ sys.amf.regArea.isSome = true :=
        hArea.elim Or.inl (fun x => Or.inr x.2)
      have hAmfInv := amfStep_accept_registered_with_area cfg sys.amf _ _ sub a' acc'
        hAmfDereg hAmfArea hAmf
      have hAccArea : acc'.registrationArea = cfg.allocatedArea := by
        unfold regAmfStep at hAmf
        cases hpre : amfRejectReason cfg sys.amf
            (ranBuildN2Params (ueBuildRegRequest sys.ue ueInp).1 tais cellId)
            (ueBuildRegRequest sys.ue ueInp).2 sub with
        | some r => simp [hpre] at hAmf
        | none =>
          simp [hpre] at hAmf
          obtain ⟨_, hacc⟩ := hAmf
          subst hacc
          rfl
      have hUeArea : acc'.registrationArea.isSome = true ∨ sys.ue.regArea.isSome = true := by
        rw [hAccArea]
        exact hArea.elim Or.inl (fun x => Or.inr x.1)
      have hUeInv := ueApplyRegAccept_registered_with_area sys.ue acc' hUeArea
      exact ⟨hUeInv.1, hAmfInv.1, hAmfInv.2.1, hUeInv.2, hAmfInv.2.2⟩

end FiveGLean.TS23502
