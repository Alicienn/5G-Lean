/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm

/-!
# TS 23.502 registration details and UE reachability

Small executable models for the registration introduction, AMF re-allocation,
SNPN onboarding, and UE reachability procedures.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Registration context and PEI handling -/

/-- Registration facts used by the introduction and PEI exchange. -/
structure RegistrationMiscContext where
  alreadyRegisteredNonThreeGpp : Bool := false
  initialRegistration : Bool := false
  peiNeeded : Bool := false
  peiRetrieved : Bool := false
  peiFromInitialAmf : Bool := false
  deriving DecidableEq, Repr

/-- PEI obtained during security establishment when it is needed for an initial registration. -/
@[req "REQ-23502-4.2.2.2.1-001" "REQ-23502-4.2.2.2.1-002"]
def retrievePeiDuringRegistration (c : RegistrationMiscContext) : Bool :=
  c.initialRegistration && c.peiNeeded

/-- Whether an operator performs an optional equipment identity check. -/
@[req "REQ-23502-4.2.2.2.1-003"]
def operatorChecksPei (operatorChoosesCheck : Bool) : Bool := operatorChoosesCheck

/-- Send an available PEI to the UDM to keep its stored association current. -/
@[req "REQ-23502-4.2.2.2.1-004"]
def peiForUdm (c : RegistrationMiscContext) : Option Nat :=
  if c.peiRetrieved then some 1 else none

/-- Whether the UDM stores a received PEI update in the UDR. -/
@[req "REQ-23502-4.2.2.2.1-005"]
def udmStoresPeiInUdr (udmChoosesStorage : Bool) : Bool := udmChoosesStorage

/-! ## AMF re-allocation -/

/-- Route used by the initial AMF when forwarding a registration request. -/
inductive RegistrationReroute where
  | keepAtInitialAmf
  | forwardDirectly
  | forwardViaRan
  deriving DecidableEq, Repr

/-- Facts available to the initial AMF for selecting a re-allocation route. -/
structure RerouteContext where
  rerouteNeeded : Bool := false
  maySkipStepsTwoThree : Bool := false
  securityAssociationEstablished : Bool := false
  initialAmfInTargetSet : Bool := true
  candidateAmfAvailable : Bool := true
  ranCanSelectTarget : Bool := true
  /-- The UE was in CM-CONNECTED state: the request arrived as Uplink NAS Transport, and the
  re-allocation via the (R)AN is not supported (NOTE 4). -/
  ueCmConnected : Bool := false
  deriving DecidableEq, Repr

/-- Select a safe AMF re-allocation route from registration and discovery facts. -/
@[req "REQ-23502-4.2.2.2.3-001" "REQ-23502-4.2.2.2.3-002"
  "REQ-23502-4.2.2.2.3-010" "REQ-23502-4.2.2.2.3-011"]
def selectRegistrationReroute (c : RerouteContext) : RegistrationReroute :=
  if !c.rerouteNeeded then .keepAtInitialAmf
  else if c.securityAssociationEstablished then .forwardDirectly
  else if !c.ueCmConnected && !c.initialAmfInTargetSet && !c.candidateAmfAvailable &&
      c.ranCanSelectTarget then
    .forwardViaRan
  else .forwardDirectly

/-- Slice subscription information can be obtained from the UDR. -/
@[req "REQ-23502-4.2.2.2.3-003"]
def subscriptionMayComeFromUdr (configured : Bool) : Bool := configured

/-- Whether a disaster roaming indication accompanies a subscription request. -/
@[req "REQ-23502-4.2.2.2.3-004"]
def sendDisasterRoamingIndication (disasterRoaming : Bool) : Bool := disasterRoaming

/-- Optional information returned by the NSSF during slice selection. -/
structure NssfOptionalReturn where
  nsiIds : List Nat := []
  nrfIds : List Nat := []
  rejectedSlices : List Nat := []
  configuredNssai : Option Nat := none
  configuredNssaiMapping : Option Nat := none
  deriving DecidableEq, Repr

/-- Package the optional NSSF information returned for selected slices. -/
@[req "REQ-23502-4.2.2.2.3-005" "REQ-23502-4.2.2.2.3-006"
  "REQ-23502-4.2.2.2.3-007" "REQ-23502-4.2.2.2.3-008"]
def nssfOptionalReturn (nsi nrf rejected configured mapping : Option Nat) : NssfOptionalReturn :=
  { nsiIds := nsi.toList, nrfIds := nrf.toList, rejectedSlices := rejected.toList,
    configuredNssai := configured, configuredNssaiMapping := mapping }

/-- Candidate AMF service-discovery details. -/
structure CandidateAmfServices where
  serviceNames : List Nat := []
  notificationEndpoints : List Nat := []
  deriving DecidableEq, Repr

/-- Keep service names and notification endpoints returned by the NRF. -/
@[req "REQ-23502-4.2.2.2.3-009"]
def candidateAmfServices (names endpoints : List Nat) : CandidateAmfServices :=
  { serviceNames := names, notificationEndpoints := endpoints }

/-- Security-context choice at the target AMF. -/
inductive RegistrationSecuritySource where
  | initialAmf
  | oldAmf
  deriving DecidableEq, Repr

/-- Prefer a security context forwarded by the initial AMF when present. -/
@[req "REQ-23502-4.2.2.2.3-012"]
def targetSecuritySource (receivedFromInitialAmf : Bool) : RegistrationSecuritySource :=
  if receivedFromInitialAmf then .initialAmf else .oldAmf

/-! ## SNPN onboarding -/

/-- Registration kind relevant to ON-SNPN onboarding. -/
inductive OnboardingRegistrationKind where
  | initialOnboarding
  | mobilityUpdate
  | periodicUpdate
  deriving DecidableEq, Repr

/-- Onboarding credentials and access information carried by the UE. -/
structure OnboardingRequest where
  kind : OnboardingRegistrationKind
  access : Access
  hasDefaultCredentialSuci : Bool := false
  contextRegisteredForOnboarding : Bool := false
  deriving DecidableEq, Repr

/-- AN onboarding indication required for initial and onboarding mobility registration. -/
@[req "REQ-23502-4.2.2.2.4-004" "REQ-23502-4.2.2.2.4-006"]
def onboardingIndicationRequired (r : OnboardingRequest) : Bool :=
  match r.kind with
  | .initialOnboarding => true
  | .mobilityUpdate => r.contextRegisteredForOnboarding
  | .periodicUpdate => false

/-- Check that onboarding registration presents a SUCI from default UE credentials. -/
@[req "REQ-23502-4.2.2.2.4-005"]
def onboardingSuciPresent (r : OnboardingRequest) : Bool :=
  r.kind == .initialOnboarding && r.hasDefaultCredentialSuci

/-- Access procedures supported for onboarding registration. -/
@[req "REQ-23502-4.2.2.2.4-001" "REQ-23502-4.2.2.2.4-002"
  "REQ-23502-4.2.2.2.4-003"]
def onboardingAccessSupported (access : Access) : Bool :=
  match access with
  | .threeGpp | .nonThreeGpp => true

/-- AMF onboarding context retained after accepting the registration. -/
structure OnboardingAmfContext where
  registeredForOnboarding : Bool
  locallyRestrictedToOnboarding : Bool
  deriving DecidableEq, Repr

/-- Accepting onboarding stores its marker and applies the onboarding usage restriction. -/
def acceptOnboarding : OnboardingAmfContext :=
  { registeredForOnboarding := true, locallyRestrictedToOnboarding := true }

/-- Optional implementation-specific timer for an accepted onboarding registration. -/
@[req "REQ-23502-4.2.2.2.4-007" "REQ-23502-4.2.2.2.4-008"]
def onboardingDeregistrationTimer (accepted policyStartsTimer : Bool) : Option Nat :=
  if accepted && policyStartsTimer then some 1 else none

/-- PVS locations delivered through the authentication path. -/
structure PvsLocations where
  fqdns : List Nat := []
  ipAddresses : List Nat := []
  deriving DecidableEq, Repr

/-- Forward PVS locations supplied during authentication to the AMF. -/
@[req "REQ-23502-4.2.2.2.4-009"]
def pvsLocationsToAmf (fqdns ipAddresses : List Nat) : PvsLocations :=
  { fqdns := fqdns, ipAddresses := ipAddresses }

/-! ## UE reachability notification -/

/-- Reachability notification kind requested by a subscriber. -/
inductive ReachabilityEvent where
  | ueReachableForDl
  | ueReachabilityStatusChange
  | smsDelivery
  deriving DecidableEq, Repr

/-- Result of a UDM authorization check. -/
inductive ReachabilityRequestResult where
  | accepted
  | rejected
  | discarded
  deriving DecidableEq, Repr

/-- UDM response to a reachability subscription request. -/
@[req "REQ-23502-4.2.5.2-001" "REQ-23502-4.2.5.2-003"]
def authorizeReachabilityRequest (authorized knownEntity : Bool) : ReachabilityRequestResult :=
  if authorized then .accepted
  else if knownEntity then .rejected
  else .discarded

/-- Retrieve the configured authorized NF identities used for reachability authorization. -/
@[req "REQ-23502-4.2.5.2-002"]
def retrieveAuthorizedReachabilityNfs (udrLookupConfigured : Bool) : Bool := udrLookupConfigured

/-- Whether an NF directly subscribes to AMF reachability status changes. -/
@[req "REQ-23502-4.2.5.2-004"]
def nfSubscribesToAmfReachability (nfRequestsSubscription : Bool) : Bool := nfRequestsSubscription

/-- Whether reachability notifications are sent directly by the AMF to an NF. -/
@[req "REQ-23502-4.2.5.2-005" "REQ-23502-4.2.5.2-006"]
def directReachabilityNotification (directRequested : Bool) (event : ReachabilityEvent) : Bool :=
  directRequested && event != .smsDelivery

/-- Reachability state reported by the AMF. -/
inductive ReachabilityState where
  | reachable
  | unreachable
  deriving DecidableEq, Repr

/-- AMF reachability subscription state for one consumer. -/
structure AmfReachabilityContext where
  event : ReachabilityEvent
  reportOnceWhenReachable : Bool
  directToNf : Bool := false
  deriving DecidableEq, Repr

/-- Notification destination selected by the AMF on a reachability state change. -/
inductive ReachabilityDestination where
  | none
  | udm
  | nf
  deriving DecidableEq, Repr

/-- Deliver a subscribed activity change to UDM or directly to the NF, then clear the
one-shot report flag. -/
def amfReachabilityActivity (c : AmfReachabilityContext) (state : ReachabilityState) :
    AmfReachabilityContext × ReachabilityDestination :=
  if !c.reportOnceWhenReachable || (c.event == .ueReachableForDl && state == .unreachable) then
    (c, .none)
  else if c.directToNf then ({ c with reportOnceWhenReachable := false }, .nf)
  else ({ c with reportOnceWhenReachable := false }, .udm)

end FiveGLean.TS23502
