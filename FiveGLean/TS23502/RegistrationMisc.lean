/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm
import FiveGLean.TS33501.SecurityModeAlg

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

/-- The Security Mode Command that establishes the NAS security context of an initial
registration asks for the PEI when the PEI is needed. A request already in the command is
kept. -/
@[req "REQ-23502-4.2.2.2.1-002"]
def retrievePeiDuringRegistration (c : RegistrationMiscContext)
    (cmd : FiveGLean.TS33501.NasSmcCommand) : FiveGLean.TS33501.NasSmcCommand :=
  { cmd with peiRequested := cmd.peiRequested || (c.initialRegistration && c.peiNeeded) }

/-- Where the AMF operator may send the PEI for a check. -/
structure EirCheck where
  /-- The PEI to check. -/
  pei : Nat
  deriving DecidableEq, Repr

/-- The AMF operator may check the PEI with an EIR. -/
@[req "REQ-23502-4.2.2.2.1-003"]
def operatorEirCheck (operatorChecks : Bool) (pei : Nat) : Option EirCheck :=
  if operatorChecks then some ⟨pei⟩ else none

/-- The Nudm_UECM_Registration request of the AMF. -/
structure UecmRegistration where
  /-- The registering AMF. -/
  amfId : Nat
  /-- The PEI, when the AMF retrieved it from the UE or from another AMF. -/
  pei : Option Nat
  deriving DecidableEq, Repr

/-- A PEI the AMF retrieved (from the UE or another AMF) is provided to the UDM in
Nudm_UECM_Registration, so that the UDM has the latest PEI. -/
@[req "REQ-23502-4.2.2.2.1-004"]
def amfUecmRegistration (amfId : Nat) (retrievedPei : Option Nat) : UecmRegistration :=
  ⟨amfId, retrievedPei⟩

/-- A Nudr_SDM_Update request storing the PEI of a subscriber in the UDR. -/
structure NudrSdmPeiUpdate where
  /-- The subscriber. -/
  supi : Nat
  /-- The PEI. -/
  pei : Nat
  deriving DecidableEq, Repr

/-- The UDM may store the PEI in the UDR by Nudr_SDM_Update. -/
@[req "REQ-23502-4.2.2.2.1-005"]
def udmPeiUpdate (udmStores : Bool) (supi pei : Nat) : Option NudrSdmPeiUpdate :=
  if udmStores then some ⟨supi, pei⟩ else none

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
@[req "REQ-23502-4.2.2.2.3-001" "REQ-23502-4.2.2.2.3-010"]
def selectRegistrationReroute (c : RerouteContext) : RegistrationReroute :=
  if !c.rerouteNeeded then .keepAtInitialAmf
  else if c.securityAssociationEstablished then .forwardDirectly
  else if !c.ueCmConnected && !c.initialAmfInTargetSet && !c.candidateAmfAvailable &&
      c.ranCanSelectTarget then
    .forwardViaRan
  else .forwardDirectly

/-- Whether a step of the re-allocation call flow is performed when the AMF skips steps 2
and 3 (`skipTwoAndThree`). -/
@[req "REQ-23502-4.2.2.2.3-002"]
def rerouteStepPerformed (skipTwoAndThree : Bool) (step : Nat) : Bool :=
  !(skipTwoAndThree && (step == 2 || step == 3))

/-- The N2 reroute request sent through the (R)AN (step 7(B)). -/
structure RerouteViaRanRequest where
  /-- Allowed NSSAI. -/
  allowedNssai : List Nat
  /-- Optional Partially Allowed NSSAI. -/
  partiallyAllowedNssai : List Nat := []
  /-- The target AMF Set, for the (R)AN to select the AMF. -/
  amfSet : Nat
  deriving DecidableEq, Repr

/-- An initial AMF outside the target AMF Set that cannot get candidate AMFs from the NRF
reroutes through the (R)AN, with the Allowed NSSAI, optionally the Partially Allowed NSSAI
and the AMF Set, unless a security association with the UE has been established. -/
def rerouteViaRanRequest (c : RerouteContext) (allowed partly : List Nat) (amfSet : Nat) :
    Option RerouteViaRanRequest :=
  if !c.initialAmfInTargetSet && !c.candidateAmfAvailable &&
      !c.securityAssociationEstablished then
    some ⟨allowed, partly, amfSet⟩
  else none

/-- That initial AMF forwards the NAS message to the target AMF via the (R)AN, together with the
information that lets the (R)AN select it. -/
@[req "REQ-23502-4.2.2.2.3-011"]
def forwardNasViaRan (c : RerouteContext) (nasMessage : List UInt8) (allowed partly : List Nat)
    (amfSet : Nat) : Option (List UInt8 × RerouteViaRanRequest) :=
  (rerouteViaRanRequest c allowed partly amfSet).map (nasMessage, ·)

/-- A Nudr_DM_Query of the UDM. -/
structure SliceSubscriptionQuery where
  /-- The subscriber. -/
  supi : Nat
  deriving DecidableEq, Repr

/-- The UDM may get the Slice Selection Subscription data from the UDR by
Nudr_DM_Query(SUPI, Slice Selection Subscription data). -/
@[req "REQ-23502-4.2.2.2.3-003"]
def udmSliceSubscriptionQuery (fromUdr : Bool) (supi : Nat) :
    Option SliceSubscriptionQuery :=
  if fromUdr then some ⟨supi⟩ else none

/-- The Nudm_SDM_Get request for the Slice Selection Subscription data. -/
structure SliceSubscriptionGet where
  /-- The subscriber. -/
  supi : Nat
  /-- Indication of Disaster Roaming service. -/
  disasterRoaming : Bool
  deriving DecidableEq, Repr

/-- For a Disaster Roaming Registration the AMF may provide the indication of Disaster
Roaming service to the UDM. -/
@[req "REQ-23502-4.2.2.2.3-004"]
def amfSliceSubscriptionGet (supi : Nat) (disasterRegistration provide : Bool) :
    SliceSubscriptionGet :=
  ⟨supi, disasterRegistration && provide⟩

/-- Optional information returned by the NSSF during slice selection. -/
structure NssfOptionalReturn where
  nsiIds : List Nat := []
  nrfIds : List Nat := []
  rejectedSlices : List Nat := []
  configuredNssai : Option Nat := none
  configuredNssaiMapping : Option Nat := none
  deriving DecidableEq, Repr

/-- Package the optional NSSF information returned for selected slices: the mapping of the
Configured NSSAI is only returned with a Configured NSSAI. -/
@[req "REQ-23502-4.2.2.2.3-008"]
def nssfOptionalReturn (nsi nrf rejected configured mapping : Option Nat) : NssfOptionalReturn :=
  { nsiIds := nsi.toList, nrfIds := nrf.toList, rejectedSlices := rejected.toList,
    configuredNssai := configured,
    configuredNssaiMapping := if configured.isSome then mapping else none }

/-- The NSSF may return, for S-NSSAIs, the NSI ID(s) of the network slice instances that
correspond to them. -/
@[req "REQ-23502-4.2.2.2.3-005"]
def nssfNsiIds (returns : Bool) (sNssais : List Nat) (instancesOf : Nat → List Nat) :
    List (Nat × List Nat) :=
  if returns then sNssais.map fun s => (s, instancesOf s) else []

/-- The NSSF may return, for each selected Network Slice instance, the NRF(s) to be used to
select NFs and services within it. -/
@[req "REQ-23502-4.2.2.2.3-006"]
def nssfSliceNrfs (returns : Bool) (selectedInstances : List Nat) (nrfsOf : Nat → List Nat) :
    List (Nat × List Nat) :=
  if returns then selectedInstances.map fun i => (i, nrfsOf i) else []

/-- The NSSF may also return the rejection cause of each S-NSSAI not included in the Allowed
NSSAI: pairs of S-NSSAI and cause. -/
@[req "REQ-23502-4.2.2.2.3-007"]
def nssfRejections (returns : Bool) (requested allowed : List Nat) (cause : Nat → Nat) :
    List (Nat × Nat) :=
  if returns then (requested.filter fun s => !allowed.contains s).map fun s => (s, cause s)
  else []

/-- What the NRF may provide for one candidate AMF. -/
structure CandidateAmfServices where
  /-- The candidate AMF. -/
  amf : Nat
  /-- The services it offers. -/
  serviceNames : List Nat := []
  /-- Pairs of notification service type and the end-point the AMF registered for it. -/
  notificationEndpoints : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- The NRF may provide, for the candidate AMFs, the services they offer and, for each type
of notification service an AMF registered with the NRF, its notification end-point, if
available. -/
@[req "REQ-23502-4.2.2.2.3-009"]
def candidateAmfServices (provides : Bool) (candidates : List Nat) (servicesOf : Nat → List Nat)
    (notificationTypes : List Nat) (registeredEndpoint : Nat → Nat → Option Nat) :
    List CandidateAmfServices :=
  if provides then
    candidates.map fun a =>
      { amf := a, serviceNames := servicesOf a
        notificationEndpoints := notificationTypes.filterMap fun t =>
          (registeredEndpoint a t).map fun e => (t, e) }
  else []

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
def onboardingSuciPresent (r : OnboardingRequest) : Bool :=
  r.kind == .initialOnboarding && r.hasDefaultCredentialSuci

/-- The Registration Request of an SNPN Onboarding Registration: it always carries a
SUCI. -/
structure OnboardingRegistrationRequest (Suci : Type) where
  /-- The SUCI of the UE. -/
  suci : Suci

/-- For SNPN Onboarding Registration the UE includes a SUCI generated from a SUPI derived
from its Default UE Credentials. -/
@[req "REQ-23502-4.2.2.2.4-005"]
def ueOnboardingRegistrationRequest {Credentials Supi Suci : Type}
    (deriveSupi : Credentials → Supi) (generateSuci : Supi → Suci)
    (defaultCredentials : Credentials) : OnboardingRegistrationRequest Suci :=
  ⟨generateSuci (deriveSupi defaultCredentials)⟩

/-- Access procedures supported for onboarding registration. -/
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

/-- The deregistration timer the AMF starts for an onboarding registered UE. -/
structure OnboardingDeregTimerStart where
  /-- The implementation specific value of the timer. -/
  value : Nat
  deriving DecidableEq, Repr

/-- Once the registration succeeded, the new AMF may start an implementation specific
deregistration timer, to decide when to deregister the UE, if the UE context says the UE is
registered for onboarding. -/
@[req "REQ-23502-4.2.2.2.4-007"]
def timerAfterContextTransfer (completed registeredForOnboarding starts : Bool) (timer : Nat) :
    Option OnboardingDeregTimerStart :=
  if completed && registeredForOnboarding && starts then some ⟨timer⟩ else none

/-- On a Registration Request of type "SNPN Onboarding" the AMF may, based on ON-SNPN
policies, start the deregistration timer configured for UE Onboarding. -/
@[req "REQ-23502-4.2.2.2.4-008"]
def onboardingDeregistrationTimer (r : OnboardingRequest) (policyStarts : Bool)
    (configured : Nat) : Option OnboardingDeregTimerStart :=
  if r.kind == .initialOnboarding && policyStarts then some ⟨configured⟩ else none

/-- PVS locations delivered through the authentication path. -/
structure PvsLocations where
  fqdns : List Nat := []
  ipAddresses : List Nat := []
  deriving DecidableEq, Repr

/-- The functions that PVS locations pass through during authentication. -/
inductive PvsRelayNode where
  | dcsAaaServer
  | nssaaf
  | ausf
  | amf
  deriving DecidableEq, Repr

/-- During authentication the AAA Server of the DCS domain may provide PVS FQDN(s) and/or IP
address(es) to the AUSF through the NSSAAF, and the AUSF then provides them to the AMF. Each
element is a transfer: sender, receiver and the locations carried. -/
@[req "REQ-23502-4.2.2.2.4-009"]
def pvsLocationsToAmf (aaaProvides : Bool) (locations : PvsLocations) :
    List (PvsRelayNode × PvsRelayNode × PvsLocations) :=
  if aaaProvides then
    [(.dcsAaaServer, .nssaaf, locations), (.nssaaf, .ausf, locations),
      (.ausf, .amf, locations)]
  else []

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

/-- A service-related entity may subscribe in the UDM to the UE Reachability and the UE
Reachability for SMS delivery events. -/
@[req "REQ-23502-4.2.5.2-001"]
def udmSubscribable : ReachabilityEvent → Bool
  | .ueReachableForDl | .smsDelivery => true
  | .ueReachabilityStatusChange => false

/-- UDM response to a reachability subscription request. For an entity that is not authorized the
UDM chooses to reject or to discard silently (`discardSilently`); the specification gives a
recognised entity as an example of rejection and an unrecognised one as an example of discard. -/
@[req "REQ-23502-4.2.5.2-003"]
def authorizeReachabilityRequest (authorized discardSilently : Bool) :
    ReachabilityRequestResult :=
  if authorized then .accepted
  else if discardSilently then .discarded
  else .rejected

/-- The UDM's query to the UDR for the NFs that the HPLMN authorizes to request
reachability notifications for a UE. -/
structure AuthorizedNfQuery where
  /-- The subscriber. -/
  supi : Nat
  deriving DecidableEq, Repr

/-- The UDM may retrieve from the UDR the list of NF IDs authorized by the HPLMN to request
notifications on this UE's reachability. `none`: it does not. -/
@[req "REQ-23502-4.2.5.2-002"]
def udmAuthorizedNfQuery (retrieve : Bool) (supi : Nat) : Option AuthorizedNfQuery :=
  if retrieve then some ⟨supi⟩ else none

/-- A Namf_EventExposure_Subscribe request. -/
structure AmfSubscribe where
  /-- The subscribing NF. -/
  nf : Nat
  /-- The subscriber. -/
  supi : Nat
  /-- The subscribed event. -/
  event : ReachabilityEvent
  deriving DecidableEq, Repr

/-- An NF (e.g. SMF) may subscribe to the UE reachability status change event at the AMF. -/
@[req "REQ-23502-4.2.5.2-004"]
def nfSubscribeToAmf (nf supi : Nat) : AmfSubscribe :=
  ⟨nf, supi, .ueReachabilityStatusChange⟩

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
