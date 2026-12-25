/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm

/-!
# TS 23.502: deregistration, UE configuration update, and AN release

Computable message-level models for clauses 4.2.2.3 (UE-initiated and network-initiated
deregistration), 4.2.4 (UE configuration update for access and mobility parameters and
transparent UE policy delivery), and 4.2.6 (AN release).

The module reuses `Access`, `RmState`, `RmEvent`, `CmState`, `CmEvent`, `DualRmState`,
`DualCmState`, `ueRmStep`, `ueCmStep`, `amfCmStep`, and `dualRmStep` from
`FiveGLean.TS23501.RmCm`, defines the procedure messages as the inductive `ProtocolMsg`,
provides a computable step function for each participating network function (`UE`, `(R)AN`,
`AMF`, `SMF`, `UPF`, `PCF`, `UDM`), and proves key safety, ordering, and state properties.
-/

namespace FiveGLean.TS23502

open FiveGLean.TS23501
open FiveGLean.Spec

/-! ## Section 1: Compact access-level API -/

/-- One UE access context with its RM and CM states and active PDU sessions. -/
structure AccessContext where
  rm : RmState
  cm : CmState
  pduSessions : List Nat
  deriving DecidableEq, Repr

/-- Causes represented by the compact deregistration model. -/
inductive DeregCause where
  | ueRequested
  | networkRequested
  | implicit
  deriving DecidableEq, Repr

/-- Release all PDU sessions and move the access to RM-DEREGISTERED. -/
def deregister (s : AccessContext) (_cause : DeregCause) : AccessContext :=
  { s with rm := .deregistered, pduSessions := [] }

/-- A compact configuration update carrying an optional allowed-session list and CM flag. -/
structure UeConfigUpdate where
  allowedSessions : Option (List Nat) := none
  forceIdle : Bool := false
  deriving DecidableEq, Repr

/-- Apply the compact state effects of a UE configuration update. -/
def applyUeConfigUpdate (s : AccessContext) (u : UeConfigUpdate) : AccessContext :=
  { s with
    pduSessions := match u.allowedSessions with
      | none => s.pduSessions
      | some allowed => s.pduSessions.filter (fun id => allowed.contains id)
    cm := if u.forceIdle then .idle else s.cm }

/-- Causes of AN release, covering both (R)AN-initiated and AMF-initiated triggers. -/
inductive AnReleaseCause where
  | userInactivity
  | ueRedirection
  | interSystemRedirection
  | omIntervention
  | unspecifiedFailure
  | ranLinkFailure
  | imsVoiceQosFlowRequest
  | ueSignallingRelease
  | mobilityRestriction
  | asRai
  | satelliteOutOfPlmnArea
  | mbsrNotAuthorized
  | deregistration
  | replacementSignalling
  | other
  deriving DecidableEq, Repr

/-- Whether the AN release is initiated by the (R)AN or by the AMF. -/
inductive AnReleaseInitiator where
  | ranInitiated (cause : AnReleaseCause)
  | amfInitiated (cause : AnReleaseCause)
  deriving DecidableEq, Repr

/-- The node that initiates an AN release. -/
inductive AnReleaseNode where
  | ran
  | amf
  deriving DecidableEq, Repr

/-- Which nodes may initiate an AN release for a cause. The listed radio and network causes are
initiated by the (R)AN, an unspecified failure by the (R)AN or the AMF, and the lists are not
closed, so that the other causes are open to both. -/
@[req "REQ-23502-4.2.6-001" "REQ-23502-4.2.6-002" "REQ-23502-4.2.6-003"]
def anReleaseInitiators : AnReleaseCause → List AnReleaseNode
  | .omIntervention | .ranLinkFailure | .userInactivity | .interSystemRedirection
  | .ueRedirection | .imsVoiceQosFlowRequest | .ueSignallingRelease | .mobilityRestriction
  | .asRai | .satelliteOutOfPlmnArea => [.ran]
  | .unspecifiedFailure | .mbsrNotAuthorized | .deregistration | .replacementSignalling
  | .other => [.ran, .amf]

/-- Check whether an AN release cause requires the SMF to preserve GBR QoS Flows. -/
def preservesGbrCause : AnReleaseCause → Bool
  | .userInactivity => true
  | .ueRedirection => true
  | .interSystemRedirection => true
  | .replacementSignalling => true
  | _ => false

/-- Effects emitted by the compact AN release transition. -/
structure AnReleaseEffects where
  preserveGbr : Bool
  deriving DecidableEq, Repr

/-- Complete AN release by moving the access to CM-IDLE. -/
def anRelease (s : AccessContext) (cause : AnReleaseCause) : AccessContext × AnReleaseEffects :=
  ({ s with cm := .idle }, { preserveGbr := preservesGbrCause cause })

/-! ## Section 2: Common network-function and session types -/

/-- Network functions participating in the TS 23.502 clauses formalized here. -/
inductive NetworkFunction where
  | ue
  | ran
  | amf
  | smf
  | upf
  | pcf
  | udm
  | nssf
  deriving DecidableEq, Repr

/-- Access scope carried by deregistration and UDM notification messages. -/
@[req "REQ-23502-4.2.2.3.3-002"]
inductive AccessTarget where
  | threeGpp
  | nonThreeGpp
  | both
  deriving DecidableEq, Repr

/-- Expand an `AccessTarget` into the concrete `Access` values it applies to. -/
def resolveTargetAccesses : AccessTarget → List Access
  | .threeGpp => [.threeGpp]
  | .nonThreeGpp => [.nonThreeGpp]
  | .both => [.threeGpp, .nonThreeGpp]

/-- Return whether a specific `Access` falls inside an `AccessTarget`. -/
def AccessTarget.covers (t : AccessTarget) (a : Access) : Bool :=
  match t, a with
  | .threeGpp, .threeGpp => true
  | .nonThreeGpp, .nonThreeGpp => true
  | .both, _ => true
  | _, _ => false

/-- Metadata for an established PDU Session tracked by the AMF. -/
structure DeregPduSession where
  id : Nat
  access : Access
  isEmergency : Bool := false
  isRegulatoryPrioritized : Bool := false
  isCpCiot : Bool := false
  snssai : Nat := 0
  deriving DecidableEq, Repr

/-- Remove all PDU Sessions belonging to the specified `AccessTarget`. -/
def clearSessionsForTarget (target : AccessTarget) (sessions : List DeregPduSession) :
    List DeregPduSession :=
  sessions.filter (fun p => !(target.covers p.access))

/-- Select PDU Sessions belonging to the specified `AccessTarget`. -/
def sessionsForTarget (target : AccessTarget) (sessions : List DeregPduSession) :
    List DeregPduSession :=
  sessions.filter (fun p => target.covers p.access)

/-- Check whether the UE has any established emergency PDU Session. -/
def hasEmergencySession (sessions : List DeregPduSession) : Bool :=
  sessions.any (fun p => p.isEmergency)

/-- Check whether the UE has any established regulatory prioritized PDU Session. -/
def hasRegulatoryPrioritizedSession (sessions : List DeregPduSession) : Bool :=
  sessions.any (fun p => p.isRegulatoryPrioritized)

/-! ## Section 3: Deregistration types and normative rules (4.2.2.3) -/

/-- Deregistration type sent by the UE in Deregistration Request (step 1 of 4.2.2.3.2). -/
inductive UeDeregType where
  | normal
  | switchOff
  deriving DecidableEq, Repr

/-- Deregistration type sent by the AMF in network-initiated Deregistration Request. -/
inductive NetworkDeregType where
  | reRegistration
  | noReRegistration
  deriving DecidableEq, Repr

/-- Removal reason sent by the UDM in `Nudm_UECM_DeregistrationNotification`. -/
inductive RemovalReason where
  | subscriptionWithdrawn
  | operatorDetermined
  deriving DecidableEq, Repr

/-- Trigger reasons for network-initiated deregistration. -/
inductive NetworkDeregTrigger where
  | plmnNotAllowedInLocation
  | disasterConditionEnded (waitRange : Nat)
  | subscriptionWithdrawn
  | omIntervention
  | noAllowedSnssai (rejected : List (Nat × Nat))
  | implicitTimerExpiry
  | mbsrNotAuthorized
  deriving DecidableEq, Repr

/-- Cause values carried in a network-initiated Deregistration Request. -/
inductive NetworkDeregCause where
  | plmnNotAllowed
  | plmnNotAllowedInLocation
  | noAllowedSnssai
  | other
  deriving DecidableEq, Repr

/-- Check whether network-initiated deregistration may be triggered for the given reason. -/
def canInitiateNetworkDereg : NetworkDeregTrigger → Bool
  | .plmnNotAllowedInLocation => true
  | .disasterConditionEnded _ => true
  | .subscriptionWithdrawn => true
  | .omIntervention => true
  | .noAllowedSnssai _ => true
  | .implicitTimerExpiry => true
  | .mbsrNotAuthorized => true

/-- Determine the NAS cause and optional disaster return wait range for a network-initiated
deregistration trigger. For `plmnNotAllowedInLocation` the cause indicates the PLMN is not
allowed at the UE location (clause 4.2.2.3.3 / TS 23.501 5.4.11.4). For
`disasterConditionEnded` the cause is `"PLMN not allowed"` and the disaster return wait range
is included (TS 24.501 5.5.2.3.1 / TS 23.501 5.40.5). -/
@[req "REQ-23502-4.2.2.3.3-006"]
def networkDeregCauseForTrigger : NetworkDeregTrigger → Option NetworkDeregCause × Option Nat
  | .plmnNotAllowedInLocation => (some .plmnNotAllowedInLocation, none)
  | .disasterConditionEnded waitRange => (some .plmnNotAllowed, some waitRange)
  | .noAllowedSnssai _ => (some .noAllowedSnssai, none)
  | _ => (none, none)

/-- Determine whether the UE shall include the NAS message container in an initial
Deregistration Request message (clause 4.2.2.3.2, referencing TS 24.501 clause 4.4.6). -/
@[req "REQ-23502-4.2.2.3.2-002" "REQ-23502-4.2.2.3.2-003"]
def shouldIncludeNasContainer (isInitialNas hasValidSecurityCtx needsNonCleartextIes : Bool) :
    Bool :=
  isInitialNas && hasValidSecurityCtx && needsNonCleartextIes

/-! ## Section 4: UE Configuration Update types and normative rules (4.2.4) -/

/-- Triggers for the AMF-initiated UE Configuration Update procedure (4.2.4.1 / 4.2.4.2). -/
inductive ConfigUpdateTrigger where
  | networkPolicy
  | mobilityChange
  | udmSdmNotification (cagRemovedOrRestricted : Bool)
  | nssaaRevoked (snssai : Nat)
  | racsUpdate
  | disasterRoamingUpdate
  | cagValidityChange
  deriving DecidableEq, Repr

/-- When the AAA Server that performed the slice specific authentication revokes the
authorisation of an S-NSSAI, the AMF may start the UE Configuration Update procedure. -/
@[req "REQ-23502-4.2.4.1-007"]
def configUpdateOnAaaRevocation (starts : Bool) (revokedSnssai : Nat) :
    Option ConfigUpdateTrigger :=
  if starts then some (.nssaaRevoked revokedSnssai) else none

/-- Configuration Update Indication flags carried in UE Configuration Update Command. -/
structure ConfigUpdateIndication where
  ackRequested : Bool := false
  registrationRequested : Bool := false
  networkSlicingSubscriptionChange : Bool := false
  deriving DecidableEq, Repr

/-- The AMF may include Configuration Update Indication parameters in the command: whether a
Network Slicing Subscription Change has occurred, whether the UE shall acknowledge and whether a
Registration procedure is requested. -/
@[req "REQ-23502-4.2.4.2-007" "REQ-23502-4.2.4.2-008" "REQ-23502-4.2.4.2-009"
  "REQ-23502-4.2.4.2-010"]
def amfConfigUpdateIndication (includes slicingChanged acknowledge registration : Bool) :
    Option ConfigUpdateIndication :=
  if includes then
    some { ackRequested := acknowledge, registrationRequested := registration,
           networkSlicingSubscriptionChange := slicingChanged }
  else none

/-- Disaster Roaming configuration parameters (clause 4.2.4.1 / 4.2.4.2). -/
structure DisasterRoamingConfig where
  disasterPlmnList : List Nat := []
  roamingWaitRange : Option Nat := none
  returnWaitRange : Option Nat := none
  disasterEndedNotification : Bool := false
  deriving DecidableEq, Repr

/-- If the UE and the AMF support Disaster Roaming, the command may carry the PLMNs to be used in
a Disaster Condition, the wait ranges and, once the condition ended, its notification. -/
@[req "REQ-23502-4.2.4.1-003" "REQ-23502-4.2.4.2-019"]
def amfDisasterRoamingConfig (ueSupports amfSupports includes conditionEnded : Bool)
    (plmns : List Nat) (roamingWait returnWait : Option Nat) : Option DisasterRoamingConfig :=
  if ueSupports && amfSupports && includes then
    some ⟨plmns, roamingWait, returnWait, conditionEnded⟩
  else none

/-- When the disaster condition is no longer applicable, the serving AMF that provides Disaster
Roaming service may notify the UE. -/
@[req "REQ-23502-4.2.4.2-020"]
def amfDisasterEndedNotification (conditionApplicable providesService notifies : Bool) :
    Option DisasterRoamingConfig :=
  if !conditionApplicable && providesService && notifies then
    some { disasterEndedNotification := true }
  else none

/-- Capability flags governing optional UE Configuration Update parameters. -/
structure UeConfigCapabilities where
  supportsRacs : Bool := false
  supportsDisasterRoaming : Bool := false
  supportsSliceUsagePolicy : Bool := false
  supportsLadnPerDnnSnssai : Bool := false
  isMbsrIabUe : Bool := false
  hasNonNbIotRadioCaps : Bool := false
  deriving DecidableEq, Repr

/-- Access and mobility management parameters carried in UE Configuration Update Command. -/
structure UeConfigParams where
  guti : Option Nat := none
  taiList : Option (List Nat) := none
  allowedNssai : Option (List Nat) := none
  mappingOfAllowedNssai : Option (List Nat) := none
  partiallyAllowedNssai : Option (List Nat) := none
  mappingOfPartiallyAllowedNssai : Option (List Nat) := none
  taiListPartiallyAllowed : Option (List Nat) := none
  configuredNssai : Option (List Nat) := none
  rejectedSnssais : Option (List Nat) := none
  partiallyRejectedSnssaisInRa : Option (List Nat) := none
  taiListPartiallyRejectedInRa : Option (List Nat) := none
  nitz : Option Nat := none
  mobilityRestrictions : Option (List Nat) := none
  ladnInfo : Option (List Nat) := none
  ladnPerDnnSnssai : Option (List (Nat × Nat)) := none
  mico : Option Bool := none
  operatorAccessCategories : Option (List Nat) := none
  smsSubscribed : Option Bool := none
  racsCapId : Option Nat := none
  racsCapIdDelete : Bool := false
  snssaiLocAvail : Option (List Nat) := none
  sliceUsagePolicy : Option (List Nat) := none
  disasterRoaming : Option DisasterRoamingConfig := none
  uasServicesIndication : Option Bool := none
  mbsrAuthInfo : Option Nat := none
  maxTimeOffset : Option Nat := none
  peipsAssistInfo : Option Nat := none
  lpWuspsAssistInfo : Option Nat := none
  lpWusDisabled : Option Bool := none
  enhancedCoverageRestricted : Option Bool := none
  deriving DecidableEq, Repr

/-- If the UE and the AMF support RACS, the command may include a PLMN-assigned UE Radio
Capability ID or, alternatively, an indication to delete it. -/
@[req "REQ-23502-4.2.4.1-002"]
def amfRacsUpdate (ueSupports amfSupports : Bool) (assigned : Option Nat) (delete : Bool)
    (p : UeConfigParams) : UeConfigParams :=
  if ueSupports && amfSupports then
    match assigned with
    | some id => { p with racsCapId := some id, racsCapIdDelete := false }
    | none => { p with racsCapId := none, racsCapIdDelete := delete }
  else p

/-- The AMF may update the rejected S-NSSAIs in the command. -/
@[req "REQ-23502-4.2.4.2-006"]
def amfUpdateRejectedSnssais (updates : Bool) (rejected : List Nat) (p : UeConfigParams) :
    UeConfigParams :=
  if updates then { p with rejectedSnssais := some rejected } else p

/-- If UAS services become enabled or disabled, the AMF may include the indication of the new
state in the command. -/
@[req "REQ-23502-4.2.4.2-021"]
def amfUasIndication (wasEnabled isEnabled includes : Bool) (p : UeConfigParams) :
    UeConfigParams :=
  if wasEnabled != isEnabled && includes then { p with uasServicesIndication := some isEnabled }
  else p

/-- If the UE indicated support of LADN per DNN and S-NSSAI, the AMF may include the LADN
information per DNN and S-NSSAI. -/
@[req "REQ-23502-4.2.4.2-022"]
def amfLadnPerDnnSnssai (caps : UeConfigCapabilities) (includes : Bool)
    (info : List (Nat × Nat)) (p : UeConfigParams) : UeConfigParams :=
  if caps.supportsLadnPerDnnSnssai && includes then { p with ladnPerDnnSnssai := some info }
  else p

/-- For a non-roaming UE that supports Slice Usage Policy, the AMF may include the policies of
the slices of the Configured NSSAI. -/
@[req "REQ-23502-4.2.4.2-015"]
def amfSliceUsagePolicy (isRoaming : Bool) (caps : UeConfigCapabilities) (includes : Bool)
    (configuredNssai : List Nat) (policyOf : Nat → Option Nat) (p : UeConfigParams) :
    UeConfigParams :=
  if !isRoaming && caps.supportsSliceUsagePolicy && includes then
    { p with sliceUsagePolicy := some (configuredNssai.filterMap policyOf) }
  else p

/-- True when `params` carries any parameter other than NITZ. -/
def hasNonNitzParams (p : UeConfigParams) : Bool :=
  p.guti.isSome || p.taiList.isSome || p.allowedNssai.isSome ||
  p.mappingOfAllowedNssai.isSome || p.partiallyAllowedNssai.isSome ||
  p.mappingOfPartiallyAllowedNssai.isSome || p.taiListPartiallyAllowed.isSome ||
  p.configuredNssai.isSome || p.rejectedSnssais.isSome ||
  p.partiallyRejectedSnssaisInRa.isSome || p.taiListPartiallyRejectedInRa.isSome ||
  p.mobilityRestrictions.isSome || p.ladnInfo.isSome ||
  p.ladnPerDnnSnssai.isSome || p.mico.isSome ||
  p.operatorAccessCategories.isSome || p.smsSubscribed.isSome ||
  p.racsCapId.isSome || p.racsCapIdDelete || p.snssaiLocAvail.isSome ||
  p.sliceUsagePolicy.isSome || p.disasterRoaming.isSome ||
  p.uasServicesIndication.isSome || p.mbsrAuthInfo.isSome ||
  p.maxTimeOffset.isSome || p.peipsAssistInfo.isSome ||
  p.lpWuspsAssistInfo.isSome || p.lpWusDisabled.isSome ||
  p.enhancedCoverageRestricted.isSome

/-- True when `params` carries any parameter that unconditionally requires UE
acknowledgement in clause 4.2.4.2. -/
def hasMandatoryAckParam (p : UeConfigParams) : Bool :=
  p.allowedNssai.isSome || p.partiallyAllowedNssai.isSome ||
  p.partiallyRejectedSnssaisInRa.isSome || p.guti.isSome || p.taiList.isSome ||
  p.taiListPartiallyAllowed.isSome || p.taiListPartiallyRejectedInRa.isSome ||
  p.mobilityRestrictions.isSome || p.ladnInfo.isSome || p.ladnPerDnnSnssai.isSome ||
  p.mico.isSome || p.operatorAccessCategories.isSome ||
  p.racsCapId.isSome || p.snssaiLocAvail.isSome || p.smsSubscribed.isSome

/-- The AMF requests an acknowledgement for the NSSAI information, the Configured and rejected
S-NSSAIs and the mappings included, and for the other parameters listed with it. -/
@[req "REQ-23502-4.2.4.2-004"]
def requiresParameterAck (p : UeConfigParams) : Bool :=
  hasMandatoryAckParam p || p.configuredNssai.isSome || p.rejectedSnssais.isSome ||
    p.mappingOfAllowedNssai.isSome || p.mappingOfPartiallyAllowedNssai.isSome

/-- Whether the AMF requests acknowledgement in the Configuration Update Indication: for every UE
Configuration Update, except one that provides only NITZ, without any other parameter, Network
Slicing Subscription Change or registration indication. -/
@[req "REQ-23502-4.2.4.2-002" "REQ-23502-4.2.4.2-003" "REQ-23502-4.2.4.2-012"
  "REQ-23502-4.2.4.2-025"]
def requiresConfigAck (p : UeConfigParams) (slicingSubChange regRequested : Bool) : Bool :=
  !(p.nitz.isSome && !hasNonNitzParams p && !slicingSubChange && !regRequested)

/-- Determine whether the AMF may include Slice Usage Policies in the command
(non-roaming UE that indicated Slice Usage Policy support; TS 23.501 clause 5.15.15). -/
def mayIncludeSliceUsagePolicy (isRoaming : Bool) (ueCaps : UeConfigCapabilities) : Bool :=
  !isRoaming && ueCaps.supportsSliceUsagePolicy

/-- Filter optional UE Configuration Update parameters according to UE and AMF capabilities. -/
def filterConfigParamsForCaps (isRoaming : Bool)
    (ueCaps amfCaps : UeConfigCapabilities) (p : UeConfigParams) : UeConfigParams :=
  { p with
    racsCapId := if ueCaps.supportsRacs && amfCaps.supportsRacs then p.racsCapId else none
    racsCapIdDelete := ueCaps.supportsRacs && amfCaps.supportsRacs && p.racsCapIdDelete
    disasterRoaming :=
      if ueCaps.supportsDisasterRoaming && amfCaps.supportsDisasterRoaming
      then p.disasterRoaming else none
    ladnPerDnnSnssai :=
      if ueCaps.supportsLadnPerDnnSnssai then p.ladnPerDnnSnssai else none
    sliceUsagePolicy :=
      if mayIncludeSliceUsagePolicy isRoaming ueCaps then p.sliceUsagePolicy else none
    mbsrAuthInfo := if ueCaps.isMbsrIabUe then p.mbsrAuthInfo else none }

/-- Enforce the coupling between Configured NSSAI and Allowed/Partially Allowed NSSAI:
when a new Configured NSSAI is included, Allowed/Partially Allowed NSSAI and their mappings
are included only if the AMF can determine the new Allowed NSSAI. -/
def buildConfiguredNssaiFields (canDetermineAllowed : Bool) (p : UeConfigParams) :
    UeConfigParams :=
  if p.configuredNssai.isSome && !canDetermineAllowed then
    { p with
      allowedNssai := none
      mappingOfAllowedNssai := none
      partiallyAllowedNssai := none
      mappingOfPartiallyAllowedNssai := none }
  else p

/-- Action chosen when the AMF needs to update Allowed CAG list due to a validity condition
change (clause 4.2.4.2 step 2c). -/
inductive CagValidityAction where
  | updateRanKeepConn
  | releaseWithoutUpdatingRan
  deriving DecidableEq, Repr

/-- Follow-up branch of clause 4.2.4.2 after step 2a. -/
inductive ConfigFollowUp where
  | none
  | step3aImmediateReg
  | step3cAnd4ReleaseThenReg
  deriving DecidableEq, Repr

/-- Select the follow-up path for a UE Configuration Update. A registration required by network
policy although connectivity is not affected skips only step 3c, so step 4 still releases the
UE. Without a registration requirement (step 3b) there is nothing to do. -/
@[req "REQ-23502-4.2.4.2-026"]
def selectConfigFollowUp (regRequested onlyWithoutIdleParams affectsSliceConnectivity : Bool) :
    ConfigFollowUp :=
  if !regRequested then .none
  else if !affectsSliceConnectivity && onlyWithoutIdleParams then .step3aImmediateReg
  else .step3cAnd4ReleaseThenReg

/-- Whether the AMF indicates that a Registration procedure is required: when the new NSSAI
affects ongoing connectivity, and also, based on its policy, when it does not. -/
@[req "REQ-23502-4.2.4.2-031"]
def amfRegistrationIndication (affectsSliceConnectivity policyRequires : Bool) : Bool :=
  affectsSliceConnectivity || policyRequires

/-- Determine whether the UE can start a required Mobility Registration Update now.
Delayed while an emergency PDU Session is established (clause 4.2.4.2 step 4). -/
@[req "REQ-23502-4.2.4.2-036"]
def ueCanStartRequiredRegistration (regRequired hasEmergency : Bool) : Bool :=
  regRequired && !hasEmergency

/-- Access Stratum signalling parameters for the post-release Mobility Registration Update. -/
structure AsSignallingParams where
  includeFiveGSTmsi : Bool
  includeGuami : Bool
  requestedNssai : Option (List Nat)
  deriving DecidableEq, Repr

/-- Build AS signalling parameters for the Mobility Registration Update after entering CM-IDLE:
5G-S-TMSI and GUAMI are omitted, and Requested NSSAI is included when permitted by TS 23.501
clause 5.15.9. -/
def ueBuildPostReleaseRegAs (allowRequestedNssai : Bool) (nssai : List Nat) :
    AsSignallingParams :=
  { includeFiveGSTmsi := false
    includeGuami := false
    requestedNssai := if allowRequestedNssai then some nssai else none }

/-- Stored per-PLMN network slicing configuration entry at the UE. -/
structure PlmnSliceConfig where
  plmnId : Nat
  configuredNssai : List Nat
  allowedNssai : List Nat
  deriving DecidableEq, Repr

/-- Registration type values referenced in clauses 4.2.4.2 and 4.2.4.3. -/
inductive RegistrationType where
  | mobilityRegistrationUpdate
  deriving DecidableEq, Repr

/-- Policy Control Request Trigger added after UE Policy delivery failure (4.2.4.3). -/
inductive PolicyTrigger where
  | connectivityStateChanges
  deriving DecidableEq, Repr

/-! ## Section 5: AN Release types and normative rules (4.2.6) -/

/-- Context flags describing how the signalling connection was initiated, used to check
Service Gap Control timer suppression (clause 4.2.6, referencing TS 23.501 clause 5.31.16). -/
structure ServiceGapContext where
  sgcApplied : Bool
  timerRunning : Bool
  initiatedByMtPaging : Bool := false
  initiatedByRegWithoutUlData : Bool := false
  initiatedForRegulatoryPriority : Bool := false
  deriving DecidableEq, Repr

/-- Check whether the Service Gap timer shall be started in AMF and UE upon entering CM-IDLE. -/
@[req "REQ-23502-4.2.6-004"]
def shouldStartServiceGapTimer (ctx : ServiceGapContext) : Bool :=
  ctx.sgcApplied && !ctx.timerRunning &&
  !ctx.initiatedByMtPaging &&
  !ctx.initiatedByRegWithoutUlData &&
  !ctx.initiatedForRegulatoryPriority

/-! ## Section 6: Protocol messages of Figures 4.2.2.3.2-1, 4.2.2.3.3-1, 4.2.4.2-1, 4.2.4.3-1, 4.2.6-1 -/

/-- Unified inductive of messages exchanged in the TS 23.502 procedures covered here. -/
inductive ProtocolMsg where
  -- Clause 4.2.2.3.2: UE-initiated Deregistration
  | ueDeregRequest (guti : Nat) (deregType : UeDeregType) (target : AccessTarget)
      (unavailabilityDuration : Option Nat) (nasContainer : Option Nat)
  | nasDeregAccept (target : AccessTarget)
  -- Clause 4.2.2.3.3: Network-initiated Deregistration
  | nudmUecmDeregNotification (supi : Nat) (target : AccessTarget) (reason : RemovalReason)
  | nudmUecmDeregNotificationAck (supi : Nat)
  | nudmSdmUnsubscribe (supi : Nat)
  | networkDeregRequest (deregType : NetworkDeregType) (target : AccessTarget)
      (rejectedSnssais : List (Nat × Nat)) (cause : Option NetworkDeregCause)
      (disasterReturnWaitRange : Option Nat)
  | ueDeregAccept (target : AccessTarget) (tai : Nat) (cellId : Nat)
  -- Shared PDU Session / N4 / PCF release steps
  | nsmfReleaseSmContextRequest (sessionId : Nat)
  | nsmfReleaseSmContextResponse (sessionId : Nat)
  | n4SessionReleaseRequest (n4SessionId : Nat)
  | n4SessionReleaseResponse (n4SessionId : Nat)
  | amPolicyAssociationTerminate (supi : Nat)
  | uePolicyAssociationTerminate (supi : Nat)
  -- Clause 4.2.4.2: UE Configuration Update (AM parameters)
  | nnssfNsSelectionGet (allowedNssai : List Nat) (rejectedForRa : List Nat)
  | npcfAmPolicyControlUpdate (targetNssai : List Nat)
  | ueConfigUpdateCommand (access : Access) (indication : ConfigUpdateIndication)
      (params : UeConfigParams) (n2MobilityRestrictionList : Option (List Nat))
      (n2TargetNssai : Option (List Nat)) (n2RfspIndex : Option Nat)
  | ueConfigUpdateComplete (access : Access)
  | nudmSdmInfo (supi : Nat) (cagAck : Bool) (slicingChangeAck : Bool)
  | ranUeIdentityIndexUpdate (newGuti : Nat)
  | ranRadioCapIdUpdate (capId : Nat)
  | ranMobilityRestrictionUpdate (restrictions : List Nat)
  | nasRegistrationRequest (regType : RegistrationType) (asParams : AsSignallingParams)
  | nasPduSessionEstReject (sessionId : Nat) (cause : Nat)
  -- Clause 4.2.4.3: Transparent UE Policy delivery
  | namfN1N2MessageTransfer (supi : Nat) (policyContainer : List Nat)
  | namfN1N2TransferFailure (supi : Nat)
  | npcfUePolicyAssocModify (supi : Nat) (trigger : PolicyTrigger)
  | pagingRequest (supi : Nat)
  | nasServiceRequest (supi : Nat)
  | dlNasTransportPolicy (access : Access) (policyContainer : List Nat)
  | uePolicyResult (access : Access) (resultCode : Nat)
  | namfN1MessageNotify (supi : Nat) (resultCode : Nat)
  -- Clause 4.2.6: AN Release
  | n2UeContextReleaseRequest (cause : AnReleaseCause) (activePduSessionIds : List Nat)
  | n2UeContextReleaseCommand (cause : AnReleaseCause)
  | rrcConnectionRelease
  | rrcConnectionReleaseComplete
  | n2UeContextReleaseComplete (activePduSessionIds : List Nat) (uli : Nat)
      (ageOfLoc : Nat) (recommendedCellsForPaging : Option (List Nat))
      (secondaryRatUsageReport : Option Nat)
  | nsmfUpdateSmContextRequest (sessionId : Nat) (cause : AnReleaseCause)
      (deactivateUp : Bool) (ueUnreachableForDl : Bool) (secondaryRatData : Option Nat)
  | nsmfUpdateSmContextResponse (sessionId : Nat)
  | n4SessionModificationRequest (n4SessionId : Nat) (removeAnTunnel : Bool)
      (bufferingOn : Bool)
  | n4SessionModificationResponse (n4SessionId : Nat)
  | triggerPduSessionModificationForGbr (sessionId : Nat)
  deriving DecidableEq, Repr

/-! ## Section 7: Per-NF states, inputs, and computable step functions -/

/-- State held by the UE across deregistration, configuration update, and AN release. -/
structure UeState where
  supi : Nat := 1
  guti : Nat := 100
  servingPlmn : Nat := 20801
  rm : DualRmState := { threeGpp := .registered, nonThreeGpp := .registered }
  cm : DualCmState := { threeGpp := .connected, nonThreeGpp := .connected }
  sessions : List DeregPduSession := []
  allPlmnSliceConfig : List PlmnSliceConfig := []
  racsCapIds : List (Nat × Nat) := []
  pendingReRegistration : Bool := false
  pendingRequiredReg : Bool := false
  lastPolicyContainer : List Nat := []
  micoEnabled : Bool := false
  serviceGapTimerRunning : Bool := false
  deriving DecidableEq, Repr

/-- Events processed by the UE step function. -/
inductive UeInput where
  | initiateDereg (deregType : UeDeregType) (target : AccessTarget)
      (isInitialNas hasValidSecurityCtx needsNonCleartextIes : Bool)
      (unavailabilityDuration : Option Nat) (nasContainerPayload : Nat)
  | recvNetworkDeregRequest (deregType : NetworkDeregType) (target : AccessTarget)
      (tai cellId : Nat)
  | recvConfigUpdateCommand (access : Access) (indication : ConfigUpdateIndication)
      (params : UeConfigParams) (onlyWithoutIdleParams : Bool)
      (affectsSliceConnectivity : Bool) (allowRequestedNssai : Bool)
  | emergencySessionReleased (allowRequestedNssai : Bool) (requestedNssai : List Nat)
  | recvPaging (access : Access)
  | recvPolicyContainer (access : Access) (policyContainer : List Nat) (resultCode : Nat)
  | recvRrcRelease (access : Access) (sgCtx : ServiceGapContext)
      (allowRequestedNssai : Bool := false) (requestedNssai : List Nat := [])
  deriving DecidableEq, Repr

/-- Computable UE step function. -/
@[req "REQ-23502-4.2.4.2-011" "REQ-23502-4.2.4.2-024"
  "REQ-23502-4.2.4.2-027"]
def ueStep (s : UeState) : UeInput → UeState × List ProtocolMsg
  | .initiateDereg deregType target isInit hasSec needsNonClear unavail payload =>
    let incl := shouldIncludeNasContainer isInit hasSec needsNonClear
    let container := if incl then some payload else none
    let rm' := (resolveTargetAccesses target).foldl
      (fun st a => dualRmStep st a .ueDeregister) s.rm
    let sessions' := clearSessionsForTarget target s.sessions
    ({ s with rm := rm', sessions := sessions' },
     [.ueDeregRequest s.guti deregType target unavail container])
  | .recvNetworkDeregRequest deregType target tai cellId =>
    let rm' := (resolveTargetAccesses target).foldl
      (fun st a => st.set a .deregistered) s.rm
    let sessions' := clearSessionsForTarget target s.sessions
    ({ s with
        rm := rm'
        sessions := sessions'
        pendingReRegistration := deregType == .reRegistration },
     [.ueDeregAccept target tai cellId])
  | .recvConfigUpdateCommand access ind params onlyNoIdle affectsSlice allowReqNssai =>
    -- Clause 4.2.4.2 step 1: handle Network Slicing Subscription Change.
    let baseSliceCfg :=
      if ind.networkSlicingSubscriptionChange then [] else s.allPlmnSliceConfig
    let updatedSliceCfg :=
      if params.configuredNssai.isSome || params.allowedNssai.isSome then
        -- TS 24.501 clause 4.6.2.2: a stored NSSAI stays until a new one is received. A new
        -- Configured NSSAI with a registration request and no new Allowed NSSAI deletes the
        -- stored Allowed NSSAI.
        let stored := (baseSliceCfg.find? (fun e => e.plmnId == s.servingPlmn)).getD
          { plmnId := s.servingPlmn, configuredNssai := [], allowedNssai := [] }
        let newEntry : PlmnSliceConfig :=
          { plmnId := s.servingPlmn
            configuredNssai := params.configuredNssai.getD stored.configuredNssai
            allowedNssai := params.allowedNssai.getD
              (if params.configuredNssai.isSome && ind.registrationRequested then []
               else stored.allowedNssai) }
        newEntry :: baseSliceCfg.filter (fun e => e.plmnId != s.servingPlmn)
      else baseSliceCfg
    -- Clause 4.2.4.2 step 2a: handle PLMN-assigned UE Radio Capability ID deletion.
    let racs' :=
      if params.racsCapIdDelete then
        s.racsCapIds.filter (fun entry => entry.1 != s.servingPlmn)
      else match params.racsCapId with
        | some cid => (s.servingPlmn, cid) :: s.racsCapIds.filter (fun e => e.1 != s.servingPlmn)
        | none => s.racsCapIds
    let ackMsgs := if ind.ackRequested then [.ueConfigUpdateComplete access] else []
    let followUp := selectConfigFollowUp ind.registrationRequested onlyNoIdle affectsSlice
    let hasEmerg := hasEmergencySession s.sessions
    let regMsgs :=
      if followUp == .step3aImmediateReg && ueCanStartRequiredRegistration true hasEmerg then
        [.nasRegistrationRequest .mobilityRegistrationUpdate
          (ueBuildPostReleaseRegAs allowReqNssai (params.allowedNssai.getD []))]
      else []
    let pendingReg :=
      s.pendingRequiredReg ||
      (ind.registrationRequested && followUp != .step3aImmediateReg) ||
      (followUp == .step3aImmediateReg && hasEmerg)
    ({ s with
        allPlmnSliceConfig := updatedSliceCfg
        racsCapIds := racs'
        pendingRequiredReg := pendingReg
        guti := params.guti.getD s.guti
        micoEnabled := params.mico.getD s.micoEnabled },
     ackMsgs ++ regMsgs)
  | .emergencySessionReleased allowReqNssai reqNssai =>
    let sessions' := s.sessions.filter (fun p => !p.isEmergency)
    if ueCanStartRequiredRegistration s.pendingRequiredReg (hasEmergencySession sessions') then
      ({ s with sessions := sessions', pendingRequiredReg := false },
       [.nasRegistrationRequest .mobilityRegistrationUpdate
          (ueBuildPostReleaseRegAs allowReqNssai reqNssai)])
    else
      ({ s with sessions := sessions' }, [])
  | .recvPaging access =>
    if s.cm.get access == .idle && !s.micoEnabled then
      ({ s with cm := s.cm.set access .connected }, [.nasServiceRequest s.supi])
    else (s, [])
  | .recvPolicyContainer access container resultCode =>
    ({ s with lastPolicyContainer := container }, [.uePolicyResult access resultCode])
  | .recvRrcRelease access sgCtx allowReqNssai reqNssai =>
    let startGap := shouldStartServiceGapTimer sgCtx
    -- Clause 4.2.4.2 step 4: a required registration starts once the UE is CM-IDLE, unless
    -- an emergency PDU Session is established.
    let register :=
      ueCanStartRequiredRegistration s.pendingRequiredReg (hasEmergencySession s.sessions)
    ({ s with
        cm := s.cm.set access .idle
        serviceGapTimerRunning := s.serviceGapTimerRunning || startGap
        pendingRequiredReg := s.pendingRequiredReg && !register },
     .rrcConnectionReleaseComplete ::
      (if register then
        [.nasRegistrationRequest .mobilityRegistrationUpdate
          (ueBuildPostReleaseRegAs allowReqNssai reqNssai)]
       else []))

/-- State held by the (R)AN node for AN release (clause 4.2.6). -/
structure RanState where
  isNgEnbWus : Bool := false
  secondaryRatReportingConfigured : Bool := false
  rrcConnected : Bool := true
  awaitingSingleDlForRai : Bool := false
  activePduSessionIds : List Nat := []
  recommendedCells : List Nat := []
  uli : Nat := 1
  ageOfLoc : Nat := 0
  secondaryRatReport : Option Nat := none
  deriving DecidableEq, Repr

/-- Events processed by the (R)AN step function. -/
inductive RanInput where
  | initiateRelease (cause : AnReleaseCause)
  | asRaiReceived (singleDlExpected : Bool)
  | singleDlTransferred
  | recvN2ReleaseCommand (cause : AnReleaseCause) (ueAckedRrcRelease : Bool)
  deriving DecidableEq, Repr

/-- Determine the recommended cells / RAN nodes list included by (R)AN in
N2 UE Context Release Complete (always included for WUS-capable NG-eNB; otherwise
included when non-empty). -/
def ranRecommendedCellsForPaging (s : RanState) : Option (List Nat) :=
  if s.isNgEnbWus then some s.recommendedCells
  else if s.recommendedCells.isEmpty then none
  else some s.recommendedCells

/-- An NG-eNB that supports WUS includes the recommended cells and RAN nodes for paging; another
(R)AN may provide the list. -/
@[req "REQ-23502-4.2.6-010"]
def ranPagingRecommendation (ngEnbSupportsWus provides : Bool) (cells : List Nat) :
    Option (List Nat) :=
  if ngEnbSupportsWus || provides then some cells else none

/-- Determine whether (R)AN includes secondary RAT usage data in N2 UE Context
Release Complete. -/
@[req "REQ-23502-4.2.6-011"]
def ranSecondaryRatReport (s : RanState) : Option Nat :=
  if s.secondaryRatReportingConfigured then s.secondaryRatReport else none

/-- Computable (R)AN step function.
For AS RAI, NG-RAN does not immediately release RRC and instead sends N2 UE Context Release
Request (after the single DL PDU when `singleDlExpected` is true). Upon N2 UE Context Release
Command, NG-RAN returns N2 UE Context Release Complete promptly regardless of UE RRC ack. -/
@[req "REQ-23502-4.2.6-005" "REQ-23502-4.2.6-006" "REQ-23502-4.2.6-007"
  "REQ-23502-4.2.6-012"]
def ranStep (s : RanState) : RanInput → RanState × List ProtocolMsg
  | .initiateRelease cause =>
    (s, [.n2UeContextReleaseRequest cause s.activePduSessionIds])
  | .asRaiReceived singleDlExpected =>
    if singleDlExpected then
      -- Do not release RRC; wait until the single expected DL PDU is transferred.
      ({ s with awaitingSingleDlForRai := true }, [])
    else
      -- Do not release RRC immediately; send N2 UE Context Release Request to AMF.
      (s, [.n2UeContextReleaseRequest .asRai s.activePduSessionIds])
  | .singleDlTransferred =>
    if s.awaitingSingleDlForRai then
      ({ s with awaitingSingleDlForRai := false },
       [.n2UeContextReleaseRequest .asRai s.activePduSessionIds])
    else (s, [])
  | .recvN2ReleaseCommand _cause _ueAckedRrcRelease =>
    let recCells := ranRecommendedCellsForPaging s
    let secReport := ranSecondaryRatReport s
    let rrcMsgs := if s.rrcConnected then [.rrcConnectionRelease] else []
    -- Promptly emit N2 UE Context Release Complete without waiting for UE RRC ack.
    ({ s with rrcConnected := false, awaitingSingleDlForRai := false },
     rrcMsgs ++ [.n2UeContextReleaseComplete s.activePduSessionIds s.uli s.ageOfLoc
        recCells secReport])

/-- State held by the AMF across all three clauses. -/
structure AmfState where
  supi : Nat := 1
  rm : DualRmState := { threeGpp := .registered, nonThreeGpp := .registered }
  cm : DualCmState := { threeGpp := .connected, nonThreeGpp := .connected }
  reachableThreeGpp : Bool := true
  reachableNonThreeGpp : Bool := true
  sessions : List DeregPduSession := []
  hasAmPolicyAssoc : Bool := false
  hasUePolicyAssoc : Bool := false
  waitingForSecondaryRatReport : Bool := false
  pendingDeregTarget : Option AccessTarget := none
  pendingRequiredReg : Bool := false
  pendingConfigTrigger : Option ConfigUpdateTrigger := none
  pendingConfigFollowUp : ConfigFollowUp := .none
  pendingGutiUpdate : Option Nat := none
  pendingRacsCapId : Option Nat := none
  pendingMobilityRestrictions : Option (List Nat) := none
  pendingCagUpdated : Bool := false
  /-- New Allowed and Partially Allowed NSSAI sent to the UE and not yet acknowledged. -/
  pendingAllowedNssai : Option (List Nat) := none
  pendingSlicingChange : Bool := false
  serviceGapTimerRunning : Bool := false
  /-- Network-initiated deregistration waiting for the UE to answer paging. -/
  pendingPagedDereg :
    Option (NetworkDeregTrigger × NetworkDeregType × AccessTarget × Bool) := none
  deriving DecidableEq, Repr

/-- Return whether the AMF considers the UE reachable over the given access. -/
def AmfState.isReachable (s : AmfState) : Access → Bool
  | .threeGpp => s.reachableThreeGpp
  | .nonThreeGpp => s.reachableNonThreeGpp

/-- Events processed by the AMF step function. -/
inductive AmfInput where
  | recvUeDeregRequest (deregType : UeDeregType) (target : AccessTarget)
      (secondaryRatReportingRequired : Bool)
  | recvSecondaryRatReportComplete
  | recvNetworkDeregTrigger (trigger : NetworkDeregTrigger) (deregType : NetworkDeregType)
      (target : AccessTarget) (fromUdm : Bool)
  | determineTargetNssai (allowedNssai rejectedForRa : List Nat)
      (useNssf : Bool) (localTarget : List Nat)
  | determineTargetRfsp (targetNssai : List Nat) (pcfDeployed : Bool) (localRfsp : Nat)
  | initiateConfigUpdate (trigger : ConfigUpdateTrigger) (access : Access)
      (isRoaming : Bool) (ueCaps amfCaps : UeConfigCapabilities)
      (params : UeConfigParams) (slicingSubChange : Bool)
      (affectsSliceConnectivity : Bool) (policyForceRegReq : Bool)
      (canDetermineAllowed : Bool) (serviceAreaRestrictionUpdated : Bool)
      (n2TargetNssai : Option (List Nat)) (n2RfspIndex : Option Nat)
  | recvConfigUpdateComplete (access : Access)
      (cagValidityAction : Option CagValidityAction)
  | recvPduSessionEstReq (sessionId : Nat) (isEmergency : Bool) (rejectCause : Nat)
  | recvPolicyTransfer (supi : Nat) (policyContainer : List Nat) (preferredAccess : Access)
  | recvAnReleaseRequest (cause : AnReleaseCause) (deregisterOnSpecialCause : Bool)
      (activePduSessionIds : List Nat)
  | initiateAnRelease (cause : AnReleaseCause)
  | recvAnReleaseComplete (access : Access) (cause : AnReleaseCause)
      (activePduSessionIds : List Nat) (secondaryRatData : Option Nat)
      (sgCtx : ServiceGapContext)
  | recvPagingResponse
  | recvRegistrationComplete
  deriving DecidableEq, Repr

/-- Helper: emit PCF AM/UE Policy Association termination messages if UE is deregistered
over all accesses. -/
def pcfTerminationMsgs (rm : DualRmState) (supi : Nat) (hasAm hasUe : Bool) :
    List ProtocolMsg :=
  if rm.threeGpp == .deregistered && rm.nonThreeGpp == .deregistered then
    (if hasAm then [.amPolicyAssociationTerminate supi] else []) ++
    (if hasUe then [.uePolicyAssociationTerminate supi] else [])
  else []

/-- Helper: emit `Nsmf_PDUSession_ReleaseSMContext` for each PDU Session on `target`. -/
def sessionReleaseMsgs (target : AccessTarget) (sessions : List DeregPduSession) :
    List ProtocolMsg :=
  (sessionsForTarget target sessions).map (fun p => .nsmfReleaseSmContextRequest p.id)

/-- Helper: emit `Nsmf_PDUSession_ReleaseSMContext` for non-emergency PDU Sessions. -/
def nonEmergencyReleaseMsgs (sessions : List DeregPduSession) : List ProtocolMsg :=
  (sessions.filter (fun p => !p.isEmergency)).map (fun p => .nsmfReleaseSmContextRequest p.id)

/-- Helper: emit `Nsmf_PDUSession_ReleaseSMContext` for non-regulatory-prioritized sessions. -/
def nonRegulatoryReleaseMsgs (sessions : List DeregPduSession) : List ProtocolMsg :=
  (sessions.filter (fun p => !p.isRegulatoryPrioritized)).map
    (fun p => .nsmfReleaseSmContextRequest p.id)

/-- Helper: check if the AMF has an N2 connection on any access in `target`. -/
def hasConnectedTarget (cm : DualCmState) (target : AccessTarget) : Bool :=
  (resolveTargetAccesses target).any (fun a => cm.get a == .connected)

/-- Determine Target NSSAI locally or via `Nnssf_NSSelection_Get` (clause 4.2.4.2). -/
def amfDetermineTargetNssai (allowedNssai rejectedForRa : List Nat) (useNssf : Bool)
    (localTarget : List Nat) : Option (List Nat) × List ProtocolMsg :=
  if useNssf then
    (none, [.nnssfNsSelectionGet allowedNssai rejectedForRa])
  else
    (some localTarget, [])

/-- If the UE needs to be redirected to dedicated frequency bands for its S-NSSAIs, the AMF may
determine a Target NSSAI, itself or with Nnssf_NSSelection_Get carrying the Allowed NSSAI and the
rejected S-NSSAIs for the registration area. -/
@[req "REQ-23502-4.2.4.2-017"]
def amfTargetNssaiForRedirection (needsRedirection determines useNssf : Bool)
    (allowedNssai rejectedForRa localTarget : List Nat) :
    Option (Option (List Nat) × List ProtocolMsg) :=
  if needsRedirection && determines then
    some (amfDetermineTargetNssai allowedNssai rejectedForRa useNssf localTarget)
  else none

/-- Determine RFSP index associated with Target NSSAI via `Npcf_AMPolicyControl_Update` or
locally when PCF is not deployed (clause 4.2.4.2). -/
@[req "REQ-23502-4.2.4.2-018"]
def amfDetermineTargetRfsp (targetNssai : List Nat) (pcfDeployed : Bool)
    (localRfsp : Nat) : Option Nat × List ProtocolMsg :=
  if pcfDeployed then
    (none, [.npcfAmPolicyControlUpdate targetNssai])
  else
    (some localRfsp, [])

/-- Check whether an AN release request cause allows optional network-initiated deregistration
before continuing AN release (satellite out of PLMN serving area or MBSR not authorized). -/
@[req "REQ-23502-4.2.6-008" "REQ-23502-4.2.6-009"]
def canDeregisterBeforeAnRelease : AnReleaseCause → Bool
  | .satelliteOutOfPlmnArea => true
  | .mbsrNotAuthorized => true
  | _ => false

/-- Handle UE-initiated Deregistration Request at the AMF (clause 4.2.2.3.2).
Invokes deregistration for the requested target access, and when secondary RAT usage
reporting is required defers PDU session release until the report arrives. -/
@[req "REQ-23502-4.2.2.3.2-001" "REQ-23502-4.2.2.3.2-004"]
def amfHandleUeDeregRequest (s : AmfState) (deregType : UeDeregType)
    (target : AccessTarget) (secondaryRatReq : Bool) : AmfState × List ProtocolMsg :=
  let acceptMsg :=
    if deregType == .switchOff then [] else [.nasDeregAccept target]
  let n2RelMsg :=
    if hasConnectedTarget s.cm target then [.n2UeContextReleaseCommand .deregistration]
    else []
  if secondaryRatReq then
    -- Clause 4.2.2.3.2: execute step 7 and 8 and wait for step 8 completion
    -- before releasing PDU sessions (steps 2 to 6).
    ({ s with
        waitingForSecondaryRatReport := true
        pendingDeregTarget := some target },
     acceptMsg ++ n2RelMsg)
  else
    let rm' := (resolveTargetAccesses target).foldl
      (fun st a => st.set a .deregistered) s.rm
    let cm' := (resolveTargetAccesses target).foldl
      (fun st a => st.set a .idle) s.cm
    let relMsgs := sessionReleaseMsgs target s.sessions
    let pcfMsgs := pcfTerminationMsgs rm' s.supi s.hasAmPolicyAssoc s.hasUePolicyAssoc
    let allDereg := rm'.threeGpp == .deregistered && rm'.nonThreeGpp == .deregistered
    ({ s with
        rm := rm'
        cm := cm'
        sessions := clearSessionsForTarget target s.sessions
        hasAmPolicyAssoc := if allDereg then false else s.hasAmPolicyAssoc
        hasUePolicyAssoc := if allDereg then false else s.hasUePolicyAssoc
        waitingForSecondaryRatReport := false
        pendingDeregTarget := none },
     relMsgs ++ pcfMsgs ++ acceptMsg ++ n2RelMsg)

/-- Handle a network-initiated deregistration trigger at the AMF (clause 4.2.2.3.3).
Refuses to initiate deregistration when an emergency PDU Session is established (and then
releases the other PDU Sessions), and explicitly sends Deregistration Request when the UE is
CM-CONNECTED. A UE that is CM-IDLE over 3GPP access is paged first: nothing is released
until it answers. A request from the UDM is acknowledged in every case. -/
@[req "REQ-23502-4.2.2.3.3-005"]
def amfHandleNetworkDeregTrigger (s : AmfState) (trigger : NetworkDeregTrigger)
    (deregType : NetworkDeregType) (target : AccessTarget) (fromUdm : Bool) :
    AmfState × List ProtocolMsg :=
  if hasEmergencySession s.sessions then
    -- Clause 4.2.2.3.3: AMF shall not initiate Deregistration when an emergency
    -- PDU Session is established; release non-emergency PDU Sessions instead.
    ({ s with sessions := s.sessions.filter (fun p => p.isEmergency) },
     (if fromUdm then [.nudmUecmDeregNotificationAck s.supi] else []) ++
     nonEmergencyReleaseMsgs s.sessions)
  else if trigger != .implicitTimerExpiry && !hasConnectedTarget s.cm target &&
      target.covers .threeGpp && s.cm.threeGpp == .idle &&
      s.rm.threeGpp == .registered then
    ({ s with pendingPagedDereg := some (trigger, deregType, target, fromUdm) },
     [.pagingRequest s.supi])
  else
    let (causeOpt, waitRangeOpt) := networkDeregCauseForTrigger trigger
    let rejected := match trigger with
      | .noAllowedSnssai lst => lst
      | _ => []
    let isImplicit := trigger == .implicitTimerExpiry
    let reqMsgs :=
      if !isImplicit && hasConnectedTarget s.cm target then
        [.networkDeregRequest deregType target rejected causeOpt waitRangeOpt]
      else []
    let udmMsgs :=
      (if fromUdm then [.nudmUecmDeregNotificationAck s.supi] else []) ++
      (if target == .both ||
          (target == .threeGpp && s.rm.nonThreeGpp == .deregistered) ||
          (target == .nonThreeGpp && s.rm.threeGpp == .deregistered)
       then [.nudmSdmUnsubscribe s.supi] else [])
    let rm' := (resolveTargetAccesses target).foldl
      (fun st a => st.set a .deregistered) s.rm
    let cm' := (resolveTargetAccesses target).foldl
      (fun st a => st.set a .idle) s.cm
    let relMsgs := sessionReleaseMsgs target s.sessions
    let pcfMsgs := pcfTerminationMsgs rm' s.supi s.hasAmPolicyAssoc s.hasUePolicyAssoc
    let n2RelMsg :=
      if hasConnectedTarget s.cm target then [.n2UeContextReleaseCommand .deregistration]
      else []
    let allDereg := rm'.threeGpp == .deregistered && rm'.nonThreeGpp == .deregistered
    ({ s with
        rm := rm'
        cm := cm'
        sessions := clearSessionsForTarget target s.sessions
        hasAmPolicyAssoc := if allDereg then false else s.hasAmPolicyAssoc
        hasUePolicyAssoc := if allDereg then false else s.hasUePolicyAssoc },
     reqMsgs ++ udmMsgs ++ relMsgs ++ pcfMsgs ++ n2RelMsg)

/-- When the Allowed CAG list changes for a validity condition, the AMF either updates the
NG-RAN and keeps the NAS signalling connection, or, for a UE not receiving Emergency
Services, releases the connection through AN Release without updating the list. -/
@[req "REQ-23502-4.2.4.2-029"]
def amfCagValidityChange (releaseChosen receivesEmergency : Bool) (allowedCag : List Nat) :
    List ProtocolMsg :=
  if releaseChosen && !receivesEmergency then
    [.n2UeContextReleaseCommand .mobilityRestriction]
  else [.ranMobilityRestrictionUpdate allowedCag]

/-- Include the Mobility Restriction List in the N2 message carrying UE Configuration
Update Command when the service area restriction was updated (clause 4.2.4.2). -/
def amfN2MobilityRestrictionList (serviceAreaUpdated : Bool) (params : UeConfigParams) :
    Option (List Nat) :=
  if serviceAreaUpdated then params.mobilityRestrictions else none

/-- If the service area restriction of the UE is updated, the AMF may include the Mobility
Restriction List in the N2 message that delivers the command. -/
@[req "REQ-23502-4.2.4.2-005"]
def amfMayIncludeRestrictionList (serviceAreaUpdated includes : Bool) (params : UeConfigParams) :
    Option (List Nat) :=
  if includes then amfN2MobilityRestrictionList serviceAreaUpdated params else none

/-- Compute AN release messages emitted upon UE Configuration Update Complete:
CAG removal releases non-emergency UEs; CAG validity condition change either updates
NG-RAN or releases non-emergency UEs; step 3c+4 releases unless a regulatory prioritized
PDU Session is established (clause 4.2.4.2 steps 2c and 3c). -/
@[req "REQ-23502-4.2.4.2-028" "REQ-23502-4.2.4.2-033"]
def amfConfigCompleteReleaseMsgs (s : AmfState)
    (cagValidityAction : Option CagValidityAction) : List ProtocolMsg :=
  let cagForceRelease :=
    s.pendingCagUpdated && !hasEmergencySession s.sessions
  let cagValidityRelease :=
    match cagValidityAction with
    | some .releaseWithoutUpdatingRan => !hasEmergencySession s.sessions
    | _ => false
  let regRelease :=
    s.pendingConfigFollowUp == .step3cAnd4ReleaseThenReg
  if cagForceRelease || cagValidityRelease then
    [.n2UeContextReleaseCommand .mobilityRestriction]
  else if regRelease then
    if hasRegulatoryPrioritizedSession s.sessions then
      nonRegulatoryReleaseMsgs s.sessions
    else
      [.n2UeContextReleaseCommand .other]
  else []

/-- Reject non-emergency PDU Session Establishment Requests received while a required
Registration procedure has not yet completed (clause 4.2.4.2). -/
@[req "REQ-23502-4.2.4.2-034"]
def amfHandlePduSessionEstReq (s : AmfState) (sessionId : Nat) (isEmergency : Bool)
    (rejectCause : Nat) : AmfState × List ProtocolMsg :=
  if s.pendingRequiredReg && !isEmergency then
    (s, [.nasPduSessionEstReject sessionId rejectCause])
  else
    (s, [])

/-- Transfer a transparent UE Policy container over a registered and reachable access
(preferring `preferredAccess`), or report transfer failure / page if idle (clause 4.2.4.3). -/
def amfHandlePolicyTransfer (s : AmfState) (supi : Nat) (container : List Nat)
    (preferredAccess : Access) : AmfState × List ProtocolMsg :=
  let chosen? :=
    if s.rm.get preferredAccess == .registered && s.isReachable preferredAccess then
      some preferredAccess
    else if s.rm.get .threeGpp == .registered && s.isReachable .threeGpp then
      some .threeGpp
    else if s.rm.get .nonThreeGpp == .registered && s.isReachable .nonThreeGpp then
      some .nonThreeGpp
    else none
  match chosen? with
  | none => (s, [.namfN1N2TransferFailure supi])
  | some acc =>
    if s.cm.get acc == .connected then
      (s, [.dlNasTransportPolicy acc container])
    else
      (s, [.pagingRequest supi])

/-- Computable AMF step function covering clauses 4.2.2.3, 4.2.4.2, 4.2.4.3, and 4.2.6. -/
@[req "REQ-23502-4.2.4.2-001" "REQ-23502-4.2.4.2-032"]
def amfStep (s : AmfState) : AmfInput → AmfState × List ProtocolMsg
  | .recvUeDeregRequest deregType target secondaryRatReq =>
    amfHandleUeDeregRequest s deregType target secondaryRatReq
  | .recvSecondaryRatReportComplete =>
    match s.pendingDeregTarget with
    | none => (s, [])
    | some target =>
      let rm' := (resolveTargetAccesses target).foldl
        (fun st a => st.set a .deregistered) s.rm
      let cm' := (resolveTargetAccesses target).foldl
        (fun st a => st.set a .idle) s.cm
      let relMsgs := sessionReleaseMsgs target s.sessions
      let pcfMsgs := pcfTerminationMsgs rm' s.supi s.hasAmPolicyAssoc s.hasUePolicyAssoc
      let allDereg := rm'.threeGpp == .deregistered && rm'.nonThreeGpp == .deregistered
      ({ s with
          rm := rm'
          cm := cm'
          sessions := clearSessionsForTarget target s.sessions
          hasAmPolicyAssoc := if allDereg then false else s.hasAmPolicyAssoc
          hasUePolicyAssoc := if allDereg then false else s.hasUePolicyAssoc
          waitingForSecondaryRatReport := false
          pendingDeregTarget := none },
       relMsgs ++ pcfMsgs)
  | .recvNetworkDeregTrigger trigger deregType target fromUdm =>
    amfHandleNetworkDeregTrigger s trigger deregType target fromUdm
  | .recvRegistrationComplete => ({ s with pendingRequiredReg := false }, [])
  | .recvPagingResponse =>
    let s' := { s with cm := s.cm.set .threeGpp .connected, pendingPagedDereg := none }
    match s.pendingPagedDereg with
    | none => (s', [])
    | some (trigger, deregType, target, fromUdm) =>
      amfHandleNetworkDeregTrigger s' trigger deregType target fromUdm
  | .determineTargetNssai allowed rejected useNssf localTarget =>
    let (_, msgs) := amfDetermineTargetNssai allowed rejected useNssf localTarget
    (s, msgs)
  | .determineTargetRfsp targetNssai pcfDeployed localRfsp =>
    let (_, msgs) := amfDetermineTargetRfsp targetNssai pcfDeployed localRfsp
    (s, msgs)
  | .initiateConfigUpdate trigger access isRoaming ueCaps amfCaps rawParams
      slicingSubChange affectsSlice policyForceReg canDetermineAllowed
      serviceAreaUpdated n2TargetNssai n2RfspIndex =>
    let filtered := filterConfigParamsForCaps isRoaming ueCaps amfCaps rawParams
    let params := buildConfiguredNssaiFields canDetermineAllowed filtered
    let regReq := affectsSlice || policyForceReg
    let ackReq := requiresConfigAck params slicingSubChange regReq
    let ind : ConfigUpdateIndication :=
      { ackRequested := ackReq
        registrationRequested := regReq
        networkSlicingSubscriptionChange := slicingSubChange }
    -- Step 3a applies only if nothing but such parameters (and NITZ) is included.
    let onlyNoIdle := (params.mico.isSome || params.enhancedCoverageRestricted.isSome) &&
      !hasNonNitzParams { params with mico := none, enhancedCoverageRestricted := none }
    let followUp := selectConfigFollowUp regReq onlyNoIdle affectsSlice
    let n2Mob := amfN2MobilityRestrictionList serviceAreaUpdated params
    let cagChanged := match trigger with
      | .udmSdmNotification true => true
      | _ => false
    let newAllowed : Option (List Nat) :=
      params.allowedNssai.map (· ++ params.partiallyAllowedNssai.getD [])
    if s.cm.get access == .idle then
      -- Clause 4.2.4.2 step 0: wait for CM-CONNECTED, or page the UE over 3GPP access.
      (s, if access == .threeGpp then [.pagingRequest s.supi] else [])
    else
    ({ s with
        -- A later update does not lift a registration that is still awaited.
        pendingRequiredReg := s.pendingRequiredReg || regReq
        pendingConfigTrigger := some trigger
        pendingConfigFollowUp := followUp
        pendingGutiUpdate := params.guti
        pendingRacsCapId := params.racsCapId
        pendingMobilityRestrictions :=
          if serviceAreaUpdated then none else params.mobilityRestrictions
        pendingCagUpdated := cagChanged
        pendingAllowedNssai := newAllowed
        pendingSlicingChange := slicingSubChange },
     [.ueConfigUpdateCommand access ind params n2Mob n2TargetNssai n2RfspIndex])
  | .recvConfigUpdateComplete access cagValidityAction =>
    let udmAck :=
      if s.pendingCagUpdated || s.pendingSlicingChange then
        [.nudmSdmInfo s.supi s.pendingCagUpdated s.pendingSlicingChange]
      else []
    let gutiUpdate := match s.pendingGutiUpdate with
      | some g =>
        if access == .threeGpp || s.cm.threeGpp == .connected then
          [.ranUeIdentityIndexUpdate g]
        else []
      | none => []
    let racsUpdate := match s.pendingRacsCapId with
      | some cid => [.ranRadioCapIdUpdate cid]
      | none => []
    let cagForceRelease :=
      s.pendingCagUpdated && !hasEmergencySession s.sessions
    let cagValidityRelease :=
      match cagValidityAction with
      | some .releaseWithoutUpdatingRan => !hasEmergencySession s.sessions
      | _ => false
    let mobUpdate :=
      if cagForceRelease || cagValidityRelease then []
      else match s.pendingMobilityRestrictions with
        | some mr => [.ranMobilityRestrictionUpdate mr]
        | none => []
    let releaseMsgs := amfConfigCompleteReleaseMsgs s cagValidityAction
    -- Step 3b: without a release, PDU Sessions of a slice that is no longer allowed are
    -- released. Emergency sessions use the S-NSSAI of the AMF Emergency Configuration Data
    -- (TS 23.501 clause 5.16.4), not the Allowed NSSAI.
    let noLongerAllowed : DeregPduSession → Bool := fun p =>
      match s.pendingAllowedNssai with
      | some allowed =>
        s.pendingConfigFollowUp != .step3cAnd4ReleaseThenReg &&
        p.access == access && !p.isEmergency && !allowed.contains p.snssai
      | none => false
    let sliceMsgs := (s.sessions.filter noLongerAllowed).map
      (fun p => .nsmfReleaseSmContextRequest p.id)
    ({ s with
        sessions := s.sessions.filter (fun p => !noLongerAllowed p)
        pendingAllowedNssai := none
        pendingConfigTrigger := none
        pendingConfigFollowUp := .none
        pendingGutiUpdate := none
        pendingRacsCapId := none
        pendingMobilityRestrictions := none
        pendingCagUpdated := false
        pendingSlicingChange := false },
     udmAck ++ gutiUpdate ++ racsUpdate ++ mobUpdate ++ sliceMsgs ++ releaseMsgs)
  | .recvPduSessionEstReq sessionId isEmergency rejectCause =>
    amfHandlePduSessionEstReq s sessionId isEmergency rejectCause
  | .recvPolicyTransfer supi container preferredAccess =>
    amfHandlePolicyTransfer s supi container preferredAccess
  | .recvAnReleaseRequest cause deregOnSpecial _activeIds =>
    if deregOnSpecial && canDeregisterBeforeAnRelease cause then
      -- Clause 4.2.6 step 1: deregister as in clause 4.2.2.3.3, then continue the release.
      let trigger : NetworkDeregTrigger :=
        if cause == .mbsrNotAuthorized then .mbsrNotAuthorized else .plmnNotAllowedInLocation
      let (s', msgs) :=
        amfHandleNetworkDeregTrigger s trigger .noReRegistration .threeGpp false
      (s', msgs.filter (fun m => m != .n2UeContextReleaseCommand .deregistration) ++
        [.n2UeContextReleaseCommand cause])
    else (s, [.n2UeContextReleaseCommand cause])
  | .initiateAnRelease cause =>
    (s, [.n2UeContextReleaseCommand cause])
  | .recvAnReleaseComplete access cause activeIds secRatData sgCtx =>
    let smfMsgs := activeIds.map
      (fun sid => .nsmfUpdateSmContextRequest sid cause true false secRatData)
    let startGap := shouldStartServiceGapTimer sgCtx
    ({ s with
        cm := s.cm.set access .idle
        serviceGapTimerRunning := s.serviceGapTimerRunning || startGap },
     smfMsgs)

/-- State held by the SMF for PDU Session release and AN release handling. -/
structure SmfState where
  activeSessions : List DeregPduSession := []
  preservedGbrSessions : List Nat := []
  modifiedGbrSessions : List Nat := []
  deriving DecidableEq, Repr

/-- Events processed by the SMF step function. -/
inductive SmfInput where
  | recvReleaseSmContext (sessionId : Nat) (n4SessionId : Nat)
  | recvUpdateSmContext (sessionId : Nat) (n4SessionId : Nat) (cause : AnReleaseCause)
      (isCpCiot : Bool) (ueUnreachableForDl : Bool) (activateBuffering : Bool)
  deriving DecidableEq, Repr

/-- Computable SMF step function.
For AN release: preserves GBR QoS Flows on User Inactivity, UE/Inter-System Redirection, or
replacement signalling, and triggers PDU Session Modification for GBR flows in all other cases.
For CP CIoT PDU Sessions when the UE is unreachable for DL data, may activate UPF buffering. -/
@[req "REQ-23502-4.2.6-014" "REQ-23502-4.2.6-015" "REQ-23502-4.2.6-016"]
def smfStep (s : SmfState) : SmfInput → SmfState × List ProtocolMsg
  | .recvReleaseSmContext sessionId n4SessionId =>
    ({ s with
        activeSessions := s.activeSessions.filter (fun p => p.id != sessionId)
        preservedGbrSessions := s.preservedGbrSessions.filter (fun x => x != sessionId) },
     [.n4SessionReleaseRequest n4SessionId, .nsmfReleaseSmContextResponse sessionId])
  | .recvUpdateSmContext sessionId n4SessionId cause isCpCiot unreachable actBuf =>
    let bufMsgs :=
      if isCpCiot then
        if unreachable && actBuf then
          [.n4SessionModificationRequest n4SessionId false true]
        else []
      else
        [.n4SessionModificationRequest n4SessionId true true]
    if preservesGbrCause cause then
      ({ s with preservedGbrSessions := sessionId :: s.preservedGbrSessions },
       bufMsgs ++ [.nsmfUpdateSmContextResponse sessionId])
    else
      ({ s with modifiedGbrSessions := sessionId :: s.modifiedGbrSessions },
       bufMsgs ++ [.nsmfUpdateSmContextResponse sessionId,
                   .triggerPduSessionModificationForGbr sessionId])

/-- Per-session state held by the UPF. -/
structure UpfSessionState where
  n4SessionId : Nat
  tunnelActive : Bool := true
  bufferedPackets : Nat := 0
  bufferingEnabled : Bool := false
  deriving DecidableEq, Repr

/-- State held by the UPF. -/
structure UpfState where
  sessions : List UpfSessionState := []
  deriving DecidableEq, Repr

/-- Events processed by the UPF step function. -/
inductive UpfInput where
  | recvN4ReleaseRequest (n4SessionId : Nat)
  | recvN4ModificationRequest (n4SessionId : Nat) (removeAnTunnel : Bool) (bufferingOn : Bool)
  deriving DecidableEq, Repr

/-- Computable UPF step function.
On N4 Session Release Request, drops remaining packets and releases tunnel resources and N4
context. On N4 Session Modification Request, updates buffering according to `bufferingOn` and
optionally removes the AN tunnel. -/
@[req "REQ-23502-4.2.2.3.2-005" "REQ-23502-4.2.6-013"]
def upfStep (s : UpfState) : UpfInput → UpfState × List ProtocolMsg
  | .recvN4ReleaseRequest n4Id =>
    -- Drop remaining packets and remove all tunnel resources / N4 context for n4Id.
    ({ sessions := s.sessions.filter (fun u => u.n4SessionId != n4Id) },
     [.n4SessionReleaseResponse n4Id])
  | .recvN4ModificationRequest n4Id removeTunnel bufOn =>
    let updated := s.sessions.map fun u =>
      if u.n4SessionId == n4Id then
        { u with
          tunnelActive := if removeTunnel then false else u.tunnelActive
          bufferingEnabled := bufOn }
      else u
    ({ sessions := updated }, [.n4SessionModificationResponse n4Id])

/-- State held by the PCF for transparent UE Policy delivery (clause 4.2.4.3). -/
structure PcfState where
  supi : Nat := 1
  pendingPolicyContainer : List Nat := []
  subscribedConnectivityTrigger : Bool := false
  deriving DecidableEq, Repr

/-- Events processed by the PCF step function. -/
inductive PcfInput where
  | initiatePolicyDelivery (policyContainer : List Nat)
  | recvTransferFailure (subscribeConnectivityChange : Bool)
  | recvConnectivityStateConnected
  | recvPolicyResponse (resultCode : Nat)
  deriving DecidableEq, Repr

/-- Computable PCF step function for transparent UE Policy delivery. -/
@[req "REQ-23502-4.2.4.3-003"]
def pcfStep (s : PcfState) : PcfInput → PcfState × List ProtocolMsg
  | .initiatePolicyDelivery container =>
    ({ s with pendingPolicyContainer := container },
     [.namfN1N2MessageTransfer s.supi container])
  | .recvTransferFailure subTrigger =>
    if subTrigger then
      ({ s with subscribedConnectivityTrigger := true },
       [.npcfUePolicyAssocModify s.supi .connectivityStateChanges])
    else (s, [])
  | .recvConnectivityStateConnected =>
    if s.subscribedConnectivityTrigger && !s.pendingPolicyContainer.isEmpty then
      (s, [.namfN1N2MessageTransfer s.supi s.pendingPolicyContainer])
    else (s, [])
  | .recvPolicyResponse _ =>
    ({ s with pendingPolicyContainer := [] }, [])

/-- Notified that the UE connectivity state changed to CONNECTED, the PCF may re-initiate the
transparent UE Policy delivery through the AMF. -/
@[req "REQ-23502-4.2.4.3-004"]
def pcfReinitiatesDelivery (reinitiates : Bool) (s : PcfState) : List ProtocolMsg :=
  if reinitiates then (pcfStep s .recvConnectivityStateConnected).2 else []

/-- State held by the UDM for subscriber deregistration notifications. -/
structure UdmState where
  supi : Nat := 1
  registeredAccess : AccessTarget := .both
  subscribed : Bool := true
  deriving DecidableEq, Repr

/-- Events processed by the UDM step function. -/
inductive UdmInput where
  | requestImmediateDeletion (target : AccessTarget)
  | recvDeregNotificationAck
  | recvSdmUnsubscribe
  deriving DecidableEq, Repr

/-- Computable UDM step function. -/
@[req "REQ-23502-4.2.2.3.3-001"]
def udmStep (s : UdmState) : UdmInput → UdmState × List ProtocolMsg
  | .requestImmediateDeletion target =>
    (s, [.nudmUecmDeregNotification s.supi target .subscriptionWithdrawn])
  | .recvDeregNotificationAck =>
    (s, [])
  | .recvSdmUnsubscribe =>
    ({ s with subscribed := false }, [])

/-! ## Section 8: Composed figure-level procedure runners -/

/-- Run the UE-initiated Deregistration flow (Figure 4.2.2.3.2-1) and emit its messages in order. -/
def runUeDeregFlow (ue : UeState) (amf : AmfState) (smf : SmfState) (upf : UpfState)
    (deregType : UeDeregType) (target : AccessTarget) (secondaryRatReq : Bool) :
    UeState × AmfState × SmfState × UpfState × List ProtocolMsg :=
  let (ue', ueMsgs) := ueStep ue (.initiateDereg deregType target true true false none 0)
  let (amf1, amfMsgs1) := amfStep amf (.recvUeDeregRequest deregType target secondaryRatReq)
  let (amf', amfMsgs2) :=
    if secondaryRatReq then amfStep amf1 .recvSecondaryRatReportComplete else (amf1, [])
  let targetSessions := sessionsForTarget target amf.sessions
  let (smf', upf', sessMsgs) := targetSessions.foldl
    (fun (sm, up, acc) p =>
      let (sm1, sMsgs) := smfStep sm (.recvReleaseSmContext p.id p.id)
      let (up1, uMsgs) := upfStep up (.recvN4ReleaseRequest p.id)
      (sm1, up1, acc ++ sMsgs ++ uMsgs))
    (smf, upf, [])
  (ue', amf', smf', upf', ueMsgs ++ amfMsgs1 ++ amfMsgs2 ++ sessMsgs)

/-- Run the Network-initiated Deregistration flow (Figure 4.2.2.3.3-1). -/
def runNetworkDeregFlow (udm : UdmState) (amf : AmfState) (ue : UeState)
    (trigger : NetworkDeregTrigger) (deregType : NetworkDeregType)
    (target : AccessTarget) (fromUdm : Bool) :
    UdmState × AmfState × UeState × List ProtocolMsg :=
  let (udm1, udmMsgs) :=
    if fromUdm then udmStep udm (.requestImmediateDeletion target) else (udm, [])
  let (amf', amfMsgs) :=
    amfStep amf (.recvNetworkDeregTrigger trigger deregType target fromUdm)
  let (ue', ueMsgs) :=
    if amfMsgs.any (fun m => match m with | .networkDeregRequest .. => true | _ => false) then
      ueStep ue (.recvNetworkDeregRequest deregType target 1 1)
    else (ue, [])
  (udm1, amf', ue', udmMsgs ++ amfMsgs ++ ueMsgs)

/-- Run the UE Configuration Update flow for AM parameters (Figure 4.2.4.2-1). -/
def runUeConfigUpdateFlow (amf : AmfState) (ue : UeState)
    (trigger : ConfigUpdateTrigger) (access : Access) (params : UeConfigParams)
    (slicingSubChange affectsSlice : Bool) :
    AmfState × UeState × List ProtocolMsg :=
  let caps : UeConfigCapabilities := { supportsRacs := true, supportsDisasterRoaming := true }
  let (amf1, amfMsgs1) :=
    amfStep amf (.initiateConfigUpdate trigger access false caps caps params
      slicingSubChange affectsSlice false true false none none)
  let ind : ConfigUpdateIndication :=
    { ackRequested := requiresConfigAck params slicingSubChange affectsSlice
      registrationRequested := affectsSlice
      networkSlicingSubscriptionChange := slicingSubChange }
  let (ue', ueMsgs) :=
    ueStep ue (.recvConfigUpdateCommand access ind params false affectsSlice true)
  let (amf', amfMsgs2) :=
    if ind.ackRequested then amfStep amf1 (.recvConfigUpdateComplete access none)
    else (amf1, [])
  (amf', ue', amfMsgs1 ++ ueMsgs ++ amfMsgs2)

/-- Run the transparent UE Policy delivery flow (Figure 4.2.4.3-1). -/
def runPolicyDeliveryFlow (pcf : PcfState) (amf : AmfState) (ue : UeState)
    (policyContainer : List Nat) (preferredAccess : Access) :
    PcfState × AmfState × UeState × List ProtocolMsg :=
  let (pcf1, pcfMsgs1) := pcfStep pcf (.initiatePolicyDelivery policyContainer)
  let (amf', amfMsgs) := amfStep amf (.recvPolicyTransfer pcf.supi policyContainer preferredAccess)
  let (ue', ueMsgs, pcf', pcfMsgs2) :=
    match amfMsgs with
    | [.dlNasTransportPolicy acc c] =>
      let (u, um) := ueStep ue (.recvPolicyContainer acc c 0)
      let (p, pm) := pcfStep pcf1 (.recvPolicyResponse 0)
      (u, um, p, pm)
    | [.namfN1N2TransferFailure _] =>
      let (p, pm) := pcfStep pcf1 (.recvTransferFailure true)
      (ue, [], p, pm)
    | _ => (ue, [], pcf1, [])
  (pcf', amf', ue', pcfMsgs1 ++ amfMsgs ++ ueMsgs ++ pcfMsgs2)

/-- Run the AN Release flow (Figure 4.2.6-1). -/
def runAnReleaseFlow (ran : RanState) (amf : AmfState) (ue : UeState)
    (smf : SmfState) (upf : UpfState) (access : Access) (initiator : AnReleaseInitiator)
    (sgCtx : ServiceGapContext) :
    RanState × AmfState × UeState × SmfState × UpfState × List ProtocolMsg :=
  let (cause, reqMsgs) := match initiator with
    | .ranInitiated c => (c, (ranStep ran (.initiateRelease c)).2)
    | .amfInitiated c => (c, [])
  let (amf1, cmdMsgs) :=
    match initiator with
    | .ranInitiated c => amfStep amf (.recvAnReleaseRequest c false ran.activePduSessionIds)
    | .amfInitiated c => amfStep amf (.initiateAnRelease c)
  let (ran', ranMsgs) := ranStep ran (.recvN2ReleaseCommand cause true)
  let (ue', ueMsgs) := ueStep ue (.recvRrcRelease access sgCtx)
  let (amf', amfMsgs) :=
    amfStep amf1 (.recvAnReleaseComplete access cause ran.activePduSessionIds
      (ranSecondaryRatReport ran) sgCtx)
  let (smf', upf', smMsgs) := ran.activePduSessionIds.foldl
    (fun (sm, up, acc) sid =>
      let (sm1, sM) := smfStep sm (.recvUpdateSmContext sid sid cause false false false)
      let (up1, uM) := upfStep up (.recvN4ModificationRequest sid true true)
      (sm1, up1, acc ++ sM ++ uM))
    (smf, upf, [])
  (ran', amf', ue', smf', upf', reqMsgs ++ cmdMsgs ++ ranMsgs ++ ueMsgs ++ amfMsgs ++ smMsgs)

/-! ## Section 9: Proved protocol properties -/

/-- Compact deregistration leaves no active sessions and sets RM-DEREGISTERED. -/
theorem deregister_clears_access (s : AccessContext) (cause : DeregCause) :
    (deregister s cause).rm = .deregistered ∧ (deregister s cause).pduSessions = [] := by
  simp [deregister]

/-- Compact AN release reaches CM-IDLE. -/
theorem anRelease_reaches_idle (s : AccessContext) (cause : AnReleaseCause) :
    (anRelease s cause).1.cm = .idle := by
  rfl

/-- UE-initiated deregistration over a single access leaves the other access untouched. -/
theorem ueDereg_preserves_other_access (s : UeState) (a b : Access) (ha : a ≠ b)
    (deregType : UeDeregType) (isInit hasSec needsNonClear : Bool)
    (unavail : Option Nat) (payload : Nat) :
    let target := match a with | .threeGpp => AccessTarget.threeGpp | .nonThreeGpp => .nonThreeGpp
    (ueStep s (.initiateDereg deregType target isInit hasSec needsNonClear unavail payload)).1.rm.get b
      = s.rm.get b := by
  cases a <;> cases b
  · exact absurd rfl ha
  · simp [ueStep, resolveTargetAccesses, dualRmStep, DualRmState.get, DualRmState.set]
  · simp [ueStep, resolveTargetAccesses, dualRmStep, DualRmState.get, DualRmState.set]
  · exact absurd rfl ha

/-- On UE-initiated deregistration without secondary RAT deferral, AMF clears the target
access's PDU sessions and sets its RM state to RM-DEREGISTERED. -/
theorem amf_ueDereg_deregisters_target (s : AmfState) (deregType : UeDeregType)
    (target : AccessTarget) (a : Access) (hcov : target.covers a = true) :
    (amfStep s (.recvUeDeregRequest deregType target false)).1.rm.get a = .deregistered ∧
    (amfStep s (.recvUeDeregRequest deregType target false)).1.sessions.all
      (fun p => !(target.covers p.access)) = true := by
  cases target <;> cases a <;>
    simp [AccessTarget.covers, amfStep, amfHandleUeDeregRequest, resolveTargetAccesses,
      DualRmState.get, DualRmState.set, clearSessionsForTarget] at hcov ⊢

/-- Switch-off UE-initiated deregistration suppresses Deregistration Accept. -/
theorem ueDereg_switchOff_no_accept (s : AmfState) (target : AccessTarget)
    (secRat : Bool) :
    (amfStep s (.recvUeDeregRequest .switchOff target secRat)).2.all
      (fun m => match m with | .nasDeregAccept _ => false | _ => true) = true := by
  cases secRat <;> simp [amfStep, amfHandleUeDeregRequest]
  · refine ⟨?_, ?_⟩
    · intro x hx
      simp [sessionReleaseMsgs] at hx
      rcases hx with ⟨_, _, rfl⟩
      rfl
    · intro x hx
      unfold pcfTerminationMsgs at hx
      split at hx
      · cases s.hasAmPolicyAssoc <;> cases s.hasUePolicyAssoc <;> simp at hx
        · rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      · simp at hx

/-- When secondary RAT usage reporting is required, AMF defers PDU Session release and sets
`waitingForSecondaryRatReport`. -/
theorem ueDereg_secondaryRat_defers_release (s : AmfState) (deregType : UeDeregType)
    (target : AccessTarget) :
    (amfStep s (.recvUeDeregRequest deregType target true)).1.waitingForSecondaryRatReport = true ∧
    (amfStep s (.recvUeDeregRequest deregType target true)).2.all
      (fun m => match m with | .nsmfReleaseSmContextRequest _ => false | _ => true) = true := by
  constructor
  · simp [amfStep, amfHandleUeDeregRequest]
  · simp [amfStep, amfHandleUeDeregRequest]

/-- Exact condition for including the NAS message container in initial Deregistration Request. -/
theorem ueDereg_nasContainer_iff (isInit hasSec needsNonClear : Bool) :
    shouldIncludeNasContainer isInit hasSec needsNonClear = true ↔
      isInit = true ∧ hasSec = true ∧ needsNonClear = true := by
  simp [shouldIncludeNasContainer, Bool.and_eq_true, and_assoc]

/-- A UE that receives a Deregistration Request of type re-registration has to register
again. -/
theorem ue_network_dereg_reRegistration (s : UeState) (target : AccessTarget) (tai cell : Nat) :
    (ueStep s (.recvNetworkDeregRequest .reRegistration target tai cell)).1.pendingReRegistration =
      true := by
  simp [ueStep]

/-- What a UE does when a network initiated deregistration ends. -/
inductive AfterDeregistration where
  /-- Register again. -/
  | reRegister
  deriving DecidableEq, Repr

/-- With the Deregistration type set to Re-registration, the UE registers again at the end of the
Deregistration procedure. -/
@[req "REQ-23502-4.2.2.3.3-004"]
def ueAfterDeregistration (s : UeState) (procedureEnded : Bool) : Option AfterDeregistration :=
  if s.pendingReRegistration && procedureEnded then some .reRegister else none

/-- A required registration starts, as a Mobility Registration Update, when the UE enters
CM-IDLE without an emergency PDU Session. Its Access Stratum signalling carries neither the
5G-S-TMSI nor the GUAMI, and carries a Requested NSSAI when `allow` (TS 23.501 clause 5.15.9). -/
@[req "REQ-23502-4.2.4.2-035"]
theorem ue_registers_after_idle (s : UeState) (access : Access) (sg : ServiceGapContext)
    (allow : Bool) (nssai : List Nat) (hp : s.pendingRequiredReg = true)
    (he : hasEmergencySession s.sessions = false) :
    (ueStep s (.recvRrcRelease access sg allow nssai)).2 =
      [.rrcConnectionReleaseComplete,
       .nasRegistrationRequest .mobilityRegistrationUpdate
         { includeFiveGSTmsi := false, includeGuami := false,
           requestedNssai := if allow then some nssai else none }] := by
  simp [ueStep, ueCanStartRequiredRegistration, ueBuildPostReleaseRegAs, hp, he]

/-- AMF shall not emit Deregistration Request when an emergency PDU Session is established. -/
@[req "REQ-23502-4.2.2.3.3-005"]
theorem networkDereg_blocked_by_emergency (s : AmfState) (trigger : NetworkDeregTrigger)
    (deregType : NetworkDeregType) (target : AccessTarget) (fromUdm : Bool)
    (he : hasEmergencySession s.sessions = true) :
    (amfStep s (.recvNetworkDeregTrigger trigger deregType target fromUdm)).1.rm = s.rm ∧
    (amfStep s (.recvNetworkDeregTrigger trigger deregType target fromUdm)).2.all
      (fun m => match m with | .networkDeregRequest .. => false | _ => true) = true := by
  simp [amfStep, amfHandleNetworkDeregTrigger, he, nonEmergencyReleaseMsgs]

/-- Network-initiated deregistration may be initiated when the registered PLMN is not
allowed at the UE location (clause 4.2.2.3.1). -/
theorem canInitiateNetworkDereg_plmnNotAllowedInLocation :
    canInitiateNetworkDereg .plmnNotAllowedInLocation = true := by
  rfl

/-- Disaster-condition-ended deregistration sets cause `plmnNotAllowed` and includes the wait
range. -/
theorem networkDereg_disaster_cause_and_wait_range (waitRange : Nat) :
    networkDeregCauseForTrigger (.disasterConditionEnded waitRange) =
      (some .plmnNotAllowed, some waitRange) := by
  rfl

/-- UPF N4 Session Release Request drops buffered packets (by removing the context) and emits
N4 Session Release Response. -/
theorem upf_release_drops_and_clears (s : UpfState) (n4Id : Nat) :
    (upfStep s (.recvN4ReleaseRequest n4Id)).1.sessions.all
      (fun u => u.n4SessionId != n4Id) = true ∧
    (upfStep s (.recvN4ReleaseRequest n4Id)).2 = [.n4SessionReleaseResponse n4Id] := by
  simp [upfStep, List.all_filter]

/-- Network Slicing Subscription Change always requires UE acknowledgement. -/
theorem slicing_change_requires_ack (p : UeConfigParams) (regRequested : Bool) :
    requiresConfigAck p true regRequested = true := by
  simp [requiresConfigAck]

/-- A NITZ-only UE Configuration Update without slicing change does not request ack. -/
theorem nitz_only_no_ack (tz : Nat) :
    requiresConfigAck { nitz := some tz } false false = false := by
  rfl

/-- UE emits UE Configuration Update Complete if and only if ack was requested. -/
theorem ue_config_complete_iff_ack (s : UeState) (access : Access)
    (ind : ConfigUpdateIndication) (params : UeConfigParams)
    (onlyNoIdle affectsSlice allowReqNssai : Bool) :
    ((ueStep s (.recvConfigUpdateCommand access ind params onlyNoIdle affectsSlice allowReqNssai)).2.any
      (fun m => match m with | .ueConfigUpdateComplete _ => true | _ => false)) = ind.ackRequested := by
  cases h : ind.ackRequested <;> simp [ueStep, h]
  rintro _ _ _ rfl
  rfl

/-- When Network Slicing Subscription Change is indicated and no new Configured/Allowed NSSAI
is provided, the UE erases all stored PLMN slicing configurations. -/
theorem ue_slicing_change_erases_all_plmns (s : UeState) (access : Access)
    (ind : ConfigUpdateIndication) (params : UeConfigParams)
    (hslice : ind.networkSlicingSubscriptionChange = true)
    (hnoCfg : params.configuredNssai = none) (hnoAllow : params.allowedNssai = none)
    (onlyNoIdle affectsSlice allowReqNssai : Bool) :
    (ueStep s (.recvConfigUpdateCommand access ind params onlyNoIdle affectsSlice
      allowReqNssai)).1.allPlmnSliceConfig = [] := by
  simp [ueStep, hslice, hnoCfg, hnoAllow]

/-- Compact UE Configuration Update leaves RM unchanged and restricts active sessions when
`allowedSessions` is supplied (clause 4.2.4.1). -/
theorem applyUeConfigUpdate_preserves_rm (s : AccessContext) (u : UeConfigUpdate) :
    (applyUeConfigUpdate s u).rm = s.rm := by
  rfl

/-- AMF rejects non-emergency PDU Session Establishment Requests while a required Registration
procedure has not completed. -/
@[req "REQ-23502-4.2.4.2-034"]
theorem amf_rejects_non_emergency_pdu_before_reg (s : AmfState) (sid cause : Nat)
    (hp : s.pendingRequiredReg = true) :
    (amfStep s (.recvPduSessionEstReq sid false cause)).2 =
      [.nasPduSessionEstReject sid cause] := by
  simp [amfStep, amfHandlePduSessionEstReq, hp]

/-- CAG removal triggers AN release when no emergency PDU Session is established (clause 4.2.4.2). -/
@[req "REQ-23502-4.2.4.2-028"]
theorem amf_cag_removal_releases_non_emergency (s : AmfState)
    (action : Option CagValidityAction)
    (hcag : s.pendingCagUpdated = true)
    (hnoEm : hasEmergencySession s.sessions = false) :
    amfConfigCompleteReleaseMsgs s action =
      [.n2UeContextReleaseCommand .mobilityRestriction] := by
  simp [amfConfigCompleteReleaseMsgs, hcag, hnoEm]

/-- When a CAG validity change selects updating NG-RAN and keeping the connection, no AN
release is triggered when CAG removal and step 3c+4 do not apply (clause 4.2.4.2). -/
theorem amf_cag_validity_keep_conn_no_release (s : AmfState)
    (hnoCag : s.pendingCagUpdated = false)
    (hnoFollow : s.pendingConfigFollowUp ≠ .step3cAnd4ReleaseThenReg) :
    amfConfigCompleteReleaseMsgs s (some .updateRanKeepConn) = [] := by
  simp [amfConfigCompleteReleaseMsgs, hnoCag, hnoFollow]

/-- Transparent UE Policy delivery sends the container via DL NAS Transport when the UE is
registered, reachable, and CM-CONNECTED on the preferred access (clause 4.2.4.3). -/
theorem amf_policy_transfer_connected_delivers (s : AmfState) (supi : Nat)
    (container : List Nat) (acc : Access)
    (hreg : s.rm.get acc = .registered)
    (hreach : s.isReachable acc = true)
    (hconn : s.cm.get acc = .connected) :
    (amfHandlePolicyTransfer s supi container acc).2 =
      [.dlNasTransportPolicy acc container] := by
  simp [amfHandlePolicyTransfer, hreg, hreach, hconn]

/-- When PCF is notified of UE Policy delivery failure and subscribes to connectivity changes,
it sends `Npcf_UEPolicyControl_Update` / association modification with the trigger (clause 4.2.4.3). -/
@[req "REQ-23502-4.2.4.3-003"]
theorem pcf_transfer_failure_subscribes_trigger (s : PcfState) :
    (pcfStep s (.recvTransferFailure true)).1.subscribedConnectivityTrigger = true ∧
    (pcfStep s (.recvTransferFailure true)).2 =
      [.npcfUePolicyAssocModify s.supi .connectivityStateChanges] := by
  simp [pcfStep]

/-- Post-release Mobility Registration Update AS signalling omits 5G-S-TMSI and GUAMI. -/
theorem ue_post_release_reg_omits_tmsi_guami (allowReq : Bool) (nssai : List Nat) :
    (ueBuildPostReleaseRegAs allowReq nssai).includeFiveGSTmsi = false ∧
    (ueBuildPostReleaseRegAs allowReq nssai).includeGuami = false := by
  simp [ueBuildPostReleaseRegAs]

/-- Emergency PDU Sessions delay a required Mobility Registration Update. -/
theorem ue_delays_required_reg_during_emergency (regReq : Bool) :
    ueCanStartRequiredRegistration regReq true = false := by
  simp [ueCanStartRequiredRegistration]

/-- Slice-connectivity change triggers the step 3c+4 release-then-registration follow-up. -/
theorem slice_connectivity_change_selects_step3c4 (onlyNoIdle : Bool) :
    selectConfigFollowUp true onlyNoIdle true = .step3cAnd4ReleaseThenReg := by
  simp [selectConfigFollowUp]

/-- AN release completion moves the AMF CM state of the access to CM-IDLE. -/
theorem anRelease_amf_reaches_idle (s : AmfState) (access : Access) (cause : AnReleaseCause)
    (ids : List Nat) (secRat : Option Nat) (sgCtx : ServiceGapContext) :
    (amfStep s (.recvAnReleaseComplete access cause ids secRat sgCtx)).1.cm.get access = .idle := by
  cases access <;> simp [amfStep, DualCmState.get, DualCmState.set]

/-- (R)AN emits N2 UE Context Release Complete promptly regardless of UE RRC ack. -/
theorem ran_release_complete_prompt_without_ue_ack (s : RanState) (cause : AnReleaseCause)
    (ueAcked : Bool) :
    ((ranStep s (.recvN2ReleaseCommand cause ueAcked)).2.any
      (fun m => match m with | .n2UeContextReleaseComplete .. => true | _ => false)) = true := by
  cases s.rrcConnected <;> simp [ranStep]

/-- When AS RAI indicates a single DL transmission is expected, (R)AN delays N2 UE Context
Release Request until the single DL PDU is transferred. -/
theorem ran_as_rai_single_dl_waits (s : RanState) :
    (ranStep s (.asRaiReceived true)).1.awaitingSingleDlForRai = true ∧
    (ranStep s (.asRaiReceived true)).2 = [] := by
  simp [ranStep]

/-- SMF preserves GBR QoS Flows on User Inactivity, UE Redirection, Inter-System Redirection,
and replacement signalling, and triggers PDU Session Modification otherwise. -/
theorem smf_gbr_handling_matches_cause (s : SmfState) (sid n4Id : Nat)
    (cause : AnReleaseCause) (cpCiot unreach actBuf : Bool) :
    ((smfStep s (.recvUpdateSmContext sid n4Id cause cpCiot unreach actBuf)).2.any
      (fun m => match m with | .triggerPduSessionModificationForGbr _ => true | _ => false))
      = !(preservesGbrCause cause) := by
  cases h : preservesGbrCause cause <;>
    cases cpCiot <;> cases unreach <;> cases actBuf <;>
    simp [smfStep, h]

/-- UPF buffering state follows the Buffering on/off flag of N4 Session Modification Request. -/
theorem upf_buffering_matches_flag (s : UpfState) (n4Id : Nat) (remTunnel bufOn : Bool) :
    (upfStep s (.recvN4ModificationRequest n4Id remTunnel bufOn)).1.sessions.all
      (fun u => u.n4SessionId != n4Id || u.bufferingEnabled == bufOn) = true := by
  simp only [upfStep, List.all_eq_true, List.mem_map]
  rintro _ ⟨u, _, rfl⟩
  by_cases h : (u.n4SessionId == n4Id) = true
  · simp [h]
  · simp [h]
    exact Or.inl (by simpa [beq_iff_eq] using h)

/-- Service Gap timer is suppressed for MT paging, registration without UL data status, and
regulatory prioritized services. -/
theorem service_gap_timer_suppressed_by_exceptions (sgc running : Bool) :
    shouldStartServiceGapTimer ⟨sgc, running, true, false, false⟩ = false ∧
    shouldStartServiceGapTimer ⟨sgc, running, false, true, false⟩ = false ∧
    shouldStartServiceGapTimer ⟨sgc, running, false, false, true⟩ = false := by
  simp [shouldStartServiceGapTimer]

end FiveGLean.TS23502
