/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration
import FiveGLean.TS23502.DeregConfig
import FiveGLean.TS23502.UeServiceRequest
import FiveGLean.TS23501.Operations.Selection

/-!
# TS 23.502 clauses 4.2.2 and 4.2.3: rules stated with their choice and conditions

Rules that the procedure machines apply without stating them on their own: what a network
function may do, under which condition of the sentence, with the choice as an input.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Registration (clause 4.2.2.2.2) -/

/-- A UE that supports RACS and has a UE Radio Capability ID indicates it, and the request
is built as one that has a non-cleartext IE, whatever else the UE sends. -/
@[req "REQ-23502-4.2.2.2.2-035"]
theorem regRadioCapId_nonCleartext (s : RegUeState) (inp : RegUeBuildInput) (id : Nat)
    (hr : inp.ueMmCap.racs = true) (hid : s.ueRadioCapId = some id) :
    (ueBuildRegRequest s inp).2.ueRadioCapId = some id ∧
      (ueBuildRegRequest s inp).2.nasMessageContainer =
        registrationNasContainer (s.cm.get inp.access == .idle) s.hasValidNasSecCtx true
          inp.nonCleartextPayload := by
  simp [ueBuildRegRequest, regRadioCapIdIe, selectUeRadioCapIdForReq, hr, hid]

/-- The AMF may include the Slice Usage Policies, which exist only for a non-roaming UE that
indicated support and only for slices of the Configured NSSAI. -/
@[req "REQ-23502-4.2.2.2.2-109"]
def amfMayIncludeSliceUsagePolicies (includes : Bool) (cfg : RegAmfConfig) (req : RegRequest)
    (sub : RegSubscriptionData) : List RegSliceUsagePolicy :=
  if includes then amfSelectSliceUsagePolicies cfg req sub else []

/-- A supporting AMF may provide the PEIPS Assistance Information to a UE that sent the Paging
Subgrouping Support Indication. `some id`: the AMF chooses to, with the Paging Subgroup ID. -/
@[req "REQ-23502-4.2.2.2.2-133"]
def amfMayProvidePeipsAssistance (subgroupId : Option Nat) (cfg : RegAmfConfig)
    (req : RegRequest) : Option Nat :=
  if req.pagingCaps.peipsSubgrouping && cfg.peipsSupported then subgroupId else none

/-- A supporting AMF may provide the LP-WUSPS Assistance Information to a UE that sent the
LP-WUS Subgrouping Support Indication. `some id`: the AMF chooses to, with the LP-WUS
Subgroup ID. -/
@[req "REQ-23502-4.2.2.2.2-134"]
def amfMayProvideLpWuspsAssistance (subgroupId : Option Nat) (cfg : RegAmfConfig)
    (req : RegRequest) : Option Nat :=
  if req.pagingCaps.lpWusSubgrouping && cfg.lpWuspsSupported then subgroupId else none

/-- The AMF may give the LP-WUS Disabled indication to a UE that supports LP-WUS disabling. -/
@[req "REQ-23502-4.2.2.2.2-135"]
def amfMayIndicateLpWusDisabled (provides : Bool) (cfg : RegAmfConfig) (req : RegRequest) :
    Bool :=
  provides && req.pagingCaps.lpWusDisabling && cfg.lpWusDisablingSupported

/-- A UE uses a Multi-USIM feature in its Registration Request, Release Request or Paging
Restriction, only when the AMF has indicated the feature as supported. -/
@[req "REQ-23502-4.2.2.2.2-145"]
theorem ueBuildRegRequest_multiUsim (s : RegUeState) (inp : RegUeBuildInput) :
    ((ueBuildRegRequest s inp).2.releaseRequest = true →
      s.multiUsimAllowed.connectionRelease = true) ∧
    ((ueBuildRegRequest s inp).2.pagingRestrictionInfo.isSome = true →
      s.multiUsimAllowed.pagingRestriction = true) := by
  constructor
  · simp [ueBuildRegRequest]
  · cases h : s.multiUsimAllowed.pagingRestriction <;> simp [ueBuildRegRequest, h]

/-- Once NSSAA has completed for every pending S-NSSAI, the AMF action of step 25: the Allowed
NSSAI gains the S-NSSAIs that succeeded and the failed ones are rejected with their cause.
`none` while a pending S-NSSAI has no result. -/
@[req "REQ-23502-4.2.2.2.2-162"]
def amfNssaaCompletion (allowed pending remainingDefaults : List RegSnssai)
    (rejected : List RegRejectedSnssai) (result : RegSnssai → Option Bool)
    (failureCause : Nat) : Option RegPostNssaaAction :=
  if pending.all (fun s => (result s).isSome) then
    some (amfPostNssaaAction (allowed ++ pending.filter (fun s => result s == some true))
      remainingDefaults
      (rejected ++ (pending.filter fun s => result s == some false).map (⟨·, failureCause⟩)))
  else none

/-- When some but not all of the TAIs received from the NG-RAN are forbidden, by subscription
or by operator policy, the AMF includes the forbidden ones in the Registration Accept. -/
@[req "REQ-23502-4.2.2.2.2-148"]
def amfForbiddenTaisForAccept (received : List TrackingArea)
    (bySubscription byOperator : TrackingArea → Bool) : List TrackingArea :=
  let forbidden := received.filter fun t => bySubscription t || byOperator t
  if forbidden.length < received.length then forbidden else []

/-- The UE may include the Paging Subgrouping Support Indication, the LP-WUS Subgrouping
Support Indication and the Support of LP-WUS Disabling Indication, in any combination. -/
@[req "REQ-23502-4.2.2.2.2-026"]
def ueIncludesPagingSupport (paging lpWus lpWusDisabling : Bool) (req : RegRequest) :
    RegRequest :=
  { req with
    pagingCaps :=
      { req.pagingCaps with
        peipsSubgrouping := paging
        lpWusSubgrouping := lpWus
        lpWusDisabling := lpWusDisabling } }

/-- The PCFs the AMF selects. -/
structure AmfSelectedPcfs where
  /-- The (V-)PCF. -/
  vPcf : Nat
  /-- The H-PCF, only in the roaming scenario. -/
  hPcf : Option Nat
  deriving DecidableEq, Repr

/-- An AMF that decides to perform PCF discovery and selection selects a (V-)PCF as in
TS 23.501 clause 6.3.7.1 and, when roaming, may select an H-PCF among those the V-NRF
obtained from the H-NRF (`fromHNrf`). -/
@[req "REQ-23502-4.2.2.2.2-088"]
def amfDiscoverAndSelectPcfs (decides : Bool) (assistance : List ((Nat × Nat) × Nat))
    (configured : Nat × Nat → Bool) (discovered : List Nat) (roaming : Bool)
    (fromHNrf : List Nat) (selectHPcf : List Nat → Option Nat) : Option AmfSelectedPcfs :=
  if decides then
    (TS23501.Operations.amSelectPcf assistance configured discovered).map fun v =>
      ⟨v, if roaming then selectHPcf fromHNrf else none⟩
  else none

/-- The Partially Allowed NSSAI as the AMF sends it: in the Registration Accept and in the N2
message that carries the Registration Accept. -/
structure PartialNssaiDelivery where
  /-- In the Registration Accept, each S-NSSAI with its TAI list. -/
  inRegistrationAccept : List RegPartialSnssai
  /-- In the N2 message, without the TAI lists. -/
  inN2Message : List RegSnssai
  deriving DecidableEq, Repr

/-- The AMF may include the Partially Allowed NSSAI, for a UE that indicated support for
partial slice support in a Registration Area. -/
@[req "REQ-23502-4.2.2.2.2-094"]
def amfMayIncludePartiallyAllowedNssai (includes : Bool) (req : RegRequest)
    (partly : List RegPartialSnssai) : PartialNssaiDelivery :=
  let sent := amfPartialAllowedNssai req (if includes then partly else [])
  ⟨sent.1, sent.2⟩

/-- The AMF may include LADN Information per DNN and S-NSSAI, only for a UE that indicated
support of LADN per DNN and S-NSSAI; the other LADN Information does not depend on this
choice. -/
@[req "REQ-23502-4.2.2.2.2-113"]
def amfMayIncludePerSliceLadn (perSlice : Bool) (cfg : RegAmfConfig) (req : RegRequest)
    (area : Option RegistrationArea) : List RegLadnInfo :=
  if perSlice then amfSelectLadnInfo cfg req area
  else (amfSelectLadnInfo cfg req area).filter fun l => l.snssai.isNone

/-- MBSR indication without MBSR operation in the subscription: where the PLMN allows the
MBSR to be registered (`allowMbsrFallback`) the AMF accepts and provides the MBSR
authorization information, otherwise it rejects. -/
@[req "REQ-23502-4.2.2.2.2-146"]
theorem amfMbsrWithoutSubscription (cfg : RegAmfConfig) (s : RegAmfState)
    (n2 : RegN2Params) (req : RegRequest) (sub : RegSubscriptionData)
    (hi : n2.mbsrIndication = true) (hs : sub.mbsrOperationAllowed = false) :
    (cfg.allowMbsrFallback = true →
      amfCheckMbsrReject cfg n2 sub = false ∧
        (amfBuildAccept cfg s n2 req sub).2.mbsrAuthorized = some false) ∧
    (cfg.allowMbsrFallback = false → amfCheckMbsrReject cfg n2 sub = true) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · simp [amfCheckMbsrReject, h]
  · simp [amfBuildAccept, hi, hs]
  · simp [amfCheckMbsrReject, hi, hs, h]

/-! ## Deregistration (clauses 4.2.2.3.1 and 4.2.2.3.3) -/

/-- The network may initiate a deregistration when the registered PLMN of the UE is not
allowed to operate at its present location. -/
@[req "REQ-23502-4.2.2.3.1-001"]
def amfInitiatesLocationDereg (plmnAllowedHere initiates : Bool) :
    Option NetworkDeregTrigger :=
  if !plmnAllowedHere && initiates then some .plmnNotAllowedInLocation else none

/-- The AMF may explicitly deregister a CM-CONNECTED UE by sending a Deregistration Request
with the Deregistration type, the Access Type and the rejected S-NSSAIs with their causes. -/
@[req "REQ-23502-4.2.2.3.3-003"]
def amfMayExplicitlyDeregister (cm : DualCmState) (explicit : Bool)
    (deregType : NetworkDeregType) (target : AccessTarget) (rejected : List (Nat × Nat))
    (cause : Option NetworkDeregCause) (waitRange : Option Nat) : Option ProtocolMsg :=
  if explicit && hasConnectedTarget cm target then
    some (.networkDeregRequest deregType target rejected cause waitRange)
  else none

/-- The Deregistration Request to a connected UE that was registered for Disaster Roaming,
once the disaster condition no longer applies, carries the cause "PLMN not allowed" and the
disaster return wait range. -/
@[req "REQ-23502-4.2.2.3.3-007"]
theorem networkDereg_disaster_request (s : AmfState) (waitRange : Nat)
    (deregType : NetworkDeregType) (target : AccessTarget) (fromUdm : Bool)
    (he : hasEmergencySession s.sessions = false)
    (hc : hasConnectedTarget s.cm target = true) :
    ProtocolMsg.networkDeregRequest deregType target [] (some .plmnNotAllowed)
        (some waitRange) ∈
      (amfHandleNetworkDeregTrigger s (.disasterConditionEnded waitRange) deregType target
        fromUdm).2 := by
  simp [amfHandleNetworkDeregTrigger, he, hc, networkDeregCauseForTrigger]

/-! ## Service Request (clause 4.2.3.2) -/

/-- A Service Request to establish another NAS signalling connection, received while the old
one is still maintained. -/
structure SecondNasConnection where
  /-- The Service Request. -/
  request : SrMsg
  /-- The NG-RAN node of the new connection. -/
  newNgRan : Nat
  /-- The NG-RAN node of the old connection, which may be the same node. -/
  oldNgRan : Nat
  deriving DecidableEq, Repr

/-- The AMF may receive a Service Request via a new NG-RAN while it still maintains an old
NAS signalling connection for the UE via an old NG-RAN. -/
@[req "REQ-23502-4.2.3.2-042"]
def amfSecondNasConnection (maintainedOldRan : Option Nat) (newRan : Nat) (m : SrMsg) :
    Option SecondNasConnection :=
  maintainedOldRan.map fun old => ⟨m, newRan, old⟩

/-- Before steering the UE from 5GC the AMF should take into account the Preferred and
Supported Network Behaviour and the availability of EPC to the UE. `weigh` is the AMF's
policy on them; its result is what the steering decision of the Service Request reads. -/
@[req "REQ-23502-4.2.3.2-009"]
def steeringPermittedWeighed (a : AmfCtx)
    (weigh : Option RegNetworkBehaviour → RegNetworkBehaviour → Bool → Bool)
    (preferred : Option RegNetworkBehaviour) (supported : RegNetworkBehaviour) : Bool :=
  steeringPermitted { a with behaviourAllowsEpc := weigh preferred supported a.epcAvailable }

/-- For a Service Request due to user data whose user plane activation failed for some
session, the network may take further actions, which the clause does not name. -/
@[req "REQ-23502-4.2.3.2-011"]
def furtherActionsAfterFailedActivation {α : Type} (m : SrMsg) (activated : List PduSession)
    (chosen : List α) : List α :=
  if (failedActivations m activated).isEmpty then [] else chosen

end FiveGLean.TS23502
