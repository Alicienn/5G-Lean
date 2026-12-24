/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Registration

/-!
# TS 23.502 clause 4.2.2.2.2: further rules of the general registration

Rules whose sentence names one network function and one condition, stated for that function
with that condition: what the new AMF sends to the old AMF, what the UDM and the PCF
provide, what the UE does with what it receives, and what reaches the NG-RAN at the end of
a run.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Context transfer and analytics -/

/-- The new AMF asks the old AMF for the UE context, sending the complete Registration
Request and the Access Type, when the request carries a 5G-GUTI, the AMF has changed and no
UDSF is deployed. -/
@[req "REQ-23502-4.2.2.2.2-045"]
def newAmfContextTransferRequest (req : RegRequest) (access : Access)
    (amfChanged udsfDeployed : Bool) : Option (RegRequest × Access) :=
  match req.ueId with
  | .nativeGuti _ => if amfChanged && !udsfDeployed then some (req, access) else none
  | _ => none

/-- Analytics subscriptions taken over by the new AMF, and what is left at the old one. -/
@[req "REQ-23502-4.2.2.2.2-059"]
def analyticsHandover (old : RegOldAmfState) (takeOver : Bool) (unneededIds : List Nat) :
    List Nat × RegOldAmfState :=
  (if takeOver then old.analyticsSubIds else [],
    oldAmfUpdateAnalytics old takeOver unneededIds)

/-! ## UDM and PCF -/

/-- The AMF subscribes to the changes of the data once the UDM has answered the retrieval;
the UDM may then subscribe to the UDR (second component). -/
def udmSdmSubscribe (s : RegUdmState) (amfId : Nat) (responseReceived udmSubscribesUdr : Bool) :
    RegUdmState × Bool :=
  if responseReceived then
    ({ s with subscribedAmfs := amfId :: s.subscribedAmfs.filter (· != amfId) }, udmSubscribesUdr)
  else (s, false)

/-- After a successful response the AMF subscribes to the changes with Nudm_SDM_Subscribe, and
the UDM may then subscribe to the UDR: operation and SUPI of the second subscription. -/
@[req "REQ-23502-4.2.2.2.2-067"]
def udmSdmSubscribeWithUdr (s : RegUdmState) (amfId supi : Nat)
    (responseReceived udmSubscribesUdr : Bool) : RegUdmState × Option (String × Nat) :=
  let r := udmSdmSubscribe s amfId responseReceived udmSubscribesUdr
  (r.1, if r.2 then some ("Nudr_DM_Subscribe", supi) else none)

/-- The indication of Disaster Roaming service an AMF may give the UDM, only for a Disaster
Roaming Registration. -/
def amfDisasterIndToUdm (req : RegRequest) (provide : Bool) : Bool :=
  req.regType.isDisaster && provide

/-- The indication of Disaster Roaming service that the UDM receives for a UE. -/
structure RegUdmDisasterIndication where
  supi : Nat
  deriving DecidableEq, Repr

/-- For a Disaster Roaming Registration the AMF may give the UDM the indication of Disaster
Roaming service. -/
@[req "REQ-23502-4.2.2.2.2-073"]
def amfDisasterIndicationForUdm (req : RegRequest) (supi : Nat) (provide : Bool) :
    Option RegUdmDisasterIndication :=
  if amfDisasterIndToUdm req provide then some { supi := supi } else none

/-- A Slice Usage Policy the UDM may provide: only for a subscribed S-NSSAI that is subject
to usage control and dedicated to a single AF. -/
@[req "REQ-23502-4.2.2.2.2-070"]
def udmSliceUsagePolicy (subscribed : List RegSnssai)
    (usageControlled dedicatedToSingleAf : RegSnssai → Bool)
    (candidates : List RegSliceUsagePolicy) : List RegSliceUsagePolicy :=
  candidates.filter fun p =>
    subscribed.contains p.snssai && usageControlled p.snssai && dedicatedToSingleAf p.snssai

/-- The (V-)PCF and H-PCF of the UE: newly selected when the AMF decides to perform
discovery and selection, the H-PCF only in roaming; otherwise the old ones. -/
@[req "REQ-23502-4.2.2.2.2-088"]
def amfSelectPcfs (discover roaming : Bool) (oldPcf : Nat) (oldHPcf : Option Nat)
    (selectedPcf : Nat) (selectedHPcf : Option Nat) : Nat × Option Nat :=
  if discover then (selectedPcf, if roaming then selectedHPcf else none) else (oldPcf, oldHPcf)

/-- The updated Mobility Restrictions the PCF provides to the AMF, after the AMF asked for
an adjustment or the PCF changed them itself. -/
@[req "REQ-23502-4.2.2.2.2-089"]
def pcfRestrictionUpdate (amfNotified pcfChanged : Bool) (updated : Nat) : Option Nat :=
  if amfNotified || pcfChanged then some updated else none

/-- Slice Usage Policies the PCF may provide, for subscribed S-NSSAIs subject to usage
control. -/
@[req "REQ-23502-4.2.2.2.2-090"]
def pcfSliceUsagePolicy (subscribed : List RegSnssai) (usageControlled : RegSnssai → Bool)
    (candidates : List RegSliceUsagePolicy) : List RegSliceUsagePolicy :=
  candidates.filter fun p => subscribed.contains p.snssai && usageControlled p.snssai

/-- The Homogeneous Support of IMS Voice over PS Sessions indication the AMF sends to the
UDM, once it has evaluated the support and needs to update it. -/
def amfHomogeneousImsVoiceUpdate (evaluated needsUpdate value : Bool) : Option Bool :=
  if evaluated && needsUpdate then some value else none

/-- Nudm_UECM_Update from the AMF to the UDM with the Homogeneous Support of IMS Voice over PS
Sessions indication. -/
structure RegImsVoiceUecmUpdate where
  udm : Nat
  supi : Nat
  operation : String
  homogeneousImsVoice : Bool
  deriving DecidableEq, Repr

/-- The AMF sends the UDM the Homogeneous Support of IMS Voice over PS Sessions indication, once
it has evaluated the support and needs to update it. -/
@[req "REQ-23502-4.2.2.2.2-160"]
def amfImsVoiceUecmUpdate (evaluated needsUpdate value : Bool) (udm supi : Nat) :
    Option RegImsVoiceUecmUpdate :=
  (amfHomogeneousImsVoiceUpdate evaluated needsUpdate value).map fun v =>
    { udm := udm, supi := supi, operation := "Nudm_UECM_Update", homogeneousImsVoice := v }

/-! ## AMF decisions -/

/-- An AMF that verified the location of a UE using NR satellite access rejects it where the
PLMN is not allowed to operate. -/
def amfSatelliteLocationRejects (nrSatelliteAccess plmnAllowedAtLocation : Bool) : Bool :=
  nrSatelliteAccess && !plmnAllowedAtLocation

/-- For NR satellite access the AMF may verify the UE location and determine whether the PLMN
is allowed to operate there. `none`: no determination was made. -/
@[req "REQ-23502-4.2.2.2.2-042"]
def amfDeterminePlmnAtLocation (nrSatelliteAccess verifies : Bool) (ueLocation : Nat)
    (plmnMayOperateAt : Nat → Bool) : Option Bool :=
  if nrSatelliteAccess && verifies then some (plmnMayOperateAt ueLocation) else none

/-- An Emergency Registration goes on whatever the UDM answered. -/
@[req "REQ-23502-4.2.2.2.2-082"]
def amfContinuesAfterUdm (regType : RegType) (udmSucceeded : Bool) : Bool :=
  udmSucceeded || regType == .emergency

/-- When the AMF decides to steer the UE to EPS, it does so by rejecting the request. -/
@[req "REQ-23502-4.2.2.2.2-128"]
theorem amfRejectReason_steersToEps (cfg : RegAmfConfig) (s : RegAmfState) (n2 : RegN2Params)
    (req : RegRequest) (sub : RegSubscriptionData) (hb : req.preferredNetworkBehaviour = none)
    (hsteer : cfg.steerToEps = true) (hepc : cfg.epcAvailable = true) :
    amfRejectReason cfg s n2 req sub = some (.steeringToEps, [], false) := by
  unfold amfRejectReason
  simp [hb, amfCheckSteerToEps, hsteer, hepc]

/-- With MICO accepted and mobile terminated data or signalling pending, the Extended
Connected Time is given to the RAN and the N2 connection is kept at least that long (second
component). -/
@[req "REQ-23502-4.2.2.2.2-130"]
def amfMicoConnectionHold (micoAccepted mtPending : Bool) (extendedTime : Nat) :
    Option Nat × Nat :=
  if micoAccepted && mtPending then (some extendedTime, extendedTime) else (none, 0)

/-- MBSR indication without MBSR operation in the subscription: the AMF either accepts and
gives the authorization information (first component) or, where the PLMN does not allow
registration, rejects (second component). -/
@[req "REQ-23502-4.2.2.2.2-146"]
def amfMbsrOutcome (mbsrIndication subscriptionAllows plmnAllowsRegistration : Bool) :
    Option Bool × Bool :=
  if mbsrIndication && !subscriptionAllows then
    if plmnAllowsRegistration then (some false, false) else (none, true)
  else (if mbsrIndication then some true else none, false)

/-- The RRC Inactive Assistance Information as the AMF sends it to NG-RAN. -/
structure AmfRrcInactiveAssistance where
  info : TS23501.RrcInactiveAssistance
  ueSupportsPagingCauseForVoice : Bool
  deriving DecidableEq, Repr

/-- If the Multi-USIM UE and the network support the Paging Cause Indication for Voice Service,
the AMF includes in the RRC Inactive Assistance Information sent to NG-RAN that the UE supports
it, so that NG-RAN can apply it to RAN based paging. -/
@[req "REQ-23502-4.2.2.2.2-159"]
def amfRrcInactiveAssistance (info : TS23501.RrcInactiveAssistance)
    (multiUsim ueSupports networkSupports : Bool) : AmfRrcInactiveAssistance :=
  ⟨info, multiUsim && ueSupports && networkSupports⟩

/-! ## The UE on receiving the Registration Accept -/

/-- The PLMNs the UE holds a slicing configuration for after the accept: all are erased on a
subscription change, and the current one is configured from what was received. -/
@[req "REQ-23502-4.2.2.2.2-120"]
def ueSlicingConfigAfterAccept (s : RegUeState) (currentPlmn : Nat) (acc : RegAccept) :
    List Nat :=
  let kept := (ueApplySlicingAndCapUpdates s acc).1
  if acc.configuredNssai.isEmpty then kept
  else currentPlmn :: kept.filter (· != currentPlmn)

/-- Whether the UE uses Enhanced Coverage after the accept: the stored value of Enhanced
Coverage Restricted decides. -/
@[req "REQ-23502-4.2.2.2.2-125"]
def ueUsesEnhancedCoverage (s : RegUeState) (acc : RegAccept) : Bool :=
  (ueApplyRegAccept s acc).enhancedCoverageRestricted != some true

/-- The UE once the registration connection is released: with a stored Service Gap Time the
Service Gap timer starts, unless paging initiated the connection or it was a mobility or
periodic update without Follow-on Request and Uplink data status. -/
@[req "REQ-23502-4.2.2.2.2-131"]
def ueReleaseAfterRegistration (s : RegUeState) (acc : RegAccept)
    (initiatedByPaging updateWithoutUplink : Bool) : RegUeState :=
  let s' := ueApplyRegAccept s acc
  { s' with
    serviceGapTimerRunning := s'.serviceGapTimerRunning ||
      (s'.serviceGapTime.isSome && !initiatedByPaging && !updateWithoutUplink) }

/-! ## What reaches the NG-RAN -/

/-- An accepted run sets up the UE context in the NG-RAN with the indications of the AMF
decision and of the subscription. -/
theorem runGeneralRegistration_accept_ran (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData)
    (sys sys' : RegSystemState) (acc : RegAccept)
    (h : runGeneralRegistration cfg inp tais cell sub sys = (sys', .accept acc)) :
    sys'.ran = ranApplyContextSetup sys.ran cfg.epsFallbackSupported
      sub.iabOperationAllowed sub.mbsrOperationAllowed sub.ncrOperationAllowed := by
  unfold runGeneralRegistration at h
  generalize hb : ueBuildRegRequest sys.ue inp = b at h
  obtain ⟨an, req⟩ := b
  dsimp only at h
  generalize hr : regAmfStep cfg sys.amf (ranBuildN2Params an tais cell) req sub = r at h
  obtain ⟨amf', out⟩ := r
  cases out with
  | accept a =>
    dsimp only at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    rfl
  | reject rej => exact absurd (Prod.mk.inj h).2 (by simp)

/-- An AMF that supports EPS fallback sends the "Redirection for EPS fallback for voice is
possible" indication towards the NG-RAN. -/
@[req "REQ-23502-4.2.2.2.2-057"]
theorem runGeneralRegistration_epsFallback (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData)
    (sys sys' : RegSystemState) (acc : RegAccept) (hsup : cfg.epsFallbackSupported = true)
    (h : runGeneralRegistration cfg inp tais cell sub sys = (sys', .accept acc)) :
    sys'.ran.epsFallbackPossible = some true := by
  rw [runGeneralRegistration_accept_ran cfg inp tais cell sub sys sys' acc h, hsup]
  rfl

/-- The AMF sets up the UE context in the NG-RAN with the IAB-node and MBSR authorization
of the subscription. -/
@[req "REQ-23502-4.2.2.2.2-069"]
theorem runGeneralRegistration_authorizations (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData)
    (sys sys' : RegSystemState) (acc : RegAccept)
    (h : runGeneralRegistration cfg inp tais cell sub sys = (sys', .accept acc)) :
    sys'.ran.hasSecurityContext = true ∧ sys'.ran.iabAuthorized = sub.iabOperationAllowed ∧
      sys'.ran.mbsrAuthorized = sub.mbsrOperationAllowed := by
  rw [runGeneralRegistration_accept_ran cfg inp tais cell sub sys sys' acc h]
  exact ⟨rfl, rfl, rfl⟩

/-- The AMF sets up the UE context in the NG-RAN with the NCR-MT authorization of the
subscription. -/
@[req "REQ-23502-4.2.2.2.2-072"]
theorem runGeneralRegistration_ncrAuthorization (cfg : RegAmfConfig) (inp : RegUeBuildInput)
    (tais : List TrackingArea) (cell : Nat) (sub : RegSubscriptionData)
    (sys sys' : RegSystemState) (acc : RegAccept)
    (h : runGeneralRegistration cfg inp tais cell sub sys = (sys', .accept acc)) :
    sys'.ran.hasSecurityContext = true ∧ sys'.ran.ncrMtAuthorized = sub.ncrOperationAllowed := by
  rw [runGeneralRegistration_accept_ran cfg inp tais cell sub sys sys' acc h]
  exact ⟨rfl, rfl⟩

end FiveGLean.TS23502
