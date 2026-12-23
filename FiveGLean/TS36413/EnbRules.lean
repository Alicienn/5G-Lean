/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Store

/-!
# What the eNB keeps from the messages of the MME

One `Rule` per IE of each message of clause 8 that the eNB stores or uses (the use itself is
defined by the specification the sentence refers to: TS 23.401, TS 36.300, TS 33.401, ...).
-/

namespace FiveGLean.TS36413

/-! ## INITIAL CONTEXT SETUP REQUEST (clause 8.3.1.2) -/

namespace Ics

@[req "REQ-36413-8.3.1.2-019"] def maskedImeisv : Rule := .ifSup .maskedImeisv
@[req "REQ-36413-8.3.1.2-020"] def expectedUeBehaviour : Rule := .ifSup .expectedUeBehaviour
@[req "REQ-36413-8.3.1.2-031" "REQ-36413-8.3.1.2-032"] def traceActivation : Rule := .ifSup .traceActivation
@[req "REQ-36413-8.3.1.2-036"] def registeredLai : Rule := .keep .registeredLai
@[req "REQ-36413-8.3.1.2-038"] def gummei : Rule := .ifSup .gummei
@[req "REQ-36413-8.3.1.2-039"] def mmeUeS1apId2 : Rule := .ifSup .mmeUeS1apId2
@[req "REQ-36413-8.3.1.2-040"] def mdtAllowed : Rule := .ifSup .managementBasedMdtAllowed
@[req "REQ-36413-8.3.1.2-041"] def upCiot : Rule := .ifSup .ueUserPlaneCiotSupport
@[req "REQ-36413-8.3.1.2-042"] def enhancedCoverage : Rule := .keep .enhancedCoverageRestricted
@[req "REQ-36413-8.3.1.2-043"] def ceModeB : Rule :=
  { ie := .ceModeBRestricted, cond := .enhancedCoverageNotRestricted }
@[req "REQ-36413-8.3.1.2-044"] def nrUeSecurityCapabilities : Rule := .ifSup .nrUeSecurityCapabilities
@[req "REQ-36413-8.3.1.2-045"] def aerialUe : Rule := .ifSup .aerialUeSubscription
@[req "REQ-36413-8.3.1.2-046"] def pendingData : Rule := .keep .pendingDataIndication
@[req "REQ-36413-8.3.1.2-047"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.3.1.2-048"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.3.1.2-049"] def coarseUeLocation : Rule := .keep .coarseUeLocation
@[req "REQ-36413-8.3.1.2-050"] def timeReference : Rule := .ifSup .timeReferenceDistribution
/-- The Handover Restriction List may restrict roaming and access. -/
@[req "REQ-36413-8.3.1.2-010"] def handoverRestriction : Rule := .keep .handoverRestrictionList
/-- The Subscriber Profile ID for RAT/Frequency priority. -/
@[req "REQ-36413-8.3.1.2-013"] def subscriberProfile : Rule := .keep .subscriberProfileId

/-! The "eNB shall store" list of the same clause. -/

def radioCapability : Rule := .keep .ueRadioCapability
def additionalRrmPolicy : Rule := .ifSup .additionalRrmPolicyIndex
def srvccPossible : Rule := .keep .srvccOperationPossible
def ueSecurityCapabilities : Rule := .keep .ueSecurityCapabilities
def securityKey : Rule := .keep .securityContext
def csgMembership : Rule := .ifSup .csgMembershipStatus
def mdtPlmnList : Rule := .ifSup .managementBasedMdtPlmnList
def proSe : Rule := .ifSup .proSeAuthorized
def v2x : Rule := .ifSup .v2xServicesAuthorized
def sidelinkAmbr : Rule := .ifSup .ueSidelinkAmbr
def iabAuthorized : Rule := .ifSup .iabAuthorized
def nrV2x : Rule := .ifSup .nrV2xServicesAuthorized
def nrSidelinkAmbr : Rule := .ifSup .nrUeSidelinkAmbr
def pc5Qos : Rule := .ifSup .pc5QosParameters

/-- The rules of the INITIAL CONTEXT SETUP REQUEST. -/
def rules : List Rule :=
  [maskedImeisv, expectedUeBehaviour, traceActivation, registeredLai, gummei, mmeUeS1apId2,
    mdtAllowed, upCiot, enhancedCoverage, ceModeB, nrUeSecurityCapabilities, aerialUe,
    pendingData, subscriptionDifferentiation, radioCapabilityId, coarseUeLocation, timeReference,
    handoverRestriction, subscriberProfile, radioCapability, additionalRrmPolicy, srvccPossible,
    ueSecurityCapabilities, securityKey, csgMembership, mdtPlmnList, proSe, v2x, sidelinkAmbr,
    iabAuthorized, nrV2x, nrSidelinkAmbr, pc5Qos]

end Ics

/-! ## HANDOVER REQUEST (clause 8.4.2.2), including the source to target container -/

namespace HoReq

@[req "REQ-36413-8.4.2.2-001" "REQ-36413-8.4.2.2-002"] def handoverRestriction : Rule := .keep .handoverRestrictionList
@[req "REQ-36413-8.4.2.2-006"] def ueSecurityCapabilities : Rule := .keep .ueSecurityCapabilities
@[req "REQ-36413-8.4.2.2-007"] def srvccPossible : Rule := .keep .srvccOperationPossible
@[req "REQ-36413-8.4.2.2-008"] def securityContext : Rule := .keep .securityContext
@[req "REQ-36413-8.4.2.2-009" "REQ-36413-8.4.2.2-010"] def traceActivation : Rule := .ifSup .traceActivation
@[req "REQ-36413-8.4.2.2-018"] def subscriberProfile : Rule := .keep .subscriberProfileId
@[req "REQ-36413-8.4.2.2-019" "REQ-36413-8.4.2.2-052"] def additionalRrmPolicy : Rule := .ifSup .additionalRrmPolicyIndex
@[req "REQ-36413-8.4.2.2-020"] def ueHistory : Rule := .ifSup .ueHistoryInformation
@[req "REQ-36413-8.4.2.2-022"] def mobilityInformation : Rule := .ifSup .mobilityInformation
@[req "REQ-36413-8.4.2.2-023"] def emergencyIndicator : Rule := .ifSup .emergencyIndicator
@[req "REQ-36413-8.4.2.2-024"] def expectedUeBehaviour : Rule := .ifSup .expectedUeBehaviour
@[req "REQ-36413-8.4.2.2-035" "REQ-36413-8.4.2.2-036"] def gummei : Rule := .keep .gummei
@[req "REQ-36413-8.4.2.2-037"] def mmeUeS1apId2 : Rule := .keep .mmeUeS1apId2
@[req "REQ-36413-8.4.2.2-038"] def mdtAllowed : Rule := .ifSup .managementBasedMdtAllowed
@[req "REQ-36413-8.4.2.2-039"] def maskedImeisv : Rule := .ifSup .maskedImeisv
@[req "REQ-36413-8.4.2.2-042"] def upCiot : Rule := .ifSup .ueUserPlaneCiotSupport
@[req "REQ-36413-8.4.2.2-041"] def proSe : Rule := .ifSup .proSeAuthorized
@[req "REQ-36413-8.4.2.2-044"] def v2x : Rule := .ifSup .v2xServicesAuthorized
@[req "REQ-36413-8.4.2.2-045"] def sidelinkAmbr : Rule := .ifSup .ueSidelinkAmbr
@[req "REQ-36413-8.4.2.2-046"] def enhancedCoverage : Rule := .keep .enhancedCoverageRestricted
@[req "REQ-36413-8.4.2.2-047"] def ceModeB : Rule :=
  { ie := .ceModeBRestricted, cond := .enhancedCoverageNotRestricted }
@[req "REQ-36413-8.4.2.2-048"] def nrUeSecurityCapabilities : Rule := .ifSup .nrUeSecurityCapabilities
@[req "REQ-36413-8.4.2.2-049"] def aerialUe : Rule := .ifSup .aerialUeSubscription
@[req "REQ-36413-8.4.2.2-050"] def pendingData : Rule := .keep .pendingDataIndication
@[req "REQ-36413-8.4.2.2-051"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.4.2.2-054"] def iabAuthorized : Rule := .ifSup .iabAuthorized
@[req "REQ-36413-8.4.2.2-055"] def nrV2x : Rule := .ifSup .nrV2xServicesAuthorized
@[req "REQ-36413-8.4.2.2-056"] def nrSidelinkAmbr : Rule := .ifSup .nrUeSidelinkAmbr
@[req "REQ-36413-8.4.2.2-057"] def pc5Qos : Rule := .ifSup .pc5QosParameters
@[req "REQ-36413-8.4.2.2-058" "REQ-36413-8.4.2.2-059" "REQ-36413-8.4.2.2-060"] def interSystemMeasurement : Rule := .ifSup .interSystemMeasurementConfig
@[req "REQ-36413-8.4.2.2-064"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.4.2.2-067"] def imsVoiceFallback : Rule := .ifSup .imsVoiceEpsFallback
@[req "REQ-36413-8.4.2.2-070"] def ueContextReference : Rule := .keep .ueContextReferenceAtSource
@[req "REQ-36413-8.4.2.2-071" "REQ-36413-8.4.2.2-073"] def sourceAddress : Rule := .ifSup .sourceTransportLayerAddress
@[req "REQ-36413-8.4.2.2-074"] def sourceSnId : Rule := .ifSup .sourceSnId
@[req "REQ-36413-8.4.2.2-076"] def directForwarding : Rule := .keep .directForwardingPath
@[req "REQ-36413-8.4.2.2-078"] def timeReference : Rule := .ifSup .timeReferenceDistribution
@[req "REQ-36413-8.4.2.2-021"] def ueHistoryFromUe : Rule :=
  { ie := .ueHistoryInformation, target := .mobilityInformation, cond := .ifSupported }

/-- The rules of the HANDOVER REQUEST (`ueHistoryFromUe` shares the history slot). -/
def rules : List Rule :=
  [handoverRestriction, ueSecurityCapabilities, srvccPossible, securityContext,
    traceActivation, subscriberProfile, additionalRrmPolicy, ueHistory, mobilityInformation,
    emergencyIndicator, expectedUeBehaviour, gummei, mmeUeS1apId2, mdtAllowed, maskedImeisv,
    upCiot, proSe, v2x, sidelinkAmbr, enhancedCoverage, ceModeB, nrUeSecurityCapabilities,
    aerialUe, pendingData, subscriptionDifferentiation, iabAuthorized, nrV2x, nrSidelinkAmbr,
    pc5Qos, interSystemMeasurement, radioCapabilityId, imsVoiceFallback, ueContextReference,
    sourceAddress, sourceSnId, directForwarding, timeReference]

end HoReq

/-! ## DOWNLINK NAS TRANSPORT (clause 8.6.2.2) -/

namespace DlNas

@[req "REQ-36413-8.6.2.2-003" "REQ-36413-8.6.2.2-004"] def handoverRestriction : Rule := .keep .handoverRestrictionList
@[req "REQ-36413-8.6.2.2-009"] def subscriberProfile : Rule := .ifSup .subscriberProfileId
@[req "REQ-36413-8.6.2.2-010"] def additionalRrmPolicy : Rule := .ifSup .additionalRrmPolicyIndex
@[req "REQ-36413-8.6.2.2-011"] def srvccPossible : Rule := .keep .srvccOperationPossible
@[req "REQ-36413-8.6.2.2-012"] def radioCapability : Rule := .keep .ueRadioCapability
@[req "REQ-36413-8.6.2.2-013"] def enhancedCoverage : Rule := .keep .enhancedCoverageRestricted
@[req "REQ-36413-8.6.2.2-014"] def ceModeB : Rule :=
  { ie := .ceModeBRestricted, cond := .enhancedCoverageNotRestricted }
@[req "REQ-36413-8.6.2.2-015"] def nrUeSecurityCapabilities : Rule := .ifSup .nrUeSecurityCapabilities
@[req "REQ-36413-8.6.2.2-016"] def endIndication : Rule := .keep .endIndication
@[req "REQ-36413-8.6.2.2-017"] def pendingData : Rule := .keep .pendingDataIndication
@[req "REQ-36413-8.6.2.2-018"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.6.2.2-019"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.6.2.2-020"] def maskedImeisv : Rule := .ifSup .maskedImeisv
@[req "REQ-36413-8.6.2.2-021"] def coarseUeLocation : Rule := .keep .coarseUeLocation
@[req "REQ-36413-8.6.2.2-022"] def deliveryAckRequest : Rule := .keep .dlNasPduDeliveryAckRequest
@[req "REQ-36413-8.6.2.2-023"] def capabilityInfoRequest : Rule := .keep .ueCapabilityInfoRequest

/-- The rules of the DOWNLINK NAS TRANSPORT. -/
def rules : List Rule :=
  [handoverRestriction, subscriberProfile, additionalRrmPolicy, srvccPossible, radioCapability,
    enhancedCoverage, ceModeB, nrUeSecurityCapabilities, endIndication, pendingData,
    subscriptionDifferentiation, radioCapabilityId, maskedImeisv, coarseUeLocation,
    deliveryAckRequest, capabilityInfoRequest]

end DlNas

/-! ## CONNECTION ESTABLISHMENT INDICATION (clause 8.3.9.2) -/

namespace ConnEst

@[req "REQ-36413-8.3.9.2-002"] def radioCapability : Rule := .keep .ueRadioCapability
@[req "REQ-36413-8.3.9.2-003"] def enhancedCoverage : Rule := .keep .enhancedCoverageRestricted
@[req "REQ-36413-8.3.9.2-004"] def dlCpSecurity : Rule := .keep .dlCpSecurityInformation
@[req "REQ-36413-8.3.9.2-005"] def ceModeB : Rule :=
  { ie := .ceModeBRestricted, cond := .enhancedCoverageNotRestricted }
@[req "REQ-36413-8.3.9.2-006"] def endIndication : Rule := .keep .endIndication
@[req "REQ-36413-8.3.9.2-007"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.3.9.2-008"] def ueLevelQos : Rule := .ifSup .ueLevelQos
@[req "REQ-36413-8.3.9.2-009"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.3.9.2-010"] def maskedImeisv : Rule := .ifSup .maskedImeisv
@[req "REQ-36413-8.3.9.2-011"] def coarseUeLocation : Rule := .keep .coarseUeLocation

/-- The rules of the CONNECTION ESTABLISHMENT INDICATION. -/
def rules : List Rule :=
  [radioCapability, enhancedCoverage, dlCpSecurity, ceModeB, endIndication,
    subscriptionDifferentiation, ueLevelQos, radioCapabilityId, maskedImeisv, coarseUeLocation]

end ConnEst

/-! ## UE INFORMATION TRANSFER (clause 8.3.11.2) -/

namespace UeInfo

@[req "REQ-36413-8.3.11.2-001"] def ueLevelQos : Rule := .keep .ueLevelQos
@[req "REQ-36413-8.3.11.2-002"] def radioCapability : Rule := .keep .ueRadioCapability
@[req "REQ-36413-8.3.11.2-003"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.3.11.2-004"] def pendingData : Rule := .keep .pendingDataIndication
@[req "REQ-36413-8.3.11.2-005"] def maskedImeisv : Rule := .ifSup .maskedImeisv

/-- The rules of the UE INFORMATION TRANSFER. -/
def rules : List Rule :=
  [ueLevelQos, radioCapability, subscriptionDifferentiation, pendingData, maskedImeisv]

end UeInfo

/-! ## UE CONTEXT MODIFICATION REQUEST (clause 8.3.4.2) -/

namespace CtxMod

@[req "REQ-36413-8.3.4.2-006" "REQ-36413-8.3.4.2-007" "REQ-36413-8.3.4.2-008"] def csgMembership : Rule := { ie := .csgMembershipStatus, cond := .hybridCell }
@[req "REQ-36413-8.3.4.2-014"] def registeredLai : Rule := .keep .registeredLai
@[req "REQ-36413-8.3.4.2-015"] def proSe : Rule := .ifSup .proSeAuthorized
@[req "REQ-36413-8.3.4.2-017"] def srvccPossible : Rule := .keep .srvccOperationPossible
/-- SRVCC Operation Not Possible removes the SRVCC Operation Possible information. -/
@[req "REQ-36413-8.3.4.2-018"] def srvccNotPossible : Rule :=
  { ie := .srvccOperationNotPossible, target := .srvccOperationPossible, cond := .ifSupported,
    action := .remove }
@[req "REQ-36413-8.3.4.2-019"] def v2x : Rule := .ifSup .v2xServicesAuthorized
@[req "REQ-36413-8.3.4.2-021" "REQ-36413-8.3.4.2-022" "REQ-36413-8.3.4.2-023"] def sidelinkAmbr : Rule := .ifSup .ueSidelinkAmbr
@[req "REQ-36413-8.3.4.2-024"] def aerialUe : Rule := .ifSup .aerialUeSubscription
@[req "REQ-36413-8.3.4.2-025"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.3.4.2-027"] def nrV2x : Rule := .ifSup .nrV2xServicesAuthorized
@[req "REQ-36413-8.3.4.2-029" "REQ-36413-8.3.4.2-030" "REQ-36413-8.3.4.2-031"] def nrSidelinkAmbr : Rule := .ifSup .nrUeSidelinkAmbr
@[req "REQ-36413-8.3.4.2-032"] def pc5Qos : Rule := .ifSup .pc5QosParameters
@[req "REQ-36413-8.3.4.2-033"] def timeReference : Rule := .ifSup .timeReferenceDistribution

/-! The "eNB shall store" list of the same clause. -/

def securityKey : Rule := .keep .securityContext
def ueSecurityCapabilities : Rule := .keep .ueSecurityCapabilities
def nrUeSecurityCapabilities : Rule := .ifSup .nrUeSecurityCapabilities
def subscriberProfile : Rule := .keep .subscriberProfileId
def additionalRrmPolicy : Rule := .ifSup .additionalRrmPolicyIndex
def iabAuthorized : Rule := .ifSup .iabAuthorized

/-- The rules of the UE CONTEXT MODIFICATION REQUEST. `srvccPossible` and `srvccNotPossible`
write the same slot: a message carries at most one of the two IEs. -/
def rules : List Rule :=
  [csgMembership, registeredLai, proSe, srvccPossible, srvccNotPossible, v2x, sidelinkAmbr,
    aerialUe, radioCapabilityId, nrV2x, nrSidelinkAmbr, pc5Qos, timeReference, securityKey,
    ueSecurityCapabilities, nrUeSecurityCapabilities, subscriberProfile, additionalRrmPolicy,
    iabAuthorized]

end CtxMod

/-! ## PATH SWITCH REQUEST ACKNOWLEDGE (clause 8.4.4.2) -/

namespace PathAck

@[req "REQ-36413-8.4.4.2-011"] def securityContext : Rule := .keep .securityContext
@[req "REQ-36413-8.4.4.2-019"] def mmeUeS1apId2 : Rule := .keep .mmeUeS1apId2
@[req "REQ-36413-8.4.4.2-022"] def proSe : Rule := .ifSup .proSeAuthorized
@[req "REQ-36413-8.4.4.2-024"] def upCiot : Rule := .ifSup .ueUserPlaneCiotSupport
@[req "REQ-36413-8.4.4.2-025"] def v2x : Rule := .ifSup .v2xServicesAuthorized
@[req "REQ-36413-8.4.4.2-027" "REQ-36413-8.4.4.2-028" "REQ-36413-8.4.4.2-029"] def sidelinkAmbr : Rule := .ifSup .ueSidelinkAmbr
@[req "REQ-36413-8.4.4.2-030"] def enhancedCoverage : Rule := .keep .enhancedCoverageRestricted
@[req "REQ-36413-8.4.4.2-031"] def ceModeB : Rule :=
  { ie := .ceModeBRestricted, cond := .enhancedCoverageNotRestricted }
@[req "REQ-36413-8.4.4.2-034"] def nrUeSecurityCapabilities : Rule := .ifSup .nrUeSecurityCapabilities
@[req "REQ-36413-8.4.4.2-035"] def ueSecurityCapabilities : Rule := .ifSup .ueSecurityCapabilities
@[req "REQ-36413-8.4.4.2-036"] def aerialUe : Rule := .ifSup .aerialUeSubscription
@[req "REQ-36413-8.4.4.2-037"] def pendingData : Rule := .keep .pendingDataIndication
@[req "REQ-36413-8.4.4.2-038"] def subscriptionDifferentiation : Rule := .ifSup .subscriptionDifferentiation
@[req "REQ-36413-8.4.4.2-039"] def handoverRestriction : Rule := .ifSup .handoverRestrictionList
@[req "REQ-36413-8.4.4.2-042" "REQ-36413-8.4.4.2-043"] def additionalRrmPolicy : Rule := .ifSup .additionalRrmPolicyIndex
@[req "REQ-36413-8.4.4.2-044"] def radioCapabilityId : Rule := .ifSup .ueRadioCapabilityId
@[req "REQ-36413-8.4.4.2-046"] def nrV2x : Rule := .ifSup .nrV2xServicesAuthorized
@[req "REQ-36413-8.4.4.2-048" "REQ-36413-8.4.4.2-049" "REQ-36413-8.4.4.2-050"] def nrSidelinkAmbr : Rule := .ifSup .nrUeSidelinkAmbr
@[req "REQ-36413-8.4.4.2-051"] def pc5Qos : Rule := .ifSup .pc5QosParameters
@[req "REQ-36413-8.4.4.2-054"] def timeReference : Rule := .ifSup .timeReferenceDistribution

/-- The rules of the PATH SWITCH REQUEST ACKNOWLEDGE. -/
def rules : List Rule :=
  [securityContext, mmeUeS1apId2, proSe, upCiot, v2x, sidelinkAmbr, enhancedCoverage, ceModeB,
    nrUeSecurityCapabilities, ueSecurityCapabilities, aerialUe, pendingData,
    subscriptionDifferentiation, handoverRestriction, additionalRrmPolicy, radioCapabilityId,
    nrV2x, nrSidelinkAmbr, pc5Qos, timeReference]

end PathAck

/-! ## Every rule list writes each slot once -/

theorem ics_slots : (Ics.rules.map (·.target)).Nodup := by decide
theorem connEst_slots : (ConnEst.rules.map (·.target)).Nodup := by decide
theorem ueInfo_slots : (UeInfo.rules.map (·.target)).Nodup := by decide
theorem dlNas_slots : (DlNas.rules.map (·.target)).Nodup := by decide
theorem pathAck_slots : (PathAck.rules.map (·.target)).Nodup := by decide

/-- A CE-Mode-B restriction is not stored while enhanced coverage is restricted, either in the
message or in the context (clauses 8.3.1.2, 8.4.2.2, 8.4.4.2). -/
theorem ceModeB_not_stored (env : Env) (m : Received) (s : Store)
    (h : m.get .enhancedCoverageRestricted = some 1 ∨ s .enhancedCoverageRestricted = some 1) :
    applyRules env [Ics.ceModeB] m s = s := by
  simp only [applyRules, List.foldl_cons, List.foldl_nil, Rule.apply]
  split
  · rfl
  · have : Ics.ceModeB.cond.holds env m s Ics.ceModeB.ie = false := by
      rcases h with h | h <;> simp [Ics.ceModeB, Condition.holds, h]
    simp [this]

/-- A rule that is not supported changes nothing. -/
theorem ifSup_unsupported (env : Env) (m : Received) (s : Store) (k : Info)
    (h : env.supported k = false) : applyRules env [Rule.ifSup k] m s = s := by
  simp only [applyRules, List.foldl_cons, List.foldl_nil, Rule.apply]
  split
  · rfl
  · simp [Condition.holds, h]

end FiveGLean.TS36413
