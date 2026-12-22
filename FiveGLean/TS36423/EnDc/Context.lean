/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36423.EnDc.Types

/-!
# What the en-gNB stores in the UE context (TS 36.423 clauses 8.7.4 and 8.7.6)

The `SGNB ADDITION REQUEST` and `SGNB MODIFICATION REQUEST` messages carry information
elements that the en-gNB stores, replaces or uses. Those that are stored follow one of two
rules: `newer` (a received value replaces the previous one, an absent IE keeps it) and
`stored` (the same, only when the feature is supported, "shall, if supported").
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.TS33501 (AlgId)

/-- Optional features of an en-gNB, for the "shall, if supported" statements. -/
inductive Feature where
  | expectedUeBehaviour
  | handoverRestriction
  | coordinationAssistance
  | maskedImeisv
  | sgnbUeId
  | traceActivation
  | managementMdt
  | ueContextReference
  | fastMcgRecovery
  | radioCapabilityId
  | iab
  | sourceDlForwardingIp
  | scgInformation
  | ueHistoryFromUe
  | pscellChangeHistory
  | conditionalHandover
  | cpac
  | directForwarding
  | scgActivation
  | pdcpSnLength
  | headerCompressionHint
  | contextKept
  | snStatus
  deriving DecidableEq, Repr

/-- The information elements of the addition and modification requests that the en-gNB keeps
or acts on, all optional. -/
structure ContextIes where
  servingPlmn : Option Nat := none
  subscriberProfileId : Option Nat := none
  additionalRrmPolicyIndex : Option Nat := none
  expectedUeBehaviour : Option Nat := none
  handoverRestrictionList : Option Nat := none
  ueAmbr : Option Nat := none
  ulCoordination : Option Nat := none
  dlCoordination : Option Nat := none
  coordinationAssistance : Option Nat := none
  maskedImeisv : Option Nat := none
  traceActivation : Option Nat := none
  mdtConfigurationNr : Option Nat := none
  managementMdtAllowed : Option Bool := none
  managementMdtPlmnList : Option Nat := none
  ueContextReference : Option Nat := none
  radioCapabilityId : Option Nat := none
  iabNodeIndication : Option Bool := none
  iabAuthorized : Option Bool := none
  ueHistory : Option Nat := none
  sourceDlForwardingIp : Option Nat := none
  ulPdcpSnLength : Option Nat := none
  dlPdcpSnLength : Option Nat := none
  desiredActivityNotificationLevel : Option Nat := none
  securityKey : Option Nat := none
  /-- `Pscell Change History` set to "reporting full history". -/
  reportFullPscellHistory : Option Bool := none
  /-- `CHO Information SN Addition` / `SN Modification` with the source eNB IDs. -/
  choInformation : Option Nat := none
  estimatedArrivalProbability : Option Nat := none
  /-- `Conditional PSCell Addition Information Request`. -/
  cpacRequest : Option Nat := none
  deriving DecidableEq, Repr

/-- The en-gNB UE context. -/
structure SnContext where
  ies : ContextIes := {}
  /-- Selected ciphering and integrity algorithms. -/
  ciphering : Option AlgId := none
  integrity : Option AlgId := none
  /-- The `SgNB UE X2AP ID` of the request (TS 37.340). -/
  sgnbUeId : Option Nat := none
  deriving DecidableEq, Repr

/-- A received value replaces the previous one; an absent IE keeps it. -/
def newer {α : Type} (new old : Option α) : Option α := new.or old

/-- `newer` for an IE that is stored only if the feature is supported. -/
def stored {α : Type} (supported : Bool) (new old : Option α) : Option α :=
  if supported then new.or old else old

theorem newer_present {α : Type} (v : α) (old : Option α) : newer (some v) old = some v := rfl

theorem newer_absent {α : Type} (old : Option α) : newer none old = old := rfl

theorem stored_supported {α : Type} (v : α) (old : Option α) :
    stored true (some v) old = some v := rfl

theorem stored_absent {α : Type} (s : Bool) (old : Option α) : stored s none old = old := by
  cases s <;> rfl

theorem stored_unsupported {α : Type} (new old : Option α) : stored false new old = old := rfl

variable (sup : Feature → Bool) (new old : ContextIes)

/-- The UL and DL coordination information stay valid until a new update for the same UE. -/
@[req "REQ-36423-8.7.4.2-007" "REQ-36423-8.7.4.2-008" "REQ-36423-8.7.6.2-022"
  "REQ-36423-8.7.6.2-023"]
def coordinationValue : Option Nat × Option Nat :=
  (newer new.ulCoordination old.ulCoordination, newer new.dlCoordination old.dlCoordination)

/-- Coordination assistance information, used if supported. -/
@[req "REQ-36423-8.7.4.2-009" "REQ-36423-8.7.6.2-024"]
def coordinationAssistanceValue : Option Nat :=
  stored (sup .coordinationAssistance) new.coordinationAssistance old.coordinationAssistance

/-- Serving PLMN, SPID and additional RRM policy index, which the en-gNB may use for RRM. -/
@[req "REQ-36423-8.7.4.2-003" "REQ-36423-8.7.4.2-011" "REQ-36423-8.7.4.2-012"
  "REQ-36423-8.7.6.2-015"]
def rrmInformation : Option Nat × Option Nat × Option Nat :=
  (newer new.servingPlmn old.servingPlmn,
    newer new.subscriberProfileId old.subscriberProfileId,
    newer new.additionalRrmPolicyIndex old.additionalRrmPolicyIndex)

/-- The expected UE behaviour and the masked IMEISV, kept if supported. -/
@[req "REQ-36423-8.7.4.2-004" "REQ-36423-8.7.4.2-014"]
def ueCharacteristics : Option Nat × Option Nat :=
  (stored (sup .expectedUeBehaviour) new.expectedUeBehaviour old.expectedUeBehaviour,
    stored (sup .maskedImeisv) new.maskedImeisv old.maskedImeisv)

/-- The handover restriction list is stored, and a new one replaces the previous one. -/
@[req "REQ-36423-8.7.4.2-005" "REQ-36423-8.7.6.2-016"]
def restrictionValue : Option Nat :=
  stored (sup .handoverRestriction) new.handoverRestrictionList old.handoverRestrictionList

/-- A new SgNB UE aggregate maximum bit rate replaces the previous one. -/
@[req "REQ-36423-8.7.6.2-017" "REQ-36423-8.7.6.2-018" "REQ-36423-8.7.6.2-019"]
def ambrValue : Option Nat := newer new.ueAmbr old.ueAmbr

/-- Management based MDT permissions, stored if supported. -/
@[req "REQ-36423-8.7.4.2-046"]
def managementMdtValue : Option Bool × Option Nat :=
  (stored (sup .managementMdt) new.managementMdtAllowed old.managementMdtAllowed,
    stored (sup .managementMdt) new.managementMdtPlmnList old.managementMdtPlmnList)

/-- The trace activation and its MDT configuration, initiated if supported. -/
@[req "REQ-36423-8.7.4.2-044" "REQ-36423-8.7.4.2-045"]
def traceValue : Option Nat × Option Nat :=
  (stored (sup .traceActivation) new.traceActivation old.traceActivation,
    stored (sup .traceActivation) new.mdtConfigurationNr old.mdtConfigurationNr)

/-- The UE context reference at the source NG-RAN node and the UE radio capability ID,
stored if supported. -/
@[req "REQ-36423-8.7.4.2-048" "REQ-36423-8.7.4.2-050"]
def ueReferences : Option Nat × Option Nat :=
  (stored (sup .ueContextReference) new.ueContextReference old.ueContextReference,
    stored (sup .radioCapabilityId) new.radioCapabilityId old.radioCapabilityId)

/-- IAB node indication and IAB authorization, stored if supported. -/
@[req "REQ-36423-8.7.4.2-051" "REQ-36423-8.7.4.2-052" "REQ-36423-8.7.6.2-071"
  "REQ-36423-8.7.6.2-072"]
def iabValue : Option Bool × Option Bool :=
  (stored (sup .iab) new.iabNodeIndication old.iabNodeIndication,
    stored (sup .iab) new.iabAuthorized old.iabAuthorized)

/-- UE history information from the UE, stored if supported. -/
@[req "REQ-36423-8.7.4.2-063" "REQ-36423-8.7.6.2-078"]
def ueHistoryValue : Option Nat := stored (sup .ueHistoryFromUe) new.ueHistory old.ueHistory

/-- The source DL forwarding IP address, used for the access control list if supported. -/
@[req "REQ-36423-8.7.4.2-060" "REQ-36423-8.7.6.2-087"]
def aclValue : Option Nat :=
  stored (sup .sourceDlForwardingIp) new.sourceDlForwardingIp old.sourceDlForwardingIp

/-- UL and DL PDCP SN lengths of MN terminated bearers, stored if supported. -/
@[req "REQ-36423-8.7.4.2-039" "REQ-36423-8.7.6.2-061"]
def snLengthValue : Option Nat × Option Nat :=
  (stored (sup .pdcpSnLength) new.ulPdcpSnLength old.ulPdcpSnLength,
    stored (sup .pdcpSnLength) new.dlPdcpSnLength old.dlPdcpSnLength)

/-- The desired activity notification level decides which activity notifications follow;
a modification may stop or change them. -/
@[req "REQ-36423-8.7.4.2-075" "REQ-36423-8.7.6.2-092"]
def activityLevelValue : Option Nat :=
  newer new.desiredActivityNotificationLevel old.desiredActivityNotificationLevel

/-- Request to report every PSCell change with the latest SCG UE history information. -/
@[req "REQ-36423-8.7.4.2-064"]
def fullHistoryValue : Option Bool :=
  stored (sup .pscellChangeHistory) new.reportFullPscellHistory old.reportFullPscellHistory

/-- Conditional handover information (the SgNB addition or modification is part of a
conditional handover), considered if supported. -/
@[req "REQ-36423-8.7.4.2-065" "REQ-36423-8.7.4.2-066" "REQ-36423-8.7.4.2-067"
  "REQ-36423-8.7.6.2-079"]
def choValue : Option Nat × Option Nat :=
  (stored (sup .conditionalHandover) new.choInformation old.choInformation,
    stored (sup .conditionalHandover) new.estimatedArrivalProbability
      old.estimatedArrivalProbability)

/-- A CPAC request (or its update), considered if supported. -/
@[req "REQ-36423-8.7.4.2-068" "REQ-36423-8.7.4.2-071" "REQ-36423-8.7.6.2-083"
  "REQ-36423-8.7.6.2-086"]
def cpacValue : Option Nat := stored (sup .cpac) new.cpacRequest old.cpacRequest

/-- The stored IEs after reception of a request. -/
def storeIes (sup : Feature → Bool) (new old : ContextIes) : ContextIes :=
  { old with
    servingPlmn := (rrmInformation new old).1
    subscriberProfileId := (rrmInformation new old).2.1
    additionalRrmPolicyIndex := (rrmInformation new old).2.2
    expectedUeBehaviour := (ueCharacteristics sup new old).1
    maskedImeisv := (ueCharacteristics sup new old).2
    handoverRestrictionList := restrictionValue sup new old
    ueAmbr := ambrValue new old
    ulCoordination := (coordinationValue new old).1
    dlCoordination := (coordinationValue new old).2
    coordinationAssistance := coordinationAssistanceValue sup new old
    managementMdtAllowed := (managementMdtValue sup new old).1
    managementMdtPlmnList := (managementMdtValue sup new old).2
    traceActivation := (traceValue sup new old).1
    mdtConfigurationNr := (traceValue sup new old).2
    ueContextReference := (ueReferences sup new old).1
    radioCapabilityId := (ueReferences sup new old).2
    iabNodeIndication := (iabValue sup new old).1
    iabAuthorized := (iabValue sup new old).2
    ueHistory := ueHistoryValue sup new old
    sourceDlForwardingIp := aclValue sup new old
    ulPdcpSnLength := (snLengthValue sup new old).1
    dlPdcpSnLength := (snLengthValue sup new old).2
    desiredActivityNotificationLevel := activityLevelValue new old
    securityKey := newer new.securityKey old.securityKey
    reportFullPscellHistory := fullHistoryValue sup new old
    choInformation := (choValue sup new old).1
    estimatedArrivalProbability := (choValue sup new old).2
    cpacRequest := cpacValue sup new old }

/-- The SPID and the additional RRM policy index of a modification request are kept for
RRM. -/
@[req "REQ-36423-8.7.6.2-045" "REQ-36423-8.7.6.2-046"]
theorem storeIes_rrm (sup : Feature → Bool) (new old : ContextIes) :
    (storeIes sup new old).subscriberProfileId =
        newer new.subscriberProfileId old.subscriberProfileId ∧
      (storeIes sup new old).additionalRrmPolicyIndex =
        newer new.additionalRrmPolicyIndex old.additionalRrmPolicyIndex :=
  ⟨rfl, rfl⟩

/-- An estimated arrival probability of a conditional handover modification is kept if
supported. -/
@[req "REQ-36423-8.7.6.2-080"]
theorem storeIes_arrival (sup : Feature → Bool) (new old : ContextIes) (v : Nat)
    (hs : sup .conditionalHandover = true) (h : new.estimatedArrivalProbability = some v) :
    (storeIes sup new old).estimatedArrivalProbability = some v := by
  simp [storeIes, choValue, hs, h, stored]

/-- A request without any of these IEs leaves the context as it was. -/
theorem storeIes_empty (sup : Feature → Bool) (old : ContextIes) : storeIes sup {} old = old := by
  cases old
  simp [storeIes, rrmInformation, ueCharacteristics, restrictionValue, ambrValue,
    coordinationValue, coordinationAssistanceValue, managementMdtValue, traceValue, ueReferences,
    iabValue, ueHistoryValue, aclValue, snLengthValue, activityLevelValue, fullHistoryValue,
    choValue, cpacValue, newer, stored]

/-- A received security key is always the one applied. -/
theorem storeIes_key (sup : Feature → Bool) (new old : ContextIes) (k : Nat)
    (h : new.securityKey = some k) : (storeIes sup new old).securityKey = some k := by
  simp [storeIes, h, newer]

/-- A new aggregate maximum bit rate replaces the previous one. -/
theorem storeIes_ambr (sup : Feature → Bool) (new old : ContextIes) (v : Nat)
    (h : new.ueAmbr = some v) : (storeIes sup new old).ueAmbr = some v := by
  simp [storeIes, ambrValue, h, newer]

/-- A new handover restriction list replaces the previous one when the feature is
supported. -/
theorem storeIes_restriction (sup : Feature → Bool) (new old : ContextIes) (v : Nat)
    (hs : sup .handoverRestriction = true) (h : new.handoverRestrictionList = some v) :
    (storeIes sup new old).handoverRestrictionList = some v := by
  simp [storeIes, restrictionValue, hs, h, stored]

end FiveGLean.TS36423.EnDc
