/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 8.2.1: conditional information elements of the attach accept

Each function returns the optional information elements that must or may be present for a given
situation of the MME. Sentences that only say what an element is for are not linked.
-/

namespace FiveGLean.TS24301.Messages

open FiveGLean.Spec

/-- `ie` is present exactly when the condition holds. -/
def ieIf {α : Type} (condition : Bool) (ie : α) : List α := if condition then [ie] else []

/-- Information elements whose presence is conditional in the network messages. -/
inductive NetIe where
  | emmCause
  | t3324
  | eDrx
  | wusAssistance
  | nbDrx
  | imsiOffset
  | unavailability
  | storeAndForward
  | t3448
  | t3447
  | radioCapabilityId
  | radioCapabilityIdDeletion
  | additionalUpdateResult
  | smsServicesStatus
  | disasterPlmnList
  deriving DecidableEq, Repr

/-- What the MME knows when it builds an ATTACH ACCEPT or a TRACKING AREA UPDATE ACCEPT. -/
structure Accept where
  combined : Bool := false
  nonEpsFailed : Bool := false
  successEpsAndNonEps : Bool := false
  successSmsOnly : Bool := false
  successEpsOnly : Bool := false
  ciotRequested : Bool := false
  emergency : Bool := false
  ueIncludedT3324 : Bool := false
  supportsPsm : Bool := false
  acceptsPsm : Bool := false
  ueIncludedEdrx : Bool := false
  supportsEdrx : Bool := false
  acceptsEdrx : Bool := false
  ueSupportsWus : Bool := false
  mmeSupportsWus : Bool := false
  mmeAcceptsWus : Bool := false
  ueIncludedNbDrx : Bool := false
  supportsPagingCollisionControl : Bool := false
  ueIncludedImsiOffset : Bool := false
  needsUnavailabilityParameters : Bool := false
  needsStoreAndForwardParameters : Bool := false
  cpCongestionActive : Bool := false
  ueSupportsT3448 : Bool := false
  ueSupportsServiceGap : Bool := false
  hasServiceGapTime : Bool := false
  wbS1 : Bool := false
  bothSupportRacs : Bool := false
  assignsCapabilityId : Bool := false
  deletesCapabilityIds : Bool := false
  allowedPlmn : Bool := false
  hasNewDisasterList : Bool := false
  deriving Repr

/-- PSM is granted only when asked for, supported and accepted. -/
def psmGranted (c : Accept) : Bool := c.ueIncludedT3324 && c.supportsPsm && c.acceptsPsm

/-- eDRX is granted only when asked for, supported and accepted. -/
def edrxGranted (c : Accept) : Bool := c.ueIncludedEdrx && c.supportsEdrx && c.acceptsEdrx

/-- WUS assistance: supported by both sides, accepted, and not for emergency services. -/
def wusGranted (c : Accept) : Bool :=
  c.ueSupportsWus && c.mmeSupportsWus && c.mmeAcceptsWus && !c.emergency

/-! ## ATTACH ACCEPT (8.2.1) -/

/-- The EMM cause reports a failed non-EPS attach in a combined attach. -/
@[req "REQ-24301-8.2.1.5-001"]
def attachCause (c : Accept) : List NetIe := ieIf (c.combined && c.nonEpsFailed) .emmCause

/-- The network shall include T3324 and eDRX parameters when granted. -/
@[req "REQ-24301-8.2.1.13-001",
  req "REQ-24301-8.2.1.13-002",
  req "REQ-24301-8.2.1.13-003"]
def attachPsm (c : Accept) : List NetIe := ieIf (psmGranted c) .t3324

@[req "REQ-24301-8.2.1.14-001",
  req "REQ-24301-8.2.1.14-002",
  req "REQ-24301-8.2.1.14-003"]
def attachEdrx (c : Accept) : List NetIe := ieIf (edrxGranted c) .eDrx

@[req "REQ-24301-8.2.1.24-001",
  req "REQ-24301-8.2.1.24-002",
  req "REQ-24301-8.2.1.24-003",
  req "REQ-24301-8.2.1.24-004"]
def attachWus (c : Accept) : List NetIe := ieIf (wusGranted c) .wusAssistance

/-- Negotiated NB-S1 DRX and IMSI offset follow the request. -/
@[req "REQ-24301-8.2.1.25-001",
  req "REQ-24301-8.2.1.26-001"]
def attachPaging (c : Accept) : List NetIe :=
  ieIf c.ueIncludedNbDrx .nbDrx ++
  ieIf (c.supportsPagingCollisionControl && c.ueIncludedImsiOffset) .imsiOffset

/-- Parameters the network needs to provide. -/
@[req "REQ-24301-8.2.1.29-001",
  req "REQ-24301-8.2.1.31-001"]
def attachSatellite (c : Accept) : List NetIe :=
  ieIf c.needsUnavailabilityParameters .unavailability ++
  ieIf c.needsStoreAndForwardParameters .storeAndForward

/-- Back-off and service gap timers that may be offered. -/
@[req "REQ-24301-8.2.1.18-001",
  req "REQ-24301-8.2.1.20-001",
  req "REQ-24301-8.2.1.20-002",
  req "REQ-24301-8.2.1.20-003"]
def attachBackoff (c : Accept) : List NetIe :=
  ieIf (c.cpCongestionActive && c.ueSupportsT3448) .t3448 ++
  ieIf (c.ueSupportsServiceGap && c.hasServiceGapTime) .t3447

/-- UE radio capability ID assignment and deletion, in WB-S1 mode with RACS on both sides. -/
@[req "REQ-24301-8.2.1.22-001",
  req "REQ-24301-8.2.1.23-001"]
def attachRacs (c : Accept) : List NetIe :=
  ieIf (c.wbS1 && c.bothSupportRacs && c.assignsCapabilityId) .radioCapabilityId ++
  ieIf (c.wbS1 && c.bothSupportRacs && c.deletesCapabilityIds) .radioCapabilityIdDeletion

/-- The additional update result tells how a combined or CIoT attach succeeded. -/
@[req "REQ-24301-8.2.1.11-001",
  req "REQ-24301-8.2.1.11-002",
  req "REQ-24301-8.2.1.11-003"]
def attachUpdateResult (c : Accept) : List NetIe :=
  ieIf ((c.combined && (c.successEpsAndNonEps || c.successSmsOnly)) ||
    (c.ciotRequested && c.successSmsOnly)) .additionalUpdateResult

/-- SMS services status after a normal attach that only succeeded for EPS services, and the
disaster PLMN list from an allowed PLMN. -/
@[req "REQ-24301-8.2.1.16-001",
  req "REQ-24301-8.2.1.34-001"]
def attachOther (c : Accept) : List NetIe :=
  ieIf (!c.combined && c.successEpsOnly) .smsServicesStatus ++
  ieIf (c.allowedPlmn && c.hasNewDisasterList) .disasterPlmnList

/-! ## Absent information elements -/

/-- A received feature support value; `s1uData` is not covered by the all-zero rule. -/
structure FeatureSupport where
  others : Nat
  s1uData : Option Bool
  deriving DecidableEq, Repr

/-- An absent feature support IE reads as all zero, except for S1-U data, and an absent
policies IE reads as all zero. -/
@[req "REQ-24301-8.2.1.10-002",
  req "REQ-24301-8.2.26.13-002"]
def featureSupport (ie : Option FeatureSupport) : FeatureSupport := ie.getD ⟨0, none⟩

@[req "REQ-24301-8.2.1.17-001",
  req "REQ-24301-8.2.26.20-001"]
def networkPolicies (ie : Option Nat) : Nat := ie.getD 0

/-- An absent T3423 value means the default. -/
@[req "REQ-24301-8.2.1.7-002",
  req "REQ-24301-8.2.26.10-002"]
def t3423Value (ie : Option Nat) (defaultValue : Nat) : Nat := ie.getD defaultValue

end FiveGLean.TS24301.Messages
