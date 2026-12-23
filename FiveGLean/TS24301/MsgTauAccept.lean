/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.MsgAttachAccept

/-!
# TS 24.301 clause 8.2.26: conditional information elements of the tracking area update accept

The grant conditions shared with the attach accept are in `MsgAttachAccept.lean`.
-/

namespace FiveGLean.TS24301.Messages

open FiveGLean.Spec

/-- Conditional elements specific to the TRACKING AREA UPDATE ACCEPT. -/
inductive TauIe where
  | bearerContextStatus
  | emmCause
  deriving DecidableEq, Repr

/-! ## TRACKING AREA UPDATE ACCEPT (8.2.26) -/

/-- The kind of tracking area updating. -/
inductive TauKind where
  | normal
  | combined
  | periodic
  deriving DecidableEq, Repr

/-- The T3412 value: mandatory for normal and combined updating and when the extended value is
sent, optional for periodic updating. -/
structure T3412Rule where
  mandatory : Bool
  optional : Bool
  deriving DecidableEq, Repr

@[req "REQ-24301-8.2.26.2-001",
  req "REQ-24301-8.2.26.2-002"]
def t3412Rule (kind : TauKind) (extendedIncluded : Bool) : T3412Rule :=
  let required := kind != .periodic || extendedIncluded
  ⟨required, !required⟩

/-- Active EPS bearer contexts and the EMM cause of a combined update that only succeeded for
EPS services. -/
@[req "REQ-24301-8.2.26.5-001",
  req "REQ-24301-8.2.26.8-001"]
def tauStatus (c : Accept) (wantsBearerStatus : Bool) : List TauIe :=
  ieIf wantsBearerStatus .bearerContextStatus ++
  ieIf (c.combined && c.successEpsOnly) .emmCause

@[req "REQ-24301-8.2.26.16-001",
  req "REQ-24301-8.2.26.16-002",
  req "REQ-24301-8.2.26.16-003"]
def tauPsm (c : Accept) : List NetIe := ieIf (psmGranted c) .t3324

@[req "REQ-24301-8.2.26.17-001",
  req "REQ-24301-8.2.26.17-002",
  req "REQ-24301-8.2.26.17-003"]
def tauEdrx (c : Accept) : List NetIe := ieIf (edrxGranted c) .eDrx

@[req "REQ-24301-8.2.26.27-001",
  req "REQ-24301-8.2.26.27-002",
  req "REQ-24301-8.2.26.27-003",
  req "REQ-24301-8.2.26.27-004"]
def tauWus (c : Accept) : List NetIe := ieIf (wusGranted c) .wusAssistance

@[req "REQ-24301-8.2.26.28-001",
  req "REQ-24301-8.2.26.29-001"]
def tauPaging (c : Accept) : List NetIe :=
  ieIf c.ueIncludedNbDrx .nbDrx ++
  ieIf (c.supportsPagingCollisionControl && c.ueIncludedImsiOffset) .imsiOffset

@[req "REQ-24301-8.2.26.34-001",
  req "REQ-24301-8.2.26.36-001"]
def tauSatellite (c : Accept) : List NetIe :=
  ieIf c.needsUnavailabilityParameters .unavailability ++
  ieIf c.needsStoreAndForwardParameters .storeAndForward

@[req "REQ-24301-8.2.26.21-001",
  req "REQ-24301-8.2.26.23-001",
  req "REQ-24301-8.2.26.23-002",
  req "REQ-24301-8.2.26.23-003"]
def tauBackoff (c : Accept) : List NetIe :=
  ieIf (c.cpCongestionActive && c.ueSupportsT3448) .t3448 ++
  ieIf (c.ueSupportsServiceGap && c.hasServiceGapTime) .t3447

@[req "REQ-24301-8.2.26.25-001",
  req "REQ-24301-8.2.26.26-001"]
def tauRacs (c : Accept) : List NetIe :=
  ieIf (c.wbS1 && c.bothSupportRacs && c.assignsCapabilityId) .radioCapabilityId ++
  ieIf (c.wbS1 && c.bothSupportRacs && c.deletesCapabilityIds) .radioCapabilityIdDeletion

@[req "REQ-24301-8.2.26.14-001",
  req "REQ-24301-8.2.26.14-002",
  req "REQ-24301-8.2.26.14-003"]
def tauUpdateResult (c : Accept) : List NetIe :=
  ieIf ((c.combined && (c.successEpsAndNonEps || c.successSmsOnly)) ||
    (c.ciotRequested && c.successSmsOnly)) .additionalUpdateResult

@[req "REQ-24301-8.2.26.19-001",
  req "REQ-24301-8.2.26.39-001"]
def tauOther (c : Accept) : List NetIe :=
  ieIf (!c.combined && c.successEpsOnly) .smsServicesStatus ++
  ieIf (c.allowedPlmn && c.hasNewDisasterList) .disasterPlmnList

/-- A periodic update needs no T3412 value unless the extended value is sent. -/
theorem periodic_t3412_optional : (t3412Rule .periodic false).mandatory = false := rfl

end FiveGLean.TS24301.Messages
