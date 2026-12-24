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

/-! ### Permissions of TRACKING AREA UPDATE ACCEPT -/

/-- T3448 may be offered when control plane congestion control is active and the UE supports the
timer. -/
@[req "REQ-24301-8.2.26.21-001"]
def tauMayIncludeT3448 (c : Accept) : Bool := c.cpCongestionActive && c.ueSupportsT3448

/-- T3447 may be offered when the UE indicated service gap control in the request and the EMM
context holds a service gap time. -/
@[req "REQ-24301-8.2.26.23-001" "REQ-24301-8.2.26.23-002" "REQ-24301-8.2.26.23-003"]
def tauMayIncludeT3447 (c : Accept) : Bool := c.ueSupportsServiceGap && c.hasServiceGapTime

/-- A capability identity may be assigned in WB-S1 mode with RACS on both sides. -/
@[req "REQ-24301-8.2.26.25-001"]
def tauMayIncludeCapabilityId (c : Accept) : Bool :=
  c.wbS1 && c.bothSupportRacs && c.assignsCapabilityId

/-- The deletion of the capability identities may be requested in WB-S1 mode with RACS on both
sides. -/
@[req "REQ-24301-8.2.26.26-001"]
def tauMayIncludeCapabilityIdDeletion (c : Accept) : Bool :=
  c.wbS1 && c.bothSupportRacs && c.deletesCapabilityIds

/-- The additional update result may tell how a combined update succeeded, or a normal update
requested for CIoT optimizations that succeeded for EPS services and "SMS only". -/
@[req "REQ-24301-8.2.26.14-001" "REQ-24301-8.2.26.14-002" "REQ-24301-8.2.26.14-003"]
def tauMayIncludeUpdateResult (c : Accept) : Bool :=
  (c.combined && (c.successEpsAndNonEps || c.successSmsOnly)) ||
    (!c.combined && c.ciotRequested && c.successSmsOnly)

/-- The SMS services status may follow a normal update for EPS services and "SMS only" that
succeeded for EPS services only. -/
@[req "REQ-24301-8.2.26.19-001"]
def tauMayIncludeSmsStatus (c : Accept) : Bool :=
  !c.combined && c.smsOnlyRequested && c.successEpsOnly

/-- An allowed PLMN may assign a new list of PLMNs for disaster conditions. -/
@[req "REQ-24301-8.2.26.39-001"]
def tauMayIncludeDisasterList (c : Accept) : Bool := c.allowedPlmn && c.hasNewDisasterList

/-- A network that uses the back-off and service gap permissions. -/
def tauBackoff (c : Accept) : List NetIe :=
  ieIf (tauMayIncludeT3448 c) .t3448 ++ ieIf (tauMayIncludeT3447 c) .t3447

/-- A network that assigns and deletes capability identities as permitted. -/
def tauRacs (c : Accept) : List NetIe :=
  ieIf (tauMayIncludeCapabilityId c) .radioCapabilityId ++
  ieIf (tauMayIncludeCapabilityIdDeletion c) .radioCapabilityIdDeletion

/-- A network that reports the additional update result when permitted. -/
def tauUpdateResult (c : Accept) : List NetIe :=
  ieIf (tauMayIncludeUpdateResult c) .additionalUpdateResult

/-- A network that sends the SMS services status and the disaster PLMN list when permitted. -/
def tauOther (c : Accept) : List NetIe :=
  ieIf (tauMayIncludeSmsStatus c) .smsServicesStatus ++
  ieIf (tauMayIncludeDisasterList c) .disasterPlmnList

/-- A periodic update needs no T3412 value unless the extended value is sent. -/
theorem periodic_t3412_optional : (t3412Rule .periodic false).mandatory = false := rfl

end FiveGLean.TS24301.Messages
