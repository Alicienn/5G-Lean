/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Notify
import FiveGLean.TS29514.DataEnums

/-!
# TS 29.514: content of termination requests, event notifications and event subscriptions

Termination causes (4.2.5.3), PDU session events (4.2.5.22), user plane path changes (4.2.5.32 and
5.6.2.9), application detection subscriptions (4.2.6.9) and initial event subscriptions (4.2.6.3,
annexes B.8.2 and B.21).
-/

namespace FiveGLean.TS29514.EventContent

open FiveGLean.Spec FiveGLean.TS29514 FiveGLean.TS29514.Notify

/-! ## Termination causes -/

/-- What the PCF knows when an application session context stops being valid. -/
structure TerminationFacts where
  imsSbi : Bool := false
  vplmnErrorRep : Bool := false
  releasedUeAddrReport : Bool := false
  smfFailureDetection : Bool := false
  trafficCharChange : Bool := false
  /-- The PDU session release cause from the SMF is `PS_TO_CS_HO`. -/
  releaseCausePsToCs : Bool := false
  /-- All flows of the session failed with the code `PS_TO_CS_HAN`. -/
  allFlowsPsToCsHan : Bool := false
  overloaded : Bool := false
  qosFlowLimit : Bool := false
  sponsoredDisallowed : Bool := false
  qosUnsupportedInPlmn : Bool := false
  ueAddressReleased : Bool := false
  smfFailed : Bool := false
  ueLacksReflectiveQos : Bool := false
  deriving DecidableEq, Repr

/-- Whether a cause of clause 4.2.5.3 may be indicated. The two causes that only depend on the
SM policy association are decided by `Notify.terminationCause`. -/
@[req "REQ-29514-4.2.5.3-010" "REQ-29514-4.2.5.3-011" "REQ-29514-4.2.5.3-012"
  "REQ-29514-4.2.5.3-013"]
def causeApplies (f : TerminationFacts) : TerminationCause → Bool
  | .pduSessionTermination | .allSdfDeactivation => true
  | .psToCsHo => f.imsSbi && (f.releaseCausePsToCs || f.allFlowsPsToCsHan)
  | .insufficientServerResources => f.overloaded
  | .insufficientQosFlowResources => f.qosFlowLimit
  | .sponsoredDataDisallowed => f.sponsoredDisallowed
  | .requestQosNotSupportedInPlmn => f.vplmnErrorRep && f.qosUnsupportedInPlmn
  | .ueAddrRelease => f.releasedUeAddrReport && f.ueAddressReleased
  | .smfFailure => f.smfFailureDetection && f.smfFailed
  | .reflectiveQosNotSupported => f.trafficCharChange && f.ueLacksReflectiveQos

/-- The value of `termCause` on the wire. -/
def causeName : TerminationCause → String
  | .pduSessionTermination => "PDU_SESSION_TERMINATION"
  | .allSdfDeactivation => "ALL_SDF_DEACTIVATION"
  | .psToCsHo => "PS_TO_CS_HO"
  | .insufficientServerResources => "INSUFFICIENT_SERVER_RESOURCES"
  | .insufficientQosFlowResources => "INSUFFICIENT_QOS_FLOW_RESOURCES"
  | .sponsoredDataDisallowed => "SPONSORED_DATA_CONNECTIVITY_DISALLOWED"
  | .requestQosNotSupportedInPlmn => "REQUEST_QOS_NOT_SUPPORTED_IN_PLMN"
  | .ueAddrRelease => "UE_ADDR_RELEASE"
  | .smfFailure => "SMF_FAILURE"
  | .reflectiveQosNotSupported => "REFLECTIVE_QOS_NOT_SUPPORTED_IN_UE"

/-- Every name is a value of the `TerminationCause` data type. -/
theorem causeName_known (c : TerminationCause) : causeName c ∈ DataModel.terminationCauseValues := by
  cases c <;> decide

@[req "REQ-29514-4.2.5.3-014" "REQ-29514-4.2.5.3-015" "REQ-29514-4.2.5.3-016"]
theorem gated_causes (f : TerminationFacts) :
    (causeApplies f .sponsoredDataDisallowed = f.sponsoredDisallowed) ∧
      (f.vplmnErrorRep = false → causeApplies f .requestQosNotSupportedInPlmn = false) ∧
      (f.releasedUeAddrReport = false → causeApplies f .ueAddrRelease = false) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩ <;> simp [causeApplies, h]

@[req "REQ-29514-4.2.5.3-017" "REQ-29514-4.2.5.3-018"]
theorem smf_and_reflective_causes (f : TerminationFacts) :
    (causeApplies f .smfFailure = true ↔ f.smfFailureDetection = true ∧ f.smfFailed = true) ∧
      (causeApplies f .reflectiveQosNotSupported = true ↔
        f.trafficCharChange = true ∧ f.ueLacksReflectiveQos = true) := by
  simp [causeApplies]

/-! ## PDU session events -/

/-- Data of an established PDU session, each only when available. -/
structure SessionContext where
  dnn : Option String := none
  snssai : Option String := none
  gpsi : Option String := none
  deriving DecidableEq, Repr

/-- The body of a `PDU_SESSION_STATUS` notification. -/
structure PduSessionNotification where
  status : String
  context : Option SessionContext
  deriving DecidableEq, Repr

/-- The context of the session is reported at establishment only. -/
def pduSessionNotification (established : Bool) (c : SessionContext) :
    PduSessionNotification :=
  if established then ⟨"ESTABLISHED", some c⟩ else ⟨"TERMINATED", none⟩

@[req "REQ-29514-4.2.5.22-011" "REQ-29514-4.2.5.22-012"]
theorem status_and_context (e : Bool) (c : SessionContext) :
    (pduSessionNotification e c).status = (if e then "ESTABLISHED" else "TERMINATED") ∧
      (pduSessionNotification e c).context = (if e then some c else none) := by
  cases e <;> exact ⟨rfl, rfl⟩

/-! ## User plane path changes -/

/-- The `UP_PATH_CHANGE` entry of a notification. -/
structure UpPathNotification where
  event : String
  dnaiChgType : String
  sourceDnai : Option String
  targetDnai : Option String
  deriving DecidableEq, Repr

/-- The DNAIs are included only when the DNAI changed. -/
def upPathNotification (early changed : Bool) (source target : String) : UpPathNotification :=
  { event := "UP_PATH_CHANGE"
    dnaiChgType := if early then "EARLY" else "LATE"
    sourceDnai := if changed then some source else none
    targetDnai := if changed then some target else none }

@[req "REQ-29514-4.2.5.32-008" "REQ-29514-4.2.5.32-009" "REQ-29514-4.2.5.32-010"]
theorem up_path_content (e : Bool) (s t : String) :
    (upPathNotification e true s t).event = "UP_PATH_CHANGE" ∧
      (upPathNotification e true s t).dnaiChgType = (if e then "EARLY" else "LATE") ∧
      (upPathNotification e true s t).sourceDnai = some s ∧
      (upPathNotification e true s t).targetDnai = some t := by
  cases e <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `sourceDnai` and `targetDnai` are present exactly when the DNAI changed. -/
@[req "REQ-29514-5.6.2.9-047" "REQ-29514-5.6.2.9-048"]
theorem dnai_iff_changed (e c : Bool) (s t : String) :
    ((upPathNotification e c s t).sourceDnai.isSome = c) ∧
      ((upPathNotification e c s t).targetDnai.isSome = c) := by
  cases c <;> exact ⟨rfl, rfl⟩

/-! ## Subscriptions -/

/-- The part of `evSubsc` that matters for application detection. -/
structure Subscription where
  events : List String
  afAppIds : List String := []
  deriving DecidableEq, Repr

/-- The event of application start and stop. -/
def appDetectionEvent : String := "APP_DETECTION"

/-- Subscribing (POST) lists the event and the applications to detect. -/
@[req "REQ-29514-4.2.6.9-004" "REQ-29514-4.2.6.9-005"]
def subscribeDetection (apps : List String) : Subscription :=
  { events := [appDetectionEvent], afAppIds := apps }

/-- Modifying (PUT) keeps the other events and replaces the list of applications. -/
@[req "REQ-29514-4.2.6.9-006"]
def modifyDetection (s : Subscription) (apps : List String) : Subscription :=
  { events := appDetectionEvent :: s.events.filter (· != appDetectionEvent), afAppIds := apps }

/-- Removing (PUT) sends neither the event nor the applications. -/
@[req "REQ-29514-4.2.6.9-007"]
def removeDetection (s : Subscription) : Subscription :=
  { events := s.events.filter (· != appDetectionEvent), afAppIds := [] }

theorem removed_detection (s : Subscription) :
    appDetectionEvent ∉ (removeDetection s).events ∧ (removeDetection s).afAppIds = [] := by
  simp [removeDetection]

theorem modified_keeps_other_events (s : Subscription) (apps : List String) (e : String)
    (h : e ≠ appDetectionEvent) : e ∈ (modifyDetection s apps).events ↔ e ∈ s.events := by
  simp [modifyDetection, h]

/-- An event subscription without service information carries the events and the URI. -/
@[req "REQ-29514-4.2.6.3-021"]
def subscriptionEvents : R := shall "events" (H "evSubsc")
@[req "REQ-29514-4.2.6.3-022"]
def subscriptionNotifUri : R := shall "evSubsc.notifUri" (H "evSubsc")

/-- The P-CSCF request for network provided location information (annex B.8.2). -/
@[req "REQ-29514-B.8.2-013"]
def signallingFlowUsage : R := holds "flowUsage" ["AF_SIGNALLING"] (F "retrieveLocation")
@[req "REQ-29514-B.8.2-014"]
def locationEvent : R := holds "event" ["ANI_REPORT"] (F "retrieveLocation")
@[req "REQ-29514-B.8.2-015"]
def locationMethod : R := holds "notifMethod" ["ONE_TIME"] (F "retrieveLocation")
@[req "REQ-29514-B.8.2-016"]
def locationWanted : R := shall "reqAnis" (F "retrieveLocation")

/-- The subscription to user plane events at a change of satellite (annex B.21). -/
@[req "REQ-29514-B.21-004"]
def satelliteNotificationUri : R := shall "notificationUri" (F "ueSatUeActivated")
@[req "REQ-29514-B.21-005"]
def satelliteCorrelationId : R := shall "notifCorreId" (F "ueSatUeActivated")

end FiveGLean.TS29514.EventContent
