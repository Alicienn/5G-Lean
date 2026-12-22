/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29522.Basic

/-!
# TS 29.522: behaviour of the NEF stated in clause 5 outside the tables

Applicability of the TS 29.122 framework, NEF-only features, notifications, fetch answers,
analytics request checks and the format of the AKMA Key Identifier.
-/

namespace FiveGLean.TS29522

open FiveGLean.Spec

/-! ## Framework taken over from TS 29.122 -/

/-- HTTP usage, content type and URI structure of TS 29.122. -/
@[req "REQ-29522-5.2-001"]
def refUsage : List Reference := [⟨"29122", "5.2.2"⟩, ⟨"29122", "5.2.3"⟩, ⟨"29122", "5.2.4"⟩]

/-- Notification, errors, feature negotiation and custom headers of TS 29.122. -/
@[req "REQ-29522-5.2-002"]
def refProcedures : List Reference :=
  [⟨"29122", "5.2.5"⟩, ⟨"29122", "5.2.6"⟩, ⟨"29122", "5.2.7"⟩, ⟨"29122", "5.2.8"⟩]

/-- OpenAPI conventions of TS 29.122. -/
@[req "REQ-29522-5.2-003"]
def refOpenApi : List Reference := [⟨"29122", "5.2.9"⟩]

/-- Network function exposing a feature of TS 29.122. -/
inductive Exposer where
  | scef
  | nef
  deriving Repr, DecidableEq

/-- 5G-only features of the TS 29.122 APIs, per clause of that specification. -/
@[req "REQ-29522-5.3-001" "REQ-29522-5.3-002" "REQ-29522-5.3-003" "REQ-29522-5.3-004"]
def nefOnlyFeaturesA : List (String × List String) :=
  [("5.4.4", ["LocBdt_5G", "Group_Id", "BdtNotification_5G", "AspId_5G", "Energy"]),
   ("5.11.4", ["FailureLocation_5G"]),
   ("5.3.4", ["Number_of_UEs_in_an_area_notification_5G", "Downlink_data_delivery_status_5G",
     "Availability_after_DDN_failure_notification_enhancement", "eLCS", "eLCS_en", "NSAC",
     "MULTIQOS", "EDGEAPP", "UEId_retrieval", "Loss_of_connectivity_notification_5G", "GMEC",
     "enNB1_5G", "AppDetection_5G", "eNSAC", "Ranging_SL", "DataTransfer", "Energy", "RVAS_5G",
     "UAV", "EnPduSesRatType", "UEId_retrieval_Ext1"]),
   ("5.10.4", ["ExpectedUMT_5G", "ExpectedUmtTime_5G", "ScheduledCommType_5G", "UEId_retrieval",
     "ExpectedUmtTime_Add", "AppExpUeBehaviour", "ConfAccuLevels", "UEId_retrieval_Ext1"])]

/-- 5G-only features, continued. -/
@[req "REQ-29522-5.3-005" "REQ-29522-5.3-006" "REQ-29522-5.3-007" "REQ-29522-5.3-008"]
def nefOnlyFeaturesB : List (String × List String) :=
  [("5.5.4", ["EthChgParty_5G", "MacAddressRange_5G", "ToSTC_5G"]),
   ("5.14.4", ["EthAsSessionQoS_5G", "QoSMonitoring_5G", "PacketDelayFailureReport",
     "MacAddressRange_5G", "AlternativeQoS_5G", "TSC_5G", "DisableUENotification_5G",
     "ExposureToEAS", "AltQosWithIndParams_5G", "EnEthAsSessionQoS_5G", "enNB_5G",
     "AltQoSProfilesSupportReport", "ExtQoS_5G", "EnTSCAC", "L4S", "MultiMedia", "PowerSaving",
     "EnQoSMon", "PDUSetHandling", "RTLatency", "ToSTC_5G", "QoSTiming_5G", "ListUE_5G", "GMEC",
     "QoSMonCapRepo", "MpxMedia", "N6DelayMeasurement", "TrafficCharChange", "HeaderHandling",
     "OnPathN6MediaInfo", "RateLimitReport", " ExtQoSR19", "AcceptableQosDetails", "EnQoSMon_v2",
     "SmallBurstSizes"]),
   ("5.13.4", ["NpExpiry_5G", "UEId_retrieval", "UEId_retrieval_Ext1"]),
   ("5.12.4", ["ECR_WB_5G"])]

/-- Whether a function may support a feature: the 5G-only ones are reserved to the NEF. -/
def maySupport (who : Exposer) (feature : String) : Bool :=
  who == .nef || !(nefOnlyFeaturesA ++ nefOnlyFeaturesB).any fun c => c.2.contains feature

/-- The NEF may support every listed feature. -/
theorem nef_maySupport (f : String) : maySupport .nef f = true := rfl

example : maySupport .scef "Energy" = false := by decide

/-! ## Notifications -/

/-- Events that make the NEF, or the AF, send an HTTP POST. -/
inductive Event where
  | upPathManagement
  | upPathAckByAf
  | payloadHeaderHandling
  | analyticsInfo
  | serviceParameterNotice
  | ueLocationUpdate
  | amPolicyEvent
  | vflInference
  deriving Repr, DecidableEq

/-- The notification message. -/
structure Notification where
  method : String := "POST"
  /-- Sender and receiver. -/
  fromAf : Bool := false
  /-- Callback URI it is sent to. -/
  target : String
  deriving Repr, DecidableEq

/-- UP path management event: the NEF posts it to the AF. -/
@[req "REQ-29522-5.4.2.1-001"]
def notifyUpPath (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- Acknowledgement the AF may post about the application layer relocation. -/
@[req "REQ-29522-5.4.2.1-002"]
def ackUpPath (afAckUri : Option String) : Option Notification :=
  afAckUri.map fun u => { fromAf := true, target := u }

/-- Payload header handling event: the NEF posts the report to the AF. -/
@[req "REQ-29522-5.4.2.1-003"]
def notifyHeaderHandling (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- Analytics event: the NEF posts it to the AF. -/
@[req "REQ-29522-5.6.2.1-001"]
def notifyAnalytics (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- Service parameter authorization update or provisioning event posted to the AF. -/
@[req "REQ-29522-5.11.1A.1-001"]
def notifyServiceParameter (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- UE location update of a mobile originated location request. -/
@[req "REQ-29522-5.13.2.1-001"]
def notifyUeLocation (preconfigured : String) : Notification := { target := preconfigured }

/-- Destination of the N33 notifications of the MoLcsNotify API: preconfigured in the NEF. -/
@[req "REQ-29522-5.13.2.2-002" "REQ-29522-5.13.2.2-003" "REQ-29522-5.5.2.2-002"
  "REQ-29522-5.5.2.2-003"]
def preconfiguredDestination (configured : Option String) : Option Notification :=
  configured.map fun u => { target := u }

/-- AM policy event: the NEF posts it to the AF. -/
@[req "REQ-29522-5.17.2.1-001"]
def notifyAmPolicy (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- VFL inference event: the NEF posts it to the VFL server. -/
@[req "REQ-29522-5.47.4.1-001"]
def notifyVflInference (notificationDestination : String) : Notification :=
  { target := notificationDestination }

/-- Without a configured destination nothing is sent. -/
theorem preconfiguredDestination_none : preconfiguredDestination none = none := rfl

/-! ## Answers -/

/-- Answer to a fetch of data. -/
inductive Fetch (α : Type) where
  /-- `200 OK` with the data. -/
  | ok (data : α)
  /-- `204 No Content`. -/
  | noContent
  deriving Repr, DecidableEq

/-- A fetch of data that does not exist is answered with `204 No Content`. -/
@[req "REQ-29522-5.6.1A.2.2-002" "REQ-29522-5.14.3.2.2-002"]
def fetch {α : Type} : Option α → Fetch α
  | some a => .ok a
  | none => .noContent

theorem fetch_none {α : Type} : fetch (none : Option α) = .noContent := rfl

/-- Retrieval of all MBS group message deliveries: always a list, empty when there is none. -/
@[req "REQ-29522-5.29.2.2.3.1-003" "REQ-29522-5.29.2.2.3.1-004"]
def getAllDeliveries {α : Type} (active : List α) : Fetch (List α) := .ok active

theorem getAllDeliveries_empty {α : Type} : getAllDeliveries ([] : List α) = .ok [] := rfl

/-- A successful MBS session update returns the update information in the response body. -/
@[req "REQ-29522-5.20.2.3.3.1-003"]
def mbsUpdateAnswer {α : Type} (info : α) : Fetch α := .ok info

/-- Application errors of the analytics exposure that reject a request. -/
@[req "REQ-29522-5.6.5.3-001" "REQ-29522-5.6.5.3-002"]
def analyticsRejection (consentMissing predictionNotAllowed : Bool) : Option (Nat × String) :=
  if consentMissing then some (403, "USER_CONSENT_NOT_GRANTED")
  else if predictionNotAllowed then some (400, "PREDICTION_NOT_ALLOWED")
  else none

/-- A request is accepted only if neither reason to reject it holds. -/
theorem analyticsRejection_none (a b : Bool) :
    analyticsRejection a b = none ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp [analyticsRejection]

/-- The AM context creation may also create the events subscription sub-resource. -/
@[req "REQ-29522-5.17.1.1-001"]
def createAmContext (subscribeEvents : Bool) : List String :=
  "Individual application AM context" ::
    (if subscribeEvents then ["AM Policy Events Subscription"] else [])

/-- Events already met when subscribing may be notified in the answer. -/
@[req "REQ-29522-5.17.3.1-001" "REQ-29522-5.17.3.2-001"]
def answerReports {α : Type} (include_ : Bool) (met : List α) : List α :=
  if include_ then met else []

/-! ## Analytics exposure request checks -/

/-- Family of the expected analytics type or of the exception identifiers. -/
inductive Family where
  | mobility
  | communication
  deriving Repr, DecidableEq

/-- Mobility and communication analytics are not requested at the same time. -/
@[req "REQ-29522-5.6.3.3.6-015" "REQ-29522-5.6.3.3.13-010"]
def familiesAllowed (requested : List Family) : Bool :=
  !(requested.contains .mobility && requested.contains .communication)

/-- At least one of the listed attributes is present. -/
def atLeastOne (attrs : List String) (m : Msg) : Bool := attrs.any m.has

/-- Attribute that should accompany a mobility related request. -/
@[req "REQ-29522-5.6.3.3.6-013" "REQ-29522-5.6.3.3.13-008"]
def mobilityScoped (m : Msg) : Bool := atLeastOne ["locArea", "snssai"] m

/-- Attribute that should accompany a communication related request (subscription). -/
@[req "REQ-29522-5.6.3.3.6-014"]
def communicationScopedSub (m : Msg) : Bool :=
  atLeastOne ["locArea", "appIds", "dnn", "dnns", "snssai", "snssais"] m

/-- Attribute that should accompany a communication related request (one-time). -/
@[req "REQ-29522-5.6.3.3.13-009"]
def communicationScopedReq (m : Msg) : Bool :=
  atLeastOne ["locArea", "appIds", "dnn", "snssai"] m

example : familiesAllowed [.mobility, .mobility] = true := rfl
example : familiesAllowed [.communication, .mobility] = false := rfl
example : mobilityScoped [("dnn", "internet")] = false := by decide

/-- Attributes that may accompany a requested `TIME_TO_COLLISION` subset. -/
@[req "REQ-29522-5.6.3.3.4-005" "REQ-29522-5.6.3.3.14-003"]
def collisionAttributes (timeToCollisionRequested : Bool) : List String :=
  if timeToCollisionRequested then
    ["collisionSpace", "colSpcConfidence", "colliDirection", "colDirConfidence"]
  else []

/-- External group identifiers may be provided within `RelProxInfo`. -/
@[req "REQ-29522-5.6.3.3.4-006" "REQ-29522-5.6.3.3.14-004"]
def relProxOptional : List Rule := [.may "exterGroupIds" .tt]

/-! ## Encodings and deprecations -/

/-- UE policy containers for A2X follow TS 24.578, over PC5 and over Uu. -/
@[req "REQ-29522-5.11.2.4.2-002" "REQ-29522-5.11.2.4.2-003"]
def refA2xPolicies : List Reference := [⟨"24578", "PC5"⟩, ⟨"24578", "Uu"⟩]

/-- A UE that cannot process a UPDS message ignores it; the cause reported is unknown. -/
@[req "REQ-29522-5.11.2.4.5-001"]
def updsOutcome (responded : Bool) : Option String := if responded then none else some "UNKNOWN"

/-- With the `MBSPatchEnh` feature the PATCH body type is the enhanced one. -/
@[req "REQ-29522-5.27.2.3.3.3-003" "REQ-29522-5.27.5.1-001"]
def patchBodyType (mbsPatchEnh : Bool) : String :=
  if mbsPatchEnh then "MBSUserDataIngSessionPatchEnh" else "MBSUserDataIngSessionPatch"

/-- Feature negotiation information is returned when the AF provided it. -/
@[req "REQ-29522-5.19.5.2.3-001" "REQ-29522-5.25.5.2.3-001"]
def responseFeatures {α : Type} (negotiate : Bool) (requested : Option α) (agreed : α → α) :
    Option α :=
  if negotiate then requested.map agreed else none

theorem responseFeatures_none {α : Type} (n : Bool) (f : α → α) :
    responseFeatures n none f = none := by cases n <;> rfl

/-- The UeId API also follows clauses 6 and 7.2 (security). -/
@[req "REQ-29522-5.25.8-001"]
def refUeIdSecurity : List Reference := [⟨"29522", "6"⟩, ⟨"29522", "7.2"⟩]

/-- Purpose clauses of the provisioning APIs. -/
@[req "REQ-29522-5.33.1-002" "REQ-29522-5.34.1-002" "REQ-29522-5.37.1-002"
  "REQ-29522-5.38.1-002"]
def provisioningPurposesA : List String :=
  ["DNN and S-NSSAI specific group parameters", "network slice parameters", "RSLPPI parameters",
    "static IP address parameters"]

/-- Purpose clauses of the provisioning APIs, continued. -/
@[req "REQ-29522-5.40.1-002" "REQ-29522-5.44.1-002"]
def provisioningPurposesB : List String := ["CAG information parameters", "IMS parameters"]

/-! ## AKMA Key Identifier -/

/-- `rid<RoutingIndicator>.atid<A-TID>@<home network domain>`. -/
@[req "REQ-29522-5.14.5.4.2-003"]
def akmaKeyId (rid atid domain : String) : String :=
  "rid" ++ rid ++ ".atid" ++ atid ++ "@" ++ domain

example : akmaKeyId "012" "019345346" "5gc.mnc012.mcc345.3gppnetwork.org" =
    "rid012.atid019345346@5gc.mnc012.mcc345.3gppnetwork.org" := by decide

end FiveGLean.TS29522
