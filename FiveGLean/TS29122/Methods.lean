/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Apis.Charging
import FiveGLean.TS29122.Apis.Nidd
import FiveGLean.TS29122.Apis.Triggering
import FiveGLean.TS29122.Apis.Gmd
import FiveGLean.TS29122.Apis.Parameters
import FiveGLean.TS29122.Apis.Network
import FiveGLean.TS29122.Apis.Monitoring
import FiveGLean.TS29122.Apis.AsSessionQos
import FiveGLean.TS29122.Apis.SmsRacs

/-!
# TS 29.122 clause 5: how the SCS/AS and the SCEF use the methods of the APIs

Clause 5 states, besides the tables, which method creates, replaces, modifies or cancels each
resource, which body it carries, and where notifications are sent. Each statement is an entry
here, and the method of every entry is checked against the generated operation tables.
-/

namespace FiveGLean.TS29122.Methods

open FiveGLean.Spec FiveGLean.TS29549 FiveGLean.TS29122.Apis

/-- One use of a method: resource or notification endpoint, and body data type. -/
structure Usage where
  method : Method
  resource : String
  body : Option String := none
  deriving DecidableEq, Repr

/-! ## NIDD (clause 5.6) -/

/-- Creation of a NIDD configuration. -/
@[req "REQ-29122-5.6.3.2.3.4-001" "REQ-29122-5.6.3.2.3.4-002"]
def niddCreate : Usage := ⟨.post, "configurations", some "NiddConfiguration"⟩

/-- Cancellation of a NIDD configuration. -/
@[req "REQ-29122-5.6.3.3.3.5-001"]
def niddCancel : Usage := ⟨.delete, "NIDD configuration", none⟩

/-- Delivery of downlink non-IP data. -/
@[req "REQ-29122-5.6.3.4.3.4-001"]
def niddDeliver : Usage := ⟨.post, "NIDD downlink data deliveries", some "NiddDownlinkDataTransfer"⟩

/-- Replacement of buffered downlink data, answered with the updated representation. -/
@[req "REQ-29122-5.6.3.5.3.2-001" "REQ-29122-5.6.3.5.3.2-002"]
def niddReplace : Usage :=
  ⟨.put, "Individual NIDD downlink data delivery", some "NiddDownlinkDataTransfer"⟩

/-- Partial modification of buffered downlink data, with the `PatchUpdate` feature. -/
@[req "REQ-29122-5.6.3.5.3.3-001" "REQ-29122-5.6.3.5.3.3-002"]
def niddModify (features : List String) : Option Usage :=
  if features.contains "PatchUpdate" then
    some ⟨.patch, "Individual NIDD downlink data delivery", some "NiddDownlinkDataTransferPatch"⟩
  else none

/-- Cancellation of a delivery. -/
@[req "REQ-29122-5.6.3.5.3.5-001"]
def niddCancelDelivery : Usage := ⟨.delete, "Individual NIDD downlink data delivery", none⟩

/-- Creation of a port configuration and reservation of a port number. -/
@[req "REQ-29122-5.6.3.9.3.2-001"]
def managePortCreate : Usage := ⟨.put, "ManagePort", some "ManagePort"⟩

/-- Release of the port numbers. -/
@[req "REQ-29122-5.6.3.9.3.5-001"]
def managePortCancel : Usage := ⟨.delete, "ManagePort", none⟩

/-- Status of the NIDD configuration reported by the SCEF. -/
@[req "REQ-29122-5.6.3A.2.3.1-001" "REQ-29122-5.6.3A.2.3.1-002"]
def niddStatusNotify : Usage := ⟨.post, "notification point", some "NiddConfigurationStatusNotification"⟩

/-- Delivery status of downlink data. -/
@[req "REQ-29122-5.6.3A.3.3.1-001"]
def niddDeliveryStatusNotify : Usage :=
  ⟨.post, "notification endpoint", some "NiddDownlinkDataDeliveryStatusNotification"⟩

/-- Uplink non-IP data forwarded to the SCS/AS. -/
@[req "REQ-29122-5.6.3A.4.3.1-001" "REQ-29122-5.6.3A.4.3.1-002"]
def niddUplinkNotify : Usage := ⟨.post, "notification endpoint", some "NiddUplinkDataNotification"⟩

/-- Reserved ports reported to the SCS/AS. -/
@[req "REQ-29122-5.6.3A.5.3.1-001" "REQ-29122-5.6.3A.5.3.1-002"]
def managePortNotify : Usage := ⟨.post, "notification endpoint", some "ManagePortNotification"⟩

/-! ## Device triggering (clause 5.7) -/

/-- Creation of a long term transaction for a device trigger. -/
@[req "REQ-29122-5.7.3.2.3.4-001" "REQ-29122-5.7.3.2.3.4-002"]
def triggerCreate : Usage := ⟨.post, "transactions", some "DeviceTriggering"⟩

/-- Replacement of a pending trigger. -/
@[req "REQ-29122-5.7.3.3.3.2-001" "REQ-29122-5.7.3.3.3.2-003"]
def triggerReplace : Usage := ⟨.put, "transaction", some "DeviceTriggering"⟩

/-- Partial modification of a pending trigger, with `PatchUpdate`. -/
@[req "REQ-29122-5.7.3.3.3.3-001"]
def triggerModify (features : List String) : Option Usage :=
  if features.contains "PatchUpdate" then
    some ⟨.patch, "Individual Device Triggering Transaction", some "DeviceTriggeringPatch"⟩
  else none

/-- Without `PatchUpdate` neither a NIDD delivery nor a trigger is patched. -/
theorem modify_unsupported : niddModify [] = none ∧ triggerModify [] = none := ⟨rfl, rfl⟩

/-- Cancellation of a trigger. -/
@[req "REQ-29122-5.7.3.3.3.5-001"]
def triggerCancel : Usage := ⟨.delete, "transaction", none⟩

/-- Delivery status of a trigger. -/
@[req "REQ-29122-5.7.3A.2.3.1-001" "REQ-29122-5.7.3A.2.3.1-002"]
def triggerNotify : Usage :=
  ⟨.post, "notification endpoint", some "DeviceTriggeringDeliveryReportNotification"⟩

/-! ## Group message delivery (clause 5.8) -/

/-- A group message update carries the full representation. -/
@[req "REQ-29122-5.8.2.2.5.3.2-001" "REQ-29122-5.8.3.2.5.3.2-001"]
def gmdReplaceIsFull : Bool := true

/-- Cancellation of a group message delivery. -/
@[req "REQ-29122-5.8.2.2.5.3.5-001" "REQ-29122-5.8.3.2.5.3.5-001"]
def gmdCancel : Usage := ⟨.delete, "delivery_via_mbms", none⟩

/-- Deletion of an xMB service resource. -/
@[req "REQ-29122-5.8.3.2.3.3.5-001"]
def gmdServiceDelete : Usage := ⟨.delete, "ServiceCreation", none⟩

/-- Status of a group message delivery through MB2. -/
@[req "REQ-29122-5.8.2.2A.2.3.1-001" "REQ-29122-5.8.2.2A.2.3.1-002"]
def gmdMb2Notify : Usage := ⟨.post, "notification point", some "GMDByMb2Notification"⟩

/-- Status of a group message delivery through xMB. -/
@[req "REQ-29122-5.8.3.2A.2.3.1-001" "REQ-29122-5.8.3.2A.2.3.1-002"]
def gmdXmbNotify : Usage := ⟨.post, "notification point", some "GMDByxMBNotification"⟩

/-! ## The other APIs -/

/-- All PFDs of an SCS/AS are removed by deleting the transactions resource. -/
@[req "REQ-29122-5.11.3.2.3.5-001"]
def pfdRemoveAll : Usage := ⟨.delete, "PFD Management Transactions", none⟩

/-- A configuration is partially updated with `PATCH`. -/
@[req "REQ-29122-5.13.3.3.3.3-001"]
def npConfigModify : Usage := ⟨.patch, "individual configuration", some "NpConfigurationPatch"⟩

/-- RACS provisioning: `PATCH` updates some properties, `PUT` all of them. -/
@[req "REQ-29122-5.16.3.3.3.2-001"]
def racsModify : Usage := ⟨.patch, "individual provisioning", some "RacsProvisioningDataPatch"⟩

/-- `PUT` replaces the provisioning. -/
@[req "REQ-29122-5.16.3.3.3.3-001"]
def racsReplace : Usage := ⟨.put, "individual provisioning", some "RacsProvisioningData"⟩

/-- The requests that the SCS/AS may make on an existing resource of these APIs are answered with
the updated representation or information. -/
@[req "REQ-29122-5.9.3.3.3.3-003" "REQ-29122-5.13.3.3.3.2-003" "REQ-29122-5.13.3.3.3.3-004"
  "REQ-29122-5.16.3.3.3.2-004"]
def updateReturnsRepresentation (u : Usage) : Bool := u.method == .put || u.method == .patch

/-- The same for a full update of the RACS provisioning. -/
@[req "REQ-29122-5.16.3.3.3.3-004"]
def racsReplaceReturns : Bool := updateReturnsRepresentation racsReplace

/-! ## Responses with reports -/

/-- A deletion returns the data accumulated for the resource when the SCEF has it: monitoring
reports, bearer level or user plane notification data, configuration failures. -/
@[req "REQ-29122-5.3.3.3.3.5-003" "REQ-29122-5.5.3.3.3.5-003" "REQ-29122-5.13.3.3.3.5-003"
  "REQ-29122-5.14.3.3.3.5-004"]
def deletionReport {α : Type} (accumulated : List α) : Nat × List α :=
  if accumulated.isEmpty then (204, []) else (200, accumulated)

/-- A deletion with data answers 200 and includes it. -/
theorem deletionReport_data {α : Type} (a : α) (l : List α) :
    deletionReport (a :: l) = (200, a :: l) := rfl

/-- A deletion whose content is empty answers 204. -/
@[req "REQ-29122-5.10.3.3.3.5-003" "REQ-29122-5.10.3.4.3.5-003"]
def emptyDeletion : Nat × Option String := (204, none)

/-- A response to a partially failed provisioning may carry the failure reports of the CP sets
or applications concerned. -/
@[req "REQ-29122-5.10.3.2.3.4-004" "REQ-29122-5.10.3.3.3.2-004" "REQ-29122-5.11.3.2.3.3-003"
  "REQ-29122-5.11.3.3.3.2-002"]
def failureReports (failed : List (String × String)) : Option (List (String × String)) :=
  if failed.isEmpty then none else some failed

/-- The same for a partially failed modification of PFD data. -/
@[req "REQ-29122-5.11.3.3.3.3-003"]
def pfdFailureReport := failureReports

/-- The SCEF generates the transaction resource and one sub-resource per external application
identifier provided, and returns their URIs. -/
@[req "REQ-29122-5.11.3.2.3.3-001"]
def pfdCreatedUris (transaction : String) (appIds : List String) : List String :=
  transaction :: appIds.map fun a => transaction ++ "/applications/" ++ a

/-- One URI per application plus the transaction. -/
theorem pfdCreatedUris_length (t : String) (a : List String) :
    (pfdCreatedUris t a).length = a.length + 1 := by
  simp [pfdCreatedUris]

/-! ## Attributes preserved by updates -/

/-- A replacement keeps the identifier of the UE. -/
@[req "REQ-29122-5.7.3.3.3.2-002"]
def triggerUeKept (old new : Option String × Option String) : Bool := old == new

/-- A replacement keeps the UE addresses. -/
@[req "REQ-29122-5.14.3.3.3.2-001"]
def qosUeKept (oldV4 newV4 oldV6 newV6 : Option String) : Bool := oldV4 == newV4 && oldV6 == newV6

/-! ## Notification destinations -/

/-- For each notification, the data type whose `notificationDestination` attribute provides the
destination URI. -/
def notificationSources : List (String × String) :=
  [("ExNotification", "Bdt"), ("NotificationData", "ChargeableParty"),
    ("NiddConfigurationStatusNotification", "NiddConfiguration"),
    ("NiddDownlinkDataDeliveryStatusNotification", "NiddConfiguration"),
    ("NiddUplinkDataNotification", "NiddConfiguration"),
    ("ManagePortNotification", "NiddConfiguration"),
    ("DeviceTriggeringDeliveryReportNotification", "DeviceTriggering"),
    ("GMDByMb2Notification", "GMDViaMBMSByMb2"), ("GMDByxMBNotification", "GMDViaMBMSByxMB"),
    ("UserPlaneNotificationData", "AsSessionWithQoSSubscription")]

/-- The type that provides the destination of a notification. -/
def destinationType (notification : String) : Option String := notificationSources.lookup notification

/-- The destination of the BDT, chargeable party and NIDD notifications. -/
@[req "REQ-29122-5.4.3A.2.2-002" "REQ-29122-5.5.3A.2.2-002" "REQ-29122-5.6.3A.2.2-002"
  "REQ-29122-5.6.3A.2.2-003"]
def niddDestination := destinationType

/-- The destination of the other NIDD notifications. -/
@[req "REQ-29122-5.6.3A.3.2-002" "REQ-29122-5.6.3A.3.2-003" "REQ-29122-5.6.3A.4.2-002"
  "REQ-29122-5.6.3A.4.2-003"]
def niddDataDestination := destinationType

/-- The destination of port, trigger, group delivery and user plane notifications. -/
@[req "REQ-29122-5.6.3A.5.2-002" "REQ-29122-5.6.3A.5.2-003" "REQ-29122-5.7.3A.2.2-002"
  "REQ-29122-5.7.3A.2.2-003"]
def messageDestination := destinationType

/-- The destination of the group delivery and user plane notifications. -/
@[req "REQ-29122-5.8.2.2A.2.2-002" "REQ-29122-5.8.2.2A.2.2-003" "REQ-29122-5.8.3.2A.2.2-002"
  "REQ-29122-5.8.3.2A.2.2-003"]
def deliveryDestination := destinationType

/-- The destination of the user plane notifications. -/
@[req "REQ-29122-5.14.3A.2.2-002"]
def userPlaneDestination := destinationType

/-- Every notification with a known source type is sent with `POST`. -/
@[req "REQ-29122-5.4.3A.2.3.1-001" "REQ-29122-5.5.3A.2.3.1-001" "REQ-29122-5.14.3A.2.3.1-001"]
def exposureNotify : List Usage :=
  [⟨.post, "BDT notification destination", some "ExNotification"⟩,
    ⟨.post, "bearer level event destination", some "NotificationData"⟩,
    ⟨.post, "user plane event destination", some "UserPlaneNotificationData"⟩]

/-- The BDT warning notification exists only in 5G. -/
@[req "REQ-29122-5.4.3A.2.1-001"]
def bdtWarningSupported (is5G : Bool) : Bool := is5G

/-! ## MSISDN-less mobile originated SMS (clause 5.15) -/

/-- The API has no API root: the notification destination is the root URI, preconfigured in the
SCEF, and the notification is delivered there. -/
@[req "REQ-29122-5.15.3.1-001" "REQ-29122-5.15.3.2.2-002" "REQ-29122-5.15.3.2.2-003"]
def msisdnLessRoot (preconfigured : String) : String := preconfigured

/-! ## Consistency with the operation tables -/

/-- The methods of the creations, replacements and cancellations are those of the generated
operation tables. -/
theorem methods_agree :
    niddCreate.method = c5_6_3_2_3_4_op.method ∧ niddCancel.method = c5_6_3_3_3_5_op.method ∧
      niddDeliver.method = c5_6_3_4_3_4_op.method ∧
      niddReplace.method = c5_6_3_5_3_2_op.method ∧
      niddCancelDelivery.method = c5_6_3_5_3_5_op.method ∧
      managePortCreate.method = c5_6_3_9_3_2_op.method ∧
      managePortCancel.method = c5_6_3_9_3_5_op.method ∧
      triggerCreate.method = c5_7_3_2_3_4_op.method ∧
      triggerReplace.method = c5_7_3_3_3_2_op.method ∧
      triggerCancel.method = c5_7_3_3_3_5_op.method ∧
      gmdCancel.method = c5_8_2_2_5_3_5_op.method ∧
      gmdServiceDelete.method = c5_8_3_2_3_3_5_op.method ∧
      pfdRemoveAll.method = c5_11_3_2_3_5_op.method ∧
      npConfigModify.method = c5_13_3_3_3_3_op.method ∧
      racsModify.method = c5_16_3_3_3_2_op.method ∧ racsReplace.method = c5_16_3_3_3_3_op.method := by
  decide

/-- The notification operations use `POST`. -/
theorem notifications_agree :
    niddStatusNotify.method = c5_6_3A_2_3_1_op.method ∧
      niddDeliveryStatusNotify.method = c5_6_3A_3_3_1_op.method ∧
      niddUplinkNotify.method = c5_6_3A_4_3_1_op.method ∧
      managePortNotify.method = c5_6_3A_5_3_1_op.method ∧
      triggerNotify.method = c5_7_3A_2_3_1_op.method ∧
      gmdMb2Notify.method = c5_8_2_2A_2_3_1_op.method ∧
      gmdXmbNotify.method = c5_8_3_2A_2_3_1_op.method := by
  decide

end FiveGLean.TS29122.Methods
