/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.5.2 to 4.2.5.12: Npcf_PolicyAuthorization_Notify, events, termination, QoS
notification control, deactivation, usage, resource allocation and access network information
-/

namespace FiveGLean.TS29514.Notify

open FiveGLean.Spec FiveGLean.TS29514

/-- A consumer's answer to a notification. -/
inductive Ack where
  | noContent
  | redirect
  | error (cause : String)
  deriving DecidableEq, Repr

/-- The response of the consumer: redirect if needed and supported, else 204 when accepted. -/
def acknowledge (accepted redirectNeeded es3xx : Bool) (cause : String) : Ack :=
  if redirectNeeded && es3xx then .redirect else if accepted then .noContent else .error cause

/-- The notification URI is the subscription's URI followed by the `notify` segment. -/
@[req "REQ-29514-4.2.5.2-001"]
def notifyUri (notifUri : String) : String := notifUri ++ "/notify"
@[req "REQ-29514-4.2.5.2-002" "REQ-29514-4.2.5.2-003" "REQ-29514-4.2.5.2-004"]
def eventsNotification : R := shall "evSubsUri+evNotifs" (F "eventOccurred")
@[req "REQ-29514-4.2.5.2-005"]
def eventEntry : R := shall "event" (F "eventReported")
@[req "REQ-29514-4.2.5.2-006"]
def plmnReport : Duty :=
  pShall (All [F "sub:PLMN_CHG", F "plmnIdKnown"]) "report PLMN_CHG with plmnId"
@[req "REQ-29514-4.2.5.2-006"]
def accessReport : Duty :=
  pShall (F "sub:ACCESS_TYPE_CHANGE") "report ACCESS_TYPE_CHANGE with access info"
@[req "REQ-29514-4.2.5.2-007"]
def chargingReport : Duty := pShall (All [F "IMS_SBI", F "sub:CHARGING_CORRELATION"])
  "report CHARGING_CORRELATION"
@[req "REQ-29514-4.2.5.2-008" "REQ-29514-4.2.5.2-009"]
def ackAccepted : Duty := cShall (F "notificationAccepted") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.2-010"]
def ackRejected : Duty := cShall (F "notificationRejected") "indicate the cause as in 5.7"
@[req "REQ-29514-4.2.5.2-011"]
def ackRedirect : Duty := cShall (All [F "ES3XX", F "redirectNeeded"]) "send HTTP redirect response"

theorem accepted_204 (cause : String) : acknowledge true false false cause = .noContent := rfl

/-- Why the application session context ends. -/
inductive TerminationCause where
  | pduSessionTermination
  | allSdfDeactivation
  | psToCsHo
  | insufficientServerResources
  | insufficientQosFlowResources
  | sponsoredDataDisallowed
  | requestQosNotSupportedInPlmn
  | ueAddrRelease
  | smfFailure
  | reflectiveQosNotSupported
  deriving DecidableEq, Repr

/-- The termination request goes to the `terminate` segment of the notification URI. -/
@[req "REQ-29514-4.2.5.3-001"]
def terminateUri (notifUri : String) : String := notifUri ++ "/terminate"
@[req "REQ-29514-4.2.5.3-002" "REQ-29514-4.2.5.3-003"]
def terminationInfo : R := shall "resUri+termCause" (F "contextInvalid")

/-- The cause follows from what the SMF indicated. -/
@[req "REQ-29514-4.2.5.3-004" "REQ-29514-4.2.5.3-005"]
def terminationCause (smPolicyTerminated allDeactivated psToCs : Bool) : Option TerminationCause :=
  if psToCs then some .psToCsHo
  else if smPolicyTerminated then some .pduSessionTermination
  else if allDeactivated then some .allSdfDeactivation
  else none

@[req "REQ-29514-4.2.5.3-006" "REQ-29514-4.2.5.3-007"]
def terminationAck : Duty := cShall (F "terminationAccepted")
  "answer 204 No Content and invoke the Delete service operation"
@[req "REQ-29514-4.2.5.3-008"]
def terminationReject : Duty := cShall (F "terminationRejected") "indicate the cause as in 5.7"
@[req "REQ-29514-4.2.5.3-009"]
def terminationRedirect : Duty :=
  cShall (All [F "ES3XX", F "redirectNeeded"]) "send HTTP redirect response"

#guard terminationCause true false false == some .pduSessionTermination

/-- QoS notification control values. -/
inductive NotifType where
  | guaranteed | notGuaranteed | notGuaranteedDl | notGuaranteedUl
  deriving DecidableEq, Repr

@[req "REQ-29514-4.2.5.4-001"]
def informQos : Duty := pShall (F "sub:QOS_NOTIF") "inform the consumer of the QoS guarantee change"
@[req "REQ-29514-4.2.5.4-002"]
def qosViaNotify : Duty := pShall (F "qosNotificationDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.4-003" "REQ-29514-4.2.5.4-004"]
def qosEvent : R := holds "event" ["QOS_NOTIF"] (F "qosNotificationDue")
/-- With ExtQoSR19 the non guaranteed direction can be indicated. -/
@[req "REQ-29514-4.2.5.4-005"]
def notifTypeAllowed (extR19 : Bool) : NotifType → Bool
  | .guaranteed | .notGuaranteed => true
  | .notGuaranteedDl | .notGuaranteedUl => extR19
@[req "REQ-29514-4.2.5.4-006"]
def qosFlows : R := shall "flows" (N (F "allFlowsAffected"))
@[req "REQ-29514-4.2.5.4-007"]
def altNotSupp : R := permitted "altSerReqNotSuppInd" (All [F "AltQoSProfilesSupportReport",
  F "alternativeProfilesUnsupported"]) ["true"]
@[req "REQ-29514-4.2.5.4-008"]
def altSupp : R :=
  permitted "altSerReqNotSuppInd" (N (F "alternativeProfilesUnsupported")) ["false"]
@[req "REQ-29514-4.2.5.4-009"]
def contVers : R := shall "contVers" (All [F "MediaComponentVersioning", F "versionProvided"])
@[req "REQ-29514-4.2.5.4-010"]
def severalContVers : R := shall "contVers" (F "severalVersionsReceived")
@[req "REQ-29514-4.2.5.4-011"]
def qosAck : Duty := cShall (F "qosNotificationReceived") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.4-012"]
def qosUpdate : Duty := cMay (F "qosNotificationReceived") "update the context with PATCH"

theorem guaranteed_always_allowed (b : Bool) : notifTypeAllowed b .guaranteed = true := rfl

@[req "REQ-29514-4.2.5.5-001"]
def informDeactivation : Duty :=
  pShall (All [F "sdfDeactivated", F "sub:FAILED_RESOURCES_ALLOCATION"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.5-002"]
def deactivationNotify : Duty := pShall (All [F "sdfDeactivated", N (F "allFlowsAffected")])
  "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.5-003"]
def deactivationEvent : R := holds "event" ["FAILED_RESOURCES_ALLOCATION",
  "UE_TEMPORARILY_UNAVAILABLE"] (F "sdfDeactivated")
@[req "REQ-29514-4.2.5.5-004"]
def deactivationContVers : R := shall "contVers" (All [F "MediaComponentVersioning",
  F "versionProvided"])
@[req "REQ-29514-4.2.5.5-005"]
def releaseCauseInfo : R := shall "evsNotif" (All [F "RAN-NAS-Cause", F "ranNasCauseReceived"])
@[req "REQ-29514-4.2.5.5-006" "REQ-29514-4.2.5.5-007"]
def causeAddress : R := permitted "ueIpv4Addr|ueIpv6Addr|portNumber+protocol" (F "untrustedNon3gpp")
@[req "REQ-29514-4.2.5.5-008" "REQ-29514-4.2.5.5-009"]
def causeWlan : R := permitted "twapId" (F "WLAN_Location")
@[req "REQ-29514-4.2.5.5-010"]
def ranNasEvent : R := holds "event" ["RAN_NAS_CAUSE"] (F "ranNasCauseReceived")
@[req "REQ-29514-4.2.5.5-011"]
def severalContVers5 : R := shall "contVers" (F "severalVersionsReceived")
@[req "REQ-29514-4.2.5.5-012"]
def deactivationAck : Duty := cShall (F "deactivationReceived") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.5-013"]
def deactivationUpdate : Duty := cMay (F "deactivationReceived") "update the context with PATCH"

/-- What the PCF sends when service data flows are deactivated. -/
inductive DeactivationMessage where
  | events
  | termination
  deriving DecidableEq, Repr

/-- If all flows of the session are affected, a termination notification is sent instead. -/
@[req "REQ-29514-4.2.5.5-014"]
def deactivationMessage (affected total : Nat) : DeactivationMessage :=
  if affected == total then .termination else .events

theorem all_flows_terminates (n : Nat) : deactivationMessage n n = .termination := by
  simp [deactivationMessage]

/-- Usage is reported when the threshold is reached or sponsored connectivity is disabled, for a
  sponsored session with usage thresholds. -/
@[req "REQ-29514-4.2.5.6-001" "REQ-29514-4.2.5.6-002" "REQ-29514-4.2.5.6-003"]
def reportUsage (sponsored thresholds reached disabled : Bool) : Bool :=
  sponsored && thresholds && (reached || disabled)
@[req "REQ-29514-4.2.5.6-004"]
def usageNotify : Duty := pShall (F "usageReportDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.6-005" "REQ-29514-4.2.5.6-006"]
def usageEvent : R := holds "event" ["USAGE_REPORT"] (F "usageReportDue")
@[req "REQ-29514-4.2.5.6-007"]
def usgRep : R := shall "usgRep" (F "usageReportDue")
@[req "REQ-29514-4.2.5.6-008"]
def usageAck : Duty := cShall (F "usageReceived") "acknowledge with 204 No Content"
@[req "REQ-29514-4.2.5.6-009"]
def usageFollowUp : Duty := cMay (F "usageReceived")
  "terminate the session, or give a new threshold with PATCH or PUT"

theorem no_report_without_cause (s t : Bool) : reportUsage s t false false = false := by
  cases s <;> cases t <;> rfl

@[req "REQ-29514-4.2.5.8-001"]
def allocationSuccess : Duty :=
  pShall (All [F "resourcesAllocated", F "sub:SUCCESSFUL_RESOURCES_ALLOCATION"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.8-002"]
def successNotify : Duty :=
  pShall (F "allocationSuccessDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.8-003"]
def successEvent : R := holds "event" ["SUCCESSFUL_RESOURCES_ALLOCATION"] (F "allocationSuccessDue")
@[req "REQ-29514-4.2.5.8-004"]
def successContVers : R :=
  shall "contVers" (All [F "MediaComponentVersioning", F "versionProvided"])
@[req "REQ-29514-4.2.5.8-005"]
def altSuccessNotify : Duty := pShall (All [F "allocationSuccessDue", F "alternativeSetReceived"])
  "send EventsNotification with the alternative QoS reference"
@[req "REQ-29514-4.2.5.8-006" "REQ-29514-4.2.5.8-007"]
def altSuccessEvent : R :=
  holds "event" ["SUCCESSFUL_RESOURCES_ALLOCATION"] (F "alternativeSetReceived")
@[req "REQ-29514-4.2.5.8-008"]
def succReports : R := shall "succResourcAllocReports" (F "alternativeSetReceived")
@[req "REQ-29514-4.2.5.8-009"]
def altContVers : R := shall "contVers" (All [F "MediaComponentVersioning", F "versionProvided",
  F "alternativeSetReceived"])
@[req "REQ-29514-4.2.5.8-010"]
def allocationFailure : Duty := pShall (All [F "resourcesNotAllocatable",
  F "sub:FAILED_RESOURCES_ALLOCATION"]) "inform the consumer"
@[req "REQ-29514-4.2.5.8-011"]
def failureNotify : Duty :=
  pShall (F "allocationFailureDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.8-012" "REQ-29514-4.2.5.8-013"]
def failureEvent : R := holds "event" ["FAILED_RESOURCES_ALLOCATION"] (F "allocationFailureDue")
@[req "REQ-29514-4.2.5.8-014"]
def failedReports : R := shall "failedResourcAllocReports" (F "allocationFailureDue")
@[req "REQ-29514-4.2.5.8-015"]
def failureContVers : R := shall "contVers" (All [F "MediaComponentVersioning", F "versionProvided",
  F "allocationFailureDue"])
@[req "REQ-29514-4.2.5.8-016"]
def ueUnavailable : Duty := pShall (All [F "UEUnreachable", F "ueTemporarilyUnavailable",
  F "sub:UE_TEMPORARILY_UNAVAILABLE"]) "inform the consumer"
@[req "REQ-29514-4.2.5.8-017"]
def unavailableNotify : Duty :=
  pShall (F "ueUnavailableDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.8-018" "REQ-29514-4.2.5.8-019"]
def unavailableEvent : R := holds "event" ["UE_TEMPORARILY_UNAVAILABLE"] (F "ueUnavailableDue")
@[req "REQ-29514-4.2.5.8-020"]
def unavailableReports : R := shall "failedResourcAllocReports" (F "ueUnavailableDue")
@[req "REQ-29514-4.2.5.8-021"]
def unavailableContVers : R :=
  shall "contVers" (All [F "MediaComponentVersioning", F "versionProvided",
  F "ueUnavailableDue"])
@[req "REQ-29514-4.2.5.8-022"]
def retryAfter : R := shall "retryAfter" (All [F "ueUnavailableDue", F "retryAfterFromSmf"])
@[req "REQ-29514-4.2.5.8-023"]
def severalContVers8 : R := shall "contVers" (F "severalVersionsReceived")
@[req "REQ-29514-4.2.5.8-024"]
def allocationAck : Duty := cShall (F "allocationReportReceived") "acknowledge with 204 No Content"

@[req "REQ-29514-4.2.5.10-001"]
def signallingPathLoss : Duty := pShall (All [F "signallingResourcesLost", F "sub:SIGNALLING_PATH"])
  "inform the consumer of the loss of the signalling path"
@[req "REQ-29514-4.2.5.10-002"]
def signallingNotify : Duty :=
  pShall (F "signallingPathLost") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.10-003"]
def signallingEvent : R := holds "event" ["FAILED_RESOURCES_ALLOCATION"] (F "signallingPathLost")
@[req "REQ-29514-4.2.5.10-004"]
def signallingCauseInfo : R := shall "evsNotif" (All [F "RAN-NAS-Cause", F "ranNasCauseReceived",
  F "signallingPathLost"])
@[req "REQ-29514-4.2.5.10-005" "REQ-29514-4.2.5.10-006"]
def signallingAddress : R :=
  permitted "ueIpv4Addr|ueIpv6Addr|portNumber+protocol" (F "untrustedNon3gpp")
@[req "REQ-29514-4.2.5.10-007" "REQ-29514-4.2.5.10-008"]
def signallingWlan : R := permitted "twapId" (F "WLAN_Location")
@[req "REQ-29514-4.2.5.10-009"]
def signallingRanNas : R := holds "event" ["RAN_NAS_CAUSE"] (All [F "signallingPathLost",
  F "ranNasCauseReceived"])
@[req "REQ-29514-4.2.5.10-010"]
def signallingAck : Duty := cShall (F "signallingReportReceived") "acknowledge with 204 No Content"

@[req "REQ-29514-4.2.5.11-001"]
def aniNotify : Duty := pShall (F "accessInfoReceived") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.11-002"]
def aniNotification : R := shall "evsNotif" (F "accessInfoReceived")
@[req "REQ-29514-4.2.5.11-003" "REQ-29514-4.2.5.11-004"]
def aniAddress : R := permitted "ueIpv4Addr|ueIpv6Addr|portNumber+protocol" (F "untrustedNon3gpp")
@[req "REQ-29514-4.2.5.11-005" "REQ-29514-4.2.5.11-006"]
def aniWlan : R := permitted "twapId" (F "WLAN_Location")
@[req "REQ-29514-4.2.5.11-007"]
def aniNotSupported : R := holds "noNetLocSupp" ["ANR_NOT_SUPPORTED", "TZR_NOT_SUPPORTED",
  "UE_SAT_NOT_SUPPORTED", "LOC_NOT_SUPPORTED"] (F "smfReportsUnsupported")
@[req "REQ-29514-4.2.5.11-008"]
def aniEvent : R := holds "event" ["ANI_REPORT"] (F "accessInfoReceived")
/-- Access network information is reported once per request. -/
@[req "REQ-29514-4.2.5.11-009"]
def mayReportAni (pendingRequest : Bool) : Bool := pendingRequest

@[req "REQ-29514-4.2.5.12-001"]
def outOfCredit : Duty := pShall (All [F "IMS_SBI", F "noCredit", F "sub:OUT_OF_CREDIT"])
  "inform the consumer"
@[req "REQ-29514-4.2.5.12-002"]
def outOfCreditNotify : Duty := pShall (F "outOfCreditDue") "send EventsNotification as in 4.2.5.2"
@[req "REQ-29514-4.2.5.12-003" "REQ-29514-4.2.5.12-004"]
def outOfCreditEvent : R := holds "event" ["OUT_OF_CREDIT"] (F "outOfCreditDue")
@[req "REQ-29514-4.2.5.12-005"]
def outOfCredReports : R := shall "outOfCredReports" (F "outOfCreditDue")
@[req "REQ-29514-4.2.5.12-006"]
def finUnitAct : R := shall "finUnitAct" (F "outOfCreditDue")
@[req "REQ-29514-4.2.5.12-007"]
def outOfCreditAck : Duty := cShall (F "outOfCreditReceived") "acknowledge as in 4.2.5.2"

#guard notifyUri "https://af/n" == "https://af/n/notify"
#guard terminateUri "https://af/n" == "https://af/n/terminate"

/-- All duties of this block. -/
def duties : List Duty :=
  [plmnReport, accessReport, chargingReport, ackAccepted, ackRejected, ackRedirect,
    terminationAck, terminationReject, terminationRedirect, informQos, qosViaNotify, qosAck,
    qosUpdate, informDeactivation, deactivationNotify, deactivationAck, deactivationUpdate,
    usageNotify, usageAck, usageFollowUp, allocationSuccess, successNotify, altSuccessNotify,
    allocationFailure, failureNotify, ueUnavailable, unavailableNotify, allocationAck,
    signallingPathLoss, signallingNotify, signallingAck, aniNotify, outOfCredit, outOfCreditNotify,
    outOfCreditAck]
/-- All rules of this block. -/
def rules : List R :=
  [eventsNotification, eventEntry, terminationInfo, qosEvent, qosFlows, altNotSupp, altSupp,
    contVers, severalContVers, deactivationEvent, deactivationContVers, releaseCauseInfo,
    causeAddress, causeWlan, ranNasEvent, severalContVers5, usageEvent, usgRep, successEvent,
    successContVers, altSuccessEvent, succReports, altContVers, failureEvent, failedReports,
    failureContVers, unavailableEvent, unavailableReports, unavailableContVers, retryAfter,
    severalContVers8, signallingEvent, signallingCauseInfo, signallingAddress, signallingWlan,
    signallingRanNas, aniNotification, aniAddress, aniWlan, aniNotSupported, aniEvent,
    outOfCreditEvent, outOfCredReports, finUnitAct]
end FiveGLean.TS29514.Notify

