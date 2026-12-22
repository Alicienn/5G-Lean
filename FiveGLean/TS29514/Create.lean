/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clause 4.2.2: Npcf_PolicyAuthorization_Create, request, session binding and response
-/

namespace FiveGLean.TS29514.Create

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.1.3.1-001"]
def monitoringSubscription : Duty :=
  pMay (F "consumerRequestsMonitoring") "notify delay and congestion"
@[req "REQ-29514-4.1.3.1-002"]
def receiveRoutingRequirements : Duty :=
  pMay (F "consumerSendsRouting") "accept routing requirements"
@[req "REQ-29514-4.1.3.1-003"]
def receiveAlternativeQos : Duty := pMay (F "consumerSendsQos") "notify guaranteed QoS target"
@[req "REQ-29514-4.1.3.1-004"]
def receivePduSetQos : Duty :=
  pMay (F "pduSetHandlingEnabled") "derive PCC policy from PDU set info"
@[req "REQ-29514-4.1.3.2-001"]
def pcfForUeMayDiffer : Duty := pMay (F "splitPcfDeployment") "be served by distinct PCFs"
@[req "REQ-29514-4.1.3.2-002"]
def pcfForUeSubscribes : Duty :=
  pMay (Any [F "accessPolicyDependsOnTraffic", F "urspAdjustedByReports"])
  "subscribe to PDU session PCF events"

@[req "REQ-29514-4.2.2.2-001"]
def invokeCreate : Duty :=
  cShall (All [F "newSession", F "mediaInfoAvailable", F "needsPccControl"])
  "POST app-sessions"
@[req "REQ-29514-4.2.2.2-002"]
def ascReqData : R := shall "ascReqData" T
@[req "REQ-29514-4.2.2.2-003"]
def ueAddressV4 : R := shall "ueIpv4" (All [F "ipSession", N (H "ueIpv6")])
@[req "REQ-29514-4.2.2.2-003"]
def ueAddressV6 : R := shall "ueIpv6" (All [F "ipSession", N (H "ueIpv4")])
@[req "REQ-29514-4.2.2.2-003"]
def ueMac : R := shall "ueMac" (F "ethernetSession")
@[req "REQ-29514-4.2.2.2-003"]
def tsnMac : R := permitted "ueMac" (All [F "ethernetSession",
  Any [F "TimeSensitiveNetworking", F "TimeSensitiveCommunication"]]) ["dsTtPortMac"]
@[req "REQ-29514-4.2.2.2-004"]
def medComponents : R := shall "medComponents" (F "serviceInfoAvailable")
@[req "REQ-29514-4.2.2.2-005"]
def fStatusPerComponent : Duty := cShall (H "medComponents") "indicate fStatus per media component"
@[req "REQ-29514-4.2.2.2-006"]
def filtersInSubComponents : Duty := cShall (F "flowFiltersAvailable")
  "give flow filters in medSubComps, one UL and or DL per subcomponent"
@[req "REQ-29514-4.2.2.2-007" "REQ-29514-4.2.2.2-008"]
def monitoringSubscriptionLevel : Duty :=
  cMay (F "EnQoSMon") "evSubsc in MediaSubComponent or ReqData"
@[req "REQ-29514-4.2.2.2-009"]
def requiredQosInfo : Duty :=
  cMay (F "AuthorizationWithRequiredQoS") "put required QoS in MediaComponent"
@[req "REQ-29514-4.2.2.2-010" "REQ-29514-4.2.2.2-011"]
def afAppId : R := permitted "afAppId" T
@[req "REQ-29514-4.2.2.2-013"]
def appDetection : Duty := pMay (H "afAppId") "trigger SMF and UPF application detection"
@[req "REQ-29514-4.2.2.2-014"]
def afChargId : R := permitted "afChargId" (F "IMS_SBI")
@[req "REQ-29514-4.2.2.2-015"]
def tscInfo : Duty := cMay (Any [F "TimeSensitiveNetworking", F "TimeSensitiveCommunication"])
  "provide TSC information"
@[req "REQ-29514-4.2.2.2-016"]
def multiModalId : R := permitted "multiModalId" (F "MultiMedia")
@[req "REQ-29514-4.2.2.2-017"]
def pduSetData : Duty := cMay (F "PDUSetHandling") "provide PDU set handling data"
@[req "REQ-29514-4.2.2.2-018"]
def powerSavingData : Duty :=
  cMay (F "PowerSaving") "provide traffic periodicity and protocol description"
@[req "REQ-29514-4.2.2.2-019"]
def evSubsc : R := permitted "evSubsc" T
@[req "REQ-29514-4.2.2.2-020"]
def subscriptionContent : Duty := cShall (H "evSubsc") "set events and notifUri"
@[req "REQ-29514-4.2.2.2-021"]
def notifUri : R := shall "notifUri" T
@[req "REQ-29514-4.2.2.2-022"]
def errorResponse : Duty :=
  pShall (Any [F "internalError", F "requestError"]) "send HTTP error response"
@[req "REQ-29514-4.2.2.2-023"]
def sessionBinding : Duty :=
  pShall (All [F "createReceived", N (F "internalError"), N (F "requestError")])
  "apply session binding"
@[req "REQ-29514-4.2.2.2-024"]
def bindingAddress : Duty := cShall (F "createReceived") "give UE IP or MAC address for binding"
@[req "REQ-29514-4.2.2.2-025"]
def dnn : R := permitted "dnn" (F "availableForBinding")
@[req "REQ-29514-4.2.2.2-025"]
def supi : R := permitted "supi" (F "availableForBinding")
@[req "REQ-29514-4.2.2.2-025"]
def gpsi : R := permitted "gpsi" (F "availableForBinding")
@[req "REQ-29514-4.2.2.2-025"]
def sliceInfo : R := permitted "sliceInfo" (F "availableForBinding")
@[req "REQ-29514-4.2.2.2-026"]
def ipDomain : R := permitted "ipDomain" T
@[req "REQ-29514-4.2.2.2-027"]
def bindingFailed : Reject := rej 500 "PDU_SESSION_NOT_AVAILABLE" (F "bindingFailed")
@[req "REQ-29514-4.2.2.2-028"]
def storeServiceInfo : Duty := pShall (H "medComponents") "store service information"
@[req "REQ-29514-4.2.2.2-029" "REQ-29514-4.2.2.2-030"]
def policyDecision : Duty := pShall (H "medComponents") "process per operator policy and resPrio"
@[req "REQ-29514-4.2.2.2-031" "REQ-29514-4.2.2.2-032"]
def notAuthorized : Reject := rej 403 "REQUESTED_SERVICE_NOT_AUTHORIZED" (F "serviceInfoRejected")
@[req "REQ-29514-4.2.2.2-033"]
def acceptableInfo : Duty := pMay (F "serviceInfoRejected") "include acceptableServInfo"
@[req "REQ-29514-4.2.2.2-034"]
def networkFailure : Reject := rej 403 "TEMPORARY_NETWORK_FAILURE"
  (Any [F "temporaryNetworkFailure", All [F "SmfFailureDetection", F "smfFailed"]])
@[req "REQ-29514-4.2.2.2-035"]
def temporarilyNotAuthorized : Reject := mayRej 403 "REQUESTED_SERVICE_TEMPORARILY_NOT_AUTHORIZED"
  (F "temporaryCongestion")
@[req "REQ-29514-4.2.2.2-036"]
def retryAfter : Duty := pMay (F "temporaryCongestion") "include Retry-After header"
@[req "REQ-29514-4.2.2.2-038"]
def invalidServiceInfo : Reject := rej 400 "INVALID_SERVICE_INFORMATION" (F "serviceInfoInvalid")
@[req "REQ-29514-4.2.2.2-039"]
def filterRestrictions : Reject := rej 400 "FILTER_RESTRICTIONS" (F "filterRestrictionsViolated")
@[req "REQ-29514-4.2.2.2-040"]
def duplicatedAfSession : Reject := rej 400 "DUPLICATED_AF_SESSION" (F "afChargIdInUse")
@[req "REQ-29514-4.2.2.2-041"]
def invalidSignalingPath : Reject := rej 403 "INVALID_SIGNALING_PATH"
  (All [F "SignalingPathValidation", F "originNefOrAf", F "tsctsfRequired"])
@[req "REQ-29514-4.2.2.2-042"]
def qosNotSupportedInPlmn : Reject := mayRej 403 "REQUEST_QOS_NOT_SUPPORTED_IN_PLMN"
  (All [F "VPLMNErrorRep", F "requiredQosUnsupportedInPlmn"])
@[req "REQ-29514-4.2.2.2-043"]
def reflectiveQos : Reject := rej 403 "REFLECTIVE_QOS_NOT_SUPPORTED_IN_UE"
  (All [F "TrafficCharChange", F "expeditedWithReflectiveQos", N (F "ueSupportsReflectiveQos")])
@[req "REQ-29514-4.2.2.2-044"]
def mpxNotSupported : Reject := mayRej 403 "MPX_MEDIA_NOT_SUPPORTED_IN_UE"
  (All [F "MpxMedia", F "uplinkMediaFlows", N (F "ueSupportsMpx")])
@[req "REQ-29514-4.2.2.2-045"]
def ulBitrateRecommendation : Duty := cMay (F "ExtQoSR19") "indicate RAN UL bitrate recommendation"
@[req "REQ-29514-4.2.2.2-046"]
def ipFilters : Duty := cShall (All [F "ipSession", F "flowFiltersAvailable"])
  "give source and destination addresses and ports in fDescs"
@[req "REQ-29514-4.2.2.2-046"]
def ethFilters : Duty := cShall (All [F "ethernetSession", F "flowFiltersAvailable"])
  "give Ethernet packet filters in ethfDescs"
@[req "REQ-29514-4.2.2.2-047"]
def tosClass : Duty := cMay (F "ipSession") "give tosTrCl with fDescs"
@[req "REQ-29514-4.2.2.2-048"]
def priorityLevels : Duty := cMay T "give resPrio at session and component level"
@[req "REQ-29514-4.2.2.2-049"]
def pccRuleCheck : Duty := pShall (F "serviceInfoAccepted") "check whether PCC rules are required"
@[req "REQ-29514-4.2.2.2-050"]
def pccProvisioning : Duty :=
  pShall (F "pccRulesRequired") "provision PCC rules to SMF per TS 29.512"
@[req "REQ-29514-4.2.2.2-051"]
def smfSubscription : Duty :=
  pMay (F "subscriptionReceived") "subscribe to PDU session events at SMF"
@[req "REQ-29514-4.2.2.2-052" "REQ-29514-4.2.2.2-053"
  "REQ-29514-4.2.2.2-054" "REQ-29514-4.2.2.2-055"]
def createdResponse : Duty :=
  pShall (F "contextCreated") "201 Created with Location and AppSessionContext"
@[req "REQ-29514-4.2.2.2-056"]
def locationUri : Duty := pShall (F "contextCreated") "Location is the individual app session URI"
@[req "REQ-29514-4.2.2.2-057"]
def subResourceUri : Duty := cShall (F "eventsSubscriptionCreated") "append /events-subscription"
@[req "REQ-29514-4.2.2.2-058"]
def representation : Duty := pShall (F "contextCreated") "return the created representation"
@[req "REQ-29514-4.2.2.2-059"]
def evsNotifPlmn : Duty :=
  pShall (All [F "sub:PLMN_CHG", F "plmnIdKnown"]) "report PLMN_CHG with plmnId"
@[req "REQ-29514-4.2.2.2-059"]
def evsNotifAccess : Duty := pShall (All [F "sub:ACCESS_TYPE_CHANGE", F "accessTypeKnown"])
  "report ACCESS_TYPE_CHANGE"
@[req "REQ-29514-4.2.2.2-060"]
def evsNotifCharging : Duty := pShall (All [F "IMS_SBI", F "sub:CHARGING_CORRELATION"])
  "report CHARGING_CORRELATION"
@[req "REQ-29514-4.2.2.2-060"]
def evsNotifReach : Duty := pShall (All [F "UEUnreachable", F "sub:UE_REACH_STATUS_CH"])
  "report UE_REACH_STATUS_CH with ueReachStatus"
@[req "REQ-29514-4.2.2.2-061"]
def ackOrdering : Duty :=
  pShould (F "pccRulesRequired") "acknowledge before or with PCC provisioning"

/-- The application identifier in force for a media component: the component level wins. -/
@[req "REQ-29514-4.2.2.2-012"]
def effectiveAfAppId (session component : Option String) : Option String :=
  component.or session
/-- After a Retry-After answer, the same service information is not sent again before the
  interval has elapsed. -/
@[req "REQ-29514-4.2.2.2-037"]
def maySend (now rejectedAt retryAfter : Nat) (sameInfo : Bool) : Bool :=
  !sameInfo || decide (rejectedAt + retryAfter ≤ now)
/-- The requested priority when `resPrio` is absent is PRIO_1. -/
@[req "REQ-29514-4.2.2.2-048"]
def effectivePriority (resPrio : Option Nat) : Nat := resPrio.getD 1

theorem component_afAppId_wins (s : Option String) (c : String) :
    effectiveAfAppId s (some c) = some c := rfl

theorem no_early_resend (now t r : Nat) (h : now < t + r) : maySend now t r true = false := by
  simp [maySend]; omega

/-- All duties of this block. -/
def duties : List Duty :=
  [monitoringSubscription, receiveRoutingRequirements, receiveAlternativeQos, receivePduSetQos,
    pcfForUeMayDiffer, pcfForUeSubscribes, invokeCreate, fStatusPerComponent,
    filtersInSubComponents, monitoringSubscriptionLevel, requiredQosInfo, appDetection, tscInfo,
    pduSetData, powerSavingData, subscriptionContent, errorResponse, sessionBinding, bindingAddress,
    storeServiceInfo, policyDecision, acceptableInfo, retryAfter, ulBitrateRecommendation,
    ipFilters, ethFilters, tosClass, priorityLevels, pccRuleCheck, pccProvisioning, smfSubscription,
    createdResponse, locationUri, subResourceUri, representation, evsNotifPlmn, evsNotifAccess,
    evsNotifCharging, evsNotifReach, ackOrdering]
/-- All rules of this block. -/
def rules : List R :=
  [ascReqData, ueAddressV4, ueAddressV6, ueMac, tsnMac, medComponents, afAppId, afChargId,
    multiModalId, evSubsc, notifUri, dnn, supi, gpsi, sliceInfo, ipDomain]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [bindingFailed, notAuthorized, networkFailure, temporarilyNotAuthorized, invalidServiceInfo,
    filterRestrictions, duplicatedAfSession, invalidSignalingPath, qosNotSupportedInPlmn,
    reflectiveQos, mpxNotSupported]
end FiveGLean.TS29514.Create

