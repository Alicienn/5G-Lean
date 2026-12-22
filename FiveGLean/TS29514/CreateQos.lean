/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.2.23 to 4.2.2.35: QoS monitoring, time sensitive communication, mission
critical services, P-CSCF restoration and required QoS at session creation
-/

namespace FiveGLean.TS29514.QosMonitoring

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.23.1-001" "REQ-29514-4.2.2.23.1-002"]
def reqQosMonParams : R := shall "reqQosMonParams" (F "packetDelayMonitoring")
@[req "REQ-29514-4.2.2.23.1-003"]
def monEvent : R := holds "event" ["QOS_MONITORING"] (F "packetDelayMonitoring")
@[req "REQ-29514-4.2.2.23.1-004"]
def monMethod : R := holds "notifMethod" ["EVENT_DETECTION", "PERIODIC"] (F "packetDelayMonitoring")
@[req "REQ-29514-4.2.2.23.1-005" "REQ-29514-4.2.2.23.1-006" "REQ-29514-4.2.2.23.1-007"]
def thresholds : R := shall "repThreshDl|repThreshUl|repThreshRp"
  (All [F "packetDelayMonitoring", F "eventDetection"])
@[req "REQ-29514-4.2.2.23.1-008"]
def notifCorreId : R := permitted "notifCorreId" (H "reqQosMonParams")
@[req "REQ-29514-4.2.2.23.1-009" "REQ-29514-4.2.2.23.1-010"]
def enhancedMonParams : R := shall "reqQosMonParams" (F "EnQoSMon")
@[req "REQ-29514-4.2.2.23.1-011" "REQ-29514-4.2.2.23.1-012"]
def enhancedEvent : R := holds "event" ["QOS_MONITORING"] (F "EnQoSMon")
@[req "REQ-29514-4.2.2.23.1-013"]
def qosMonParamType : R := shall "qosMonParamType" (F "EnQoSMon")
@[req "REQ-29514-4.2.2.23.1-014"]
def enhancedMethod : R := holds "notifMethod" ["EVENT_DETECTION", "PERIODIC"] (F "EnQoSMon")
@[req "REQ-29514-4.2.2.23.1-015" "REQ-29514-4.2.2.23.1-016" "REQ-29514-4.2.2.23.1-017"]
def directNotifInd : R := permitted "directNotifInd" (F "EnQoSMon") ["true"]
@[req "REQ-29514-4.2.2.23.1-018"]
def monitoringConsumerInfo : Duty := cMay (F "consumerSupportsQosMonitoring")
  "indicate QoS monitoring features in 3gpp-Sbi-Consumer-Info"
@[req "REQ-29514-4.2.2.23.1-019"]
def oneSubscriptionPerMethod : Duty := cShall (F "severalNotificationMethods")
  "send one AfEventSubscription per notification method"
@[req "REQ-29514-4.2.2.23.1-020"]
def monitoringReply : Duty := pShall (H "reqQosMonParams") "reply as in 4.2.2.2"

/-- How the QoS monitoring reports reach the consumer. -/
inductive Delivery where
  | directFromUpf
  | viaPcf
  deriving DecidableEq, Repr

/-- Direct notification requires a request for it and no parameter that the PCF must derive (packet
  delay variation, or round trip delay over two service data flows that cannot be consolidated). -/
@[req "REQ-29514-4.2.2.23.1-021"]
def delivery (directRequested pcfDerives : Bool) : Delivery :=
  if directRequested && !pcfDerives then .directFromUpf else .viaPcf

@[req "REQ-29514-4.2.2.23.1-022"]
def monitoringRule : Duty :=
  pShall (H "reqQosMonParams") "set QoS monitoring subscription in the PCC rule"

theorem pcf_derived_not_direct (d : Bool) : delivery d true = .viaPcf := by
  cases d <;> rfl

@[req "REQ-29514-4.2.2.23.2-001"]
def sdfComponents : R := shall "medComponents" (F "perFlowMonitoring")
@[req "REQ-29514-4.2.2.23.2-002"]
def sdfMonitoring : R := shall "medSubComps+evSubsc" (F "perFlowMonitoring")
@[req "REQ-29514-4.2.2.23.2-003"]
def sdfNotDirect : Duty := pShall (F "directNotificationRefused")
  "subscribe to SMF reports instead of direct notification"
@[req "REQ-29514-4.2.2.23.2-004"]
def sdfRule : Duty :=
  pShall (F "perFlowMonitoring") "set QoS monitoring subscription in the PCC rules"

/-- All duties of this block. -/
def duties : List Duty :=
  [monitoringConsumerInfo, oneSubscriptionPerMethod, monitoringReply, monitoringRule,
    sdfNotDirect, sdfRule]
/-- All rules of this block. -/
def rules : List R :=
  [reqQosMonParams, monEvent, monMethod, thresholds, notifCorreId, enhancedMonParams,
    enhancedEvent, qosMonParamType, enhancedMethod, directNotifInd, sdfComponents, sdfMonitoring]
end FiveGLean.TS29514.QosMonitoring

namespace FiveGLean.TS29514.Tsc

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.24-001"]
def tscaiAllowed : Duty := cMay (F "TimeSensitiveNetworking") "provide TSCAI input and QoS data"
@[req "REQ-29514-4.2.2.24-002"]
def deriveTscai : Duty :=
  cShall (F "tscStream") "derive TSCAI input and QoS related data per stream"
@[req "REQ-29514-4.2.2.24-003"]
def tsctsfDerive : Duty :=
  cMay (F "consumerIsTsctsf") "determine TSCAI input from AF or NEF information"
@[req "REQ-29514-4.2.2.24-004"]
def tscaiInput : R := permitted "tscaiInputUl|tscaiInputDl" (F "tscStream")
@[req "REQ-29514-4.2.2.24-005"]
def tscPeriodicity : R := permitted "periodicity" (H "tscaiInputUl|tscaiInputDl")
@[req "REQ-29514-4.2.2.24-006"]
def burstArrivalTime : R := permitted "burstArrivalTime" (H "tscaiInputUl|tscaiInputDl")
@[req "REQ-29514-4.2.2.24-007"]
def tscFlowFilters : Duty :=
  cShall (F "tscStream") "encode flows in ethfDescs or fDescs of medSubComps"
@[req "REQ-29514-4.2.2.24-008"]
def tscaiTimeDom : R := permitted "tscaiTimeDom" (F "TimeSensitiveCommunication")
@[req "REQ-29514-4.2.2.24-009"]
def capBatAdaptation : R := permitted "capBatAdaptation" (F "EnTSCAC")
@[req "REQ-29514-4.2.2.24-010"]
def batOffsetEvent : R := holds "event" ["BAT_OFFSET_INFO"] (All [F "EnTSCAC", F "wantsBatOffset"])
@[req "REQ-29514-4.2.2.24-011" "REQ-29514-4.2.2.24-012"]
def tsnQos : R := permitted "tsnQos" (F "tscStream")
@[req "REQ-29514-4.2.2.24-013"]
def maxBitrates : R := permitted "marBwUl+marBwDl" (F "tscStream")
@[req "REQ-29514-4.2.2.24-014"]
def minBitrates : R := permitted "mirBwUl+mirBwDl" (All [F "tscStream", N (F "ieeeTsn")])
@[req "REQ-29514-4.2.2.24-015"]
def tscQosReference : R := permitted "qosReference"
  (All [F "TimeSensitiveCommunication", F "AuthorizationWithRequiredQoS"])
@[req "REQ-29514-4.2.2.24-016"]
def tscAltSerReqs : R := permitted "altSerReqs" (F "supportsAlternativeQos")
@[req "REQ-29514-4.2.2.24-017"]
def tscAltSerReqsData : R := permitted "altSerReqsData"
  (All [F "TimeSensitiveCommunication", F "AltSerReqsWithIndQoS", F "individualQos"])
@[req "REQ-29514-4.2.2.24-018"]
def tscReply : Duty := pShall (F "tscStream") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.24-019"]
def tscRuleCheck : Duty := pShall (F "tscStream") "check whether PCC rules are required"
@[req "REQ-29514-4.2.2.24-020"]
def tscProvisioning : Duty :=
  pShall (F "pccRulesRequired") "provision PCC rules to SMF per TS 29.512"

@[req "REQ-29514-4.2.2.25-001"]
def receiveTscManagement : Duty :=
  pMay (F "tscPduSession") "receive TSC node and port management information"
@[req "REQ-29514-4.2.2.25-002"]
def sendManagement : Duty :=
  cMay (Any [F "TimeSensitiveNetworking", F "TimeSensitiveCommunication"])
  "provide UMIC and PMICs with a Create"
@[req "REQ-29514-4.2.2.25-003" "REQ-29514-4.2.2.25-004"]
def pmic : R := permitted "tsnPortManContDstt|tsnPortManContNwtts" (F "tscManagement")
@[req "REQ-29514-4.2.2.25-005"]
def pmicContent : R := shall "portManCont+portNum" (H "tsnPortManContDstt|tsnPortManContNwtts")
@[req "REQ-29514-4.2.2.25-006"]
def umic : R := permitted "tsnBridgeManCont" (F "tscManagement")
@[req "REQ-29514-4.2.2.25-007"]
def tscNotif : R := permitted "tscNotifUri+tscNotifCorreId" (F "ExposureToTSC")
@[req "REQ-29514-4.2.2.25-008"]
def forwardManagement : Duty :=
  pShall (F "tscManagement") "provide the containers for the PDU session"

@[req "REQ-29514-4.2.2.26-001" "REQ-29514-4.2.2.26-002"]
def mcsId : R := permitted "mcsId" (F "mcsSession")
@[req "REQ-29514-4.2.2.26-003"]
def mcsResPrio : R := shall "resPrio" (H "mcsId")
@[req "REQ-29514-4.2.2.26-004"]
def mcsPriorityHeader : Duty := cShall (All [H "mcsId", F "supportsSbiMessagePriority"])
  "include 3gpp-Sbi-Message-Priority header"
@[req "REQ-29514-4.2.2.26-005"]
def mcsPrioritize : Duty := pShall (H "mcsId") "prioritise the MCS session per TS 29.512"

/-- All duties of this block. -/
def duties : List Duty :=
  [tscaiAllowed, deriveTscai, tsctsfDerive, tscFlowFilters, tscReply, tscRuleCheck,
    tscProvisioning, receiveTscManagement, sendManagement, forwardManagement, mcsPriorityHeader,
    mcsPrioritize]
/-- All rules of this block. -/
def rules : List R :=
  [tscaiInput, tscPeriodicity, burstArrivalTime, tscaiTimeDom, capBatAdaptation, batOffsetEvent,
    tsnQos, maxBitrates, minBitrates, tscQosReference, tscAltSerReqs, tscAltSerReqsData, pmic,
    pmicContent, umic, tscNotif, mcsId, mcsResPrio]
end FiveGLean.TS29514.Tsc

namespace FiveGLean.TS29514.PcscfRestoration

open FiveGLean.Spec FiveGLean.TS29514

/-- The response of the P-CSCF restoration custom operation. -/
inductive Response where
  | noContent
  | error (status : Nat) (cause : String)
  deriving DecidableEq, Repr

/-- A `PcscfRestorationRequestData`: an IP address, with the disambiguating attributes, or a SUPI
  and DNN. -/
structure Request where
  ip : Option Nat
  ipUnique : Bool
  ipDomain : Option Nat
  sliceInfo : Option Nat
  supi : Option Nat
  dnn : Option Nat

@[req "REQ-29514-4.2.2.27-001"]
def invokeRestoration : Duty := cShall (F "pcscfRestorationNeeded") "POST pcscf-restoration"
/-- A request identifies the UE by address (with `ipDomain` or `sliceInfo` if the address is not
  unique, when available) or else by SUPI and DNN. -/
@[req "REQ-29514-4.2.2.27-002" "REQ-29514-4.2.2.27-003"]
def valid (r : Request) : Bool :=
  (r.ip.isSome && (r.ipUnique || r.ipDomain.isSome || r.sliceInfo.isSome)) ||
    (r.supi.isSome && r.dnn.isSome)

/-- The PCF rejects with PDU_SESSION_NOT_AVAILABLE when it cannot identify the PDU session, and
  otherwise acknowledges with 204. -/
@[req "REQ-29514-4.2.2.27-004" "REQ-29514-4.2.2.27-005" "REQ-29514-4.2.2.27-006"]
def respond (sessionFound : Bool) : Response :=
  if sessionFound then .noContent else .error 500 "PDU_SESSION_NOT_AVAILABLE"

@[req "REQ-29514-4.2.2.27-007"]
def forwardRestoration : Duty :=
  pShall (F "pduSessionIdentified") "request P-CSCF restoration from the SMF"

#guard respond false == .error 500 "PDU_SESSION_NOT_AVAILABLE"
#guard !valid ⟨some 1, false, none, none, none, none⟩

/-- All duties of this block. -/
def duties : List Duty :=
  [invokeRestoration, forwardRestoration]
end FiveGLean.TS29514.PcscfRestoration

namespace FiveGLean.TS29514.RequiredQos

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.28-001"]
def maxPacketLossRate : R := permitted "maxPacketLossRateUl|maxPacketLossRateDl" (F "CHEM")
@[req "REQ-29514-4.2.2.29-001"]
def flusId : R := permitted "flusId" (F "FLUS")
@[req "REQ-29514-4.2.2.29-002"]
def flusQos : R := permitted "desMaxLatency|desMaxLoss" (H "flusId")
@[req "REQ-29514-4.2.2.30-001"]
def epsFallbackEvent : R := holds "event" ["EPS_FALLBACK"] (F "subscribeEpsFallback")
@[req "REQ-29514-4.2.2.30-002"]
def epsFallbackWithVoice : Duty :=
  cShall (F "subscribeEpsFallback") "provide voice service information"
@[req "REQ-29514-4.2.2.30-003"]
def epsFallbackReply : Duty := pShall (F "subscribeEpsFallback") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.30-004"]
def epsFallbackRule : Duty :=
  pShall (F "subscribeEpsFallback") "set EPS Fallback report in PCC rules"
@[req "REQ-29514-4.2.2.31-001"]
def tsnBridgeEvent : R := holds "event" ["TSN_BRIDGE_INFO"] (F "subscribeTscNode")
@[req "REQ-29514-4.2.2.31-002"]
def tscNodeReply : Duty := pShall (F "subscribeTscNode") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.31-003"]
def tscNodeNotif : Duty := pShall (All [F "subscribeTscNode", F "storedUpdatedContainers"])
  "report unreported containers in evsNotif"
@[req "REQ-29514-4.2.2.31-004"]
def tscNodeSubscription : Duty :=
  pShall (F "subscribeTscNode") "subscribe to containers if not already done"
@[req "REQ-29514-4.2.2.32-001"]
def qosReference : R := permitted "qosReference" (F "AuthorizationWithRequiredQoS")
/-- Alternative QoS references are ordered by priority: the lower the index, the higher. -/
@[req "REQ-29514-4.2.2.32-002"]
def preferred {α : Type} (alternatives : List α) : Option α := alternatives.head?
@[req "REQ-29514-4.2.2.32-003"]
def altSerReqsData : R := permitted "altSerReqsData"
  (All [F "AltSerReqsWithIndQoS", F "individualQos", N (H "altSerReqs")])
@[req "REQ-29514-4.2.2.32-004"]
def disUeNotif : R := permitted "disUeNotif" (F "DisableUENotification") ["true", "false"]
@[req "REQ-29514-4.2.2.32-005"]
def alternativeSubscriptions : Duty := cShall (Any [H "altSerReqs", H "altSerReqsData"])
  "subscribe to resource allocation and QoS notification control"
@[req "REQ-29514-4.2.2.32-006"]
def requiredQosRules : Duty := pMay (Any [H "qosReference", H "altSerReqs", H "altSerReqsData"])
  "provision or modify PCC rules"
@[req "REQ-29514-4.2.2.32-007"]
def requiredQosReply : Duty := pShall (H "qosReference") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.33-001"]
def qosHint : R := permitted "desMaxLatency|desMaxLoss" (F "QoSHint")
@[req "REQ-29514-4.2.2.34-001"]
def reallocationEvent : R := holds "event" ["REALLOCATION_OF_CREDIT"] (F "subscribeReallocation")
@[req "REQ-29514-4.2.2.34-002"]
def reallocationRule : Duty :=
  pShall (F "subscribeReallocation") "set reallocation notification in PCC rules"
@[req "REQ-29514-4.2.2.34-003"]
def reallocationReply : Duty := pShall (F "subscribeReallocation") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [epsFallbackWithVoice, epsFallbackReply, epsFallbackRule, tscNodeReply, tscNodeNotif,
    tscNodeSubscription, alternativeSubscriptions, requiredQosRules, requiredQosReply,
    reallocationRule, reallocationReply]
/-- All rules of this block. -/
def rules : List R :=
  [maxPacketLossRate, flusId, flusQos, epsFallbackEvent, tsnBridgeEvent, qosReference,
    altSerReqsData, disUeNotif, qosHint, reallocationEvent]
end FiveGLean.TS29514.RequiredQos

