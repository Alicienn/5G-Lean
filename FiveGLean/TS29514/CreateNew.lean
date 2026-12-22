/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clauses 4.2.2.36 to 4.2.2.52: later features of session creation (extra UE addresses,
multi-modal, round trip latency, PDU Sets, delay variation, L4S, QoS timing, traffic changes)
-/

namespace FiveGLean.TS29514.CreateNew

open FiveGLean.Spec FiveGLean.TS29514

@[req "REQ-29514-4.2.2.35-001"]
def satEvent : R := holds "event" ["SAT_CATEGORY_CHG"] (F "subscribeSatCategory")
@[req "REQ-29514-4.2.2.35-002"]
def satReply : Duty := pShall (F "subscribeSatCategory") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.35-003"]
def satBackhaulCategory : R := shall "satBackhaulCategory"
  (All [F "subscribeSatCategory", F "satInfoRequested"])
@[req "REQ-29514-4.2.2.35-004"]
def satSubscription : Duty :=
  pShall (F "subscribeSatCategory") "subscribe to satellite backhaul changes"
@[req "REQ-29514-4.2.2.36-001"]
def actualList : Duty :=
  pShall (F "extraAddrReport") "report the currently allocated addresses or prefixes"
@[req "REQ-29514-4.2.2.36-002"]
def extraAddrEvent : R := holds "event" ["EXTRA_UE_ADDR"] (F "subscribeExtraAddr")
@[req "REQ-29514-4.2.2.36-003"]
def extraAddrReply : Duty := pShall (F "subscribeExtraAddr") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.36-004" "REQ-29514-4.2.2.36-005"]
def ipv4AddrList : R := shall "ipv4AddrList" (All [F "subscribeExtraAddr", F "ipv4FramedRoutes"])
@[req "REQ-29514-4.2.2.36-006"]
def ipv6PrefixList : R := shall "ipv6PrefixList"
  (All [F "subscribeExtraAddr", Any [F "ipv6FramedRoutes", F "ipv6PrefixesKept"]])
@[req "REQ-29514-4.2.2.36-007"]
def extraAddrSubscription : Duty :=
  pShall (F "subscribeExtraAddr") "subscribe to UE IP address reports"
@[req "REQ-29514-4.2.2.37-001"]
def multiModal : R := permitted "multiModalId" (All [F "MultiMedia", F "multiModalService"])
@[req "REQ-29514-4.2.2.37-002"]
def multiModalCreate : Duty :=
  cShall (F "multiModalService") "follow 4.2.2.2 for service information"
@[req "REQ-29514-4.2.2.37-003"]
def multiModalComponents : R := shall "medComponents" (F "severalMediaInService")
@[req "REQ-29514-4.2.2.37-004"]
def subComponentsOnlyFlows : Duty :=
  cShall (F "multiModalService") "describe only flows in medSubComps"
@[req "REQ-29514-4.2.2.37-005"]
def distinctMonitoring : Duty := cShall (F "distinctFlowMonitoring") "follow 4.2.2.23.2"
@[req "REQ-29514-4.2.2.38-001"]
def rtDirections : Duty := cMay (F "RTLatency") "provision round trip latency for one or two flows"
@[req "REQ-29514-4.2.2.38-002"]
def rTLatencyInd : R := permitted "rTLatencyInd" (All [F "RTLatency", F "singleFlowRt"])
/-- With two flows the sum of the one way delays must meet the round trip requirement. -/
@[req "REQ-29514-4.2.2.38-003" "REQ-29514-4.2.2.38-004"
  "REQ-29514-4.2.2.38-005" "REQ-29514-4.2.2.38-006"]
def rtMet (ulDelay dlDelay requirement : Nat) : Bool := decide (ulDelay + dlDelay ≤ requirement)
@[req "REQ-29514-4.2.2.38-007"]
def rtCorrelation : R := permitted "rTLatencyIndCorreId" (All [F "RTLatency", F "twoFlowRt"])
@[req "REQ-29514-4.2.2.38-008"]
def rtRules : Duty :=
  pMay (F "rtLatencyRequested") "provision or modify PCC rules per TS 29.512 4.2.6.2.22"

/-- With one flow the requirement is twice the single direction delay. -/
def singleFlowRequirement (oneWay : Nat) : Nat := 2 * oneWay

theorem rtMet_symmetric_budget (d : Nat) : rtMet d d (singleFlowRequirement d) = true := by
  simp [rtMet, singleFlowRequirement, Nat.two_mul]

@[req "REQ-29514-4.2.2.39-001"]
def pduSetHandlingData : Duty :=
  cMay (F "PDUSetHandling") "provide PDU Set QoS and protocol description"
@[req "REQ-29514-4.2.2.39-002"]
def pduSetQos : R := permitted "pduSetQosDl|pduSetQosUl" (F "PDUSetHandling")
@[req "REQ-29514-4.2.2.39-003" "REQ-29514-4.2.2.39-004"]
def pduSetDelayBudget : R := permitted "pduSetDelayBudget" (H "pduSetQosDl|pduSetQosUl")
/-- With ExtQoSR19 the PDU Set budgets given for a direction must also appear in the alternative
  QoS sets of that direction, and must not appear there otherwise. -/
@[req "REQ-29514-4.2.2.39-005"]
def alternativesConsistent (extR19 mainGiven altGiven : Bool) : Bool :=
  altGiven == (extR19 && mainGiven)
@[req "REQ-29514-4.2.2.39-006"]
def protoDesc : R := permitted "protoDescDl|protoDescUl" (F "PDUSetHandling")
@[req "REQ-29514-4.2.2.39-007"]
def pduSetReply : Duty := pShall (F "pduSetData") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.39-008"]
def pduSetRules : Duty := pShall (F "pduSetData") "set PDU Set handling parameters in PCC rules"

#guard alternativesConsistent true true true
#guard !alternativesConsistent false true true

@[req "REQ-29514-4.2.2.40-001"]
def batEvent : R := holds "event" ["BAT_OFFSET_INFO"] (F "subscribeBatOffset")
@[req "REQ-29514-4.2.2.40-002"]
def batRule : Duty := pShall (F "subscribeBatOffset") "set BAT offset notification in PCC rules"

@[req "REQ-29514-4.2.2.41-001" "REQ-29514-4.2.2.41-002"]
def pdvEvent : R := holds "event" ["PACK_DEL_VAR"] (F "subscribePdv")
@[req "REQ-29514-4.2.2.41-003"]
def pdvMethod : R := holds "notifMethod" ["EVENT_DETECTION", "PERIODIC"] (F "subscribePdv")
@[req "REQ-29514-4.2.2.41-004"]
def pdvReqMonParams : R := shall "pdvReqMonParams" (F "subscribePdv")
@[req "REQ-29514-4.2.2.41-005" "REQ-29514-4.2.2.41-006" "REQ-29514-4.2.2.41-007"]
def pdvThresholds : R := shall "repThreshDl|repThreshUl|repThreshRp"
  (All [F "subscribePdv", F "eventDetection"])
@[req "REQ-29514-4.2.2.41-008"]
def pdvPerMethod : Duty :=
  cShall (F "severalNotificationMethods") "send one AfEventSubscription per method"
@[req "REQ-29514-4.2.2.41-009"]
def pdvComponents : R := shall "medComponents" (F "perFlowPdv")
@[req "REQ-29514-4.2.2.41-010"]
def pdvFlows : R := shall "medSubComps+evSubsc" (F "perFlowPdv")
@[req "REQ-29514-4.2.2.41-011"]
def pdvNotDirect : R := holds "servAuthInfo" ["DIRECT_NOTIF_NOT_POSSIBLE"] (F "pdvNeedsDerivation")
@[req "REQ-29514-4.2.2.41-012" "REQ-29514-4.2.2.41-013"]
def pdvViaPcf : Duty := pShall (F "pdvNeedsDerivation")
  "no direct notification; subscribe to SMF QoS Monitoring reports"
@[req "REQ-29514-4.2.2.41-014"]
def pdvReply : Duty := pShall (F "subscribePdv") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.41-015"]
def pdvDerive : Duty :=
  pShall (F "subscribePdv") "derive delay variation from packet delay monitoring"

@[req "REQ-29514-4.2.2.42-001"]
def powerInfo : Duty := cMay (F "PowerSaving") "provide traffic information for UE power saving"
@[req "REQ-29514-4.2.2.42-002" "REQ-29514-4.2.2.42-003"]
def periods : R := permitted "periodUl|periodDl" (F "PowerSaving")
@[req "REQ-29514-4.2.2.42-004"]
def powerProtoDesc : R := permitted "protoDescDl" (F "PowerSaving")
@[req "REQ-29514-4.2.2.42-005"]
def periodicityToSmf : Duty :=
  pShall (H "periodUl|periodDl") "send periodicity information to the SMF"
@[req "REQ-29514-4.2.2.42-006"]
def powerReply : Duty := pShall (F "PowerSaving") "reply as in 4.2.2.2"

@[req "REQ-29514-4.2.2.43-001"]
def l4sInd : R := permitted "l4sInd" (F "L4S") ["UL", "DL", "UL_DL"]
@[req "REQ-29514-4.2.2.43-002"]
def l4sEvent : R := holds "event" ["L4S_SUPP"] (H "l4sInd")
@[req "REQ-29514-4.2.2.43-003"]
def l4sSmf : Duty := pMay (H "l4sInd") "indicate ECN marking for L4S to the SMF"

@[req "REQ-29514-4.2.2.44-001" "REQ-29514-4.2.2.44-002"]
def rttComponents : R := shall "medComponents+evSubsc" (F "subscribeRtTwoFlows")
@[req "REQ-29514-4.2.2.44-003"]
def rttEvent : R := holds "event" ["RT_DELAY_TWO_QOS_FLOWS"] (F "subscribeRtTwoFlows")
@[req "REQ-29514-4.2.2.44-004"]
def rttMethod : R := holds "notifMethod" ["EVENT_DETECTION", "PERIODIC"] (F "subscribeRtTwoFlows")

/-- How the two service data flows of a round trip measurement are mapped to media components. -/
structure RttMapping where
  components : Nat
  subComponents : Nat
  deriving DecidableEq, Repr

/-- Same QoS for UL and DL: one media component; one media subcomponent if the two directions have
  the same events, two if not. -/
@[req "REQ-29514-4.2.2.44-005" "REQ-29514-4.2.2.44-006"
  "REQ-29514-4.2.2.44-007" "REQ-29514-4.2.2.44-008"]
def rttMapping (sameQos sameEvents : Bool) : RttMapping :=
  if sameQos then ⟨1, if sameEvents then 1 else 2⟩ else ⟨2, 2⟩
@[req "REQ-29514-4.2.2.44-009" "REQ-29514-4.2.2.44-010"]
def rttFlowRef : R := permitted "rttFlowRef" (F "flowsInDifferentSubComponents")
@[req "REQ-29514-4.2.2.44-011" "REQ-29514-4.2.2.44-012"]
def rttSubscriptions : Duty := cMay (F "differentQosPerDirection")
  "subscribe per subcomponent, marking the monitored direction"
@[req "REQ-29514-4.2.2.44-013"]
def rttPerMethod : Duty :=
  cShall (F "severalNotificationMethods") "send one AfEventSubscription per method"
@[req "REQ-29514-4.2.2.44-014"]
def rttNotDirect : R := holds "servAuthInfo" ["DIRECT_NOTIF_NOT_POSSIBLE"] (F "rttNeedsDerivation")
@[req "REQ-29514-4.2.2.44-015" "REQ-29514-4.2.2.44-016"]
def rttViaPcf : Duty := pShall (F "rttNeedsDerivation")
  "no direct notification; subscribe to SMF QoS Monitoring reports"
@[req "REQ-29514-4.2.2.44-017"]
def rttReply : Duty := pShall (F "subscribeRtTwoFlows") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.44-018"]
def rttDerive : Duty :=
  pShall (F "subscribeRtTwoFlows") "derive round trip delay and subscribe at the SMF"

theorem rtt_different_qos_uses_two_components (e : Bool) : (rttMapping false e).components = 2 :=
  rfl

@[req "REQ-29514-4.2.2.45-001"]
def qosTiming : Duty := cShall (F "QoSTiming_5G") "indicate the period when the QoS applies"
@[req "REQ-29514-4.2.2.45-002" "REQ-29514-4.2.2.45-003"]
def qosDuration : R := permitted "qosDuration" (F "QoSTiming_5G")
/-- With a periodic QoS duration the resources are held in the first `duration` of each period,
  until the AF session is revoked. -/
@[req "REQ-29514-4.2.2.45-004" "REQ-29514-4.2.2.45-005"]
def resourcesAllocated (period duration now : Nat) (revoked : Bool) : Bool :=
  !revoked && decide (now % period < duration)
@[req "REQ-29514-4.2.2.45-006"]
def qosInactInt : R := permitted "qosInactInt" (F "QoSTiming_5G")
@[req "REQ-29514-4.2.2.45-007"]
def qosTimingReply : Duty := pShall (H "qosDuration") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.45-008"]
def qosTimingResources : Duty := pShall (H "qosDuration") "allocate and release PCC rule resources"

theorem revoked_releases (p d n : Nat) : resourcesAllocated p d n true = false := rfl

@[req "REQ-29514-4.2.2.46-001"]
def capabilityMayChange : Duty :=
  pMay (F "ngRanChanged") "see a change of QoS monitoring capability"
@[req "REQ-29514-4.2.2.46-002"]
def capEvent : R := holds "event" ["QOS_MON_CAP_REPO"] (F "subscribeMonCapability")
@[req "REQ-29514-4.2.2.46-003"]
def capTypes : R := shall "capTypes" (F "subscribeMonCapability")
@[req "REQ-29514-4.2.2.47-001"]
def mpxInfos : R := permitted "mpxMediaUlInfos|mpxMediaDlInfos" (F "MpxMedia")
@[req "REQ-29514-4.2.2.47-002"]
def mpxUnsupported : R := permitted "servAuthInfo" (All [F "MpxMedia", N (F "ueSupportsMpx")])
  ["MPX_MEDIA_NOT_SUPPORTED_IN_UE"]
@[req "REQ-29514-4.2.2.47-003"]
def mpxReply : Duty := pShall (H "mpxMediaUlInfos|mpxMediaDlInfos") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.47-004"]
def mpxRules : Duty :=
  pShall (H "mpxMediaUlInfos|mpxMediaDlInfos") "determine PCC rules for the SMF"
@[req "REQ-29514-4.2.2.48-001" "REQ-29514-4.2.2.48-002"]
def datBurstSizeInd : R := permitted "datBurstSizeInd" (F "TrafficCharChange")
@[req "REQ-29514-4.2.2.48-003"]
def burstProtoDesc : R := permitted "protoDescDl" (F "TrafficCharChange")
@[req "REQ-29514-4.2.2.48-004" "REQ-29514-4.2.2.48-005"]
def ttnbInd : R := permitted "timetoNextBurstInd" (F "TrafficCharChange")
@[req "REQ-29514-4.2.2.48-006"]
def ttnbProtoDesc : R := permitted "protoDescDl" (F "TrafficCharChange")
@[req "REQ-29514-4.2.2.48-007" "REQ-29514-4.2.2.48-008"]
def expeditedFlows : R := permitted "medComponents:sameSdfDifferentQos" (F "TrafficCharChange")
@[req "REQ-29514-4.2.2.48-009" "REQ-29514-4.2.2.48-010"]
def expTranInd : R := permitted "expTranInd" (F "TrafficCharChange") ["true", "false"]
@[req "REQ-29514-4.2.2.48-011"]
def trafficCharReply : Duty := pShall (F "TrafficCharChange") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.49-001" "REQ-29514-4.2.2.49-002"]
def onPathN6SigInfo : R := permitted "onPathN6SigInfo" (F "OnPathN6MediaInfo")
@[req "REQ-29514-4.2.2.49-003"]
def udpOption : R := permitted "protoDescDl" (F "methodConnectUdp")
@[req "REQ-29514-4.2.2.49-004"]
def moqNoSigInfo : R := shallNot "onPathN6SigInfo" (F "moqIndicated")
@[req "REQ-29514-4.2.2.49-005"]
def onPathReply : Duty := pShall (F "OnPathN6MediaInfo") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.50-001"]
def rateLimitEvent : R := holds "event" ["RATE_LIMIT_INFO_REPO"] (F "subscribeRateLimit")
@[req "REQ-29514-4.2.2.50-002"]
def rateLimitReply : Duty := pShall (F "subscribeRateLimit") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.50-003"]
def rateLimitRepo : R := shall "rateLimitRepoUl|rateLimitRepoDl"
  (All [F "subscribeRateLimit", F "authorizedBitrateKnown", N (F "reportDeferred")])
@[req "REQ-29514-4.2.2.50-004"]
def rateLimitLater : Duty :=
  pMay (F "subscribeRateLimit") "report the rate limitation later by notification"
@[req "REQ-29514-4.2.2.51-001" "REQ-29514-4.2.2.51-002"]
def healthEvent : R := holds "event" ["CN_HEALTH_MONITOR"] (F "requestCnHealth")
@[req "REQ-29514-4.2.2.51-003"]
def healthMethod : R := holds "notifMethod" ["ONE_TIME"] (F "requestCnHealth")
@[req "REQ-29514-4.2.2.51-004"]
def healthReply : Duty := pShall (F "requestCnHealth") "reply as in 4.2.2.2"
@[req "REQ-29514-4.2.2.51-005"]
def healthRequest : Duty :=
  pShall (F "requestCnHealth") "request health monitoring information from the SMF"
@[req "REQ-29514-4.2.2.52-001" "REQ-29514-4.2.2.52-002"]
def ulBrRecInd : R := permitted "ulBrRecInd" (F "ExtQoSR19")
@[req "REQ-29514-4.2.2.52-003"]
def ulBrReply : Duty := pShall (H "ulBrRecInd") "reply as in 4.2.2.2"

/-- All duties of this block. -/
def duties : List Duty :=
  [satReply, satSubscription, actualList, extraAddrReply, extraAddrSubscription, multiModalCreate,
    subComponentsOnlyFlows, distinctMonitoring, rtDirections, rtRules, pduSetHandlingData,
    pduSetReply, pduSetRules, batRule, pdvPerMethod, pdvViaPcf, pdvReply, pdvDerive, powerInfo,
    periodicityToSmf, powerReply, l4sSmf, rttSubscriptions, rttPerMethod, rttViaPcf, rttReply,
    rttDerive, qosTiming, qosTimingReply, qosTimingResources, capabilityMayChange, mpxReply,
    mpxRules, trafficCharReply, onPathReply, rateLimitReply, rateLimitLater, healthReply,
    healthRequest, ulBrReply]
/-- All rules of this block. -/
def rules : List R :=
  [satEvent, satBackhaulCategory, extraAddrEvent, ipv4AddrList, ipv6PrefixList, multiModal,
    multiModalComponents, rTLatencyInd, rtCorrelation, pduSetQos, pduSetDelayBudget, protoDesc,
    batEvent, pdvEvent, pdvMethod, pdvReqMonParams, pdvThresholds, pdvComponents, pdvFlows,
    pdvNotDirect, periods, powerProtoDesc, l4sInd, l4sEvent, rttComponents, rttEvent, rttMethod,
    rttFlowRef, rttNotDirect, qosDuration, qosInactInt, capEvent, capTypes, mpxInfos,
    mpxUnsupported, datBurstSizeInd, burstProtoDesc, ttnbInd, ttnbProtoDesc, expeditedFlows,
    expTranInd, onPathN6SigInfo, udpOption, moqNoSigInfo, rateLimitEvent, rateLimitRepo,
    healthEvent, healthMethod, ulBrRecInd]
end FiveGLean.TS29514.CreateNew

