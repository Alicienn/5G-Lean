/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.40 to 6.1.6.2.70: auxiliary data types

Exemption, N4, tunnelling, rate status, MO/MT data, QoS and retrieval types.
Value lists are string tags; presence conditions are facts.
-/

namespace FiveGLean.TS29502.Data

open FiveGLean.Spec

namespace ExemptionInd

inductive A where
  | dnnCongestion | snssaiOnlyCongestion | snssaiDnnCongestion
  deriving DecidableEq, Repr

inductive F where
  | dnnExempted | snssaiExempted | snssaiDnnExempted
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.40-001"]
def dnnCongestion : Rule A F String := shall .dnnCongestion (.is .dnnExempted) ["true"]
@[req "REQ-29502-6.1.6.2.40-002"]
def snssaiOnlyCongestion : Rule A F String :=
  shall .snssaiOnlyCongestion (.is .snssaiExempted) ["true"]
@[req "REQ-29502-6.1.6.2.40-003"]
def snssaiDnnCongestion : Rule A F String :=
  shall .snssaiDnnCongestion (.is .snssaiDnnExempted) ["true"]

def rules : List (Rule A F String) := [dnnCongestion, snssaiOnlyCongestion, snssaiDnnCongestion]

end ExemptionInd

namespace PsaInformation

inductive A where
  | psaInd | dnaiList | ueIpv6Prefix | psaUpfId
  deriving DecidableEq, Repr

inductive F where
  | hasIsmf | psaAndUlClOrBp | ipv6MultiHoming | psaUpfInserted
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.41-001"]
def psaInd : Rule A F String :=
  shall .psaInd (.is .hasIsmf) ["PSA and UL CL/BP inserted", "PSA and UL CL/BP removed",
    "PSA only inserted", "PSA only removed"]
@[req "REQ-29502-6.1.6.2.41-002"]
def dnaiList : Rule A F String := shall .dnaiList .always
@[req "REQ-29502-6.1.6.2.41-003"]
def ueIpv6Prefix : Rule A F String :=
  shall .ueIpv6Prefix (.and (.is .psaAndUlClOrBp) (.is .ipv6MultiHoming))
@[req "REQ-29502-6.1.6.2.41-004" "REQ-29502-6.1.6.2.41-005"]
def psaUpfId : Rule A F String := shall .psaUpfId (.is .psaUpfInserted)

def rules : List (Rule A F String) := [psaInd, dnaiList, ueIpv6Prefix, psaUpfId]

end PsaInformation

namespace DnaiInformation

inductive A where
  | dnai | noDnaiChangeInd | noLocalPsaChangeInd
  deriving DecidableEq, Repr

inductive F where
  | insertionControlledByIsmf
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.42-001" "REQ-29502-6.1.6.2.42-002"
  "REQ-29502-6.1.6.2.42-003" "REQ-29502-6.1.6.2.42-004"]
def noDnaiChangeInd : Rule A F String :=
  shall .noDnaiChangeInd (.is .insertionControlledByIsmf) ["true", "false"]
@[req "REQ-29502-6.1.6.2.42-005" "REQ-29502-6.1.6.2.42-006"
  "REQ-29502-6.1.6.2.42-007" "REQ-29502-6.1.6.2.42-008"]
def noLocalPsaChangeInd : Rule A F String :=
  shall .noLocalPsaChangeInd (.is .insertionControlledByIsmf) ["true", "false"]

def rules : List (Rule A F String) := [noDnaiChangeInd, noLocalPsaChangeInd]

end DnaiInformation

namespace N4Information

inductive A where
  | n4MessageType | n4MessagePayload | n4DnaiInfo | psaUpfId | ulClBpId | n9UlPdrIdList
  deriving DecidableEq, Repr

inductive F where
  | relatesToPsa | multipleLocalPsas | ulClBpIdentified | easContinuityOnUlClRelocation
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.43-001"]
def n4MessageType : Rule A F String := shall .n4MessageType .always
@[req "REQ-29502-6.1.6.2.43-002"]
def n4MessagePayload : Rule A F String := shall .n4MessagePayload .always
@[req "REQ-29502-6.1.6.2.43-003" "REQ-29502-6.1.6.2.43-004"]
def n4DnaiInfo : Rule A F String := shall .n4DnaiInfo (.is .relatesToPsa)
@[req "REQ-29502-6.1.6.2.43-005" "REQ-29502-6.1.6.2.43-006"]
def psaUpfId : Rule A F String := permitted .psaUpfId (.is .multipleLocalPsas)
@[req "REQ-29502-6.1.6.2.43-007"]
def ulClBpId : Rule A F String := permitted .ulClBpId (.is .ulClBpIdentified)
@[req "REQ-29502-6.1.6.2.43-008" "REQ-29502-6.1.6.2.43-009"]
def n9UlPdrIdList : Rule A F String :=
  shall .n9UlPdrIdList (.is .easContinuityOnUlClRelocation)

def rules : List (Rule A F String) :=
  [n4MessageType, n4MessagePayload, n4DnaiInfo, psaUpfId, ulClBpId, n9UlPdrIdList]

end N4Information

namespace IndirectDataForwardingTunnelInfo

inductive A where
  | ipv4Addr | ipv6Addr | gtpTeid | drbId | additionalTnlNb
  deriving DecidableEq, Repr

inductive F where
  | forSpecificDrb | additionalForMultiConnectivity
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.44-001" "REQ-29502-6.1.6.2.44-002" "REQ-29502-6.1.6.2.44-003"]
def ipv4Addr : Rule A F String := shall .ipv4Addr (.not (.has .ipv6Addr))
@[req "REQ-29502-6.1.6.2.44-004" "REQ-29502-6.1.6.2.44-005" "REQ-29502-6.1.6.2.44-006"]
def ipv6Addr : Rule A F String := shall .ipv6Addr (.not (.has .ipv4Addr))
/-- One TEID, shared by both addresses. -/
@[req "REQ-29502-6.1.6.2.44-007" "REQ-29502-6.1.6.2.44-008"]
def gtpTeid : Rule A F String := shall .gtpTeid .always
@[req "REQ-29502-6.1.6.2.44-009"]
def drbId : Rule A F String := shall .drbId (.is .forSpecificDrb)
@[req "REQ-29502-6.1.6.2.44-010"]
def drbIdExclusion : Rule A F String := shallNot .drbId (.has .additionalTnlNb)
@[req "REQ-29502-6.1.6.2.44-011" "REQ-29502-6.1.6.2.44-012"]
def additionalTnlNb : Rule A F String :=
  shall .additionalTnlNb (.is .additionalForMultiConnectivity) ["1", "2", "3"]
@[req "REQ-29502-6.1.6.2.44-013"]
def additionalExclusion : Rule A F String := shallNot .additionalTnlNb (.has .drbId)

def rules : List (Rule A F String) :=
  [ipv4Addr, ipv6Addr, gtpTeid, drbId, drbIdExclusion, additionalTnlNb, additionalExclusion]

#guard !valid rules (ctx []) (msg [(.gtpTeid, "01")])
#guard valid rules (ctx []) (msg [(.gtpTeid, "01"), (.ipv6Addr, "::1")])
#guard !valid rules (ctx []) (msg [(.gtpTeid, "01"), (.ipv4Addr, "a"), (.drbId, "1"),
  (.additionalTnlNb, "1")])

end IndirectDataForwardingTunnelInfo

/-! The rate control statuses, shared by `SmContextReleasedData` and `ReleasedData`. -/
namespace RateStatus

inductive A where
  | smallDataRateStatus | apnRateStatus | n4Info | n4InfoExt1 | n4InfoExt2
  deriving DecidableEq, Repr

inductive F where
  | ciotSupported | smallDataStatusAvailable | apnStatusAvailable | n4ForIsmfPsa
  deriving DecidableEq, Repr

/-- Condition of the small data rate status. -/
def smallData : Cond A F := .and (.is .ciotSupported) (.is .smallDataStatusAvailable)

/-- Condition of the APN rate status. -/
def apn : Cond A F := .and (.is .ciotSupported) (.is .apnStatusAvailable)

@[req "REQ-29502-6.1.6.2.45-001" "REQ-29502-6.1.6.2.45-002"]
def releasedSmallData : Rule A F String := shall .smallDataRateStatus smallData
@[req "REQ-29502-6.1.6.2.45-003" "REQ-29502-6.1.6.2.45-004"]
def releasedApn : Rule A F String := shall .apnRateStatus apn

@[req "REQ-29502-6.1.6.2.46-001" "REQ-29502-6.1.6.2.46-002"]
def smallDataRateStatus : Rule A F String := shall .smallDataRateStatus smallData
@[req "REQ-29502-6.1.6.2.46-003" "REQ-29502-6.1.6.2.46-004"]
def apnRateStatus : Rule A F String := shall .apnRateStatus apn
@[req "REQ-29502-6.1.6.2.46-005"]
def n4Info : Rule A F String := permitted .n4Info (.is .n4ForIsmfPsa)
@[req "REQ-29502-6.1.6.2.46-006"]
def n4InfoExt1 : Rule A F String := permitted .n4InfoExt1 (.is .n4ForIsmfPsa)
@[req "REQ-29502-6.1.6.2.46-007"]
def n4InfoExt2 : Rule A F String := permitted .n4InfoExt2 (.is .n4ForIsmfPsa)

def smContextReleasedRules : List (Rule A F String) := [releasedSmallData, releasedApn]

def releasedRules : List (Rule A F String) :=
  [smallDataRateStatus, apnRateStatus, n4Info, n4InfoExt1, n4InfoExt2]

end RateStatus

/-! `SendMoDataReqData` and `TransferMoDataReqData`. -/
namespace MoData

inductive A where
  | moData | moExpDataCounter | ueLocation
  deriving DecidableEq, Repr

inductive F where
  | moExceptionCounterToSend | counterReceivedFromAmf | locationKnown
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.47-001"]
def sendMoData : Rule A F String := shall .moData .always
@[req "REQ-29502-6.1.6.2.47-002" "REQ-29502-6.1.6.2.47-003"]
def sendCounter : Rule A F String :=
  shall .moExpDataCounter (.is .moExceptionCounterToSend)
@[req "REQ-29502-6.1.6.2.47-004"]
def sendUeLocation : Rule A F String := permitted .ueLocation (.is .locationKnown)

@[req "REQ-29502-6.1.6.2.50-001"]
def transferMoData : Rule A F String := shall .moData .always
@[req "REQ-29502-6.1.6.2.50-002" "REQ-29502-6.1.6.2.50-003"]
def transferCounter : Rule A F String :=
  shall .moExpDataCounter (.is .counterReceivedFromAmf)
@[req "REQ-29502-6.1.6.2.50-004"]
def transferUeLocation : Rule A F String := permitted .ueLocation (.is .locationKnown)

def sendRules : List (Rule A F String) := [sendMoData, sendCounter, sendUeLocation]

def transferRules : List (Rule A F String) :=
  [transferMoData, transferCounter, transferUeLocation]

end MoData

namespace UlclBpInformation

inductive A where
  | ulclBpUpfId
  deriving DecidableEq, Repr

inductive F where
  | separateUlClBpInserted
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.49-001" "REQ-29502-6.1.6.2.49-002"]
def ulclBpUpfId : Rule A F String := shall .ulclBpUpfId (.is .separateUlClBpInserted)

end UlclBpInformation

namespace TransferMt

inductive A where
  | mtData | maxWaitingTime
  deriving DecidableEq, Repr

inductive F where
  | waitTimeAvailable
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.51-001"]
def mtData : Rule A F String := shall .mtData .always

@[req "REQ-29502-6.1.6.2.53-001" "REQ-29502-6.1.6.2.53-002"]
def maxWaitingTime : Rule A F String := shall .maxWaitingTime (.is .waitTimeAvailable)

end TransferMt

namespace VplmnQos

/-- `fiveQi` is `5qi` and `fiveQiPL` is `5qiPL`. -/
inductive A where
  | fiveQi | add5QiList | arp | sessionAmbr | maxFbrDl | maxFbrUl | guaFbrDl | guaFbrUl
  | fiveQiPL
  deriving DecidableEq, Repr

inductive F where
  | fiveQiAccepted | arpAccepted | ambrAccepted | gbrFlow | nonDefaultPriorityLevel
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.54-001"]
def fiveQi : Rule A F String := permitted .fiveQi (.is .fiveQiAccepted)
@[req "REQ-29502-6.1.6.2.54-002" "REQ-29502-6.1.6.2.54-003"]
def add5QiList : Rule A F String := permitted .add5QiList (.has .fiveQi)
@[req "REQ-29502-6.1.6.2.54-004"]
def arp : Rule A F String := permitted .arp (.is .arpAccepted)
@[req "REQ-29502-6.1.6.2.54-005"]
def sessionAmbr : Rule A F String := permitted .sessionAmbr (.is .ambrAccepted)
@[req "REQ-29502-6.1.6.2.54-006"]
def maxFbrDl : Rule A F String := permitted .maxFbrDl (.is .gbrFlow)
@[req "REQ-29502-6.1.6.2.54-007"]
def maxFbrUl : Rule A F String := permitted .maxFbrUl (.is .gbrFlow)
@[req "REQ-29502-6.1.6.2.54-008"]
def guaFbrDl : Rule A F String := permitted .guaFbrDl (.is .gbrFlow)
@[req "REQ-29502-6.1.6.2.54-009"]
def guaFbrUl : Rule A F String := permitted .guaFbrUl (.is .gbrFlow)
@[req "REQ-29502-6.1.6.2.54-010"]
def fiveQiPL : Rule A F String := shall .fiveQiPL (.is .nonDefaultPriorityLevel)

def rules : List (Rule A F String) :=
  [fiveQi, add5QiList, arp, sessionAmbr, maxFbrDl, maxFbrUl, guaFbrDl, guaFbrUl, fiveQiPL]

end VplmnQos

namespace DdnFailureSubs

inductive A where
  | ddnFailureSubsInd | ddnFailureSubsInfoList | notifyCorrelationId | dddTrafficDescriptorList
  deriving DecidableEq, Repr

inductive F where
  | subscribed | descriptorsFromUdm
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.55-001"]
def ddnFailureSubsInd : Rule A F String :=
  permitted .ddnFailureSubsInd .always ["true", "false"]
@[req "REQ-29502-6.1.6.2.55-002"]
def ddnFailureSubsInfoList : Rule A F String :=
  shall .ddnFailureSubsInfoList (.is .subscribed)

@[req "REQ-29502-6.1.6.2.60-001"]
def notifyCorrelationId : Rule A F String := shall .notifyCorrelationId .always
@[req "REQ-29502-6.1.6.2.60-002" "REQ-29502-6.1.6.2.60-003"]
def dddTrafficDescriptorList : Rule A F String :=
  shall .dddTrafficDescriptorList (.is .descriptorsFromUdm)

def rules : List (Rule A F String) :=
  [ddnFailureSubsInd, ddnFailureSubsInfoList, holds .ddnFailureSubsInd ["true"] (.is .subscribed)]

def infoRules : List (Rule A F String) := [notifyCorrelationId, dddTrafficDescriptorList]

end DdnFailureSubs

namespace Retrieval

inductive A where
  | smallDataRateStatusReq | pduSessionContextType | smallDataRateStatus | afCoordinationInfo
  deriving DecidableEq, Repr

inductive F where
  | rateStatusRequested | afCoordinationRequested | rateStatusAvailable
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.56-001" "REQ-29502-6.1.6.2.56-002"]
def smallDataRateStatusReq : Rule A F String :=
  shall .smallDataRateStatusReq (.is .rateStatusRequested) ["true"] (.is .rateStatusRequested)
@[req "REQ-29502-6.1.6.2.56-003"]
def pduSessionContextType : Rule A F String :=
  shall .pduSessionContextType (.is .afCoordinationRequested) ["AF_COORDINATION_INFO"]

@[req "REQ-29502-6.1.6.2.57-001" "REQ-29502-6.1.6.2.57-002"]
def smallDataRateStatus : Rule A F String :=
  shall .smallDataRateStatus (.and (.is .rateStatusRequested) (.is .rateStatusAvailable))
@[req "REQ-29502-6.1.6.2.57-003"]
def afCoordinationInfo : Rule A F String :=
  shall .afCoordinationInfo (.is .afCoordinationRequested)

def requestRules : List (Rule A F String) :=
  [smallDataRateStatusReq, pduSessionContextType,
    holds .smallDataRateStatusReq ["false"] (.not (.is .rateStatusRequested))]

def responseRules : List (Rule A F String) := [smallDataRateStatus, afCoordinationInfo]

end Retrieval

/-! `SecurityResult` and `UpSecurityInfo`. -/
namespace UpSecurity

inductive A where
  | integrityProtectionResult | confidentialityProtectionResult | upSecurity
  | maxIntegrityProtectedDataRateUl | maxIntegrityProtectedDataRateDl | securityResult
  deriving DecidableEq, Repr

inductive F where
  | integrityResultAvailable | confidentialityResultAvailable | integrityPreferredOrRequired
  | securityResultAvailable
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.58-001"]
def integrityProtectionResult : Rule A F String :=
  shall .integrityProtectionResult (.is .integrityResultAvailable)
@[req "REQ-29502-6.1.6.2.58-002"]
def confidentialityProtectionResult : Rule A F String :=
  shall .confidentialityProtectionResult (.is .confidentialityResultAvailable)

/-- Integrity protection preferred or required by the `upSecurity` of the same message. -/
def integrityWanted : Cond A F := .and (.has .upSecurity) (.is .integrityPreferredOrRequired)

@[req "REQ-29502-6.1.6.2.59-001"]
def upSecurity : Rule A F String := shall .upSecurity .always
@[req "REQ-29502-6.1.6.2.59-002" "REQ-29502-6.1.6.2.59-003"]
def rateUl : Rule A F String := shall .maxIntegrityProtectedDataRateUl integrityWanted
@[req "REQ-29502-6.1.6.2.59-004" "REQ-29502-6.1.6.2.59-005"]
def rateDl : Rule A F String := shall .maxIntegrityProtectedDataRateDl integrityWanted
@[req "REQ-29502-6.1.6.2.59-006" "REQ-29502-6.1.6.2.59-007"]
def securityResult : Rule A F String :=
  shall .securityResult (.is .securityResultAvailable)

def resultRules : List (Rule A F String) :=
  [integrityProtectionResult, confidentialityProtectionResult]

def infoRules : List (Rule A F String) := [upSecurity, rateUl, rateDl, securityResult]

end UpSecurity

namespace AlternativeQosProfile

inductive A where
  | index | guaFbrDl | guaFbrUl | packetDelayBudget | packetErrRate | maxDataBurstVol
  | pduSetQosDl | pduSetQosUl
  deriving DecidableEq, Repr

inductive F where
  | delayCriticalGbr | profileHasPsdbPserDl | profileHasPsdbPserUl
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.61-001"]
def index : Rule A F String := shall .index .always
@[req "REQ-29502-6.1.6.2.61-002"]
def guaFbrDl : Rule A F String := permitted .guaFbrDl .always
@[req "REQ-29502-6.1.6.2.61-003"]
def guaFbrUl : Rule A F String := permitted .guaFbrUl .always
@[req "REQ-29502-6.1.6.2.61-004"]
def packetDelayBudget : Rule A F String := permitted .packetDelayBudget .always
@[req "REQ-29502-6.1.6.2.61-005"]
def packetErrRate : Rule A F String := permitted .packetErrRate .always
@[req "REQ-29502-6.1.6.2.61-006"]
def maxDataBurstVol : Rule A F String :=
  shallNot .maxDataBurstVol (.not (.is .delayCriticalGbr))

/-- The maximum data burst volume of an alternative profile: its own value, else the one of the
5QI attributes, else the default value. -/
@[req "REQ-29502-6.1.6.2.61-007" "REQ-29502-6.1.6.2.61-008"]
def effectiveBurstVolume (profile fiveQiAttr : Option Nat) (default : Nat) : Nat :=
  profile.getD (fiveQiAttr.getD default)

@[req "REQ-29502-6.1.6.2.61-009" "REQ-29502-6.1.6.2.61-010"]
def pduSetQosDl : Rule A F String := shall .pduSetQosDl (.is .profileHasPsdbPserDl)
@[req "REQ-29502-6.1.6.2.61-011" "REQ-29502-6.1.6.2.61-012"]
def pduSetQosUl : Rule A F String := shall .pduSetQosUl (.is .profileHasPsdbPserUl)

def rules : List (Rule A F String) :=
  [index, guaFbrDl, guaFbrUl, packetDelayBudget, packetErrRate, maxDataBurstVol, pduSetQosDl,
    pduSetQosUl]

theorem effectiveBurstVolume_own (v : Nat) (q : Option Nat) (d : Nat) :
    effectiveBurstVolume (some v) q d = v := rfl

end AlternativeQosProfile

namespace ProblemDetailsAddInfo

inductive A where
  | remoteError
  deriving DecidableEq, Repr

inductive F where
  | hrOrIsmf | originatedRemotely | originatedLocally
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.62-001" "REQ-29502-6.1.6.2.62-002"]
def remoteError : Rule A F String :=
  shall .remoteError (.and (.is .hrOrIsmf) (.is .originatedRemotely)) ["true"]
    (.and (.is .hrOrIsmf) (.is .originatedRemotely))
@[req "REQ-29502-6.1.6.2.62-003"]
def remoteErrorLocal : Rule A F String :=
  permitted .remoteError (.is .originatedLocally)

def rules : List (Rule A F String) :=
  [remoteError, remoteErrorLocal, holds .remoteError ["false"] (.is .originatedLocally)]

#guard valid rules (ctx [.originatedLocally]) (msg [(.remoteError, "false")])
#guard valid rules (ctx [.hrOrIsmf, .originatedRemotely]) (msg [(.remoteError, "true")])

end ProblemDetailsAddInfo

namespace QosMonitoring

/-- With `qosMonitoringInd` true, the I-SMF provisions the I-UPF to report the accumulated
end to end packet delay in UL GTP-U packets. -/
@[req "REQ-29502-6.1.6.2.64-001" "REQ-29502-6.1.6.2.64-002"]
def reportAccumulatedDelay (qosMonitoringInd : Option Bool) : Bool :=
  qosMonitoringInd == some true

end QosMonitoring

namespace QosFlowTunnelAndTargets

inductive A where
  | qfiList | tunnelInfo | targetDnai | smfSelectionType | sourceDnai | sourceUeIpv4Addr
  | sourceUeIpv6Prefix | notificationInfoList | upBufferInd
  deriving DecidableEq, Repr

inductive F where
  | selectionPerDnaiNeeded | removalDueToUnusedDnai | sourceDnaiAvailable
  | ipv4Available | ipv6Available | notificationAvailable | bufferingKnown
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.67-001"]
def qfiList : Rule A F String := shall .qfiList .always
@[req "REQ-29502-6.1.6.2.67-002"]
def tunnelInfo : Rule A F String := shall .tunnelInfo .always

@[req "REQ-29502-6.1.6.2.68-001" "REQ-29502-6.1.6.2.68-002"]
def targetDnai : Rule A F String := shall .targetDnai (.is .selectionPerDnaiNeeded)
@[req "REQ-29502-6.1.6.2.68-003"]
def targetDnaiAbsent : Rule A F String := shallNot .targetDnai (.is .removalDueToUnusedDnai)
@[req "REQ-29502-6.1.6.2.68-004"]
def smfSelectionType : Rule A F String := shall .smfSelectionType .always

@[req "REQ-29502-6.1.6.2.69-001" "REQ-29502-6.1.6.2.69-002"]
def sourceDnai : Rule A F String := shall .sourceDnai (.is .sourceDnaiAvailable)
@[req "REQ-29502-6.1.6.2.69-003" "REQ-29502-6.1.6.2.69-004"]
def sourceUeIpv4Addr : Rule A F String := shall .sourceUeIpv4Addr (.is .ipv4Available)
@[req "REQ-29502-6.1.6.2.69-005" "REQ-29502-6.1.6.2.69-006"]
def sourceUeIpv6Prefix : Rule A F String := shall .sourceUeIpv6Prefix (.is .ipv6Available)
@[req "REQ-29502-6.1.6.2.69-007" "REQ-29502-6.1.6.2.69-008"]
def notificationInfoList : Rule A F String :=
  shall .notificationInfoList (.is .notificationAvailable)

@[req "REQ-29502-6.1.6.2.70-001" "REQ-29502-6.1.6.2.70-002"]
def upBufferInd : Rule A F String :=
  shall .upBufferInd (.is .bufferingKnown) ["true", "false"]

/-- Uplink buffering is not required unless `upBufferInd` says so. -/
@[req "REQ-29502-6.1.6.2.70-002"]
def upBufferingRequired (ind : Option Bool) : Bool := ind.getD false

def tunnelRules : List (Rule A F String) := [qfiList, tunnelInfo]

def targetRules : List (Rule A F String) := [targetDnai, targetDnaiAbsent, smfSelectionType]

def afRules : List (Rule A F String) :=
  [sourceDnai, sourceUeIpv4Addr, sourceUeIpv6Prefix, notificationInfoList]

end QosFlowTunnelAndTargets

end FiveGLean.TS29502.Data
