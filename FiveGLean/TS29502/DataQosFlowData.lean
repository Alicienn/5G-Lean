/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.18 to 6.1.6.2.24: QoS flow types
-/

namespace FiveGLean.TS29502.Data.QosFlowItem

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowItem`. -/
inductive A where
  | qfi | cause | currentQosProfileIndex | nullQoSProfileIndex | ngApCause
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | lowestProfileNotFulfilled | ngapCauseForwardable
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.18-001"]
def qfi : R := shall .qfi .always ["QoS flow identifier"]

@[req "REQ-29502-6.1.6.2.18-002"]
def cause : R := permitted .cause .always ["cause information"]

@[req "REQ-29502-6.1.6.2.18-003"]
def currentQosProfileIndex : R :=
  permitted .currentQosProfileIndex .always ["index of the fulfilled alternative QoS profile"]

@[req "REQ-29502-6.1.6.2.18-004"]
def currentIndexNotWithNull : R := shallNot .currentQosProfileIndex (.has .nullQoSProfileIndex)

@[req "REQ-29502-6.1.6.2.18-005"]
def nullQoSProfileIndex : R :=
  shall .nullQoSProfileIndex (.is .lowestProfileNotFulfilled) ["true"]

@[req "REQ-29502-6.1.6.2.18-006"]
def nullIndexNotWithCurrent : R := shallNot .nullQoSProfileIndex (.has .currentQosProfileIndex)

@[req "REQ-29502-6.1.6.2.18-007" "REQ-29502-6.1.6.2.18-008"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseForwardable) ["NGAP cause"]

/-- All rules of the table. -/
def rules : List R :=
  [qfi, cause, currentQosProfileIndex, currentIndexNotWithNull, nullQoSProfileIndex,
    nullIndexNotWithCurrent, ngApCause]

#guard !valid rules (ctx []) (msg [(.qfi, "QoS flow identifier"),
  (.currentQosProfileIndex, "index of the fulfilled alternative QoS profile"),
  (.nullQoSProfileIndex, "true")])

end FiveGLean.TS29502.Data.QosFlowItem

namespace FiveGLean.TS29502.Data.QosFlowSetup

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowSetupItem`. -/
inductive A where
  | qfi | qosRules | protocDesc | ebi | qosFlowDescription | qosFlowProfile | associatedAnType
  | defaultQosRuleInd | ecnMarkingCongestInfoReq | transpLevelMarkInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ebiAllocated | maPduFlow | defaultRuleIndAvailable | transportMarking
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.19-001"]
def qfi : R := shall .qfi .always ["QoS flow identifier"]

@[req "REQ-29502-6.1.6.2.19-002" "REQ-29502-6.1.6.2.19-003"]
def qosRules : R :=
  shall .qosRules .always ["QoS rules IE of TS 24.501 9.11.4.13 from octet 4"]

@[req "REQ-29502-6.1.6.2.19-004" "REQ-29502-6.1.6.2.19-005"]
def protocDesc : R :=
  permitted .protocDesc .always ["Protocol description IE of TS 24.501 9.11.4.39 from octet 4"]

@[req "REQ-29502-6.1.6.2.19-006" "REQ-29502-6.1.6.2.19-007"]
def ebi : R := shall .ebi (.is .ebiAllocated) ["allocated EPS bearer ID"]

@[req "REQ-29502-6.1.6.2.19-008" "REQ-29502-6.1.6.2.19-009"]
def qosFlowDescription : R :=
  permitted .qosFlowDescription .always
    ["one QoS flow description of TS 24.501 9.11.4.12 from octet 1"]

@[req "REQ-29502-6.1.6.2.19-010"]
def qosFlowProfile : R := permitted .qosFlowProfile .always ["QoS flow level QoS parameters"]

@[req "REQ-29502-6.1.6.2.19-011" "REQ-29502-6.1.6.2.19-012"]
def associatedAnType : R :=
  permitted .associatedAnType (.is .maPduFlow) ["access type of the QoS flow"]

@[req "REQ-29502-6.1.6.2.19-013" "REQ-29502-6.1.6.2.19-014"]
def defaultQosRuleInd : R :=
  shall .defaultQosRuleInd (.is .defaultRuleIndAvailable) ["true", "false"]

@[req "REQ-29502-6.1.6.2.19-015"]
def ecnMarkingCongestInfoReq : R := permitted .ecnMarkingCongestInfoReq .always

@[req "REQ-29502-6.1.6.2.19-016" "REQ-29502-6.1.6.2.19-018"]
def transpLevelMarkInd : R :=
  permitted .transpLevelMarkInd (.is .transportMarking) ["true"]

/-- A received `transpLevelMarkInd` lets the I-SMF or V-SMF instruct its UPF to mark at transport
level (TS 29.244 clause 5.4.13). -/
@[req "REQ-29502-6.1.6.2.19-017"]
def mayInstructTransportMarking (received : Bool) : Bool := received

/-- All rules of the table. -/
def rules : List R :=
  [qfi, qosRules, protocDesc, ebi, qosFlowDescription, qosFlowProfile, associatedAnType,
    defaultQosRuleInd, ecnMarkingCongestInfoReq, transpLevelMarkInd]

#guard !valid rules (ctx []) (msg [(.qfi, "QoS flow identifier")])

end FiveGLean.TS29502.Data.QosFlowSetup

namespace FiveGLean.TS29502.Data.QosFlowAddModify

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowAddModifyRequestItem`. -/
inductive A where
  | qfi | ebi | qosRules | protocDesc | qosFlowDescription | qosFlowProfile | associatedAnType
  | ecnMarkingCongestInfoReq | tscaiUl | tscaiDl | transpLevelMarkInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ebiModified | maPduFlow | modification | transportMarking
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.20-001"]
def qfi : R := shall .qfi .always ["QoS flow identifier"]

@[req "REQ-29502-6.1.6.2.20-002" "REQ-29502-6.1.6.2.20-003"]
def ebi : R := shall .ebi (.is .ebiModified) ["EPS bearer ID"]

@[req "REQ-29502-6.1.6.2.20-004" "REQ-29502-6.1.6.2.20-005"]
def qosRules : R :=
  permitted .qosRules .always ["QoS rules IE of TS 24.501 9.11.4.13 from octet 4"]

@[req "REQ-29502-6.1.6.2.20-006" "REQ-29502-6.1.6.2.20-007"]
def protocDesc : R :=
  permitted .protocDesc .always ["Protocol description IE of TS 24.501 9.11.4.39 from octet 4"]

@[req "REQ-29502-6.1.6.2.20-008" "REQ-29502-6.1.6.2.20-009"]
def qosFlowDescription : R :=
  permitted .qosFlowDescription .always
    ["one QoS flow description of TS 24.501 9.11.4.12 from octet 1"]

@[req "REQ-29502-6.1.6.2.20-010"]
def qosFlowProfile : R :=
  permitted .qosFlowProfile .always ["QoS flow level QoS parameters", "modified attributes only"]

@[req "REQ-29502-6.1.6.2.20-011"]
def qosFlowProfileModification : R :=
  holds .qosFlowProfile ["modified attributes only"] (.is .modification)

@[req "REQ-29502-6.1.6.2.20-012" "REQ-29502-6.1.6.2.20-013"]
def associatedAnType : R :=
  permitted .associatedAnType (.is .maPduFlow) ["access type of the QoS flow"]

@[req "REQ-29502-6.1.6.2.20-014"]
def ecnMarkingCongestInfoReq : R := permitted .ecnMarkingCongestInfoReq .always

@[req "REQ-29502-6.1.6.2.20-015"]
def tscaiUl : R := permitted .tscaiUl .always ["uplink TSCAI input parameters"]

@[req "REQ-29502-6.1.6.2.20-016"]
def tscaiDl : R := permitted .tscaiDl .always ["downlink TSCAI input parameters"]

@[req "REQ-29502-6.1.6.2.20-017" "REQ-29502-6.1.6.2.20-019"]
def transpLevelMarkInd : R :=
  permitted .transpLevelMarkInd (.is .transportMarking) ["true"]

/-- A received `transpLevelMarkInd` lets the I-SMF or V-SMF instruct its UPF to mark at transport
level. -/
@[req "REQ-29502-6.1.6.2.20-018"]
def mayInstructTransportMarking (received : Bool) : Bool := received

/-- All rules of the table. -/
def rules : List R :=
  [qfi, ebi, qosRules, protocDesc, qosFlowDescription, qosFlowProfile,
    qosFlowProfileModification, associatedAnType, ecnMarkingCongestInfoReq, tscaiUl, tscaiDl,
    transpLevelMarkInd]

#guard !valid rules (ctx [.ebiModified]) (msg [(.qfi, "QoS flow identifier")])

end FiveGLean.TS29502.Data.QosFlowAddModify

namespace FiveGLean.TS29502.Data.QosFlowRelease

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowReleaseRequestItem`. -/
inductive A where
  | qfi | qosRules | qosFlowDescription
  deriving DecidableEq, Repr

abbrev R := Rule A Unit String

@[req "REQ-29502-6.1.6.2.21-001"]
def qfi : R := shall .qfi .always ["QoS flow identifier"]

@[req "REQ-29502-6.1.6.2.21-002" "REQ-29502-6.1.6.2.21-003"]
def qosRules : R :=
  permitted .qosRules .always ["QoS rules IE of TS 24.501 9.11.4.13 from octet 4"]

@[req "REQ-29502-6.1.6.2.21-004" "REQ-29502-6.1.6.2.21-005"]
def qosFlowDescription : R :=
  permitted .qosFlowDescription .always
    ["one QoS flow description of TS 24.501 9.11.4.12 from octet 1"]

/-- All rules of the table. -/
def rules : List R := [qfi, qosRules, qosFlowDescription]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.QosFlowRelease

namespace FiveGLean.TS29502.Data.QosFlowProfile

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowProfile` (`fiveQi` is `5qi`). -/
inductive A where
  | fiveQi | nonDynamic5Qi | dynamic5Qi | arp | gbrQosFlowInfo | rqa | additionalQosFlowInfo
  | qosMonitoringReq | qosRepPeriod | pduSetQosDl | pduSetQosUl | dlPduSetMarkSupInd
  | multiModalId | ulBitrateAdaptInd | noQosMonPdWoN3DlTeid
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | establishing | establishingGbrOrGbrModified | gbrFlow | nonGbrFlow | qosMonitoringRequired
  | pduSetHandlingDl | pduSetHandlingUl | multiModalService | noReportPolicy
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.22-001"]
def fiveQi : R := shall .fiveQi .always ["5QI of the QoS flow"]

@[req "REQ-29502-6.1.6.2.22-002"]
def nonDynamic5Qi : R :=
  permitted .nonDynamic5Qi .always ["characteristics of a standardized or pre-configured 5QI"]

@[req "REQ-29502-6.1.6.2.22-003"]
def dynamic5Qi : R :=
  permitted .dynamic5Qi .always ["characteristics of a non-standardized 5QI"]

@[req "REQ-29502-6.1.6.2.22-004" "REQ-29502-6.1.6.2.22-005"]
def arp : R := shall .arp (.is .establishing) ["allocation and retention priority"]

@[req "REQ-29502-6.1.6.2.22-006"]
def gbrQosFlowInfo : R := shall .gbrQosFlowInfo (.is .establishingGbrOrGbrModified)

/-- `rqa` is only used for a non-GBR flow and ignored otherwise. -/
@[req "REQ-29502-6.1.6.2.22-007"]
def usedRqa {I : Type} (gbr : Bool) (rqa : Option I) : Option I :=
  if gbr then none else rqa

@[req "REQ-29502-6.1.6.2.22-008"]
def rqa : R := permitted .rqa .always ["traffic may be subject to Reflective QoS"]

@[req "REQ-29502-6.1.6.2.22-009"]
def additionalQosFlowInfo : R := permitted .additionalQosFlowInfo (.is .nonGbrFlow)

@[req "REQ-29502-6.1.6.2.22-010" "REQ-29502-6.1.6.2.22-011"]
def qosMonitoringReq : R :=
  permitted .qosMonitoringReq .always ["UL", "DL", "BOTH", "NONE"]

@[req "REQ-29502-6.1.6.2.22-012" "REQ-29502-6.1.6.2.22-013"]
def qosRepPeriod : R :=
  should .qosRepPeriod (.is .qosMonitoringRequired) ["reporting period"]

@[req "REQ-29502-6.1.6.2.22-014" "REQ-29502-6.1.6.2.22-015"]
def pduSetQosDl : R :=
  should .pduSetQosDl (.is .pduSetHandlingDl) ["downlink PDU Set QoS parameters"]

@[req "REQ-29502-6.1.6.2.22-016" "REQ-29502-6.1.6.2.22-017"]
def pduSetQosUl : R :=
  should .pduSetQosUl (.is .pduSetHandlingUl) ["uplink PDU Set QoS parameters"]

@[req "REQ-29502-6.1.6.2.22-018" "REQ-29502-6.1.6.2.22-019"]
def dlPduSetMarkSupInd : R :=
  shall .dlPduSetMarkSupInd (.and (.is .pduSetHandlingDl) (.not (.has .pduSetQosDl))) ["true"]

@[req "REQ-29502-6.1.6.2.22-020" "REQ-29502-6.1.6.2.22-021"]
def multiModalId : R :=
  permitted .multiModalId (.is .multiModalService) ["multi-modal service identifier"]

@[req "REQ-29502-6.1.6.2.22-022" "REQ-29502-6.1.6.2.22-023"]
def ulBitrateAdaptInd : R := permitted .ulBitrateAdaptInd .always ["true", "false"]

/-- An absent `ulBitrateAdaptInd` means false when the flow is created, and leaves the value
unchanged when it is modified. -/
@[req "REQ-29502-6.1.6.2.22-024"]
def ulBitrateAdapt (creating : Bool) (received : Option Bool) (stored : Bool) : Bool :=
  received.getD (if creating then false else stored)

@[req "REQ-29502-6.1.6.2.22-025"]
def noQosMonPdWoN3DlTeid : R :=
  permitted .noQosMonPdWoN3DlTeid (.is .noReportPolicy) ["true"]

/-- With the indication, the I-SMF or V-SMF reports the status of the PDU session resource in the
NG-RAN when packet delay monitoring is requested per QoS flow. -/
@[req "REQ-29502-6.1.6.2.22-026"]
def reportsResourceStatus (indication : Bool) (delayMonitoringRequested : Bool) : Bool :=
  indication && delayMonitoringRequested

@[req "REQ-29502-6.1.6.2.22-027"]
def noQosMonTrueOnly : R := holds .noQosMonPdWoN3DlTeid ["true"]

/-- All rules of the table. -/
def rules : List R :=
  [fiveQi, nonDynamic5Qi, dynamic5Qi, arp, gbrQosFlowInfo, rqa, additionalQosFlowInfo,
    qosMonitoringReq, qosRepPeriod, pduSetQosDl, pduSetQosUl, dlPduSetMarkSupInd, multiModalId,
    ulBitrateAdaptInd, noQosMonPdWoN3DlTeid, noQosMonTrueOnly]

#guard !valid rules (ctx [.establishing]) (msg [(.fiveQi, "5QI of the QoS flow")])
#guard ulBitrateAdapt true none true == false
#guard ulBitrateAdapt false none true == true

end FiveGLean.TS29502.Data.QosFlowProfile

namespace FiveGLean.TS29502.Data.GbrQosFlow

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `GbrQosFlowInformation`. -/
inductive A where
  | maxFbrDl | maxFbrUl | guaFbrDl | guaFbrUl | notifControl | maxPacketLossRateDl
  | maxPacketLossRateUl | alternativeQosProfileList | availBitrateMonReq
  deriving DecidableEq, Repr

abbrev R := Rule A Unit String

@[req "REQ-29502-6.1.6.2.23-001"]
def maxFbrDl : R := shall .maxFbrDl .always ["maximum bit rate downlink"]

@[req "REQ-29502-6.1.6.2.23-002"]
def maxFbrUl : R := shall .maxFbrUl .always ["maximum bit rate uplink"]

@[req "REQ-29502-6.1.6.2.23-003"]
def guaFbrDl : R := shall .guaFbrDl .always ["guaranteed bit rate downlink"]

@[req "REQ-29502-6.1.6.2.23-004"]
def guaFbrUl : R := shall .guaFbrUl .always ["guaranteed bit rate uplink"]

@[req "REQ-29502-6.1.6.2.23-005"]
def notifControl : R := permitted .notifControl .always ["notification requested or not"]

@[req "REQ-29502-6.1.6.2.23-006"]
def maxPacketLossRateDl : R := permitted .maxPacketLossRateDl .always ["downlink loss rate"]

@[req "REQ-29502-6.1.6.2.23-007"]
def maxPacketLossRateUl : R := permitted .maxPacketLossRateUl .always ["uplink loss rate"]

@[req "REQ-29502-6.1.6.2.23-008"]
def alternativeQosProfileList : R :=
  permitted .alternativeQosProfileList .always ["alternative QoS profiles", "empty array"]

/-- An empty list deletes the alternative QoS profiles of the flow; an absent one keeps them. -/
@[req "REQ-29502-6.1.6.2.23-009"]
def alternativeProfiles {P : Type} (received : Option (List P)) (stored : List P) : List P :=
  received.getD stored

@[req "REQ-29502-6.1.6.2.23-010"]
def availBitrateMonReq : R :=
  permitted .availBitrateMonReq .always ["available bitrate monitoring requested or not"]

/-- All rules of the table. -/
def rules : List R :=
  [maxFbrDl, maxFbrUl, guaFbrDl, guaFbrUl, notifControl, maxPacketLossRateDl,
    maxPacketLossRateUl, alternativeQosProfileList, availBitrateMonReq]

#guard !valid rules (ctx []) (msg [])
#guard alternativeProfiles (some []) [1] == []

end FiveGLean.TS29502.Data.GbrQosFlow

namespace FiveGLean.TS29502.Data.QosFlowNotify

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `QosFlowNotifyItem`. -/
inductive A where
  | qfi | notificationCause | currentQosProfileIndex | nullQoSProfileIndex
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | lowestProfileNotFulfilled
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.24-001"]
def qfi : R := shall .qfi .always ["QoS flow identifier"]

@[req "REQ-29502-6.1.6.2.24-002"]
def currentQosProfileIndex : R :=
  permitted .currentQosProfileIndex .always ["index of the fulfilled alternative QoS profile"]

@[req "REQ-29502-6.1.6.2.24-003"]
def currentIndexNotWithNull : R := shallNot .currentQosProfileIndex (.has .nullQoSProfileIndex)

@[req "REQ-29502-6.1.6.2.24-004"]
def nullQoSProfileIndex : R :=
  shall .nullQoSProfileIndex (.is .lowestProfileNotFulfilled) ["true"]

@[req "REQ-29502-6.1.6.2.24-005"]
def nullIndexNotWithCurrent : R := shallNot .nullQoSProfileIndex (.has .currentQosProfileIndex)

/-- All rules of the table. -/
def rules : List R :=
  [qfi, currentQosProfileIndex, currentIndexNotWithNull, nullQoSProfileIndex,
    nullIndexNotWithCurrent]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.QosFlowNotify
