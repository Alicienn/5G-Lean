/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Qos

/-!
# TS 23.501: tests of the QoS model and parameters (clauses 5.7.1, 5.7.2)
-/

namespace FiveGLean.TS23501.QosTests

open FiveGLean.TS23501 FiveGLean.TS23501.QosModel

def nonGbr5Qi9 : QosFiveQi := { value := 9, kind := .standardized, isNonGbr := true }
def gbr5Qi1 : QosFiveQi := { value := 1, kind := .standardized, isNonGbr := false }
def gbrDc5Qi82 : QosFiveQi :=
  { value := 82, kind := .standardized, isNonGbr := false, isDelayCritical := true }

def arpServing : QosArp :=
  { priorityLevel := 4, preEmptionCapability := .enabled, preEmptionVulnerability := .disabled }
def arpHome : QosArp :=
  { priorityLevel := 12, preEmptionCapability := .disabled, preEmptionVulnerability := .enabled }

def defaultProfile : QosProfile := { fiveQi := nonGbr5Qi9, arp := arpHome }
def gbrProfile : QosProfile :=
  { fiveQi := gbr5Qi1
    arp := arpServing
    flowBitRates := some { gfbrUl := 100, gfbrDl := 200, mfbrUl := 150, mfbrDl := 400 }
    notificationControl := true }
def badGbrProfile : QosProfile :=
  { fiveQi := gbr5Qi1
    arp := arpServing
    flowBitRates := some { gfbrUl := 300, gfbrDl := 200, mfbrUl := 150, mfbrDl := 400 } }

#guard nonGbr5Qi9.isStandardizedNonGbr
#guard !gbr5Qi1.isStandardizedNonGbr
#guard defaultProfile.wf
#guard !defaultProfile.isGbr
#guard gbrProfile.wf
#guard gbrProfile.isGbr
#guard !badGbrProfile.wf
#guard qosSubscribedDefault5QiValid nonGbr5Qi9
#guard !qosSubscribedDefault5QiValid gbr5Qi1

#guard arpServing.wf
#guard arpServing.isServingNetworkAuthorized
#guard !arpServing.isHomeNetworkAuthorized
#guard arpHome.isHomeNetworkAuthorized
#guard arpServing.canPreEmpt arpHome
#guard !arpHome.canPreEmpt arpServing
#guard qosArpAdmit false arpServing [arpHome]
#guard !qosArpAdmit false arpHome [arpServing]
#guard arpServing.defaultFlowSafe
#guard !arpHome.defaultFlowSafe

#guard qosQfiRequiredForPduType .ipv4 (some { val := 9, isDynamic := false })
#guard !qosQfiRequiredForPduType .ethernet (some { val := 64, isDynamic := true })
#guard !qosQfiRequiredForPduType .unstructured none
#guard qosQfisUniqueInSession [1, 5, 9]
#guard !qosQfisUniqueInSession [1, 5, 1]
#guard qosQfiAssignmentValid nonGbr5Qi9 { val := 9, isDynamic := false }
#guard !qosQfiAssignmentValid gbr5Qi1 { val := 1, isDynamic := false }
#guard qosQfiAssignmentValid gbr5Qi1 { val := 10, isDynamic := true }
#guard !qosControlOptionAllowed .threeGpp .opt1a
#guard qosControlOptionAllowed .threeGpp .opt1b
#guard qosControlOptionAllowed .nonThreeGpp .opt1a
#guard qosN2ControlValid .opt1a { defaultArpPreconfigured := true, arpSentN2 := false, qfiSentN2 := false, profileSentN2 := false }
#guard !qosN2ControlValid .opt1b { defaultArpPreconfigured := true, arpSentN2 := false, qfiSentN2 := true, profileSentN2 := false }
#guard qosN2ControlValid .opt2 { defaultArpPreconfigured := false, arpSentN2 := false, qfiSentN2 := true, profileSentN2 := true }

def tcpHttpsFilter : QosPacketFilter := { id := 1, proto := some 6, dstPort := some 443 }
def matchAllFilter : QosPacketFilter := { id := 2, matchAll := true }
def ruleHttps : QosRule := { ruleId := 1, qfi := 5, precedence := 10, filters := [tcpHttpsFilter] }
def ruleDefault : QosRule :=
  { ruleId := 2, qfi := 9, precedence := 255, filters := [matchAllFilter], isDefault := true }
def pktHttps : QosPacket := { proto := 6, srcPort := 50000, dstPort := 443 }
def pktOther : QosPacket := { proto := 17, srcPort := 50000, dstPort := 53 }

#guard qosClassifyUl .ipv4 [ruleDefault, ruleHttps] pktHttps == some 5
#guard qosClassifyUl .ipv4 [ruleDefault, ruleHttps] pktOther == some 9
#guard qosClassifyUl .ipv4 [ruleHttps] pktOther == none
#guard qosClassifyUl .unstructured [{ ruleId := 1, qfi := 7, precedence := 1, filters := [], isDefault := true }] pktOther == some 7
#guard qosRulesDefaultValid .ipv4 [ruleHttps, ruleDefault]
#guard !qosRulesDefaultValid .ipv4 [ruleHttps, { ruleDefault with precedence := 5 }]
#guard qosSignalledFilterLimitOk (some 2) [ruleHttps, ruleDefault]
#guard !qosSignalledFilterLimitOk (some 1) [ruleHttps, ruleDefault]
#guard qosDefaultReflectiveRecommended .ipv4 ruleDefault false false
#guard !qosDefaultReflectiveRecommended .ipv4 ruleDefault true false

def pdr1 : QosDlPdr := { pdrId := 1, qfi := 5, precedence := 10, filters := [tcpHttpsFilter], rqi := true }
def pdr2 : QosDlPdr := { pdrId := 2, qfi := 9, precedence := 255, filters := [matchAllFilter], rqi := false }

#guard qosClassifyDl [pdr2, pdr1] pktHttps == some (5, true)
#guard qosClassifyDl [pdr2, pdr1] pktOther == some (9, false)
#guard qosClassifyDl [pdr1] pktOther == none

def baseChar : QosCharacteristics :=
  { resourceType := .gbr, priorityLevel := 20, pdb := 100, per := 10, averagingWindow := 2000 }
def alt1 : QosAltProfile :=
  { ref := 1, pdb := 150, per := 20, averagingWindow := 2000, gfbrUl := 80, gfbrDl := 160 }
def alt2 : QosAltProfile :=
  { ref := 2, pdb := 200, per := 30, averagingWindow := 2000, gfbrUl := 50, gfbrDl := 100 }
def metricsAlt1 : QosFulfilledMetrics :=
  { gfbrUl := 90, gfbrDl := 170, pdbUl := 140, pdbDl := 140, perUl := 15, perDl := 15 }
def metricsNone : QosFulfilledMetrics :=
  { gfbrUl := 10, gfbrDl := 10, pdbUl := 500, pdbDl := 500, perUl := 100, perDl := 100 }

#guard qosFindBestAlt [alt1, alt2] baseChar metricsAlt1 == some 1
#guard qosFindBestAlt [alt1, alt2] baseChar metricsNone == none
#guard qosImpactedDir false true == some .ul
#guard qosImpactedDir true false == some .dl
#guard qosImpactedDir false false == none
#guard qosNotifStepNoAlt true .fulfilled false true false ==
  (.degraded none false, some (.cannotGuarantee none false (some .ul)))
#guard qosNotifStepNoAlt true (.degraded none false) true true false ==
  (.fulfilled, some .canAgainGuarantee)
#guard qosNotifStepWithAlt true [alt1, alt2] baseChar metricsAlt1 false false .fulfilled ==
  (.degraded (some 1) false, some (.cannotGuarantee (some 1) false none))
#guard qosNotifStepWithAlt true [alt1, alt2] baseChar metricsNone false false .fulfilled ==
  (.degraded none true, some (.cannotGuarantee none true none))
#guard qosRanAdmissionWithAlt false true [alt1, alt2] baseChar metricsAlt1 == .acceptAlt 1 true
#guard qosRanAdmissionWithAlt false true [alt1, alt2] baseChar metricsNone == .reject
#guard (qosSmfOnHandover (.degraded (some 1) false) true none true false false).notifyPcf ==
  some .canAgainGuarantee
#guard (qosSmfOnHandover (.degraded (some 1) false) true (some 2) false false false).notifyPcf ==
  some (.cannotGuarantee (some 2) false none)

#guard qosShapeRate 500 300 == 300
#guard qosExcessBitRatePriority 100 300 20 200 == some 20
#guard qosExcessBitRatePriority 100 300 20 100 == none
#guard qosComputeUeAmbr 1000 [400, 300] == 700
#guard qosComputeUeAmbr 500 [400, 300] == 500
#guard qosComputeUeSliceMbr 1000 [400, 300] [200, 200] == 1000
#guard qosSliceAdmitGbr (some 500) [200, 150] 150
#guard !qosSliceAdmitGbr (some 500) [200, 150] 200
#guard qosSliceAggregateOk 500 [200, 100] [150] [150, 100]
#guard !qosSliceAggregateOk 500 [200, 100] [150] [250, 100]

#guard qosUpfEnforcesSessionAmbr .ulClassifier .n6Terminating true .dl
#guard !qosUpfEnforcesSessionAmbr .ulClassifier .n6Terminating true .ul
#guard qosUpfEnforcesSessionAmbr .multiHomed .branchingPoint true .ul
#guard qosUeEnforcesMfbr .nonThreeGpp true .ul
#guard !qosUeEnforcesMfbr .threeGpp true .ul

def roamConstraints : QosRoamingConstraints :=
  { allowed5Qis := [9], maxPriorityLevel := some 90, maxArpPriority := some 12,
    maxSessionAmbr := some { ul := 1000, dl := 2000 } }
#guard qosCheckRoamingConstraints roamConstraints { fiveQi := nonGbr5Qi9, arp := arpHome, priorityLevel := some 90 } { ul := 500, dl := 1000 }
#guard !qosCheckRoamingConstraints roamConstraints { fiveQi := nonGbr5Qi9, arp := arpHome, priorityLevel := some 90 } { ul := 1500, dl := 1000 }
#guard qosVsmfRoamingDecision true (some arpServing) false false false false false false == .overrideImsArp arpServing
#guard qosVsmfRoamingDecision false none false false false false false true == .rejectSession

example : qosClassifyUl .ipv4 [ruleDefault, ruleHttps] pktHttps = some 5 := by decide
example : gbrProfile.wf = true := by decide

end FiveGLean.TS23501.QosTests
