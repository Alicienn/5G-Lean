/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.QosChar

/-!
# TS 23.501: QoS characteristic and reflective QoS tests
-/

namespace FiveGLean.TS23501.QosCharTests

open FiveGLean.TS23501

def nonGbrQos : QosCharacteristics := {
  resourceType := .nonGbr, priorityLevel := 60, packetDelayBudget := 300,
  packetErrorNumerator := 1, packetErrorDenominator := 1000,
  averagingWindow := none, maximumDataBurstVolume := none
}

def criticalQos : QosCharacteristics := {
  resourceType := .delayCriticalGbr, priorityLevel := 20, packetDelayBudget := 50,
  packetErrorNumerator := 1, packetErrorDenominator := 100000,
  averagingWindow := some 2000, maximumDataBurstVolume := some 1200
}

def delayBudgetExample : QosDelayBudget := {
  endToEnd := 100, staticCore := 20, dynamicUplink := some 15, dynamicDownlink := none
}
#guard nonGbrQos.valid
#guard criticalQos.valid
#guard !( { nonGbrQos with averagingWindow := some 1000 }).valid
#guard effectivePriority 50 (some 10) == 10
#guard effectivePriority 50 none == 50
#guard prioritizeQosFlows [40, 10, 30] == [10, 30, 40]
#guard delayBudgetExample.accessBudget .uplink == 85
#guard withinQosDelayBudget 50 50
#guard shouldSignalDynamicCnPdb none 20
#guard !shouldSignalDynamicCnPdb (some 20) 20
#guard effectiveAveragingWindow 1000 (some 500) == 500
#guard effectiveMaximumDataBurstVolume 1200 none == 1200
#guard (revokeReflectiveSupport
  { ueSupports := true, networkKnowsSupport := true, networkEnforcement := true } []).revokedForLifetime
def flowExample : ReflectiveFlowState := { qfi := 7, currentBinding := 1 }
#guard (updateReflectiveFlow flowExample .useReflective).upfMarking
#guard !(updateReflectiveFlow flowExample .noLongerReflective).rqaProvided
#guard (updateReflectiveFlow flowExample (.markedDownlink 9 44 500)).qfi == 9
#guard (updateReflectiveFlow flowExample (.markedDownlink 9 44 500)).derivedRules.length == 1
#guard (updateReflectiveFlow { qfi := 7, currentBinding := 1 }
  (.markedDownlink 9 44 500)).derivedRules.length == 1

end FiveGLean.TS23501.QosCharTests
