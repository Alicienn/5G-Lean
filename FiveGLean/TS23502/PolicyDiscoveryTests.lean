/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.PolicyAssociation
import FiveGLean.TS23502.PolicyServices
import FiveGLean.TS23502.NfDiscovery
import FiveGLean.TS23502.PfdUpuRat

/-! Executable tests of the policy, discovery and PFD models. -/

namespace FiveGLean.TS23502.PolicyDiscoveryTests

open PolicyAssociation PolicyServices NfDiscovery PfdUpuRat

private def full : PcfPolicy :=
  { usesUdr := true, subscribesUdr := true, usesNwdaf := true, usesChf := true,
    registersBsf := true, storesCounters := true, roaming := false }

#guard establishAm full ==
  [.udrQuery, .udrSubscribe, .nwdafSubscribe, .bsfRegister, .answer]
#guard establishSm full ⟨true, false⟩ == [.reject]
#guard selectPcf 1 (· == 2) [1, 2, 3] == some (.other 2)
#guard (terminateSm full ⟨0, 0⟩).contains .chfTerminateReport
#guard statusAt ⟨1, 0, [(5, 2), (10, 3)]⟩ 7 == 2
#guard (terminateUePolicy full true false).contains .bsfDeregister == false
#guard vnGroupStore true [(1, [])] 2 [2] == [(2, [2]), (1, [])]
#guard vnGroupStore false [(1, [])] 2 [2] == [(1, [])]
#guard alterCounterReporting true true false [1] == some .initial
#guard alterCounterReporting true true true [] == some .final
#guard alterCounterReporting false true true [1] == none
#guard udrAmSubscriptions true true true == []
#guard newAfSessionAddress .tsctsf false ⟨none, false, some 7, some (1, 2)⟩ ==
  some (.ipv4Private 7 1 2)
#guard newAfSessionAddress .tsnAf false ⟨some 5, true, none, none⟩ == some (.macAddress 5)
#guard newAfSessionAddress .tsnAf true ⟨some 5, true, none, none⟩ == none
#guard pcfMayInitiate true none == false
#guard removalSteps true true == []
#guard afPdtqResponse ⟨1, (0, 1)⟩ none == (1, none, ⟨1, (0, 1)⟩)
#guard associationsToUpdate [(1, 9), (2, 9), (3, 8)] 9 (· == 2) == [2]
#guard uePcfRegistration true true 1 2 == none

private def reg : List NfProfile :=
  [{ id := 1, nfType := .udm, supiRange := some (0, 9), location := 1 },
   { id := 2, nfType := .udm, supiRange := some (10, 19), location := 2 },
   { id := 3, nfType := .udm, location := 2 }]

#guard (discover reg { target := .udm, supi := some 5, preferredLocation := some 2 }).map (·.id)
  == [3, 1]
#guard scpSelect true [⟨1, 7, true⟩, ⟨2, 8, false⟩] == some ⟨2, 8, false⟩
#guard scpSelect false [⟨1, 7, true⟩, ⟨2, 8, false⟩] == some ⟨1, 7, true⟩
#guard (scpRejects true true false ⟨1, 7, true⟩ 3 ⟨[7, 8], [3]⟩).2 == ⟨[8], [3]⟩
#guard (scpRejects true true true ⟨1, 7, true⟩ 3 ⟨[7, 8], [3]⟩).2 == ⟨[7, 8], []⟩
#guard chfDiscovery [⟨1, [5], [6], some 2, [3], none⟩] {} == [⟨1, [5], [6], some 2, [3], none⟩]
#guard chfDiscovery [⟨1, [5], [6], some 2, [3], none⟩] { gpsi := some 7 } == []
#guard upfSelectionSteps true true == [.nrfProvisioning, .n4NodeLevel, .selectUpf]
#guard (applyPfd [⟨1, [1]⟩] .partialUpdate ⟨1, [1, 2]⟩) == [⟨1, [1, 2]⟩]
#guard distributionDelay 30 (some 10) == 10
#guard amfReportUsage true 3 (.ranUsageDataReport, 9) == some (3, 9)
#guard amfReportUsage false 3 (.ranUsageDataReport, 9) == none
#guard usageReport true true true 4 == some (.ranUsageDataReport, 4)
#guard usageReport true false true 4 == none
#guard managePfds [⟨1, [1]⟩, ⟨2, [2]⟩] (.applications [⟨1, [9]⟩]) == [⟨2, [2]⟩, ⟨1, [9]⟩]
#guard managePfds [⟨1, [1]⟩] (.allApplications []) == []
#guard provisioningDeadlines [3, 4] 10 (some 5) == [(3, 15), (4, 15)]

end FiveGLean.TS23502.PolicyDiscoveryTests
