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
#guard vnGroupCache [(1, [])] [1, 2] (fun g => [g]) == [(1, []), (2, [2])]

private def reg : List NfProfile :=
  [{ id := 1, nfType := .udm, supiRange := some (0, 9), location := 1 },
   { id := 2, nfType := .udm, supiRange := some (10, 19), location := 2 },
   { id := 3, nfType := .udm, location := 2 }]

#guard (discover reg { target := .udm, supi := some 5, preferredLocation := some 2 }).map (·.id)
  == [3, 1]
#guard scpSelect [⟨1, true, false⟩, ⟨2, false, false⟩] matches .ok ⟨2, false, false⟩
#guard (applyPfd [⟨1, [1]⟩] .partialUpdate ⟨1, [1, 2]⟩) == [⟨1, [1, 2]⟩]
#guard distributionDelay 30 (some 10) == 10
#guard usageReportPath true true true == [.ranToAmf, .amfToSmf]

end FiveGLean.TS23502.PolicyDiscoveryTests
