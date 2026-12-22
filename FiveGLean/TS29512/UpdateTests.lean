/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateUe
import FiveGLean.TS29512.UpdateLate

/-! Executable checks of the Update operation. -/

namespace FiveGLean.TS29512

#guard buildUpdate [] [] {} == none
#guard (buildUpdate [] ["UE_IP_CH"] { ipv6Prefixes := ["a", "b", "c"] }).map
  (·.addIpv6AddrPrefixes) == some none
#guard (buildUpdate ["MultiIpv6AddrPrefix"] ["UE_IP_CH"] { ipv6Prefixes := ["a", "b"] }).map
  (·.addIpv6AddrPrefixes) == some (some "b")
#guard (pcfUpdate { incoherent := true } (fun _ => {}) {}).status == 400
#guard (pcfUpdate { conflicting := true } (fun _ => {}) {}).status == 403
#guard pcfMayRetry ["UEUnreachable"] "UE_TEMPORARILY_UNAVAILABLE" (some 10) 5 false == false
#guard (pcfApplyRequest "n" 1 (toRequest (.delete "a" "1")) [{ pccRuleId := "a" }]) == []
#guard requestedGbr (some (100, 50)) 60 == 110
#guard cancelDdn .failure
  { pccRuleId := "r", flowInfos := [], precedence := 1, policyControl := false,
    ddNotifCtrl := some { notifCtrlInds := [.failure] } } == none

end FiveGLean.TS29512
