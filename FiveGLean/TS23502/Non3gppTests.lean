/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.Non3gppAccess
import FiveGLean.TS23502.TrustedAccess

/-!
# Tests for TS 23.502 non-3GPP access procedures
-/

open FiveGLean.TS23502

#guard !(Untrusted.ikeAuth ⟨true, true, true, true⟩).hasAuthPayload
#guard Untrusted.oneDefault (Untrusted.singleSa 1 [1] 9 ++ [Untrusted.dedicatedSa 1 2 9])
#guard (Untrusted.uplinkSa (Untrusted.singleSa 1 [1] 9 ++ [Untrusted.dedicatedSa 1 2 9]) 2).map
  (·.isDefault) == some false
#guard (Untrusted.uplinkSa (Untrusted.singleSa 1 [1] 9) 7).map (·.isDefault) == some true
#guard Trusted.answer false false == .indicateFailure
#guard Trusted.reservations [(1, 5), (2, 6)] (some 1) == [(2, 6)]
