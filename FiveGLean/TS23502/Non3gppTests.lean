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
#guard (Untrusted.pduSetSa true true 1 2 9).map (·.qfis) == some [2]
#guard Untrusted.oneDefault (Untrusted.singleSa 1 [1] 9 ++ (Untrusted.pduSetSa true true 1 2 9).toList)
#guard (Untrusted.uplinkSa (Untrusted.singleSa 1 [1] 9 ++
  (Untrusted.pduSetSa true true 1 2 9).toList) 2).map (·.isDefault) == some false
#guard (Untrusted.uplinkSa (Untrusted.singleSa 1 [1] 9) 7).map (·.isDefault) == some true
#guard Trusted.answer false false == .indicateFailure
#guard Trusted.reservations [(1, 5), (2, 6)] (some 1) == [(2, 6)]
#guard Untrusted.planChildSas (· % 2) [1, 2, 3] == [[1, 3], [2]]
#guard (Untrusted.markPacket (some 46) ⟨1, 2, none⟩).dscp == some 46
#guard Untrusted.useDifferentN3iwf [1, 2] [1, 2] [1] (fun _ => true)
#guard !Untrusted.useDifferentN3iwf [1, 2] [1] [1] (fun _ => true)
#guard Untrusted.n3iwfAfterReject true ⟨some "a"⟩ false [] == some "a"
#guard Untrusted.n3iwfAfterReject true ⟨none⟩ true ["b"] == some "b"
#guard (Untrusted.serviceRequestScope .idle [1, 2] [2, 3]).userPlane == [2]
#guard Untrusted.afterChildSas [⟨1, [1], none, true, 9⟩] [] [0] == []
#guard Trusted.layer2Step .ethernet false == false
#guard Trusted.layer2Step .other false == false
#guard Trusted.aggregationAllowed [⟨1, false, none, none, none, none, false⟩,
  ⟨2, false, none, none, some 3, none, false⟩] == false
#guard (Trusted.selectNextTnan ⟨some ⟨1, none⟩, []⟩).1 == some ⟨1, none⟩
#guard Trusted.validTwifSessionIds [15, 15]
#guard !Trusted.validTwifSessionIds [15, 5]
#guard Trusted.trustedUserPlane true == .ytConnection
