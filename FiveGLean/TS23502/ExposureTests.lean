/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.SmsTrigger
import FiveGLean.TS23502.VoiceFallback
import FiveGLean.TS23502.EventExposure
import FiveGLean.TS23502.UpfExposure
import FiveGLean.TS23502.ParameterProvisioning
import FiveGLean.TS23502.AfRequests
import FiveGLean.TS23502.TimeSyncExposure
import FiveGLean.TS23502.UeIdExposure
import FiveGLean.TS23502.MemberUeSelection

/-!
# Tests for TS 23.502 clauses 4.13 to 4.15
-/

open FiveGLean.TS23502

#guard (Sms.udmAnswer [] true [1, 2, 3, 4, 5] fun _ => true).nodes == [1, 2, 3, 4]
#guard Sms.activate [(.threeGpp, 1)] .threeGpp 2 == [(.threeGpp, 2)]
#guard VoiceFallback.fallbackDecision ⟨true, false, false, true⟩ == some .interRat
#guard Exposure.guardDeadline 0 10 (some 5) == 5
#guard Exposure.report [(1, 3), (2, 3)] 1 == [(1, 2), (2, 3)]
#guard Provisioning.meets (.range true false 9) 3 3
#guard !Provisioning.meets (.range false false 9) 3 3
#guard TimeSync.sendToRan .other ⟨true, none, none, none, false⟩ == none
#guard UeIdExposure.verify 33600000000 33600000000
#guard MemberSelection.separated 10 [0, 10, 30]
#guard !MemberSelection.separated 10 [0, 5]
