/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.RrcState
import FiveGLean.TS23502.Handover
import FiveGLean.TS23502.AccessHandover

/-!
# Tests for TS 23.502 clauses 4.8 and 4.9
-/

open FiveGLean.TS23502

#guard RrcState.mayInactivateForMt ⟨true, false, true, 11, 1, false⟩
#guard !RrcState.mayInactivateForMt ⟨true, false, true, 10, 1, false⟩
#guard (RrcState.onEnterIdle ⟨true, false⟩ .other).running
#guard !(RrcState.onEnterIdle ⟨true, false⟩ .pagingMt).running
#guard (RrcState.onTransition [⟨1, .singleConnected⟩] 1 .connected).2 == []

#guard Handover.outcome ⟨1, [⟨1, true, none, false⟩], false, true, true⟩ == .modified
#guard Handover.pathSwitchFails [⟨1, [⟨1, false, none, false⟩], false, false, false⟩]
#guard Handover.pathModificationOrder [1, 2, 3] 2 == [1, 3, 2]
#guard Handover.amfWait [30, 10, 20] == some 10
#guard Handover.cancel true .timerExpiry [1] == none

#guard (AccessHandover.move ⟨1, .threeGpp, [1, 2], [], false, true, true⟩
  .untrustedNon3gpp (· != 2)).establishmentFlows == [1]
#guard !AccessHandover.mayMove ⟨1, .threeGpp, [], [], true, true, true⟩ .untrustedNon3gpp
