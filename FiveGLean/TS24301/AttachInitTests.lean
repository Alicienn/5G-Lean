/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachInit

/-! Executable checks for the general attach rules. -/
namespace FiveGLean.TS24301.Attach

#guard attachTypeFor .emergencyBearerServices == .epsEmergencyAttach
#guard mmeRejectsEmergencyAttach false .epsEmergencyAttach
#guard !mmeRejectsEmergencyAttach true .epsEmergencyAttach
#guard mayActivateDedicatedBearers false && !mayActivateDedicatedBearers true
#guard ueMustRequestDefaultBearer true false && !ueMustRequestDefaultBearer true true
#guard sharedNetworkChoice (fun l => l.head?) [(1, 10), (2, 20)] == some (⟨1, 10⟩, 1)
#guard storageForCause12_13_15 13 == .suitableList && storageForCause12_13_15 11 == .nothing
#guard resetsAttachCounter false .poweredOn
#guard resetsAttachCounter false (.attachRejected 11) && !resetsAttachCounter false (.attachRejected 17)
#guard resetsAttachCounter true .t3402Expired && !resetsAttachCounter false .t3402Expired
#guard resetsAttachCounter false (.combinedAttachEpsOnlyCause 22)
#guard (AttemptCounters.resetAttach ⟨3, 2, 1, 5⟩) == ⟨0, 0, 0, 5⟩
#guard (AttemptCounters.increment {}).attach == 1
#guard resetsImplCounterAbnormal "la" false true && !resetsImplCounterAbnormal "l" false true
#guard gutiKind false true .native == .native
#guard maySkipAuthentication .epsRlosAttach

#guard resetsImplCounterOnN1Registration true true true
#guard !resetsImplCounterOnN1Registration true false true
#guard !resetsImplCounterOnSelectionInS1 false true
#guard disasterRoamingAttachType false true = none
#guard disasterRoamingAttachType true true = some .disasterRoamingAttach

end FiveGLean.TS24301.Attach
