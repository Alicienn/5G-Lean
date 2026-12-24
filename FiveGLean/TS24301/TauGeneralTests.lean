/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauGeneral

/-! Executable checks for the general tracking area updating rules. -/
namespace FiveGLean.TS24301.Tau

open FiveGLean.TS24301.Attach

#guard !manualCsgSelectionAllowed true && manualCsgSelectionAllowed false
#guard mayRequestReestablishment false true == some .allActiveBearers
#guard mayRequestReestablishment true true == some .bearersWithoutControlPlaneOnly
#guard mayRequestReestablishment true false == none
#guard tauSharedNetworkChoice (fun l => l.head?) [(1, 10), (2, 20)] == some (⟨1, 10⟩, 1)
#guard tauStorageForCause12_13_15 15 == .suitableList && tauStorageForCause12_13_15 11 == .nothing
#guard tauStorageForCause11 11 true == .forbiddenPlmnList true
#guard tauStorageForCause11 14 true == .nothing
#guard (TauCounters.increment {}).tau == 1
#guard tauFollowUp { tau := 4 } == .retryAfterT3411 && tauFollowUp { tau := 5 } == .waitT3402
#guard resetsTauCounter .procedureCompleted && resetsTauCounter (.combinedCompletedEpsOnly 18)
#guard !resetsTauCounter (.combinedCompletedEpsOnly 17) && resetsTauCounter .newPlmnSelected
#guard resetsTauCounterWhenAttempting true .t3402Expired && !resetsTauCounterWhenAttempting false .t3346Started
#guard ({ tau := 3, stopT3411Attempts := 2, tauWhileT3402 := 1, implSpecific := 7 } : TauCounters).reset
  == { implSpecific := 7 }
#guard resetsTauImplCounter .poweredOn && resetsTauImplCounter (.tauFailedAbnormal "k" true)
#guard !resetsTauImplCounter (.tauFailedAbnormal "k" false) && resetsTauImplCounter (.tauFailedAbnormal "d" false)
#guard !resetsTauImplCounter (.n1RegistrationCompleted false)
#guard mmeMaySkipAuthentication true true false && !mmeMaySkipAuthentication false true true
#guard mmeMustNotAuthenticateBeforeCompletion true true (gutiPlmnDiffers 1 2)
#guard !mmeMustNotAuthenticateBeforeCompletion true true (gutiPlmnDiffers 1 1)
#guard mappedPtmsiPlmnDiffers false 1 2 && !mappedPtmsiPlmnDiffers true 1 2
#guard tauOldGutiKind false true .native == .native

end FiveGLean.TS24301.Tau
