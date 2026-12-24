/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauAcceptUe

/-! Executable checks for the TRACKING AREA UPDATE ACCEPT model (MME and UE sides). -/
namespace FiveGLean.TS24301.Tau

open FiveGLean.TS24301.Attach

#guard (mmeGutiAssignment true).startsT3450 && !(mmeGutiAssignment false).gutiIncluded
#guard taiListAssignable [.nbS1, .nbS1] && !taiListAssignable [.nbS1, .wbS1]
#guard storedCapabilityOctets [1, 2, 3, 4] 2 == [1, 2]
#guard emcBsBitNbS1 true true == false && emcBsBitNbS1 false true
#guard storedDrx (some 1) (some 2) == some 2 && storedDrx (some 1) none == some 1
#guard negotiatedDrxNbS1 (some 1) (some 5) (some 3) == (some 3, some 3)
#guard cpCiotFeatureBits true false == (true, false)
#guard (wusAssistanceOutcome true true true true false).includesNegotiated == false
#guard (wusAssistanceOutcome true true false false true).erasesNegotiated
#guard sfParamsMayBeSent true true true { waitTime := some 5 } && !sfParamsMayBeSent true true true {}
#guard unavailabilityDuration (some { duration := some 3 }) .ue (some 9) == some 3 &&
  unavailabilityDuration (some {}) .coverage (some 9) == some 9 && unavailabilityDuration none .coverage (some 9) == none
#guard unavailabilityStartOrReceived (some {}) 100 == some 100 && unavailabilityStartOrReceived none 100 == none
#guard releasesAfterUpdate (some {}) && !releasesAfterUpdate (some { start := some 1 }) && !releasesAfterUpdate none
#guard timerBases true true == [.duration, .start]
#guard bearersDeactivatedByStatus [5, 6, 7] [5] == [6, 7]
#guard pdnDeactivatedLocally true true false == false && pdnDeactivatedLocally true true true
#guard combinedUpdateResult true true true && !combinedUpdateResult false true true
#guard isrDeactivated false true && !isrDeactivated false false
#guard mustInformBearerDeactivation true false true && !mustInformBearerDeactivation true true false
#guard siptoAction true (.collocatedLGw 1 (some 2)) true true false false == some .detachReattachRequired
#guard siptoAction true (.standaloneGw 1 none) false false false true == some (.deactivateDefaultBearer 39)
#guard siptoAction true (.standaloneGw 1 (some 1)) true true true false == none
#guard reestablishWhenActive true true == .withoutControlPlaneOnly && reestablishWhenActive false false == .nothing
#guard iwkN26Bit true true true == some false && iwkN26Bit false true true == none
#guard featureBitsB true true false true false true true == (true, false, true)
#guard (featureBitsB false false true true true false false).2.1
#guard negotiatedImsiOffset 5 (some 7) == 7 && negotiatedImsiOffset 5 none == 5
#guard atucIeIncluded true true && atucRestrictedTechnologies [1, 2] 2 == [1]
#guard storesPagingRestriction .accepted && discardsPagingRestriction .rejected
#guard securityActionIdleFromGeranIu true true true true false == .useCurrentContext
#guard securityActionIdleFromGeranIu true false true false false == .mapNewContextAndSmc
#guard plmnWithDisasterCondition none (some ⟨2, true, true⟩) (some ⟨3, true, true⟩) (some 4) == some 2
#guard plmnWithDisasterCondition none (some ⟨2, true, false⟩) none (some 4) == some 4
#guard includesEpsUpdateResult true true == false

#guard (onTauAccept ⟨true, 3, 4, false, false⟩) == ⟨false, 0, 0, true, true⟩
#guard gutiAfterAccept (some 1) none == some 1 && gutiAfterAccept (some 1) (some 2) == some 2
#guard (countersResetOnAccept true).disasterPlmn && !(countersResetOnAccept true).plmnSpecific
#guard t3412After (some 1) (some 2) (some 3) == some 1 && t3412After none none (some 3) == some 3
#guard ueBearersDeactivated [1, 2, 3] [2] == [1, 3]
#guard imsiOffsetToLowerLayers none false (some 4) == none
#guard eplmnFiltered [1, 2, 3] [2] 9 true true == [1, 3, 9]
#guard forbiddenAfterAccept [1, 2] 2 true == [1]
#guard tinMustBeGuti false false false false && !tinMustBeGuti true false false false
#guard tinWithIsr .ptmsi false == .ratRelatedTmsi && tinWithIsr .ptmsi true == .guti
#guard interworkingMode true true true == .dual && interworkingMode true false true == .single
#guard !redirectionAllowed none && redirectionAllowed (some true)
#guard allowedCsgAfterAccept [] true true 7 1 == [(7, 1)]
#guard returnsComplete false false true
#guard tmsiAfterAccept true (some 5) (some 4) == none && tmsiAfterAccept false none (some 4) == some 4
#guard t3448After true (some 0) (some 7) true == some 7 && t3448After false (some 3) none false == some 3
#guard t3447After none == (none, true)
#guard onRadioCapabilityIdDeletion [1] true == ([], true, false)
#guard sfWaitHandling (some 0) == (false, none) && sfWaitHandling (some 4) == (true, some 4)
#guard atucAfterAccept [(1, 5)] 1 none true == []
#guard (smsFailureCounterUpdate 4).startsT3402 && (smsFailureCounterUpdate 2).startsT3411
#guard (smsPermanentFailure .congestion).map (fun r => (r.counter, r.startsT3402)) == some (5, true)
#guard smsUntreatedStatus .other

end FiveGLean.TS24301.Tau
