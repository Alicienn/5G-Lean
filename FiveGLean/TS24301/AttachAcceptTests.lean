/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAccept

/-! Executable checks for the attach accept model (TS 24.301 5.5.1.2.4). -/

namespace FiveGLean.TS24301.AttachAccept

open FiveGLean.TS24301.Attach

#guard !mmeChecksRestrictions true false false
#guard mmeChecksRestrictions true false true
#guard !mmeChecksRestrictions false true false
#guard mmeChecksRestrictions false false false
#guard !appliesApnCongestionControl true true && appliesApnCongestionControl false true
#guard mmeAcceptStart true == { sendsAccept := true, t3450Running := true }
#guard (answerToPdnRequest true true true false false).esm = .esmDummyMessage
#guard !(answerToPdnRequest true true true true false).discardsRequestContainer
#guard mayActivateDedicatedBearers true false
#guard !mayActivateDedicatedBearers false true
#guard !emcBsBit true true
#guard storedCapabilityOctets [1, 2, 3, 4] 2 == [1, 2]
#guard mmeNegotiatedNbDrx (some 1) (some 2) 3 true == ⟨some 3, some 3, some 3⟩
#guard mmeNegotiatedNbDrx (some 1) (some 2) 3 false == ⟨none, some 1, none⟩
#guard taiListAssignable [.nbS1, .nbS1]
#guard !taiListAssignable [.nbS1, .wbS1]
#guard (mmeStoredDrx (some 1) (some 2) true).usedForDownlink = some 2
#guard mayIncludeT3412Extended true true && !mayIncludeT3412Extended false true
#guard includesT3324 true true && !includesT3324 false true
#guard (setEpco {} true true).epco
#guard !(setEpco {} true false).epco
#guard (setIwkN26 {} true true true true).iwkN26WithoutN26 == some false
#guard (setIwkN26 {} true true true false).iwkN26WithoutN26 == some true
#guard (setIwkN26 {} true true false false).iwkN26WithoutN26 == none
#guard negotiatedImsiOffset (some 3) (some 4) true == some 4
#guard negotiatedImsiOffset (some 3) none true == some 3
#guard alternativeImsiAfter none none (some 9) (· + 1) == none
#guard alternativeImsiAfter (some 1) (some 4) none (· + 1) == some 5
#guard atucIncluded true true && atucRestrictedRats [1, 2] 2 == [1]
#guard ueAtucStore [(5, 1), (6, 2)] 5 none true == [(6, 2)]
#guard ueAtucStore [(5, 1)] 5 (some 3) true == [(5, 3)]
#guard ueGutiAfterAccept (some 1) none == some 1
#guard tinAfterAttachAccept true .ptmsi == .guti
#guard ueT3412 (some 5) (some 3) == some 5
#guard ueEplmnList (some [1, 2, 3]) [2] 5 false == [1, 3, 5]
#guard ueEplmnList none [] 5 false == []
#guard ueEplmnWithoutForbidden [1, 2] [2] false false false == [1]
#guard ueEplmnWithoutForbidden [1, 2] [2] false false true == [1, 2]
#guard sfMonitoringProvided true true none true = some .deletePrevious
#guard sfParamsProvided true false true (some 1) none none = none
#guard (mmeForbiddenTaiReport true [1, 2, 3] (· == 2) (fun _ => false)).isSome
#guard (mmeForbiddenTaiReport true [1, 2] (fun _ => true) (fun _ => false)).isNone
#guard forbiddenPlmnsAfterAccept [1, 2] 2 false == [1]
#guard ueInterworkingMode true (some false) true == [.single]
#guard ueInterworkingMode true (some true) true == [.dual, .single]
#guard ueInterworkingMode false none true == []
#guard (ueRedirection none).networkPolicy == .notAllowed
#guard (ueRedirectionOnEvent false true false).isSome
#guard allowedCsgAfterAccept [] 7 1 true true (some 4) [] true == [⟨7, 1, some 4⟩]
#guard allowedCsgAfterAccept [] 7 1 true true (some 4) [4] true == [⟨7, 1, none⟩]
#guard (ueOnAttachAccept true true).completeSent
#guard ueAttachCompleteEsm true true true false = some .esmDummyMessage
#guard ueAttachCompleteEsm false true false true = some .activateDefaultBearerContextAccept
#guard !ueForwardsToEsm false true
#guard countersReset true false true == ⟨false, false, true⟩
#guard ueT3448After (some 3) (some 0) false true == some 3
#guard ueT3448After (some 3) (some 9) false true == some 9
#guard ueT3447After true ⟨some 1, some 1⟩ none == ⟨none, none⟩
#guard ueOnRadioCapIdDeletion [⟨1, true, 7⟩, ⟨1, false, 8⟩] 1 true true true == ⟨[⟨1, false, 8⟩], some .afterAttachOnExistingConnection⟩
#guard ueForbiddenTaiStore [(1, 1)] [(1, 1), (1, 2), (2, 3)] [1] == [(1, 1), (1, 2)]
#guard ueStoreForbiddenTaiIes ⟨[(1, 1)], []⟩ [(1, 2)] [(1, 3), (2, 4)] [1] == ⟨[(1, 1), (1, 2)], [(1, 3)]⟩
#guard ueStoredRadioCapId true true (some 1) (some 2) == some 2
#guard ueStoredRadioCapId false true (some 1) (some 2) == some 1
#guard unavailabilityStart (some 5) 9 false == 9
#guard unavailabilityValue (some 5) 9 true == 5
#guard ueSfWaitTime ⟨none, some 2⟩ (some 9) == ⟨some 9, none⟩
#guard ueOnSfParameters true ⟨none, some 2⟩ (some 9) == ⟨some 9, none⟩
#guard ueOnSfParameters false ⟨none, some 2⟩ (some 9) == ⟨none, some 2⟩
#guard disasterPlmnSource true false (.mappedFrom5gGuti true) (some true) false == some .additionalGuti
#guard disasterPlmnSource true false (.mappedFrom5gGuti false) none true == some .agreement
#guard disasterPlmnSource true false (.mappedFrom5gGuti false) none false == none
#guard disasterPlmnSource true false .notMappedFrom5gGuti (some true) true == none
#guard disasterPlmnSource false true .notIncluded none true == none
#guard !includesEpsAttachResult true true
#guard ueDisasterWaitRanges ⟨some 1, some 3⟩ (some 2) none true == ⟨some 2, some 3⟩
#guard ueDisasterWaitRanges ⟨some 1, some 3⟩ (some 2) none false == ⟨some 1, some 3⟩

end FiveGLean.TS24301.AttachAccept
