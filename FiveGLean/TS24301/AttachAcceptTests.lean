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
#guard !appliesApnCongestionControl true
#guard mmeAcceptStart true == { sendsAccept := true, t3450Running := true }
#guard mayAcceptWithoutPdn true true false false
#guard !mayAcceptWithoutPdn true true true false
#guard mayActivateDedicatedBearers true false
#guard !mayActivateDedicatedBearers false true
#guard !emcBsBit true true
#guard storedCapabilityOctets [1, 2, 3, 4] 2 == [1, 2]
#guard mmeNegotiatedNbDrx (some 1) (some 2) true == (some 2, some 2)
#guard mmeNegotiatedNbDrx (some 1) (some 2) false == (none, some 1)
#guard taiListAssignable [true, true]
#guard !taiListAssignable [true, false]
#guard includesPsmTimers true true true == (true, true)
#guard (setEpco {} true true).epco
#guard !(setEpco {} true false).epco
#guard (setIwkN26 {} true true true).iwkN26WithoutN26 == some false
#guard (setIwkN26 {} true true false).iwkN26WithoutN26 == some true
#guard (setIwkN26 {} false true false).iwkN26WithoutN26 == none
#guard negotiatedImsiOffset (some 3) (some 4) true == some 4
#guard negotiatedImsiOffset (some 3) none true == some 3
#guard alternativeImsiAfter none (some 9) == none
#guard atucIncluded true true [1] 2
#guard !atucIncluded true true [2] 2
#guard ueAtucStore (some 1) none true == none
#guard ueGutiAfterAccept (some 1) none == some 1
#guard tinAfterAttachAccept true .ptmsi == .guti
#guard ueT3412 (some 5) (some 3) == some 5
#guard ueEplmnList (some [1, 2, 3]) [2] 5 false == [1, 3, 5]
#guard ueEplmnList none [] 5 false == []
#guard (mmeForbiddenTaiReport [1, 2, 3] (· == 2) (fun _ => false)).isSome
#guard (mmeForbiddenTaiReport [1, 2] (fun _ => true) (fun _ => false)).isNone
#guard forbiddenPlmnsAfterAccept [1, 2] 2 false == [1]
#guard ueInterworkingMode true (some false) true == some .single
#guard ueInterworkingMode true (some true) true == some .dual
#guard ueInterworkingMode false none true == none
#guard ueRedirectionAllowed none == false
#guard allowedCsgAfterAccept [] 7 1 true true == [(7, 1)]
#guard (ueOnAttachAccept true true).completeSent
#guard countersReset true true == (false, true, true)
#guard ueT3448After (some 0) false true == none
#guard ueT3448After (some 9) false true == some 9
#guard ueT3447After none == (none, true)
#guard ueOnRadioCapIdDeletion [1, 2] true == ([], true)
#guard ueForbiddenTaiStore [(1, 1)] [(1, 1), (1, 2), (2, 3)] [1] == [(1, 1), (1, 2)]
#guard unavailabilityValue (some 5) 9 true == 5
#guard ueSfWaitTime (some 0) == none
#guard disasterPlmnSource false true true == .additionalGuti
#guard !includesEpsAttachResult true true
#guard ueMintStore (some 1) (some 2) true == some 2
#guard ueMintStore (some 1) (some 2) false == some 1

end FiveGLean.TS24301.AttachAccept
