/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAbnormal

/-! Executable checks for the attach reject and abnormal case models (TS 24.301 5.5.1.2.5 and 5.5.1.2.6). -/

namespace FiveGLean.TS24301

open AttachReject

#guard (mmeAnswerAttach none) == none
#guard (mmeAnswerAttach (some 22)).map (·.emmCause) == some 22
#guard (mmePdnAttachReject false true true (some .bearerSetup) 29 false false).map (·.emmCause) == some 19
#guard (mmePdnAttachReject false true true (some .bearerSetup) 29 true true).map (·.extendedEutranNotAllowed) == some true
#guard (mmePdnAttachReject false true true (some .esmProcedure) 27 true true).map (·.pdnRejectEsmCause) == some (some 27)
#guard mmePdnAttachReject true true true (some .bearerSetup) 29 true false == none
#guard (mmeCongestionReject false true true false false 5 9).map (·.t3346) == some (some 5)
#guard mmeCongestionReject false false true false false 5 9 == none
#guard (mmeCongestionReject false false false true true 5 9).map (·.t3346) == some (some 9)
#guard mmeAttachRejectCause false false false true == some 31
#guard (mmeSfAttachReject true true true (some { waitTime := some 3 })).map (·.emmCause) == some 83
#guard mmeSfAttachReject false true true none == none
#guard mmeCauseNot83WithoutSf false 15
#guard mmeDisasterReject true false == some 80
#guard (mmeLocationReject false true true true).map (·.emmCause) == some 78
#guard mmeLocationReject false true false true == none
#guard (mmeAtucReject true false true true 7 []).map (·.atucCurrentPlmnRestricted) == some [7]
#guard mmeAtucReject true true true true 7 [] == none
#guard (ueOnAttachRejectReceived false 25).discards
#guard (ueOnAttachRejectReceived true 25).stopsT3410
#guard (ueOnAttachRejectReceived false 3).stopsT3410
#guard (mmeForbiddenTaiReport true [1, 2] (· == 1) (· == 2)).regional == [2]
#guard mmeForbiddenTaiReport false [1, 2] (· == 1) (· == 2) == {}
#guard ueRejectForbiddenTais false [] [(1, 2)] [1] false true == []
#guard (c368State {}).state == .deregNoImsi
#guard !c7UsimInvalidity.nonEps
#guard (c368Counters { integrityOk := true }).counterGprsMax
#guard (c7State {}).state == .dereg
#guard (c1135Plmn { t3245Configured := true }).startsT3245
#guard (c1135Plmn { s101 := true }).state == .deregNoCellAvailable
#guard (c35FiveGs true).map (·.resetsRegistrationCounter) == some true
#guard (c12State {} false).memorizeNonIntegrity
#guard !(c12State {} true).memorizeNonIntegrity
#guard (s101Reject { s101 := true, t3245Configured := true }).startsT3245
#guard (s101Reject {}) == {}
#guard (c13State2 {} true).state == .deregPlmnSearch
#guard (c13PlmnSelection false false false).plmnSelection
#guard !(c13PlmnSelection false true true).plmnSelection
#guard c14SetsPsAttemptCounterMax { integrityOk := true } true
#guard c15Atuc true true false == some .ignore
#guard c15StoresTai false true true
#guard !(c15Tai {} true true false).storeTaiRoaming
#guard (c15Extended true false true true false true (some .eutranNotAllowed)).disablesEutra
#guard (c15Extended true false true true true true (some .satelliteEutranNotAllowed)).disablesSatelliteEutran
#guard (c15Extended true false true true true false (some .satelliteEutranNotAllowed)).search == some .otherTrackingArea
#guard t3346Usable true 5 false
#guard !t3346Usable true 0 false
#guard t3346Start true 7 9 == 7
#guard t3346Start false 7 9 == 9
#guard c22T3346Actions true true 7 9 == [.stop, .start 7]
#guard (c22State {}).state == .deregAttemptingToAttach
#guard c25Csg [(1, 2), (3, 4)] 1 2 == [(3, 4)]
#guard (c31State {}).enableN1
#guard (c42State {}).setsAttachCounter5
#guard c42EutraDisabledFor (some 60) 5 == 120
#guard c78IsAbnormal 78 false
#guard !c78IsAbnormal 42 false
#guard (c78Stores false 1 none).list == .lspPlmnsNotAllowedAtLocation
#guard !disasterAttachAllowed true true 100 720 3
#guard disasterAttachAllowed true false 100 720 3
#guard sfTimersAfterReject true (some 0) true 9 == {}
#guard (sfTimersAfterReject true (some 4) false 9).startsT3452 == some 9
#guard (attachRejectEffectFor 99 {}) == {}
#guard (attachRejectEffectFor 8 { singleReg := true }).fiveGHandled
#guard (attachRejectEffectFor 36 { t3245Configured := true }).startsT3245

open AttachAbnormal

#guard attachStartedWhenBarred false true true
#guard !attachStartedWhenBarred true false false
#guard attachStartedAcdc true false true false
#guard caseAaRetry 1 2 5 30 60 == ⟨some (.t3411 30), 2, 2⟩
#guard caseAaRetry 2 2 3 30 60 == ⟨some (.t3402 60), 3, 5⟩
#guard mayCounterTo5ForCause19 false 30
#guard !mayCounterTo5ForCause19 false 54
#guard counterTo5ForCause 95 false
#guard !counterTo5ForCause 95 true
#guard detachDuringAttach true none == .detachProgressedReleaseLocallyThenReattach
#guard detachDuringAttach false (some 2) == .detachIgnored
#guard detachDuringAttach false none == .detachProgressedAttachAborted
#guard onCompleteTransmissionFailure false == .restartAttach
#guard extendedWaitUsed false true false 9 3 == ⟨some 9, 0⟩
#guard extendedWaitUsed false true true 9 3 == ⟨none, 3⟩
#guard mayStartWhileT3346Basic false true
#guard mayStartWhileT3346Other true true true false false
#guard attachCounterIncrement 5 false false == 5
#guard attachCounterIncrement 2 false false == 3 && attachCounterIncrement 2 false true == 2
#guard attachCounterIncrement 2 true false == 2
#guard (counter5Effect 0).expiryActions
#guard (counter5Effect 7).startsT3402
#guard selectsOtherRat true == .mayAttempt && selectsOtherRat false == .shallAttempt
#guard mayDisableEutra false true true == false

end FiveGLean.TS24301
