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
#guard mmeSfRejectIe (some 3) (some .deleteStored) == some { waitTime := some 3, listUpdate := some .deleteStored }
#guard mmeSfRejectIe none none == none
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
#guard (c368State 3).state == .deregNoImsi
#guard c368State 7 == {}
#guard c368UsimInvalidity 7 == none
#guard (c7UsimInvalidity 7).map (·.nonEps) == some false
#guard (c368Counters 3 { integrityOk := true, gprsCounter := true }).counterGprsMax
#guard !(c368Counters 3 { integrityOk := true }).counterGprsMax
#guard (c368Counters 8 { singleReg := true }).fiveGHandled == false
#guard (c8FiveGs 8 true).map (·.updateStatus) == some 3
#guard c8FiveGs 3 true == none
#guard (c8FiveGs 8 true).map (·.state) == some .deregistered
#guard (c7State 7 {}).state == .dereg
#guard c7State 3 {} == {}
#guard c7Delegated 3 { singleReg := true } == {}
#guard (c1135Plmn 11 { t3245Configured := true }).startsT3245
#guard (c1135Plmn 35 { s101 := true }).state == .deregNoCellAvailable
#guard c1135Plmn 12 {} == {}
#guard (c1135Delegated 11 { singleReg := true }).fiveGHandled
#guard !(c1135Delegated 35 { singleReg := true }).fiveGHandled
#guard (c35FiveGs 35 true).map (·.resetsRegistrationCounter) == some true
#guard c35FiveGs 11 true == none
#guard (c12State 12 {} false).memorizeNonIntegrity
#guard !(c12State 12 {} true).memorizeNonIntegrity
#guard c12State 13 {} false == {}
#guard (s101Reject 13 { s101 := true, t3245Configured := true }).startsT3245
#guard s101Reject 13 {} == {}
#guard s101Reject 42 { s101 := true } == {}
#guard (c13State2 13 {} true).state == .deregPlmnSearch
#guard c13State2 14 {} true == {}
#guard (c13PlmnSelection 13 false false false).plmnSelection
#guard !(c13PlmnSelection 13 false true true).plmnSelection
#guard !(c13PlmnSelection 14 false false false).plmnSelection
#guard c14SetsPsAttemptCounterMax 14 { integrityOk := true } true
#guard !c14SetsPsAttemptCounterMax 13 { integrityOk := true } true
#guard c15Atuc 15 true true false == some .ignore
#guard c15Atuc 14 true true true == none
#guard c15StoresTai 15 false true true
#guard !c15StoresTai 13 false false false
#guard !(c15Tai 15 {} true true false).storeTaiRoaming
#guard c15Tai 13 {} false false false == {}
#guard (c15Extended 15 true false true true false true (some .eutranNotAllowed)).disablesEutra
#guard (c15Extended 15 true false true true true true (some .satelliteEutranNotAllowed)).disablesSatelliteEutran
#guard (c15Extended 15 true false true true true false (some .satelliteEutranNotAllowed)).search == some .otherTrackingArea
#guard c15Extended 13 true false true true true true (some .eutranNotAllowed) == {}
#guard (c15Search 15 {} false).searchSuitableCell
#guard !(c15Search 15 {} true).searchSuitableCell
#guard t3346Usable true 5 false
#guard !t3346Usable true 0 false
#guard t3346Start 22 true 7 9 == some 7
#guard t3346Start 22 false 7 9 == some 9
#guard t3346Start 25 true 7 9 == none
#guard c22T3346Actions 22 true true 7 9 == [.stop, .start 7]
#guard c22T3346Actions 25 true true 7 9 == []
#guard (c22State 22 { t3346 := some 5 }).state == .deregAttemptingToAttach
#guard c22State 22 {} == {}
#guard c22State 22 { t3346 := some 5, t3346Deactivated := true } == {}
#guard c25Csg 25 { csgCell := true } [(1, 2), (3, 4)] 1 2 == [(3, 4)]
#guard c25Csg 25 {} [(1, 2)] 1 2 == [(1, 2)]
#guard c25Csg 25 { csgCell := true, notProtected := true } [(1, 2)] 1 2 == [(1, 2)]
#guard c25State 25 {} == {}
#guard c25FiveGs 25 false true == none
#guard (c31State 31 { ciotAndN1Indicated := true }).enableN1
#guard c31State 31 {} == {}
#guard (c36Rest 36 { integrityOk := true, plmnCounter := true }).counterPlmnMax
#guard !(c36Rest 36 { integrityOk := true, plmnCounter := true, s101 := true }).counterPlmnMax
#guard (c42State 42).setsAttachCounter5
#guard c42State 40 == {}
#guard c42EutraDisabledFor 42 (some 60) 5 == some 120
#guard c42EutraDisabledFor 40 (some 60) 5 == none
#guard c42Gmm 42 false == none
#guard c78IsAbnormal 78 false
#guard !c78IsAbnormal 42 false
#guard (c78State 78 { satelliteFeaturesCell := true }).plmnSelection
#guard c78State 78 {} == {}
#guard c78State 78 { satelliteFeaturesCell := true, notProtected := true } == {}
#guard (c78Stores 78 false 1 none).map (·.list) == some .lspPlmnsNotAllowedAtLocation
#guard c78Stores 42 false 1 none == none
#guard (disasterState 80 { disasterAttach := true }).resetsAttachCounter
#guard disasterState 80 {} == {}
#guard !disasterAttachAllowed 80 true true 100 720 3
#guard disasterAttachAllowed 80 true false 100 720 3
#guard disasterAttachAllowed 42 true true 1 720 3
#guard (c83State 83 { sfSupported := true, sfCell := true }).resetsAttachCounter
#guard c83State 83 { sfSupported := true } == {}
#guard sfTimersAfterReject 83 true (some 0) true 9 == {}
#guard (sfTimersAfterReject 83 true (some 4) false 9).startsT3452 == some 9
#guard sfTimersAfterReject 22 true (some 4) false 9 == {}
#guard (attachRejectEffectFor 99 {}) == {}
#guard (attachRejectEffectFor 8 { singleReg := true }).fiveGHandled
#guard (attachRejectEffectFor 36 { t3245Configured := true }).startsT3245

open AttachAbnormal

#guard attachStartedWhenBarred false true true
#guard !attachStartedWhenBarred true false false
#guard attachStartedAcdc true false true false
#guard attachStartedOriginatingBarred true true false false == some false
#guard attachStartedOriginatingBarred true false true true == some true
#guard attachStartedOriginatingBarred false true false false == none
#guard caseAaRetry 1 2 5 30 60 == ⟨some (.t3411 30), 2, 2⟩
#guard caseAaRetry 2 2 3 30 60 == ⟨some (.t3402 60), 3, 5⟩
#guard caseAa true true false true true 1 2 5 30 60 == some ⟨some (.t3411 30), 2, 2⟩
#guard caseAa true false false true true 1 2 5 30 60 == none
#guard attachStartedDespiteBarring true .originatingSignallingByAccessClass .acdcApplicable
#guard !attachStartedDespiteBarring true .acdcCategory .acdcApplicable
#guard mayCounterTo5ForCause19 19 false 30
#guard !mayCounterTo5ForCause19 19 false 54
#guard !mayCounterTo5ForCause19 22 false 30
#guard counterTo5ForCause 95 false false
#guard !counterTo5ForCause 95 true false
#guard !counterTo5ForCause 95 false true
#guard detachDuringAttach true none == .detachProgressedReleaseLocallyThenReattach
#guard detachDuringAttach false (some 2) == .detachIgnored
#guard detachDuringAttach false none == .detachProgressedAttachAborted
#guard onCompleteTransmissionFailure false == .restartAttach
#guard extendedWaitUsed false true false 9 3 == ⟨some 9, 0⟩
#guard extendedWaitUsed false true true 9 3 == ⟨none, 3⟩
#guard mayStartWhileT3346Basic true false true
#guard !mayStartWhileT3346Basic true false false
#guard mayStartWhileT3346Other true true true true false false
#guard !mayStartWhileRestricted true false false false
#guard attachCounterIncrement 5 false false == 5
#guard attachCounterIncrement 2 false false == 3 && attachCounterIncrement 2 false true == 2
#guard attachCounterIncrement 2 true false == 2
#guard (counter5Effect 0).expiryActions
#guard (counter5Effect 7).startsT3402
#guard selectsOtherRat true == .mayAttempt && selectsOtherRat false == .shallAttempt
#guard mayDisableEutra false true true == false
#guard (c15StoreCurrentTai {} (1, 2) 15 true false false).forRoaming == [(1, 2)]
#guard (c15StoreCurrentTai {} (1, 2) 15 true true false).forRoaming == []
#guard (c15NbIot 15 true true (some .nbIotNotAllowed)).search == some .eutran
#guard c15NbIot 15 true false (some .nbIotNotAllowed) == {}
#guard c15DefaultSearch 15 false false == some .otherTrackingOrLocationArea
#guard c22Handling 22 (some 0) false == some .abnormalCase
#guard c22Handling 22 (some 5) false == some .proceed
#guard c22T3346OnReject 22 (some 5) false true true 9 == [.stop, .start 5]
#guard c22T3346OnReject 22 (some 0) false true true 9 == []
#guard (c22DelegatedWhenProceeding 22 { singleReg := true, t3346 := some 5 }).fiveGHandled
#guard c22DelegatedWhenProceeding 22 { singleReg := true, t3346 := some 0 } == {}
#guard (c42Gmm 42 true).map (·.state) == some .deregistered
#guard c78StoresEntry 78 { satelliteFeaturesCell := false } true 1 none == none
#guard (c78StoresEntry 78 { satelliteFeaturesCell := true } true 1 none).isSome
#guard disasterRetryAllowed 80 { disasterAttach := false } true true 0 720 3 == none
#guard disasterRetryAllowed 80 { disasterAttach := true } true true 0 720 3 == some false
#guard sfTimersAfterSfCellReject 83 { sfSupported := true, sfCell := false } (some 5) 9 == {}
#guard (sfTimersAfterSfCellReject 83 { sfSupported := true, sfCell := true } (some 5) 9).startsT3452 == some 5
#guard c83FiveGsFromSfCell 83 { sfSupported := true, sfCell := false, singleReg := true } == none
#guard (c83FiveGsFromSfCell 83 { sfSupported := true, sfCell := true, singleReg := true }).isSome

end FiveGLean.TS24301
