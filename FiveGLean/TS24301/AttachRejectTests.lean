/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachAbnormal

/-! Executable checks for the attach reject and abnormal case models (TS 24.301 5.5.1.2.5 and 5.5.1.2.6). -/

namespace FiveGLean.TS24301

open AttachReject

#guard mmeCauseForPdnReject true == 15
#guard mmeCauseForPdnReject false == 19
#guard mmeAttachRejectCause true false false false == some 22
#guard mmeAttachRejectCause false false false true == some 31
#guard mmeSfRejectCause true true true == some 83
#guard mmeSfRejectCause false true true == none
#guard mmeCauseNot83WithoutSf false 15
#guard ueOnAttachRejectReceived false 25 == (false, true)
#guard ueOnAttachRejectReceived true 25 == (true, false)
#guard ueOnAttachRejectReceived false 3 == (true, false)
#guard (c368State {}).state == .deregNoImsi
#guard (c368Counters { integrityOk := true }).counterGprsMax
#guard (c7State {}).state == .dereg
#guard (c1135Plmn { t3245Configured := true }).startsT3245
#guard (c1135Plmn { s101 := true }).state == .deregNoCellAvailable
#guard (c12State {} false).memorizeNonIntegrity
#guard !(c12State {} true).memorizeNonIntegrity
#guard (c13State2 {} true).state == .deregPlmnSearch
#guard (c14State { t3245Configured := true }).forbiddenPlmnGprs
#guard (c15State {} true true).storeTaiRoaming == false
#guard (c15Extended true false true false true (some 0)).disableEutra
#guard (c15Extended true false false false true (some 0)) == {}
#guard t3346Usable true 5 false
#guard !t3346Usable true 0 false
#guard t3346Start true 7 9 == 7
#guard t3346Start false 7 9 == 9
#guard (c22State {}).state == .deregAttemptingToAttach
#guard c25Csg [(1, 2), (3, 4)] 1 2 == [(3, 4)]
#guard (c31State {}).enableN1
#guard (c42State {}).setsAttachCounter5
#guard c42IsAbnormal false
#guard disasterBlockMinutes true == (720, 1440)
#guard disasterBlockMinutes false == (3, 10)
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
