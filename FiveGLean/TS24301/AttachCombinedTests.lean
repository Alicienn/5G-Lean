/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachCombined

/-! Executable checks for the combined attach and the SMS-only, emergency, RLOS and network abnormal
models (TS 24.301 5.5.1.2.4A to 5.5.1.2.7 and 5.5.1.3). -/

namespace FiveGLean.TS24301

open AttachMore

#guard mmeSmsAccept.epsOnly && !mmeSmsAccept.smsOnlyIndicated
#guard (ueAfterSmsReject .notAvailable).map (·.counter) == some 0
#guard ueAfterSmsReject .congestion == none
#guard usimInvalidForSms .notAvailable false false false
#guard !usimInvalidForSms .notAvailable true false false
#guard !usimInvalidForSms .notAvailableInPlmn false false false
#guard (smsTemporaryFailure .networkFailure 2).map (fun s => (s.counter, s.startsT3411)) == some (3, true)
#guard (smsTemporaryFailure .networkFailure 4).map (fun s => (s.counter, s.startsT3402)) == some (5, true)
#guard (smsPersistentFailure .congestion).map (·.counter) == some 5
#guard smsUntreatedStatus .other
#guard mmeEmergencyAttachReject false true 3 == some 5
#guard mmeEmergencyAttachReject true true 3 == none
#guard emergencyRejectAction 5 == .noImsi
#guard emergencyRejectAction 3 == .normalRejectAndInform
#guard emergencyAbnormalInform "a" == .failureToAccessNetwork
#guard emergencyAbnormalInform "c" == .failureOfProcedure
#guard (sharedNetworkAbnormalOptions true "a").length == 2
#guard emergencyPdnAbnormalA false true "a" == .failureToAccessNetwork
#guard emergencyPdnAbnormalBcd false true true false "l" == []
#guard handoverRetryAction true true "b" 19 == .epsAttachWithEmergencyHandover
#guard handoverRetryAction true true "b" 3 == .emergencyAttachWithEmergencyHandover
#guard handoverRetryAction true false "b" 19 == .none
#guard mmeRejectsRlos true false
#guard !mmeRejectsRlos true true
#guard mmeRlosAttachReject true false true 3 == some 35
#guard (rlosCause35SearchesPlmn true 35).isSome
#guard rlosHandlingOfRejectAction .disablesEutra true == .skip
#guard rlosHandlingOfRejectAction .searchesEutranCell true == .proceedAndAttachForRlosInNewTrackingArea
#guard rlosActionSkipped "b" true true
#guard !rlosActionSkipped "a" true true
#guard (smsAbnormalTimer true .other 4).map (fun s => (s.counter, s.startsT3402)) == some (5, true)
#guard (smsAbnormalCounter true .congestion 4) == none
#guard (mmeOnLowerLayerFailure false).map (·.resendsAccept) == some false
#guard (tauBeforeAttachComplete true false).map (·.tauRejectCause) == some 10
#guard (esmErrorMayProceed true true 7).length == 2
#guard securityCapabilitiesReject 0 1 true true 23 == some 23
#guard securityCapabilitiesReject 1 1 true true 23 == none
#guard gutiValid 1 1 2 true
#guard gutiValid 2 1 2 true
#guard !gutiValid 1 1 2 false
#guard t3450OnExpiry 4 == .retransmitAndRestart
#guard t3450OnExpiry 5 == .abortAndDeregister
#guard duplicateAttachBeforeComplete true true == some .abortOldProgressNew
#guard duplicateAttachBeforeComplete false true == some .resendAcceptRestartT3450
#guard duplicateAttachBeforeAccept false == .continueIgnoreSecond

open AttachCombined AttachReject

#guard combinedAttachSmsOnly true
#guard (combinedAttachIes false true).tmsiStatus
#guard combinedAttachTmsi (some 1) true none == none
#guard (combinedAttachSmsAccept false true true true false []).nonBroadcastLai
#guard (combinedAttachSmsAccept false false false true true [3, 9]).newTmsi == some 10
#guard !(combinedAttachCsfbRules .mode2 true false true).mayAttemptCsfbForMo
#guard (combinedAttachLaiLists [1] [2] 1 [5] 7 8).2 == [5, 7]
#guard (combinedUeOnAccept true true).map (·.emmRegistered) == some true
#guard combinedUeOnAccept false true == none
#guard (ca2State 2).outcome.deletesTmsiLaiCksn
#guard ca2State 16 == noAttachEpsOnly
#guard (ca2State 2).stopsT3410 && !(ca2State 2).outcome.stopsT3430
#guard ca2UsimInvalidity 18 == none
#guard (ca1617Timers 16 { mode := .mode2 } 5).startsT3402
#guard (ca1617Timers 17 {} 2).startsT3411
#guard ca1617Timers 18 {} 2 == {}
#guard !(ca18CombinedBarred 2 true false false)
#guard !(ca22State 22).outcome.failedForNonEps
#guard untreatedCauseFailsAttachNonEps (some 99)
#guard !untreatedCauseFailsAttachNonEps (some 22)
#guard (combinedAbnormalTimers none .mode2 5 0).startsT3402 == false
#guard combinedAbnormalTimers (some 18) .mode2 5 9 == {}
#guard (combinedAbnormalStatus 5).keepsLaiTmsiCksnEplmn == false
#guard (mmeAnswerCombinedAttach false false 19).map (·.emmCause) == some 19
#guard mmeAnswerCombinedAttach true false 19 == none
#guard mmeCombinedRejectCause true false false == some 22
#guard (ueCombinedAttachRejectReceived false 25).discards
#guard (ueCombinedAttachRejectReceived true 25).entersMmIdle
#guard (cr368State 3).base.state == .deregNoImsi
#guard cr368State 7 == {}
#guard (cr7Fallback 7 true).extra.mmUpdate == some 2
#guard cr7Fallback 3 true == {}
#guard !cr7MayReselectEutran 7 false false
#guard cr7MayReselectEutran 3 false false
#guard (cr1135Rest 11 {}).extra.plmnSelection
#guard cr1135Rest 12 {} == {}
#guard (cr13State 13 {} false false).base.storeTaiRoaming
#guard cr13State 14 {} false false == {}
#guard (cr14Fallback 14 .mode2 true true).map (·.options) == some []
#guard (cr14Fallback 14 .mode1ImsVoiceAvailable false true).map (·.options.length) == some 2
#guard cr14Fallback 15 .mode2 true true == none
#guard (cr14Rest 14 {} true false).extra.deletesEplmn
#guard cr14Rest 13 {} true false == {}
#guard (cr22State 22 { t3346 := some 5 }).isSome
#guard (cr22State 22 { t3346 := some 0 }).isNone
#guard (cr22State 25 { t3346 := some 5 }).isNone
#guard cr25Csg 25 { csgCell := true } [(1, 2)] 1 2 == []
#guard cr25State 25 {} == {}
#guard cr31State 31 {} == {}
#guard (cr36Rest 36 {}).extra.plmnSelection
#guard (cr42State 42).base.setsAttachCounter5
#guard (combinedAttachRejectFor 99 {}) == {}
#guard (combinedAttachRejectFor 7 {}).extra.mmUpdate == some 2

end FiveGLean.TS24301
