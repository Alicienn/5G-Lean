/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.AttachCombined

/-! Executable checks for the combined attach and the SMS-only, emergency, RLOS and network abnormal
models (TS 24.301 5.5.1.2.4A to 5.5.1.2.7 and 5.5.1.3). -/

namespace FiveGLean.TS24301

open AttachMore

#guard mmeSmsAccept.epsOnly && !mmeSmsAccept.smsOnlyIndicated
#guard ueAfterSmsReject.counter == 0
#guard usimInvalidForSms false false false
#guard !usimInvalidForSms true false false
#guard (smsTemporaryFailure 2).1.counter == 3
#guard (smsTemporaryFailure 5).1.counter == 5
#guard emergencyRejectAction 5 == .noImsi
#guard emergencyRejectAction 3 == .normalRejectAndInform
#guard emergencyAbnormalInform "a" == .failureToAccessNetwork
#guard emergencyAbnormalInform "c" == .failureOfProcedure
#guard handoverRetryAction 19 == .epsAttach
#guard handoverRetryAction 3 == .emergencyAttach
#guard mmeRejectsRlos false
#guard !mmeRejectsRlos true
#guard rlosActionSkipped true true
#guard smsAbnormalCounter 5 == 5
#guard mmeOnLowerLayerFailure.deregistered && !mmeOnLowerLayerFailure.resendsAccept
#guard gutiValid 1 1 2 true
#guard gutiValid 2 1 2 true
#guard !gutiValid 1 1 2 false
#guard t3450OnExpiry 4 == .retransmitAndRestart
#guard t3450OnExpiry 5 == .abortAndDeregister
#guard duplicateAttachBeforeComplete true true == some .abortOldProgressNew
#guard duplicateAttachBeforeComplete false true == some .resendAcceptRestartT3450
#guard duplicateAttachBeforeAccept false == .continueIgnoreSecond
#guard tauBeforeAttachComplete.2.2 == 10
#guard securityCapabilitiesAcceptable 1 1 true true
#guard !securityCapabilitiesAcceptable 0 1 true true

open AttachCombined AttachReject

#guard combinedAttachSmsOnly true
#guard (combinedAttachIes false true).tmsiStatus
#guard combinedAttachTmsi (some 1) true none == none
#guard combinedAttachSmsAccept false true true == (true, true)
#guard (combinedAttachCsfbRules .mode2 true false).1 == false
#guard (combinedAttachLaiLists [1] [2] 1 [5] 7 8).2 == [5, 7]
#guard combinedUeAfterComplete true == (true, true, true, true)
#guard ca2State.deletesTmsiLaiCksn
#guard (ca1617Timers { mode := .mode2 } 5).startsT3402
#guard (ca1617Timers {} 2).startsT3411
#guard ca22State.failedForNonEps
#guard (combinedAbnormalTimers .mode2 5 0).startsT3402 == false
#guard (combinedAbnormalStatus 5).keepsLaiTmsiCksnEplmn == false
#guard mmeCombinedAttachRejectCause true == 15
#guard mmeCombinedRejectCause true false false == some 22
#guard ueCombinedAttachRejectReceived false 25 == (false, true)
#guard (cr368State {}).base.state == .deregNoImsi
#guard (cr7Fallback {}).extra.mmUpdate == some 2
#guard (cr1135Rest {}).extra.plmnSelection
#guard (cr13State {} false).base.storeTaiRoaming
#guard (cr14Fallback true true).extra.disableEutra
#guard (cr14Rest {} true false).extra.deletesEplmn
#guard (cr22State {} true 5 false).isSome
#guard (cr22State {} true 0 false).isNone
#guard cr25Csg [(1, 2)] 1 2 == []
#guard (cr42State {}).base.setsAttachCounter5
#guard (combinedAttachRejectFor 99 {}) == {}
#guard (combinedAttachRejectFor 7 {}).extra.mmUpdate == some 2

end FiveGLean.TS24301
