/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.TauAbnormal

/-! Executable checks for the TAU reject and abnormal case models. -/
namespace FiveGLean.TS24301.Tau

open FiveGLean.TS24301.Attach

#guard mmeRejectCause .generalCongestion == 22 && mmeAssignsT3346 .serviceGapControl
#guard mmeRejectCause .lipaNotAccepted == 10
#guard mmeRejectCauseFixed .satelliteFeederLinkUnavailable == 83
#guard mmeRejectCauseDisasterLocation .outsideOperatingLocation == 78
#guard !causeAllowedForUe 83 false && causeAllowedForUe 83 true
#guard atucRejectCorrect true 15 true true && !atucRejectCorrect false 15 true true
#guard disasterEndCause true == 11 && disasterEndCause false == 13
#guard ueOnRejectReceived false 25 == (false, true) && ueOnRejectReceived true 25 == (true, false)
#guard rejectForbiddenTais [] [(1, 7)] [1] false true == [(1, 7)]
#guard rejectForbiddenTais [] [(2, 7)] [1] false true == []

#guard (rejectEffectFor 3 {}).state == .deregNoImsi && (rejectEffectFor 3 {}).usimInvalidEps
#guard (rejectEffectFor 7 { csPsMode := true }).selectGeranUtran
#guard (rejectEffectFor 9 {}).startsAttach && !(rejectEffectFor 9 { emergencyPdn := true }).startsAttach
#guard (rejectEffectFor 11 { t3245Configured := true }).startsT3245
#guard (rejectEffectFor 12 { notProtected := true }).memorizeNonIntegrity
#guard (rejectEffectFor 13 {}).state == .regPlmnSearch && (rejectEffectFor 13 {}).removeTaiFromList
#guard (rejectEffectFor 14 { s1Only := true }).deletesEplmn
#guard (rejectEffectFor 15 {}).state == .regLimited
#guard (rejectEffectFor 22 {}).state == .regAttemptingToUpdate
#guard (rejectEffectFor 40 {}).deactivatesBearers
#guard (rejectEffectFor 42 {}).setsTauCounter5
#guard (rejectEffectFor 83 { singleReg := true }).fiveGHandled
#guard (rejectEffectFor 99 {}) == {}
#guard t3346Usable true 5 false && !t3346Usable true 0 false
#guard t3346Start true 10 99 == 10 && t3346Start false 10 99 == 99
#guard cause25Csg [(1, 2), (3, 4)] 1 2 == [(3, 4)]
#guard disasterBlockMinutes true == (720, 1440)
#guard cause15AtucStored true true true && !cause15AtucStored true true false
#guard rlosRejectSkipsAction true true && !rlosRejectSkipsAction true false

#guard tauBlockedByBarring true true false && !tauBlockedByBarring true true true
#guard implCounterAction 2 5 == (.retryAfterT3411, 3) && implCounterAction 4 5 == (.waitT3402, 5)
#guard counterAfterSevereCause 95 1 false == 5 && counterAfterSevereCause 95 1 true == 1
#guard detachCollision "re-attach required" 0 && !detachCollision "IMSI detach" 0
#guard !detachCollision "re-attach not required" 2
#guard extendedWaitAction true false false && !extendedWaitAction false false false
#guard extendedWaitCpDataTimer true true == some "T3448" && extendedWaitCpDataTimer true false == some "T3346"
#guard mayStartWithT3346Exception true true true false
#guard counterIncrement 5 false == 5 && counterIncrement 2 false == 3
#guard counterFiveOutcome 0 == (false, true)
#guard selectsOtherRat .accessBarredAa false == some false && selectsOtherRat .t3430TimeoutC false == some true
#guard mayDisableEutra false true true == false
#guard (smsStatusAbnormal 5).startsT3402
#guard t3450Action 4 == (true, false) && t3450Action 5 == (false, true)
#guard alternativeValuesKept 1 == 2 && alternativeValuesKept 2 == 1
#guard protocolErrorCauseAllowed 99 && !protocolErrorCauseAllowed 22
#guard repeatedRequestAction false false == "resend accept" && repeatedRequestAction true false == "abort previous and process new"
#guard retransmitAfterHandover false true true

end FiveGLean.TS24301.Tau
