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
#guard disasterEndCause true == 11 && disasterEndCause false == 13
#guard ueOnRejectReceived false 25 == (false, true) && ueOnRejectReceived true 25 == (true, false)
#guard rejectForbiddenTais true [] [(1, 7)] [1] false true == [(1, 7)]
#guard rejectForbiddenTais true [] [(2, 7)] [1] false true == []
#guard rejectForbiddenTais false [] [(1, 7)] [1] false true == []

#guard (rejectEffectFor 3 {}).state == .deregNoImsi && (rejectEffectFor 3 {}).usimInvalidEps
#guard (rejectEffectFor 7 { csPsMode := true }).selectGeranUtran
#guard (rejectEffectFor 9 {}).startsAttach && !(rejectEffectFor 9 { emergencyPdn := true }).startsAttach
#guard (rejectEffectFor 11 { t3245Configured := true }).startsT3245
#guard (rejectEffectFor 12 { notProtected := true }).memorizeNonIntegrity
#guard (rejectEffectFor 13 {}).state == .regPlmnSearch && (rejectEffectFor 13 {}).removeTaiFromList
#guard (rejectEffectFor 14 { s1Only := true }).deletesEplmn
#guard (rejectEffectFor 15 {}).state == .regLimited
#guard (rejectEffectFor 22 { t3346 := some 5 }).state == .regAttemptingToUpdate
#guard (rejectEffectFor 22 {}) == {}
#guard (rejectEffectFor 22 { t3346 := some 0 }) == {}
#guard (rejectEffectFor 40 {}).deactivatesBearers
#guard (rejectEffectFor 42 {}).setsTauCounter5
#guard (rejectEffectFor 83 { singleReg := true }).fiveGHandled
#guard (rejectEffectFor 99 {}) == {}
#guard t3346Usable true 5 false && !t3346Usable true 0 false
#guard t3346Start 22 true 10 99 == some 10 && t3346Start 22 false 10 99 == some 99
#guard t3346Start 9 true 10 99 == none
#guard cause25Csg 25 { csgCell := true } [(1, 2), (3, 4)] 1 2 == [(3, 4)]
#guard cause25Csg 25 {} [(1, 2), (3, 4)] 1 2 == [(1, 2), (3, 4)]
#guard (rejectEffectFor 25 {}) == {}
#guard (rejectEffectFor 25 { csgCell := true }).state == .regLimited
#guard (rejectEffectFor 31 {}) == {}
#guard (rejectEffectFor 31 { ciotAndN1Indicated := true }).enablesN1
#guard (rejectEffectFor 78 {}) == {}
#guard (rejectEffectFor 78 { satelliteFeaturesCell := true }).deletesEplmn
#guard (rejectEffectFor 80 {}) == {}
#guard (rejectEffectFor 80 { disasterRoamingRequested := true }).plmnSelection
#guard cause368State 3 { integrityOk := true, gprsCounter := true } == cause368State 6 { integrityOk := true, gprsCounter := true }
#guard !(cause368State 3 { integrityOk := true }).counterGprsMax
#guard cause368State 9 {} == {} && cause7State 9 {} == {}
#guard (cause14Lists 14 { periodic := true, csPsMode := true, s1Only := true }).deletesEplmn == false
def testBar : DisasterBar := ⟨12, 3, by decide, by decide⟩
#guard disasterAttachBarred 80 testBar 100 true true && !disasterAttachBarred 80 testBar 100 true false
#guard disasterAttachBarred 80 testBar 2 true false && !disasterAttachBarred 80 testBar 720 true true
#guard !disasterAttachBarred 80 testBar 1 false true
#guard cause15AtucStored 15 true true true && !cause15AtucStored 15 true true false
#guard (cause15Satellite 15 true true false).ignoresValue && (cause15Satellite 15 true true true).disablesSatelliteEutran
#guard rlosRejectSkipsAction true true && !rlosRejectSkipsAction true false

#guard tauBlockedByBarring true true false && !tauBlockedByBarring true true true
#guard (implCounterAction 2 5 60 720).startsT3411 == some 60
#guard (implCounterAction 4 5 60 720).startsT3402 == some 720
  && (implCounterAction 4 5 60 720).setsTauCounter == some 5
#guard counterAfterSevereCause 95 1 false == 5 && counterAfterSevereCause 95 1 true == 1
#guard detachCollision "re-attach required" 0 && !detachCollision "IMSI detach" 0
#guard !detachCollision "re-attach not required" 2
#guard (extendedWaitAction true false false 30).t3346 == some 30
  && (extendedWaitAction false false false 30) == {}
#guard (extendedWaitCpDataTimer true true 30).t3448 == some 30
  && (extendedWaitCpDataTimer true false 30).t3346 == some 30
#guard mayStartWithT3346Exception true true true true false
#guard !mayStartWithT3346A true false false false
#guard mayStartWithT3346 true false false false true false false false false false false false false false false
#guard !mayStartWithT3346 true false false false false false false false false false false false false false false
#guard !mayStartWithFlagsUnderT3447 true false false false false
#guard !maySetSignallingActive true false true false false false
#guard maySetSignallingActive true false true false true false
#guard counterIncrement .t3430TimeoutC false false false 5 == 5
  && counterIncrement .t3430TimeoutC false false false 2 == 3
  && counterIncrement .extendedWaitK false false false 2 == 2
#guard (counterFiveOutcome 0 false).performsT3402ExpiryActions
  && (counterFiveOutcome 0 false).startsT3402 == none
#guard selectsOtherRat true false == some .may && selectsOtherRat false false == some .shall
#guard mayDisableEutra false true true == false
#guard (smsStatusAbnormal 5).startsT3402
#guard t3450Action 4 == (true, false) && t3450Action 5 == (false, true)
#guard pagingProbabilitiesInUse true true true (some 1) (some 2) [] == some [1, 2]
#guard pagingProbabilitiesInUse true true true (some 1) none [] == some [1]
#guard pagingProbabilitiesInUse true true true (some 1) (some 2) [1] == some [2]
#guard pagingProbabilitiesInUse true true true (some 1) (some 1) [] == none
#guard protocolErrorCauseAllowed 99 && !protocolErrorCauseAllowed 22
#guard repeatedRequestAction false false == "resend accept" && repeatedRequestAction true false == "abort previous and process new"
#guard retransmitAfterHandover false false true true
#guard !retransmitAfterHandover true false false false

end FiveGLean.TS24301.Tau
