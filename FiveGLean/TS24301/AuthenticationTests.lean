/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.Authentication

/-! Executable checks for the authentication procedure model (clause 5.4.2). -/

namespace FiveGLean.TS24301.Auth

#guard !mayProceedWithChallenge false && mayProceedWithChallenge true
#guard eksiDiffersFromInitial (some 3) 4 && !eksiDiffersFromInitial (some 3) 3
#guard mayRenegotiateWithHss 21 && !mayRenegotiateWithHss 20
#guard plmnBeforeHandover true == .selectedPlmn
#guard plmnAfterHandover false false == .broadcast && plmnAfterHandover true true == .gutiPlmn
#guard plmnAfterInterSystemHandover true false == .raiPlmn && plmnAfterInterSystemHandover false true == .fiveGGutiPlmn
#guard onAuthenticationRequest { rand := some 5, res := some 9 } 5 == .answerWithStoredRes 9
#guard onAuthenticationRequest { rand := some 5, res := some 9 } 6 == .passToUsim
#guard onAuthenticationRequest {} 5 == .passToUsim
#guard (storeAfterUsim 1 2).t3416Running
#guard afterMessage (storeAfterUsim 1 2) .securityModeCommand == {}
#guard afterMessage (storeAfterUsim 1 2) .authenticationReject == {}
#guard afterMessage (storeAfterUsim 1 2) .other == storeAfterUsim 1 2
#guard reactionToFailure true false false == .identificationProcedure
#guard reactionToFailure true true true == .restartAuthentication
#guard reactionToFailure true true false == .authenticationReject
#guard reactionToFailure false false false == .authenticationReject
#guard (rejectIdentity true false).eu3 && !(rejectIdentity false false).eu3 && (rejectIdentity false true).deletesKsi
#guard startsT3247 false true false false false false && !startsT3247 true true false false false false
#guard !startsT3247 false true false false true false
#guard rejectActions.deregistered && rejectActions.stopsTimers
#guard failureForMacOrSeparation .macInvalid == some (20, 'c')
#guard failureForMacOrSeparation .separationBitZero == some (26, 'd')
#guard failureForSqn .sqnOutOfRange == some (21, 'e', true) && failureForSqn .ok == none
#guard afterAuthenticationFailure (storeAfterUsim 1 2) == {}
#guard onT3460Expiry 1 == .retransmit && onT3460Expiry 5 == .abortAndRelease
#guard macFailureResponse.startsTimer == 3418 && synchFailureResponse.startsTimer == 3420
#guard nonEpsFailureResponse.cause == 26
#guard mappingOutcome false == (.restartAuthentication, true) && mappingOutcome true == (.authenticationReject, false)
#guard successRestartsTimers true [3410, 3430] == [3410, 3430] && successRestartsTimers false [3410] == []
#guard secondRequestDuringT3418 true true false == some 'd' && secondRequestDuringT3418 true false false == some 'c'
#guard secondRequestDuringT3418 false false true == some 'e'
#guard requestDuringT3420 true false false false == none
#guard reinitiate true false == .tau && reinitiate false true == .attach && reinitiate false false == .none
#guard taiNotInList false true == (true, true)
#guard mmeRetransmitsAfterHandover true true false false && mmeRetransmitsAfterHandover false false true true
#guard discardsRejectWithoutTimers false false false == (true, true)
#guard networkFailsCheck true false 0 && networkFailsCheck false false 3 && !networkFailsCheck false false 2
#guard mmeMayRespond true == .nullAlgorithms && mmeMayRespond false == .abortKeepContext
#guard mmeDeactivatesNonEmergency true == (false, true, true)
#guard emergencyPassedCheck true true && !emergencyPassedCheck false true
#guard emergencyOnExpiry true false == (false, true, false)
#guard rlosOnExpiry true == (false, true) && rlosPassedCheck true true
#guard restartsRetransmissionTimers true false && !restartsRetransmissionTimers true true

end FiveGLean.TS24301.Auth
