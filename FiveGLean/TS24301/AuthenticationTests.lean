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
#guard plmnAfterHandover false false false false == .broadcast
#guard plmnAfterHandover true true false false == .gutiPlmn
#guard plmnAfterHandover true false true false == .raiPlmn
#guard plmnAfterHandover true false false true == .fiveGGutiPlmn
#guard onAuthenticationRequest { rand := some 5, res := some 9 } 5 == .answerWithStoredRes 9
#guard onAuthenticationRequest { rand := some 5, res := some 9 } 6 == .passToUsim
#guard onAuthenticationRequest {} 5 == .passToUsim
#guard (storeAfterUsim {} 1 2).map (·.t3416Running) == some true
#guard storeAfterUsim { rand := some 1, res := some 2 } 1 3 == none
#guard afterMessage { rand := some 1, res := some 2, t3416Running := true } .securityModeCommand == {}
#guard afterMessage { rand := some 1 } .other == { rand := some 1 }
#guard reactionToFailure true false false == .identificationProcedure
#guard reactionToFailure true true true == .restartAuthentication
#guard reactionToFailure true true false == .authenticationReject
#guard reactionToFailure false false false == .authenticationReject
#guard (rejectIdentity true false).eu3 && !(rejectIdentity false false).eu3
#guard rejectResetsCounter true false (some .serviceRequest) == some .serviceRequestAttempts
#guard rejectUsimInvalid true false false false false && !rejectUsimInvalid true false true false false
#guard rejectCounters true false ⟨some 1, none⟩ 8 9 == ⟨some 8, none⟩
#guard (rejectDelegation true false true false).length == 10
#guard (rejectDelegation false true false true).length == 6
#guard rejectDelegation false false true true == []
#guard startsT3247 false true false false false false 0 == some 30
#guard startsT3247 false true false false false false 30 == some 60
#guard startsT3247 true true false false false false 0 == none
#guard (rejectActions true [3410, 3411]).map (·.stoppedTimers) == some [3410]
#guard (mmeAfterReject true true false).map (·.deactivatesNonEmergencyAt) == some .authenticationCompletion
#guard failureForMacOrSeparation .macInvalid == some (20, 'c')
#guard failureForMacOrSeparation .separationBitZero == some (26, 'd')
#guard failureForSqn 9 .sqnOutOfRange == some ⟨21, 9, 'e'⟩ && failureForSqn 9 .ok == none
#guard afterAuthenticationFailure { rand := some 1, res := some 2 } == {}
#guard onT3460Expiry 1 none == .retransmitAndRestartT3460
#guard onT3460Expiry 5 (some .attach) == .abortAndRelease (some .attach)
#guard (macFailureResponse .macInvalid).map (·.startsTimer) == some 3418
#guard (synchFailureResponse .sqnOutOfRange).map (·.startsTimer) == some 3420
#guard (nonEpsFailureResponse .separationBitZero).map (·.cause) == some 26
#guard nonEpsFailureResponse .macInvalid == none
#guard mappingOutcome false == .restartAuthentication && mappingOutcome true == .authenticationReject
#guard (onNewRequestAfterFailure (some 3420)).stopsTimer == some 3420
#guard (onValidatedRequest true [3410]).map (·.startedTimers) == some [3410]
#guard onValidatedDuringT3420 false true [] == none
#guard secondRequestDuringT3418 true true false == some 'd' && secondRequestDuringT3418 true false false == some 'c'
#guard secondRequestDuringT3418 false false true == some 'e'
#guard requestDuringT3420 true false false false == none
#guard (resynchronisation true).isSome
#guard (onTransmissionFailure [3418, 3410] true false).stoppedTimers == [3418]
#guard (serviceRequestTransmissionFailure [] true false).initiatesTau
#guard (taiNotInList false false).map (·.mayDiscardResponse) == some true
#guard mmeRetransmitsAfterHandover true true true false false
#guard mmeRetransmitsAfterHandover true false false true true
#guard !mmeRetransmitsAfterHandover false true true true true
#guard (discardsRejectWithoutTimers false false false false).isSome
#guard discardsRejectWithoutTimers true false false false == none
#guard networkFailsCheck true false [] && networkFailsCheck false false [(20, true), (21, true), (26, false)]
#guard !networkFailsCheck false false [(20, true), (21, false), (26, true)]
#guard mmeMayRespond true true false false (some .nullAlgorithms) == some .nullAlgorithms
#guard mmeMayRespond false false true true none == none
#guard mmeMayRespond true false false true (some .abortKeepContext) == none
#guard (mmeDeactivatesNonEmergency true true true).map (·.deactivatesOnCompletion) == some true
#guard (smcDuringFailureTimer true false true (some 3418)).isSome
#guard smcDuringFailureTimer false false true (some 3418) == none
#guard (emergencyOnExpiry true false).map (·.disconnectsNow) == some true
#guard (rlosOnExpiry true).map (·.keepsSecurityContext) == some true
#guard restartsRetransmissionTimers true true false && !restartsRetransmissionTimers true true true
#guard !restartsRetransmissionTimers false true false
#guard rlosRestartsTimers true true false && !rlosRestartsTimers false true false

end FiveGLean.TS24301.Auth
