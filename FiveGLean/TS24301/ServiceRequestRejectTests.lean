/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequestReject3

/-! Executable checks for the SERVICE REJECT model (clauses 5.6.1.5, 5.6.1.5A, 5.6.1.5B, 5.6.1.7). -/

namespace FiveGLean.TS24301.ServiceRequestReject

-- MME side
#guard mmeAnswerService true 9 == none && (mmeAnswerService false 9).map (·.cause) == some 9
#guard (timerChangeReject true false false false true).isSome
#guard timerChangeReject false true false false true == none
#guard exemptFromAccessControl true true true true true
#guard csfbAccessControlReject true true true true == none
#guard (mtCsfbAbortedReject true).map (·.t3442) == some (some 0)
#guard (lipaOnlyReject true true true).map (·.cause) == some 40
#guard siptoOnlyAnswer true true false == some .abortAndDetachReattachRequired
#guard (serviceGapReject true true 30 true).map (·.t3346) == some (some 30)
#guard cpsrCongestionReject true true true true 5 == none
#guard (atucReject true false true true).map (·.cause) == some 15
#guard atucReject true true true true == none
#guard disasterPlmnReject true true true true false none == none
#guard (disasterLocationReject true true true none).map (·.cause) == some 13
#guard discardsUnprotected false 25 && !discardsUnprotected true 25
#guard causeAllowedFor 83 false == false

-- UE side per cause
#guard (onRejectReceived true false 25) == none && (onRejectReceived true true 25).isSome
#guard storeForbiddenRoaming true false [⟨7, true⟩, ⟨8, false⟩] [1] == [1, 7]
#guard storeForbiddenRoaming true true [⟨7, true⟩] [1] == [1]
#guard (e368State 3).map (·.state) == some .deregNoImsi && e368State 7 == none
#guard (e368Delegation { singleReg := true } 8).map (·.fiveG) == some .deregU3
#guard (e368Delegation { singleReg := true } 6).map (·.fiveG) == some .perTs24501
#guard (e368Counters { keepsGprsCounter := true, integrity := false } 3).map (·.counterGprsMax) ==
  some false
#guard (e7CsPs { csPsMode := true } 7).map (·.neverReselectEutra) == some true
#guard e7CsPs {} 7 == none
#guard (e9State 9).map (·.eu) == some (some .eu2)
#guard e9Csfb { csfb := true, csfbCancelled := true } 9 == none
#guard (e9Onex { onexCsfb := true, dualRxTx := true, supportsEnhanced1xCsfb := true } 9).map
  (·.newAttach) == some true
#guard (e9Onex { onexCsfb := true, dualRxTx := true } 9).map (·.newAttach) == some false
#guard e9Onex { emergencyPdn := true } 9 == none
#guard (e11Delegation { singleReg := true } 35).map (·.fiveG) == some .deregU3
#guard e11DisasterWait 11 true none (some (1, 2)) == some (1, 2)
#guard e11DisasterWait 35 true none (some (1, 2)) == none
#guard (e12Forbidden { integrity := false } 12).map (·.memorizesNonIntegrity) == some true
#guard (e15Forbidden 15 false false true).map (·.storesTaiRoaming) == some true
#guard (e15Forbidden 15 false true true).map (·.storesTaiRoaming) == some false
#guard e15Atuc 15 1 (some 4) true [(1, 3), (2, 5)] == [(2, 5), (1, 4)]
#guard e15Atuc 15 1 (some 4) false [(1, 3)] == [(1, 3)]

#guard cause22Handling 22 .zeroOrDeactivated == some .abnormalCase
#guard e22Abort 22 .value true == none
#guard (t3346Restart 22 .value false 10 20).map (·.start) == some (some (.randomDefault, 20))
#guard e22Csfb { csfb := true } false 22 .value == none
#guard (t3448OnValue 22 .value true .value true 10 20).map (·.timer.start) ==
  some (some (.ieValue, 10))
#guard (t3448OnZero 22 .value true .zeroOrDeactivated).isSome
#guard t3448Missing 22 .value true .absent == some .abnormalCase
#guard e25State 25 false == none
#guard (e31Modes {} 31 true true).map (·.enablesN1) == some true
#guard (e39Timer 39 0).map (·.startsT3442) == some false
#guard e39BlocksEsr true false true false && !e39BlocksEsr false false true false
#guard e40LegacyCause { aGbOrIu := true } 40 == some 10
#guard e42Exclusion 42 5 true == some ⟨10, true⟩
#guard e78State 78 false == none
#guard (e78Store 78 true true true (some 3)).map (·.list) == some .lspPlmnsNotAllowed
#guard sfWaitTimer 83 true true (some 0) true == none
#guard (sfWaitTimer 83 true true (some 9) false).map (·.startsT3452) == some .unprotectedRule

-- Emergency, RLOS and network abnormal cases
#guard emergencyFailureProcedure true true true == some .authenticationReject
#guard emergencyFailureProcedure false true true == none
#guard emergencyAbnormalOther true .l false == none && emergencyAbnormalOther true .b false != none
#guard rlosAfterReject true true 17 false false != none && rlosAfterReject true true 9 false false == none
#guard rlosAbnormalProcedure true .h == none
#guard (protocolErrorReject true .unspecified).map (·.cause) == some 111
#guard duplicateRequestAction true true == none
#guard (attachDuringServiceRequest false true false).map (·.abortsServiceRequest) == some false
#guard (attachDuringServiceRequest false false true).map (·.deletesContext) == some true
#guard (tauDuringServiceRequest false false true).map (·.deletesContext) == some false
#guard userDataForDeactivatedBearer true false == none

end FiveGLean.TS24301.ServiceRequestReject
