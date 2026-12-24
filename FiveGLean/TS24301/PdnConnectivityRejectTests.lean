/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivityReject

/-! Executable checks for the PDN CONNECTIVITY REJECT model (clauses 6.5.1.4.1 to 6.5.1.4.3). -/

namespace FiveGLean.TS24301.Pdn

private def alone : Sent :=
  { requestType := .initialRequest, pdnType := .ipv4v6, apn := some "a", withAttach := false }

private def attach : Sent := { alone with apn := none, withAttach := true }

private def rej (cause : Nat) (backoff : BackoffIe) : Received := { cause, backoff }

#guard !mayIncludeBackoffFor26 26 true false && mayIncludeBackoffFor26 26 false false
#guard !mayIncludeBackoffOther 8 true && mayIncludeBackoffOther 26 true
#guard mayIncludeReattempt 8 true && !mayIncludeReattempt 26 true
#guard (mmeAnswersUnacceptable false 3 27 none).map (·.pti) == some 3
#guard mmeAnswersUnacceptable true 3 27 none == none
#guard reattemptTopicsWithoutBackoff 66 false == [.equivalentPlmnS1]
#guard (reattemptTopicsWithBackoff 8 true).length == 2
#guard (onRejectReceived 1 ⟨1, .pending, true, true⟩).state == .inactive
#guard mayChangeApn (some 19) && !mayChangeApn (some 17)
#guard retryPdnTypeAfterReject { alone with pdnType := .ethernet } 58 == some .nonIp
#guard !maySendUasRequest true false true false && maySendUasRequest true false true true
#guard ignoresReattemptFor26 26 true
#guard standaloneT3396ToStop alone (rej 26 .value) == some (.apn "a")
#guard standaloneT3396ToStop { alone with apn := none, requestType := .emergency } (rej 26 .value)
  == none
#guard (standaloneT3396Prohibition alone (rej 26 .value)).isSome
#guard (standaloneT3396Zero alone (rej 26 .zero)).map (·.stopsT3396Of) == some (.apn "a")
#guard (unprotectedAttachT3396Start attach (rej 26 .value)).map (·.value) == some .randomDefault
#guard (protectedAttachT3396Start attach { rej 26 .value with integrityProtected := true }).isSome
#guard !mayStopBackoffTimerOn .plmnChange && mayStopBackoffTimerOn .switchOff
#guard t3396AfterSwitchOn 100 (some 30) true == some 70 && t3396AfterSwitchOn 100 (some 130) true == none
#guard t3396AfterSwitchOn 100 none true == some 100
#guard generalBackoffApplies 8 .value && !generalBackoffApplies 26 .value
#guard (standaloneBackoffStart 1 alone (rej 8 .value)).isSome
#guard standaloneBackoffZero alone (rej 8 .zero) == [.apn "a", .noApn]
#guard (subscriptionCauseBackoff 1 true (some 5) alone (rej 27 .absent)).map (·.value) ==
  some (.minutes 5)
#guard (subscriptionCauseBackoff 1 false (some 5) alone (rej 27 .absent)).map (·.value) ==
  some (.minutes 12)
#guard (equivalentPlmnBackoff [2, 3] alone
  { rej 8 .value with reattempt := some ⟨false, true⟩ }).length == 2
#guard (prohibitionFromN1Timers 2 false 1 .noApn).map (·.lifts) == some [.allTimersExpire]
#guard blockedWithMultipleTimers 2 true == .switchOffOrUsim
#guard (unknownPdnType alone (rej 28 .absent)).isSome
#guard ignoresBackoffForIpTypeCauses 61 && !ignoresBackoffForIpTypeCauses 8
#guard !mayAutoRequestAfterTypeCause alone (rej 50 .absent) [.ipv4] alone []
#guard mayAutoRequestAfterTypeCause alone (rej 50 .absent) [.ipv4] alone [.switchedOff]
#guard ignoresRatcBit 66 && !ignoresRatcBit 8
#guard maxBearersDetermined 65 7 == some 7 && maxBearersDetermined 8 7 == none
#guard determinationsAfter false .registeredWithNewPlmn [(1, 2)] == [(1, 2)]
#guard (cause66Standalone 1 [1, 2] alone
  { rej 66 .absent with reattempt := some ⟨false, false⟩ }).map (·.plmns) == some [1, 2]
#guard (cause66StandaloneTimer 1 alone (rej 66 .zero)).bind (·.maySendFor) == some (.apn "a")
#guard (cause66Unprotected 1 attach (rej 66 .absent)).isSome
#guard (nextRequestAfter54 alone (rej 54 .absent)).map (·.requestType) == some .initialRequest
#guard (onUasReject true true true).map (·.mayAttemptUasPdnConnection) == some false

end FiveGLean.TS24301.Pdn
