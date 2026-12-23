/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequest

/-! Executable checks for the service request model (TS 24.301 5.6.1.1 to 5.6.1.4.3). -/

namespace FiveGLean.TS24301.ServiceRequest

#guard invokesOnPsPaging true true == some .a
#guard invokesOnPsPaging false true == none
#guard mayInitiate true true false
#guard !mayInitiate true false false
#guard !mayInitiate true true true
#guard !musimMayRequestRelease true false
#guard musimMayRequestRelease false false
#guard counterAfter 3 (some .tauCompleted) == 0
#guard counterAfter 3 none == 3
#guard counterResetByRejectOrDereg 4 .serviceRequestRejected == 0
#guard initiationClauses .cpCiotOverheadReduction == [2, 3]
#guard packetRequestMessage true true == .extendedServiceRequestPacket
#guard packetRequestMessage true false == .serviceRequest
#guard timerAfterRequest .b == .t3417
#guard timerAfterRequest .d == .t3417ext
#guard caseEAction true false == (.t3417extMt, none)
#guard caseEAction false false == (.none, some .rejected)
#guard timerForOnexCases .g == .t3417
#guard (caseOExtended true).2.1 == .t3417
#guard cpRequestForCaseA.2.2 == .mobileTerminating
#guard cpCaseBUserPlane.2.1
#guard emmTransportMayCarryData .a
#guard dataContainerType true == .sms
#guard acceptWithoutBearers true true .a
#guard !acceptWithoutBearers true true .d
#guard (completionByRadioBearer .b true).isSome
#guard (completionByRadioBearer .d true).isNone
#guard mmeLocalDeactivation [1, 2, 3] [1, 3] == [2]
#guard deactivatesPdnConnection false false
#guard !deactivatesPdnConnection true false
#guard csgExpiredDeactivation [(1, true), (2, false)] == [2]
#guard (csfbCompletion .d false true).isNone == false
#guard (csfbCompletion .e false true).isNone
#guard onexOutcome .rejection == ⟨false, false, false⟩
#guard (onexOutcome .redirectionOrChange).noCellAvailable
#guard casesIJRelease .i true
#guard (musimCompletion .p true true).isSome
#guard ueLocalDeactivationAfterService [(1, false), (2, true)] false == [1]
#guard ueLocalDeactivationAfterService [(1, false)] true == []
#guard lipaHandling 0 false
#guard siptoDeactivationCause == 39
#guard pagingRestrictionDecision (some 3) true == (some .accepted, some 3)
#guard pagingRestrictionDecision (some 3) false == (some .rejected, none)
#guard checksMultipleDrb true .m
#guard acceptIncludesBearerStatus true false false
#guard !acceptIncludesBearerStatus true true false
#guard acceptT3448 false (some 5) == none
#guard mmeCpCompletes true true false
#guard mmeCpCompletes false false true
#guard cpRrcRelease .b == some true
#guard cpRrcRelease .a == some false
#guard t3449Update false true false
#guard !t3449Update true true true
#guard serviceAcceptAction false false == (false, true)
#guard ueT3448FromAccept (some 3) (some 0) false true == ⟨some 3, false⟩
#guard ueT3448FromAccept none (some 9) false true == ⟨some 9, true⟩
#guard (cpMusimCompletion .q true).isSome
#guard transportT3448Abnormal none false true true == (none, true)
#guard (transportUeCompletion .b true).isSome

end FiveGLean.TS24301.ServiceRequest
