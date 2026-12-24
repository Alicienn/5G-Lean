/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.ServiceRequest

/-! Executable checks for the service request model (TS 24.301 5.6.1.1 to 5.6.1.4.3). -/

namespace FiveGLean.TS24301.ServiceRequest

#guard invokesOnPsPaging true true true == some .a
#guard invokesOnPsPaging true false true == none
#guard mayInitiate true true false
#guard !mayInitiate true true true
#guard !musimMayRequestRelease false true false
#guard musimMayRequestRelease false false false
#guard counterAfter 3 (some .tauCompleted) == 0
#guard counterAfterServiceRequest 3 false true == 3
#guard counterResetByRejectOrDereg 4 .serviceRequestRejected == 0
#guard abortPendingFor .other .emergencyPdnConnection .t3417 true ==
  some ⟨.t3417, .emergencyPdnConnection⟩
#guard abortPendingFor .csfbEmergencyCall .emergencyPdnConnection .t3417ext true == none
#guard initiationClauses .cpCiotOverheadReduction == [2, 3]
#guard packetRequestMessage .a true true == some .extendedServiceRequestPacket
#guard packetRequestMessage .d true true == none
#guard (afterPacketRequest .b .serviceRequest).isSome
#guard (caseDRequest .d).isSome
#guard caseERequest .e false false ==
  some ⟨.extendedServiceRequest, .none, .registeredNormalService, some .rejected⟩
#guard (onexRequest .g).isSome
#guard caseORequest .o false == none
#guard (casePqSending .q true (some 2)).map (·.request.csfbResponse) == some (some .rejected)
#guard (cpSending .withoutCp).isNone
#guard cpCaseAType .a == some .mobileTerminating
#guard (cpCaseBControlPlane .b true true 7).map (·.inNasRequest) == some true
#guard (cpCaseBmUserPlane .m true).map (·.activeFlag) == some true
#guard (cpCaseC .c (some 4)).map (·.esmContainer) == some none
#guard (cpCaseORequest .o true (some 1) (some 2)).map (·.esmContainer) == some none
#guard (transportSending .cpCiot).isNone
#guard !mayUseEmmTransport .cpCiotOverheadReduction .other
#guard (caseCContainer .c (.lcs 3 (some 1) none)).map (·.dataType) == some .locationServices
#guard mmeSendsAcceptWithoutBearers true true .a .serviceRequest true
#guard !mmeSendsAcceptWithoutBearers true true .a .serviceRequest false
#guard (completionByRadioBearer .b true).isSome
#guard mmeDeactivationFromStatus [1, 2, 3] (some [1, 3]) == [2]
#guard mmeDeactivationFromStatus [1, 2, 3] none == []
#guard !mmeReleasesPdnConnection true true false
#guard (csgExpiredHandling true true true .serviceRequest [(1, true), (2, false)]).map
  (·.deactivated) == some [2]
#guard (csfbCompletion .d false true).map (·.state) == some .registeredNoCellAvailable
#guard csfbCompletion .e false true == none
#guard (onexOutcome .f .dualRxTxRedirection).map (·.selects1x) == some true
#guard (casesIJRelease .i true).isSome
#guard ueDeactivationAfterPacketService [(1, false), (2, true)] .serviceRequest true false == [1]
#guard ueDeactivationAfterCsfbEstablishment [(1, false)] true false == []
#guard (lipaHandling none 1 [5] []).map (·.accepted) == some false
#guard lipaHandling (some 1) 1 [5] [] == none
#guard siptoRejects (.standalone 1 (some 2)) true
#guard siptoReactivations (.collocated 1 none) true true true [6] == [⟨6, 39⟩]
#guard pagingRestrictionDecision (some 3) false == (some .rejected, none)
#guard mmeCaseAMustAccept .a .mobileTerminating true { forbiddenTais := true }
#guard mmeCaseBMay .b .mobileOriginating true { activeFlag := true } .setUpUserPlane
#guard !mmeCaseBMaySendAccept .b .mobileOriginating true { otherActionInitiated := true }
#guard mmeCaseM .m .mobileOriginating true false [] == some .serviceAccept
#guard storedRestrictionAfterRejection .p (some .releaseNasConnection) (some 1) false (some 2) ==
  none
#guard mmeChecksDrbSupport true .m true false == some false
#guard cpIncludesT3448 true true true false == false
#guard onDeactivateCongestionControl true true == some ⟨none, false⟩
#guard mmeCpCompletedOnAccept .a true false true
#guard !mmeCpCompletedIdle true false ⟨true, true, true, false, false⟩
#guard mmeForwardsContainers true (some 1) none == [.toEsmLayer 1]
#guard cpUeCompletionEvent .a .securityModeCommand
#guard !cpUeCompletionEvent .a (.protectedEmm true false)
#guard cpRrcRelease .a == some .abnormalCaseItemB
#guard (cpPqCompletion .q (some .rejectPaging) true).map (·.deactivated) == some []
#guard cpT3449 .a false .securityModeCommand
#guard cpT3449 .a true (.protectedEmm false true)
#guard !cpT3449 .a true .protectedEsm
#guard cpOnServiceAccept false false == ⟨false, false, true⟩
#guard ueT3448FromAccept (some 3) (some 0) false true == ⟨some 3, false⟩
#guard transportT3448StopsWhenAbsent true (transportT3448Effective (some 0) false) true
#guard transportMmeMay .a .emmTransport true { downlinkSignallingPending := true }
  .sendNasSignalling
#guard mmeTransportForwards true ⟨.sms, 9, none, none, none⟩ == some (.smsEntity, 9)
#guard (transportUeCompletion .b true).isSome
#guard (transportAfterSuccess .c true).isSome

end FiveGLean.TS24301.ServiceRequest
