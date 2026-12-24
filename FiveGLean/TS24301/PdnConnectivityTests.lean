/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivity

/-! Executable checks for the UE requested PDN connectivity model (clauses 6.5.1.1 to 6.5.1.7). -/

namespace FiveGLean.TS24301.Pdn

#guard !mmeChecksRestrictions .emergency && mmeChecksRestrictions .initialRequest
#guard !mayRequestEmergencyPdn true && !mayRequestOtherPdn true && !mayRequestAdditionalPdn true
#guard deviceTriggeredRequest true true true == some { pdnType := .nonIp, defaultApn := true }
#guard !mmeChecksRestrictions .handoverEmergency
#guard includesApn .handoverEmergency false true true == false
#guard !(initiation true).startsT3482 && !(initiation true).mayIncludeApn && (initiation false).startsT3482
#guard includesApn .initialRequest false true false == true
#guard includesApn .emergency false true false == false
#guard includesApn .initialRequest true true false == false
#guard pdnTypeFor true true false false == some .ipv4v6 && pdnTypeFor false false true false == some .nonIp
#guard mayIncludeHeaderCompression .ipv4 true && !mayIncludeHeaderCompression .nonIp true
#guard handoverPdnType true true == some .ipv4v6 && handoverPdnType false true == some .ipv6
#guard requestTypeOf .newEmergency == .emergency && requestTypeOf .newRlos == .rlos
#guard requestTypeOf .n1TransferEmergency == .handoverEmergency
#guard requestTypeOf .addAccessToWlanPdn == .handover && requestTypeOf .newPdnAttachOrStandalone == .initialRequest
#guard (pduSessionIdHandling true .emergency .none).map (·.source) == some .generated
#guard pduSessionIdHandling false .emergency .none == none
#guard (pduSessionIdHandling true .handover .n1PduSession).map (·.source) == some .fromExistingPduSession
#guard (pduSessionIdHandling true .handover (.nonThreeGppEpc (some 5) false (some (1, 2)))).bind
  (·.associatedSnssaiAndPlmn) == some (1, 2)
#guard (pduSessionIdHandling true .handoverEmergency (.nonThreeGppEpc (some 5) true (some (1, 2)))).bind
  (·.associatedSnssaiAndPlmn) == none
#guard pduSessionIdHandling true .handover (.nonThreeGppEpc none false none) == none
#guard (twoOctetIndicators true false ⟨true, false⟩) == ⟨true, false⟩
#guard (twoOctetIndicators false false ⟨true, true⟩) == ⟨false, false⟩
#guard (uasServicesContainer true .uasServices "u" none []).isSome
#guard (uasServicesContainer true .other "u" none []).isNone
#guard (uasServicesPayloads true .uasServices (some [1]) true [2]).map (·.type) ==
  [.uuaa, .c2Authorization]
#guard (c2AfterAttachContainer true .c2AfterAttach "u" [2]).isSome
#guard uasContainerMessages true .c2AfterAttach == [.pdnConnectivityRequest]
#guard mayIncludeEcsIndicator true .pdnConnectivityRequest &&
  !mayIncludeEcsIndicator true .esmInformationResponse
#guard (sdnaepcContent true true false ⟨"a@b"⟩).permittedDnIdentity == none
#guard (sdnaepcContent true true true ⟨"a@b"⟩).includesSupportIndicator
#guard (urspContent true false true []).isSome && (urspContent true false false []).isNone
#guard (urspContent true false true [⟨true, true, false⟩]).isNone
#guard (urspContent true true false [⟨true, true, false⟩]).isSome
#guard apnChoices false .initialRequest false == [.defaultApn]
#guard apnChoices true .initialRequest false == [.requested]
#guard apnChoices true .emergency true == [.emergencyApn, .staticPdnGwForUnauthenticated]
#guard apnChoices false .rlos false == [.rlosApn]
#guard (storeLocalGatewayValues .lipa ⟨some [1], some [2], some [3]⟩ ⟨none, none⟩).pgwAddress ==
  some [1]
#guard storeLocalGatewayValues .siptoAtLocalNetwork ⟨some [1], some [2], some [3]⟩ ⟨none, none⟩ ==
  ⟨some [2], some [3]⟩
#guard (onConnectivityAccepted true false false .ipv4v6 (some .ipv4Only)).bind (·.esmCause) ==
  some 50
#guard (onConnectivityAccepted true true true .ipv4 (some .ipv4Only)).map (·.esmCause) == some none
#guard onConnectivityAccepted false true true .ipv4v6 none == none
#guard (onActivateDefaultRequest 1 ⟨1, .pending, true, true⟩).state == .inactive
#guard (onActivateDefaultRequest 2 ⟨1, .pending, true, true⟩).t3482Running
#guard !mayAutoRequestAfterIpv4Only .ipv4v6 .ipv4 (some 50) none none .ipv6 []
#guard mayAutoRequestAfterIpv4Only .ipv4v6 .ipv4 (some 50) none none .ipv6 [.switchedOff]
#guard !mayAutoRequestAfterIpv6Only .ipv4v6 .ipv6 (some 51) none none .ipv4v6 [.other]
#guard !maySendRequestAtMaximum true false && maySendRequestAtMaximum true true
#guard !mayDeactivateBearer true
#guard (emergencyDeactivation true .locally).map (·.performsTauWithBearerContextStatus) == some true
#guard nbS1Release true true .exceptionData ⟨true, true⟩ == none
#guard (nbS1Release true true .exceptionData ⟨true, false⟩).map (·.mandatory) == some true
#guard (onT3482Expiry .emergency true 1).emergencyOptions.length == 2
#guard (onT3482Expiry .initialRequest false 4).resendsRequest
#guard (onT3482Expiry .initialRequest false 5).abortsProcedure
#guard !maySendWhileT3447Runs true true true false false false
#guard maySendWhileT3447Runs true true true true false false
#guard maySendWhileT3447Runs false true true false false false
#guard mayRetransmitAndRestartT3482 true true false && !mayRetransmitAndRestartT3482 true true true
#guard onSameApnAndPdnTypeRequest true false false true == [.resendActivateRequest]
#guard onSameApnAndPdnTypeRequest true true false false ==
  [.deactivateLocallyAndProceed, .reject 55]
#guard onRepeatedEmergencyRequest .emergency true false == [.resendActivateRequest]
#guard handoverRejectCause .handover false true true == some 54
#guard handoverRejectCause .handoverEmergency true false true == some 54
#guard handoverRejectCause .initialRequest false false false == none
#guard failureRejectCause true false true false false false == some 53
#guard failureRejectCause false false false true true false == some 31
#guard (lowPriorityOptions "a" .ipv4 .configuredForNasLowPriority "a"
  .notConfiguredForNasLowPriority).length == 2
#guard lowPriorityOptions "a" .ipv4 .configuredForNasLowPriority "b"
  .notConfiguredForNasLowPriority == []

end FiveGLean.TS24301.Pdn
