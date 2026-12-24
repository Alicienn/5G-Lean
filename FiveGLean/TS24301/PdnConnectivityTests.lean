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
#guard apnChoice false .initialRequest == .defaultApn && apnChoice true .initialRequest == .requested
#guard apnChoice true .emergency == .emergencyApn && apnChoice false .rlos == .rlosApn
#guard restrictedIpVersionCause true false false == some 50 && restrictedIpVersionCause false false true == some 52
#guard (blockAfterIpv4Only true true true).blocked && !(blockAfterIpv6Only true true false).blocked
#guard !maySendRequestAtMaximum true false && maySendRequestAtMaximum true true
#guard !mayDeactivateBearer true && deactivationForEmergency true == (true, true)
#guard !releasablePdn true true
#guard onT3482Expiry true 1 == .informUpperLayers && onT3482Expiry false 4 == .resend
#guard onT3482Expiry false 5 == .abort
#guard maySendAfterAttachWithoutPdn false false true && !maySendAfterAttachWithoutPdn false false false
#guard mayRetransmitImmediately true false && !mayRetransmitImmediately true true
#guard identicalRequestAction false false == some .resendActivateRequest
#guard differingRequestAction true false == some .deactivateLocallyOrReject55
#guard emergencyRepeatAction true true == some .deactivateLocallyOrReject55
#guard unknownHandoverCause .handover false == some 54 && unknownHandoverCause .initialRequest false == none
#guard rejectCauseForFailure true false false == some 53 && rejectCauseForFailure false true true == some 31
#guard lowPriorityRequestAllowed true false false == false && lowPriorityRequestAllowed true true false

end FiveGLean.TS24301.Pdn
