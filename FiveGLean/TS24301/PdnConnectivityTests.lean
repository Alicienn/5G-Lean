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
#guard pduSessionIdForNew .emergency == .generated && pduSessionIdForNew .handover == .none
#guard pduSessionIdForHandover true false == .fromExistingPduSession
#guard pduSessionIdForHandover false true == .fromExistingPdnConnection
#guard includesTwoOctetQosIndicators true true false && !includesTwoOctetQosIndicators false true false
#guard (uasContainerFull true true (uasContainerBase true true)).includedInEpco
#guard (uasContainerC2 true).c2Payload && !(uasContainerC2 true).serverAddress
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
