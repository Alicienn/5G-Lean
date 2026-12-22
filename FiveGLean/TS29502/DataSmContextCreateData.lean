/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.2: `SmContextCreateData`

The attribute table of the Create SM Context request, as rules of
`FiveGLean.TS29502.DataRules`, with the receiver behaviour that the table states (selection among
additional anchor SMFs, default value of the EPS interworking indication).
-/

namespace FiveGLean.TS29502.Data.SmContextCreate

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextCreateData`. -/
inductive A where
  | supi | unauthenticatedSupi | roamingUeInd | pei | gpsi | pduSessionId | dnn | selectedDnn
  | sNssai | altSnssai | hplmnSnssai | altHplmnSnssai | servingNfId | guami | serviceName
  | servingNetwork | requestType | n1SmMsg | anType | additionalAnType | ratType | presenceInLadn
  | perLadnDnnSnssaiInd | ueLocation | ueTimeZone | addUeLocation | smContextStatusUri | hSmfUri
  | hSmfId | hSmfSetId | smfUri | smfId | smfSetId | oldPduSessionId | pduSessionsActivateList
  | ueEpsPdnConnection | hoState | additionalHsmfUri | additionalHsmfId | additionalHsmfSetIdList
  | additionalSmfUri | additionalSmfId | additionalSmfSetIdList | pcfId | pcfGroupId | pcfSetId
  | nrfUri | supportedFeatures | anchorSmfFeatures | additionalAnchorSmfFeatures | selMode
  | backupAmfInfo | traceData | udmGroupId | routingIndicator | hNwPubKeyId | epsInterworkingInd
  | indirectForwardingFlag | directForwardingFlag | targetId | epsBearerCtxStatus | cpCiotEnabled
  | cpOnlyInd | invokeNef | maRequestInd | maNwUpgradeInd | n3gPathSwitchSupportInd | n2SmInfo
  | n2SmInfoType | n2SmInfoExt1 | n2SmInfoTypeExt1 | smContextRef | smContextSmfPlmnId
  | smContextSmfId | smContextSmfSetId | smContextSmfServiceSetId | smContextSmfBinding
  | upCnxState | smallDataRateStatus | apnRateStatus | extendedNasSmTimerInd | dlDataWaitingInd
  | ddnFailureSubs | smfTransferInd | oldSmfId | oldSmContextRef | wAgfInfo | tngfInfo | twifInfo
  | ranUnchangedInd | samePcfSelectionInd | targetDnai | nrfManagementUri | nrfDiscoveryUri
  | nrfAccessTokenUri | nrfOauth2Required | smfBindingInfo | pvsInfo | onboardingInd
  | oldPduSessionRef | smPolicyNotifyInd | pcfUeCallbackInfo | satelliteBackhaulCat | upipSupported
  | disasterRoamingInd | anchorSmfOauth2Required | smContextSmfOauth2Required | geoSatelliteId
  | servingSatelliteId | hrsboAllowedInd | estabRejectionInd | estabRejectionCause
  | sliceAreaRestrictInd | qosMonitoringPdSupported | qosMonitoringPdMethods
  | qosMonitoringCongestionSupported | availBitRateMonSupported | ueLevelMeasConfig | pgwChangeInd
  | localOffloadingMgtAllowedInd | priorityUserInd
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | emergencyRegistered | uiccless | supiInMessageUnauthenticated | peiAvailable
  | requestTypeEmergency | gpsiAvailable | epsTo5gsN26 | epsIdleN26 | hrPduSession
  | lboOrNonRoaming | otherDnnSelected | establishmentProcedure | vsmfOrIsmfInvolved
  | vsmfInsertionOrInterPlmnChange | interPlmnIsmfInsertionOrChange | plmnDiffersMappedInAllowed
  | nonRoamingUe | indirectNetworkSharing | consumerSupportsSliceReplacement
  | snssaiToBeReplaced | hplmnSnssaiToBeReplaced | roamingPduSession | consumerIsAmf
  | requestTypeReceivedSingleAccess | refersExisting | maPduEstablishment
  | maRequestedBothAccesses | ratTypeAvailable | dnnIsLadn | amfEnforcesLadnPerDnnSnssai
  | ueLocationAvailable | ueTimeZoneAvailable | anTypeNon3gpp | threeGppLocationAvailable
  | amfSupportsAcscr | hrRoaming | ismfSession | smfSetSupported | oldPduSessionIdFromUe
  | ueRequestedActivation | n26OrIsmfHandover | anchorFeaturesKnown
  | allAdditionalAnchorFeaturesKnown | smfSupportsEmeci | smPolicyNotifyTrue | pdMonitoringSupported
  | selModeAvailable | amfBackupWithoutUdsfCase | traceRequired | epsInterworkingPossible
  | pgwSmfSelectedAtEstablishment | n26HandoverEpsTo5gs | epsIdleUeStatusReceived
  | ciotSupportedAndEnabled | cpOnly | cpCiotAndNef | maRequested | maUpgradeAllowed
  | n3gPathSwitchConditions | n2SmInfoForIsmf | moreThanOneN2SmInfo
  | ismfOrVsmfInsertionAvailable | ismfOrVsmfChangeOrRemoval | interPlmnMobility
  | smContextSmfSetIdAvailable | smContextSmfServiceSetIdAvailable | smContextSmfBindingAvailable
  | activationCase | smallDataRateStatusAvailable | apnRateStatusAvailable | ceModeBNotRestricted
  | epsIdleN26DataForwardingFromMme | udmSubscribedDdnFailure | smfContextTransfer
  | afCoordinationUnchangedReceived | wAgfReceived | tngfReceived | twifReceived
  | ngRanUnchanged | pcfSelectionSamePcfRequired | targetDnaiReceived | nrfInfoAvailable
  | nrfManagementUriReturned | nrfDiscoveryUriReturned | nrfAccessTokenUriReturned
  | smfBindingInfoAvailable | pvsInfoReceived
  | onboardingRegistered | oldPduSessionRefReceived | featureSupported
  | fiveGsatSupported | satelliteBackhaulPresent | upipEpsSupported | disasterRoaming
  | rejectionDetermined | sliceAreaRestricted | qmeSupported | pdInfoAvailable
  | congestionInfoAvailable | avabitSupported | bitRateInfoAvailable | ueLevelMeasTask
  | pdnRestorationAtAlternativePgw | localOffloadingAllowed | priorityUserAtHrEstablishment
  deriving DecidableEq, Repr

/-- What the value of an attribute denotes. -/
inductive V where
  | subscriberSupi | yes | no | roaming | permanentEquipmentId | userGpsi | pduSessionIdentity
  | requestedDnnFull | requestedDnn | selectedDnnFull | selectedDnnValue
  | requestedSnssaiServingPlmn
  | configuredEpsSnssai | vsmfServingSnssai | ismfServingSnssai | hostingOperatorSnssai
  | snssaiAndAlternative | requestedHplmnSnssai | hplmnSnssaiOfHosting | hplmnSnssaiAndAlternative
  | servingNfIdentifier | amfGuami | amfServiceName | servingNetworkPlmn | participatingPlmn
  | requestTypeNewOrExisting | n1SmMessageBinary | accessType | additionalAccessType | ueRatType
  | ladnIn | ladnOut | ueLocationInfo | ueTimeZoneInfo | lastThreeGppLocationWithTime
  | smContextStatusCallback | apiUriOfHsmf | apiUriOfSmf | nfInstanceId | nfSetId
  | oldPduSessionIdFromUe | reactivationList | mmeUePdnConnection | hoStatePreparing
  | apiUrisOfAdditionalHsmfs | instanceIdsInUriOrder | smfSetIds | apiUrisOfAdditionalSmfs
  | pcfIdentifier | pcfGroupIdentity | pcfSetIdentity | nrfApiUri | supportedFeatureSet
  | anchorFeatureSet | additionalFeatureSetsInOrder | selVerified | selUeDnnNotVerified
  | selNwDnnNotVerified | backupInfo | traceActivation | udmGroup | routingId | hnPublicKeyId
  | interworkingPossible | interworkingNone | targetRanNodeAndTai | epsBearerStatusFromUe
  | ngapIeType | n2BinaryData | smContextAbsoluteUri | smContextPlmnIdWithNid
  | smContextSmfInstanceId | nfServiceSetId | sbiBindingLevel | activatingRequested
  | smallDataRate | apnRate | nrfOauth2Map | bindingHeaderValue | pvsServers | oldPduSessionUri
  | pcfUeCallback | wAgfN3 | tngfN3 | twifN3 | smContextInOldSmfUri | newOrExistingSmfId
  | targetDnaiValue | nrfManagementApiUri | nrfDiscoveryApiUri | nrfTokenApiUri
  | backhaulCategory | geoSatellite | servingSatellite | rejectionCause | monitoringSupported
  | monitoringNotSupported | pdMonitoringMethods | measurementConfig
  deriving DecidableEq, Repr

abbrev R := Rule A F V

/-- The N26 idle mode mobility or handover exception. -/
def notN26 : Cond A F := .not (.or (.is .epsTo5gsN26) (.is .epsIdleN26))

@[req "REQ-29502-6.1.6.2.2-001" "REQ-29502-6.1.6.2.2-002"]
def supi : R :=
  shall .supi (.not (.and (.is .emergencyRegistered) (.is .uiccless))) [.subscriberSupi]

@[req "REQ-29502-6.1.6.2.2-003" "REQ-29502-6.1.6.2.2-004"]
def unauthenticatedSupi : R :=
  shall .unauthenticatedSupi
    (.and (.has .supi) (.and (.is .supiInMessageUnauthenticated) (.is .emergencyRegistered)))
    [.yes] (.is .supiInMessageUnauthenticated)

@[req "REQ-29502-6.1.6.2.2-005" "REQ-29502-6.1.6.2.2-006"]
def roamingUeInd : R :=
  permitted .roamingUeInd (.and (.is .requestTypeEmergency) (.has .supi)) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-007"]
def peiEmergency : R :=
  shall .pei (.and (.is .emergencyRegistered)
    (.or (.is .uiccless) (.is .supiInMessageUnauthenticated))) [.permanentEquipmentId]

@[req "REQ-29502-6.1.6.2.2-008" "REQ-29502-6.1.6.2.2-009"]
def peiAvailable : R := shall .pei (.is .peiAvailable) [.permanentEquipmentId]

@[req "REQ-29502-6.1.6.2.2-010" "REQ-29502-6.1.6.2.2-011"]
def gpsi : R := shall .gpsi (.is .gpsiAvailable) [.userGpsi]

@[req "REQ-29502-6.1.6.2.2-012" "REQ-29502-6.1.6.2.2-013"]
def pduSessionId : R := shall .pduSessionId notN26 [.pduSessionIdentity]

@[req "REQ-29502-6.1.6.2.2-014" "REQ-29502-6.1.6.2.2-015"]
def dnn : R := shall .dnn notN26 [.requestedDnn, .requestedDnnFull]

/-- A HR PDU session carries the full requested DNN. -/
@[req "REQ-29502-6.1.6.2.2-015"]
def dnnFullHr : R := holds .dnn [.requestedDnnFull] (.is .hrPduSession)

/-- LBO and non-roaming: the requested DNN should be the full DNN; a DNN without Operator
Identifier stays allowed. -/
@[req "REQ-29502-6.1.6.2.2-015" "REQ-29502-6.1.6.2.2-016"]
def dnnInterpretation (hasOperatorId : Bool) (servingOperator : String) (explicit : String) :
    String :=
  if hasOperatorId then explicit else servingOperator

@[req "REQ-29502-6.1.6.2.2-017" "REQ-29502-6.1.6.2.2-018"]
def selectedDnn : R :=
  shall .selectedDnn (.is .otherDnnSelected) [.selectedDnnValue, .selectedDnnFull]

@[req "REQ-29502-6.1.6.2.2-019"]
def selectedDnnFullHr : R := holds .selectedDnn [.selectedDnnFull] (.is .hrPduSession)

/-- In LBO and non-roaming scenarios the selected DNN should be the full DNN; without Operator
Identifier the serving core network operator is assumed. -/
@[req "REQ-29502-6.1.6.2.2-019" "REQ-29502-6.1.6.2.2-020"]
def selectedDnnOperator (hasOperatorId : Bool) (servingOperator explicit : String) : String :=
  dnnInterpretation hasOperatorId servingOperator explicit

@[req "REQ-29502-6.1.6.2.2-021" "REQ-29502-6.1.6.2.2-022"]
def snssaiEstablishment : R :=
  shall .sNssai (.is .establishmentProcedure) [.requestedSnssaiServingPlmn]
    (.and (.is .establishmentProcedure) (.not (.is .indirectNetworkSharing)))

@[req "REQ-29502-6.1.6.2.2-023" "REQ-29502-6.1.6.2.2-024"]
def snssaiEpsIdle : R :=
  shall .sNssai (.and (.or (.is .epsIdleN26) (.is .epsTo5gsN26)) (.is .vsmfOrIsmfInvolved))
    [.configuredEpsSnssai]
    (.and (.or (.is .epsIdleN26) (.is .epsTo5gsN26))
      (.and (.is .vsmfOrIsmfInvolved) (.not (.is .indirectNetworkSharing))))

@[req "REQ-29502-6.1.6.2.2-025" "REQ-29502-6.1.6.2.2-026"]
def snssaiVsmf : R :=
  shall .sNssai (.is .vsmfInsertionOrInterPlmnChange) [.vsmfServingSnssai]
    (.and (.is .vsmfInsertionOrInterPlmnChange) (.not (.is .indirectNetworkSharing)))

@[req "REQ-29502-6.1.6.2.2-027" "REQ-29502-6.1.6.2.2-028"]
def snssaiIsmf : R :=
  shall .sNssai (.and (.is .interPlmnIsmfInsertionOrChange)
      (.and (.is .plmnDiffersMappedInAllowed) (.is .nonRoamingUe)))
    [.ismfServingSnssai]
    (.and (.is .interPlmnIsmfInsertionOrChange) (.not (.is .indirectNetworkSharing)))

@[req "REQ-29502-6.1.6.2.2-029" "REQ-29502-6.1.6.2.2-030"]
def snssaiIndirectSharing : R :=
  shall .sNssai (.is .indirectNetworkSharing) [.hostingOperatorSnssai]
    (.is .indirectNetworkSharing)

@[req "REQ-29502-6.1.6.2.2-031" "REQ-29502-6.1.6.2.2-032"]
def altSnssai : R :=
  shall .altSnssai (.and (.is .establishmentProcedure)
    (.and (.is .consumerSupportsSliceReplacement) (.is .snssaiToBeReplaced)))
    [.snssaiAndAlternative]

@[req "REQ-29502-6.1.6.2.2-033" "REQ-29502-6.1.6.2.2-034"]
def hplmnSnssai : R :=
  shall .hplmnSnssai (.and (.or (.is .roamingPduSession) (.is .plmnDiffersMappedInAllowed))
    notN26) [.requestedHplmnSnssai, .hplmnSnssaiOfHosting]

@[req "REQ-29502-6.1.6.2.2-035" "REQ-29502-6.1.6.2.2-036"]
def hplmnSnssaiSharing : R :=
  shall .hplmnSnssai (.is .indirectNetworkSharing) [.hplmnSnssaiOfHosting]
    (.is .indirectNetworkSharing)

@[req "REQ-29502-6.1.6.2.2-037" "REQ-29502-6.1.6.2.2-038"]
def altHplmnSnssai : R :=
  shall .altHplmnSnssai (.and (.is .roamingPduSession) (.and (.is .establishmentProcedure)
    (.and (.is .consumerSupportsSliceReplacement) (.is .hplmnSnssaiToBeReplaced))))
    [.hplmnSnssaiAndAlternative]

@[req "REQ-29502-6.1.6.2.2-039"]
def servingNfId : R := shall .servingNfId .always [.servingNfIdentifier]

@[req "REQ-29502-6.1.6.2.2-040" "REQ-29502-6.1.6.2.2-041"]
def guami : R := shall .guami (.is .consumerIsAmf) [.amfGuami]

@[req "REQ-29502-6.1.6.2.2-042" "REQ-29502-6.1.6.2.2-043"]
def serviceName : R := permitted .serviceName (.is .consumerIsAmf) [.amfServiceName]

@[req "REQ-29502-6.1.6.2.2-044" "REQ-29502-6.1.6.2.2-045"]
def servingNetwork : R :=
  shall .servingNetwork .always [.participatingPlmn] (.is .indirectNetworkSharing)

/-- Outside Indirect Network Sharing the serving core network operator is carried. -/
@[req "REQ-29502-6.1.6.2.2-044"]
def servingNetworkPlain : R :=
  holds .servingNetwork [.servingNetworkPlmn] (.not (.is .indirectNetworkSharing))

@[req "REQ-29502-6.1.6.2.2-046"]
def requestType : R :=
  shall .requestType (.and (.is .requestTypeReceivedSingleAccess) (.is .refersExisting))

@[req "REQ-29502-6.1.6.2.2-047"]
def requestTypeNotMa : R := shallNot .requestType (.is .maPduEstablishment)

@[req "REQ-29502-6.1.6.2.2-048" "REQ-29502-6.1.6.2.2-049" "REQ-29502-6.1.6.2.2-050"]
def requestTypeValue : R := permitted .requestType .always [.requestTypeNewOrExisting]

@[req "REQ-29502-6.1.6.2.2-051"]
def n1SmMsg : R := shall .n1SmMsg notN26 [.n1SmMessageBinary]

@[req "REQ-29502-6.1.6.2.2-052"]
def anType : R := shall .anType .always [.accessType]

@[req "REQ-29502-6.1.6.2.2-053"]
def additionalAnTypeValue : R := permitted .additionalAnType .always [.additionalAccessType]

@[req "REQ-29502-6.1.6.2.2-054"]
def additionalAnType : R := shall .additionalAnType (.is .maRequestedBothAccesses)

@[req "REQ-29502-6.1.6.2.2-055"]
def ratType : R := shall .ratType (.is .ratTypeAvailable) [.ueRatType]

@[req "REQ-29502-6.1.6.2.2-056" "REQ-29502-6.1.6.2.2-057"]
def presenceInLadn : R := shall .presenceInLadn (.is .dnnIsLadn) [.ladnIn, .ladnOut]

@[req "REQ-29502-6.1.6.2.2-058" "REQ-29502-6.1.6.2.2-059"]
def perLadnDnnSnssaiInd : R :=
  shall .perLadnDnnSnssaiInd (.is .amfEnforcesLadnPerDnnSnssai) [.yes, .no]

/-- Absent `perLadnDnnSnssaiInd` means the session is not subject to LADN per DNN and S-NSSAI. -/
@[req "REQ-29502-6.1.6.2.2-059"]
def ladnPerDnnSnssai (v : Option Bool) : Bool := v.getD false

@[req "REQ-29502-6.1.6.2.2-060"]
def ueLocation : R := shall .ueLocation (.is .ueLocationAvailable) [.ueLocationInfo]

@[req "REQ-29502-6.1.6.2.2-061"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneAvailable) [.ueTimeZoneInfo]

@[req "REQ-29502-6.1.6.2.2-062" "REQ-29502-6.1.6.2.2-063"]
def addUeLocation : R :=
  permitted .addUeLocation (.and (.is .anTypeNon3gpp) (.is .threeGppLocationAvailable))
    [.lastThreeGppLocationWithTime]

@[req "REQ-29502-6.1.6.2.2-064"]
def smContextStatusUri : R := shall .smContextStatusUri .always [.smContextStatusCallback]

@[req "REQ-29502-6.1.6.2.2-065" "REQ-29502-6.1.6.2.2-067" "REQ-29502-6.1.6.2.2-068"]
def hSmfUriNoAcscr : R :=
  shall .hSmfUri (.and (.is .hrRoaming) (.not (.is .amfSupportsAcscr))) [.apiUriOfHsmf]

@[req "REQ-29502-6.1.6.2.2-066"]
def hSmfUriAcscr : R :=
  shall .hSmfUri (.and (.is .hrRoaming) (.and (.is .amfSupportsAcscr)
    (.or (.is .establishmentProcedure)
      (.or (.is .epsTo5gsN26) (.is .epsIdleN26)))))

@[req "REQ-29502-6.1.6.2.2-069" "REQ-29502-6.1.6.2.2-070"]
def hSmfId : R := permitted .hSmfId (.has .hSmfUri) [.nfInstanceId]

@[req "REQ-29502-6.1.6.2.2-071" "REQ-29502-6.1.6.2.2-072"]
def hSmfSetId : R :=
  permitted .hSmfSetId (.and (.has .hSmfId) (.is .smfSetSupported)) [.nfSetId]

@[req "REQ-29502-6.1.6.2.2-073" "REQ-29502-6.1.6.2.2-075" "REQ-29502-6.1.6.2.2-076"]
def smfUriNoAcscr : R :=
  shall .smfUri (.and (.is .ismfSession) (.not (.is .amfSupportsAcscr))) [.apiUriOfSmf]

@[req "REQ-29502-6.1.6.2.2-074"]
def smfUriAcscr : R :=
  shall .smfUri (.and (.is .ismfSession) (.and (.is .amfSupportsAcscr)
    (.or (.is .establishmentProcedure)
      (.or (.is .epsTo5gsN26) (.is .epsIdleN26)))))

@[req "REQ-29502-6.1.6.2.2-077" "REQ-29502-6.1.6.2.2-078"]
def smfId : R := permitted .smfId (.has .smfUri) [.nfInstanceId]

@[req "REQ-29502-6.1.6.2.2-079" "REQ-29502-6.1.6.2.2-080"]
def smfSetId : R := permitted .smfSetId (.and (.has .smfId) (.is .smfSetSupported)) [.nfSetId]

@[req "REQ-29502-6.1.6.2.2-081" "REQ-29502-6.1.6.2.2-082"]
def oldPduSessionId : R :=
  shall .oldPduSessionId (.is .oldPduSessionIdFromUe) [.oldPduSessionIdFromUe]

@[req "REQ-29502-6.1.6.2.2-083" "REQ-29502-6.1.6.2.2-084"]
def pduSessionsActivateList : R :=
  shall .pduSessionsActivateList (.and (.is .epsIdleN26) (.is .ueRequestedActivation))
    [.reactivationList]

@[req "REQ-29502-6.1.6.2.2-085" "REQ-29502-6.1.6.2.2-086"]
def ueEpsPdnConnection : R :=
  shall .ueEpsPdnConnection (.or (.is .epsIdleN26) (.is .epsTo5gsN26)) [.mmeUePdnConnection]

@[req "REQ-29502-6.1.6.2.2-087" "REQ-29502-6.1.6.2.2-088"]
def hoState : R := shall .hoState (.is .n26OrIsmfHandover) [.hoStatePreparing]

@[req "REQ-29502-6.1.6.2.2-089" "REQ-29502-6.1.6.2.2-090" "REQ-29502-6.1.6.2.2-093"]
def additionalHsmfUri : R :=
  permitted .additionalHsmfUri (.is .hrRoaming) [.apiUrisOfAdditionalHsmfs]

/-- Which anchor SMF the V-SMF or I-SMF contacts: the primary one, unless no response comes back
or (optionally) the resource could not be created, when the additional ones are used in order. -/
@[req "REQ-29502-6.1.6.2.2-091" "REQ-29502-6.1.6.2.2-092"]
def chooseAnchor (primaryAnswers primaryCreates useForFailure : Bool) (primary : String)
    (additional : List String) : String :=
  if !primaryAnswers || (useForFailure && !primaryCreates) then additional.headD primary
  else primary

@[req "REQ-29502-6.1.6.2.2-094" "REQ-29502-6.1.6.2.2-095"]
def additionalHsmfId : R :=
  permitted .additionalHsmfId (.has .additionalHsmfUri) [.instanceIdsInUriOrder]

@[req "REQ-29502-6.1.6.2.2-096" "REQ-29502-6.1.6.2.2-097"]
def additionalHsmfSetIdList : R :=
  permitted .additionalHsmfSetIdList (.has .additionalHsmfId) [.smfSetIds]

@[req "REQ-29502-6.1.6.2.2-098" "REQ-29502-6.1.6.2.2-099" "REQ-29502-6.1.6.2.2-102"]
def additionalSmfUri : R :=
  permitted .additionalSmfUri (.is .ismfSession) [.apiUrisOfAdditionalSmfs]

/-- The same selection for the I-SMF and the additional SMFs. -/
@[req "REQ-29502-6.1.6.2.2-100" "REQ-29502-6.1.6.2.2-101"]
def chooseAnchorSmf := chooseAnchor

@[req "REQ-29502-6.1.6.2.2-103" "REQ-29502-6.1.6.2.2-104"]
def additionalSmfId : R :=
  permitted .additionalSmfId (.has .additionalSmfUri) [.instanceIdsInUriOrder]

@[req "REQ-29502-6.1.6.2.2-105" "REQ-29502-6.1.6.2.2-106"]
def additionalSmfSetIdList : R :=
  permitted .additionalSmfSetIdList (.has .additionalSmfId) [.smfSetIds]

@[req "REQ-29502-6.1.6.2.2-107"]
def pcfId : R := permitted .pcfId .always [.pcfIdentifier]

@[req "REQ-29502-6.1.6.2.2-108" "REQ-29502-6.1.6.2.2-109"]
def pcfGroupId : R := permitted .pcfGroupId .always [.pcfGroupIdentity]

@[req "REQ-29502-6.1.6.2.2-110" "REQ-29502-6.1.6.2.2-111"]
def pcfSetId : R := permitted .pcfSetId (.has .pcfId) [.pcfSetIdentity]

@[req "REQ-29502-6.1.6.2.2-112"]
def nrfUri : R := permitted .nrfUri .always [.nrfApiUri]

/-- An SMF that received `nrfUri` selects the PCF through it, otherwise through its own NRF. -/
@[req "REQ-29502-6.1.6.2.2-113"]
def nrfForPcfSelection (received : Option String) (configured : String) : String :=
  received.getD configured

@[req "REQ-29502-6.1.6.2.2-114"]
def supportedFeatures : R := shall .supportedFeatures (.is .featureSupported)
  [.supportedFeatureSet]

@[req "REQ-29502-6.1.6.2.2-115" "REQ-29502-6.1.6.2.2-116"]
def anchorSmfFeatures : R :=
  shall .anchorSmfFeatures (.and (.is .establishmentProcedure)
    (.and (.or (.is .hrPduSession) (.is .ismfSession)) (.is .anchorFeaturesKnown)))
    [.anchorFeatureSet]

/-- Absent `anchorSmfFeatures` says nothing: a feature is unsupported only if the list is present
and does not contain it. -/
@[req "REQ-29502-6.1.6.2.2-117" "REQ-29502-6.1.6.2.2-120"]
def anchorLacksFeature (features : Option (List Nat)) (f : Nat) : Bool :=
  match features with
  | none => false
  | some l => !l.contains f

@[req "REQ-29502-6.1.6.2.2-118" "REQ-29502-6.1.6.2.2-119"]
def additionalAnchorSmfFeatures : R :=
  shall .additionalAnchorSmfFeatures (.and (.is .establishmentProcedure)
    (.and (.or (.has .additionalHsmfUri) (.has .additionalSmfUri))
      (.is .allAdditionalAnchorFeaturesKnown))) [.additionalFeatureSetsInOrder]

@[req "REQ-29502-6.1.6.2.2-121" "REQ-29502-6.1.6.2.2-122"]
def selMode : R :=
  shall .selMode (.is .selModeAvailable) [.selVerified, .selUeDnnNotVerified, .selNwDnnNotVerified]

/-- The DNN that `selMode` describes: the selected DNN when one is present. -/
@[req "REQ-29502-6.1.6.2.2-123"]
def selModeSubject (dnnIe selectedIe : Option String) : Option String :=
  selectedIe.orElse fun _ => dnnIe

@[req "REQ-29502-6.1.6.2.2-124"]
def backupAmfInfo : R :=
  shall .backupAmfInfo (.and (.is .consumerIsAmf) (.is .amfBackupWithoutUdsfCase)) [.backupInfo]

@[req "REQ-29502-6.1.6.2.2-125"]
def traceData : R := shall .traceData (.is .traceRequired) [.traceActivation]

@[req "REQ-29502-6.1.6.2.2-126"]
def udmGroupId : R := permitted .udmGroupId .always [.udmGroup]

@[req "REQ-29502-6.1.6.2.2-127"]
def routingIndicator : R := permitted .routingIndicator .always [.routingId]

@[req "REQ-29502-6.1.6.2.2-128"]
def hNwPubKeyId : R := permitted .hNwPubKeyId .always [.hnPublicKeyId]

@[req "REQ-29502-6.1.6.2.2-129" "REQ-29502-6.1.6.2.2-131"]
def epsInterworkingInd : R :=
  shall .epsInterworkingInd
    (.and (.is .establishmentProcedure)
      (.and (.is .pgwSmfSelectedAtEstablishment) (.is .epsInterworkingPossible)))
    [.interworkingPossible] (.is .epsInterworkingPossible)

@[req "REQ-29502-6.1.6.2.2-130" "REQ-29502-6.1.6.2.2-132"]
def epsInterworkingIndNone : R :=
  permitted .epsInterworkingInd (.and (.is .pgwSmfSelectedAtEstablishment)
    (.not (.is .epsInterworkingPossible))) [.interworkingNone, .interworkingPossible]

/-- Without the IE the SMF assumes "NONE", or takes the decision that its subscription data give. -/
@[req "REQ-29502-6.1.6.2.2-133"]
def assumedInterworking (decideFromSubscription : Bool)
  (received subscriptionDecision : Option Bool) :
    Bool :=
  (received.orElse fun _ => if decideFromSubscription then subscriptionDecision else none).getD
    false

@[req "REQ-29502-6.1.6.2.2-134" "REQ-29502-6.1.6.2.2-135"]
def indirectForwardingFlag : R :=
  shall .indirectForwardingFlag (.is .n26HandoverEpsTo5gs) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-136" "REQ-29502-6.1.6.2.2-137"]
def directForwardingFlag : R :=
  shall .directForwardingFlag (.is .n26HandoverEpsTo5gs) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-138" "REQ-29502-6.1.6.2.2-139"]
def targetId : R :=
  shall .targetId (.and (.is .n26OrIsmfHandover) (.has .hoState)) [.targetRanNodeAndTai]

@[req "REQ-29502-6.1.6.2.2-140" "REQ-29502-6.1.6.2.2-141"]
def epsBearerCtxStatus : R :=
  shall .epsBearerCtxStatus (.and (.is .epsIdleN26) (.is .epsIdleUeStatusReceived))
    [.epsBearerStatusFromUe]

@[req "REQ-29502-6.1.6.2.2-142" "REQ-29502-6.1.6.2.2-143"]
def cpCiotEnabled : R := shall .cpCiotEnabled (.is .ciotSupportedAndEnabled) [.yes]
  (.is .ciotSupportedAndEnabled)

@[req "REQ-29502-6.1.6.2.2-144" "REQ-29502-6.1.6.2.2-145" "REQ-29502-6.1.6.2.2-146"]
def cpOnlyInd : R := shall .cpOnlyInd (.is .cpOnly) [.yes] (.is .cpOnly)

@[req "REQ-29502-6.1.6.2.2-147" "REQ-29502-6.1.6.2.2-148"]
def invokeNef : R := shall .invokeNef (.is .cpCiotAndNef) [.yes] (.is .cpCiotAndNef)

/-- The three indications above default to false when absent. -/
@[req "REQ-29502-6.1.6.2.2-143" "REQ-29502-6.1.6.2.2-146" "REQ-29502-6.1.6.2.2-148"]
def indicationDefault (v : Option Bool) : Bool := v.getD false

@[req "REQ-29502-6.1.6.2.2-149" "REQ-29502-6.1.6.2.2-150"]
def maRequestInd : R := shall .maRequestInd (.is .maRequested) [.yes] (.is .maRequested)

@[req "REQ-29502-6.1.6.2.2-151" "REQ-29502-6.1.6.2.2-152"]
def maNwUpgradeInd : R := shallNot .maNwUpgradeInd (.not (.is .maUpgradeAllowed))

@[req "REQ-29502-6.1.6.2.2-153"]
def maNwUpgradeExcluded : R := shallNot .maNwUpgradeInd (.is .maRequested)

@[req "REQ-29502-6.1.6.2.2-154" "REQ-29502-6.1.6.2.2-155"]
def n3gPathSwitchSupportInd : R :=
  shall .n3gPathSwitchSupportInd (.is .n3gPathSwitchConditions) [.yes]
    (.is .n3gPathSwitchConditions)

@[req "REQ-29502-6.1.6.2.2-156"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2SmInfoForIsmf) [.n2BinaryData]

@[req "REQ-29502-6.1.6.2.2-157" "REQ-29502-6.1.6.2.2-158"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) [.ngapIeType]

@[req "REQ-29502-6.1.6.2.2-159" "REQ-29502-6.1.6.2.2-160"]
def n2SmInfoExt1 : R := shall .n2SmInfoExt1 (.is .moreThanOneN2SmInfo) [.n2BinaryData]

@[req "REQ-29502-6.1.6.2.2-161" "REQ-29502-6.1.6.2.2-162"]
def n2SmInfoTypeExt1 : R := shall .n2SmInfoTypeExt1 (.has .n2SmInfoExt1) [.ngapIeType]

@[req "REQ-29502-6.1.6.2.2-163" "REQ-29502-6.1.6.2.2-164" "REQ-29502-6.1.6.2.2-165"]
def smContextRef : R :=
  shall .smContextRef (.or (.is .ismfOrVsmfInsertionAvailable) (.is .ismfOrVsmfChangeOrRemoval))
    [.smContextAbsoluteUri]

@[req "REQ-29502-6.1.6.2.2-166" "REQ-29502-6.1.6.2.2-167"
  "REQ-29502-6.1.6.2.2-168" "REQ-29502-6.1.6.2.2-169"]
def smContextSmfPlmnId : R :=
  shall .smContextSmfPlmnId (.and (.is .interPlmnMobility) (.has .smContextRef))
    [.smContextPlmnIdWithNid]

@[req "REQ-29502-6.1.6.2.2-170" "REQ-29502-6.1.6.2.2-171"]
def smContextSmfId : R :=
  permitted .smContextSmfId (.has .smContextRef) [.smContextSmfInstanceId]

@[req "REQ-29502-6.1.6.2.2-172" "REQ-29502-6.1.6.2.2-173"]
def smContextSmfSetId : R :=
  shall .smContextSmfSetId (.is .smContextSmfSetIdAvailable) [.nfSetId]

@[req "REQ-29502-6.1.6.2.2-174" "REQ-29502-6.1.6.2.2-175"]
def smContextSmfServiceSetId : R :=
  shall .smContextSmfServiceSetId (.is .smContextSmfServiceSetIdAvailable) [.nfServiceSetId]

@[req "REQ-29502-6.1.6.2.2-176" "REQ-29502-6.1.6.2.2-177"]
def smContextSmfBinding : R :=
  shall .smContextSmfBinding (.is .smContextSmfBindingAvailable) [.sbiBindingLevel]

@[req "REQ-29502-6.1.6.2.2-178"]
def upCnxState : R := shall .upCnxState (.is .activationCase) [.activatingRequested]
  (.is .activationCase)

@[req "REQ-29502-6.1.6.2.2-179"]
def smallDataRateStatus : R :=
  shall .smallDataRateStatus (.is .smallDataRateStatusAvailable) [.smallDataRate]

@[req "REQ-29502-6.1.6.2.2-180"]
def apnRateStatus : R := shall .apnRateStatus (.is .apnRateStatusAvailable) [.apnRate]

@[req "REQ-29502-6.1.6.2.2-181" "REQ-29502-6.1.6.2.2-182"
  "REQ-29502-6.1.6.2.2-183" "REQ-29502-6.1.6.2.2-184"]
def extendedNasSmTimerInd : R :=
  shall .extendedNasSmTimerInd (.is .ceModeBNotRestricted) [.yes] (.is .ceModeBNotRestricted)

@[req "REQ-29502-6.1.6.2.2-185" "REQ-29502-6.1.6.2.2-186"]
def dlDataWaitingInd : R :=
  shall .dlDataWaitingInd (.is .epsIdleN26DataForwardingFromMme) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-187"]
def ddnFailureSubs : R := shall .ddnFailureSubs (.is .udmSubscribedDdnFailure)

@[req "REQ-29502-6.1.6.2.2-188" "REQ-29502-6.1.6.2.2-189"]
def smfTransferInd : R :=
  shall .smfTransferInd (.is .smfContextTransfer) [.yes] (.is .smfContextTransfer)

/-- `smfTransferInd` present with the value true. -/
def transferTrue : Cond A F := .and (.has .smfTransferInd) (.is .smfContextTransfer)

@[req "REQ-29502-6.1.6.2.2-190" "REQ-29502-6.1.6.2.2-191"]
def oldSmfId : R := shall .oldSmfId transferTrue [.newOrExistingSmfId]

@[req "REQ-29502-6.1.6.2.2-192" "REQ-29502-6.1.6.2.2-193"]
def oldSmContextRefTransfer : R :=
  shall .oldSmContextRef transferTrue [.smContextAbsoluteUri, .smContextInOldSmfUri]

@[req "REQ-29502-6.1.6.2.2-194" "REQ-29502-6.1.6.2.2-195" "REQ-29502-6.1.6.2.2-196"]
def oldSmContextRefAfCoordination : R :=
  shall .oldSmContextRef (.and (.not transferTrue) (.is .afCoordinationUnchangedReceived))
    [.smContextInOldSmfUri] (.not transferTrue)

@[req "REQ-29502-6.1.6.2.2-197" "REQ-29502-6.1.6.2.2-198" "REQ-29502-6.1.6.2.2-199"]
def wAgfInfo : R := shall .wAgfInfo (.is .wAgfReceived) [.wAgfN3]

@[req "REQ-29502-6.1.6.2.2-200" "REQ-29502-6.1.6.2.2-201" "REQ-29502-6.1.6.2.2-202"]
def tngfInfo : R := shall .tngfInfo (.is .tngfReceived) [.tngfN3]

@[req "REQ-29502-6.1.6.2.2-203" "REQ-29502-6.1.6.2.2-204" "REQ-29502-6.1.6.2.2-205"]
def twifInfo : R := shall .twifInfo (.is .twifReceived) [.twifN3]

@[req "REQ-29502-6.1.6.2.2-206" "REQ-29502-6.1.6.2.2-207"]
def ranUnchangedInd : R := shall .ranUnchangedInd (.is .ngRanUnchanged) [.yes]
  (.is .ngRanUnchanged)

@[req "REQ-29502-6.1.6.2.2-208" "REQ-29502-6.1.6.2.2-209"]
def samePcfSelectionInd : R :=
  shall .samePcfSelectionInd (.is .pcfSelectionSamePcfRequired) [.yes]
    (.is .pcfSelectionSamePcfRequired)

@[req "REQ-29502-6.1.6.2.2-210" "REQ-29502-6.1.6.2.2-211" "REQ-29502-6.1.6.2.2-212"]
def targetDnai : R := shall .targetDnai (.is .targetDnaiReceived) [.targetDnaiValue]

@[req "REQ-29502-6.1.6.2.2-213" "REQ-29502-6.1.6.2.2-214"]
def nrfManagementUri : R :=
  shall .nrfManagementUri (.is .nrfManagementUriReturned) [.nrfManagementApiUri]

@[req "REQ-29502-6.1.6.2.2-215" "REQ-29502-6.1.6.2.2-216"]
def nrfDiscoveryUri : R :=
  shall .nrfDiscoveryUri (.is .nrfDiscoveryUriReturned) [.nrfDiscoveryApiUri]

@[req "REQ-29502-6.1.6.2.2-217" "REQ-29502-6.1.6.2.2-218"]
def nrfAccessTokenUri : R :=
  shall .nrfAccessTokenUri (.is .nrfAccessTokenUriReturned) [.nrfTokenApiUri]

@[req "REQ-29502-6.1.6.2.2-219" "REQ-29502-6.1.6.2.2-220"
  "REQ-29502-6.1.6.2.2-221" "REQ-29502-6.1.6.2.2-222"]
def nrfOauth2Required : R :=
  should .nrfOauth2Required (.and (.or (.has .nrfUri) (.or (.has .nrfManagementUri)
    (.has .nrfDiscoveryUri))) (.is .nrfInfoAvailable)) [.nrfOauth2Map]

@[req "REQ-29502-6.1.6.2.2-223" "REQ-29502-6.1.6.2.2-224"]
def smfBindingInfo : R :=
  shall .smfBindingInfo (.is .smfBindingInfoAvailable) [.bindingHeaderValue]

@[req "REQ-29502-6.1.6.2.2-225" "REQ-29502-6.1.6.2.2-226"]
def pvsInfo : R := shall .pvsInfo (.is .pvsInfoReceived) [.pvsServers]

@[req "REQ-29502-6.1.6.2.2-227"]
def onboardingInd : R := shall .onboardingInd (.is .onboardingRegistered) [.yes]
  (.is .onboardingRegistered)

@[req "REQ-29502-6.1.6.2.2-228" "REQ-29502-6.1.6.2.2-229" "REQ-29502-6.1.6.2.2-230"]
def oldPduSessionRef : R :=
  shall .oldPduSessionRef (.is .oldPduSessionRefReceived) [.oldPduSessionUri]

@[req "REQ-29502-6.1.6.2.2-231" "REQ-29502-6.1.6.2.2-232"]
def smPolicyNotifyInd : R := permitted .smPolicyNotifyInd .always [.yes, .no]

/-- Absent `smPolicyNotifyInd` means the events are not required. -/
@[req "REQ-29502-6.1.6.2.2-232"]
def smPolicyEventsRequired (v : Option Bool) : Bool := v.getD false

@[req "REQ-29502-6.1.6.2.2-233" "REQ-29502-6.1.6.2.2-234"]
def pcfUeCallbackInfo : R :=
  shall .pcfUeCallbackInfo (.and (.has .smPolicyNotifyInd) (.is .smPolicyNotifyTrue))
    [.pcfUeCallback]

/-- The fact `smPolicyNotifyTrue` is the value of `smPolicyNotifyInd`. -/
def smPolicyNotifyValue : List R :=
  [holds .smPolicyNotifyInd [.yes] (.is .smPolicyNotifyTrue),
    holds .smPolicyNotifyInd [.no] (.not (.is .smPolicyNotifyTrue))]

@[req "REQ-29502-6.1.6.2.2-235" "REQ-29502-6.1.6.2.2-236"]
def satelliteBackhaulCat : R :=
  permitted .satelliteBackhaulCat (.and (.is .fiveGsatSupported) (.is .satelliteBackhaulPresent))
    [.backhaulCategory]

@[req "REQ-29502-6.1.6.2.2-237" "REQ-29502-6.1.6.2.2-238" "REQ-29502-6.1.6.2.2-239"]
def upipSupported : R :=
  shall .upipSupported (.and (.is .establishmentProcedure) (.is .upipEpsSupported)) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-240" "REQ-29502-6.1.6.2.2-241"]
def disasterRoamingInd : R := permitted .disasterRoamingInd (.is .disasterRoaming) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-242"]
def anchorSmfOauth2Required : R := permitted .anchorSmfOauth2Required .always [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-243" "REQ-29502-6.1.6.2.2-244" "REQ-29502-6.1.6.2.2-245"]
def smContextSmfOauth2Required : R :=
  permitted .smContextSmfOauth2Required (.is .ismfOrVsmfChangeOrRemoval) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-246" "REQ-29502-6.1.6.2.2-247"]
def geoSatelliteId : R :=
  permitted .geoSatelliteId (.is .establishmentProcedure) [.geoSatellite]

@[req "REQ-29502-6.1.6.2.2-248" "REQ-29502-6.1.6.2.2-249"]
def servingSatelliteId : R :=
  permitted .servingSatelliteId (.is .establishmentProcedure) [.servingSatellite]

@[req "REQ-29502-6.1.6.2.2-250" "REQ-29502-6.1.6.2.2-251"]
def hrsboAllowedInd : R := permitted .hrsboAllowedInd (.is .hrRoaming) [.yes, .no]

/-- Absent `hrsboAllowedInd` means that session breakout in the VPLMN is not allowed. -/
@[req "REQ-29502-6.1.6.2.2-251"]
def hrsboAllowed (v : Option Bool) : Bool := v.getD false

@[req "REQ-29502-6.1.6.2.2-252" "REQ-29502-6.1.6.2.2-253"]
def estabRejectionInd : R := permitted .estabRejectionInd (.is .rejectionDetermined) [.yes]

@[req "REQ-29502-6.1.6.2.2-254" "REQ-29502-6.1.6.2.2-255"]
def estabRejectionCause : R :=
  shall .estabRejectionCause (.has .estabRejectionInd) [.rejectionCause]

@[req "REQ-29502-6.1.6.2.2-256" "REQ-29502-6.1.6.2.2-257"]
def sliceAreaRestrictInd : R :=
  shall .sliceAreaRestrictInd (.is .sliceAreaRestricted) [.yes]

@[req "REQ-29502-6.1.6.2.2-258" "REQ-29502-6.1.6.2.2-259"]
def qosMonitoringPdSupported : R :=
  shall .qosMonitoringPdSupported (.and (.is .qmeSupported) (.is .pdInfoAvailable))
    [.monitoringSupported, .monitoringNotSupported]

@[req "REQ-29502-6.1.6.2.2-260" "REQ-29502-6.1.6.2.2-261"]
def qosMonitoringPdMethods : R :=
  should .qosMonitoringPdMethods (.and (.has .qosMonitoringPdSupported) (.is
    .pdMonitoringSupported))
    [.pdMonitoringMethods]

/-- The fact `pdMonitoringSupported` is the value SUPPORTED of `qosMonitoringPdSupported`. -/
def pdSupportedValue : List R :=
  [holds .qosMonitoringPdSupported [.monitoringSupported] (.is .pdMonitoringSupported),
    holds .qosMonitoringPdSupported [.monitoringNotSupported] (.not (.is .pdMonitoringSupported))]

@[req "REQ-29502-6.1.6.2.2-262" "REQ-29502-6.1.6.2.2-263"]
def qosMonitoringCongestionSupported : R :=
  shall .qosMonitoringCongestionSupported (.and (.is .qmeSupported)
    (.and (.is .smfSupportsEmeci) (.is .congestionInfoAvailable))) [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-264" "REQ-29502-6.1.6.2.2-265"]
def availBitRateMonSupported : R :=
  shall .availBitRateMonSupported (.and (.is .avabitSupported) (.is .bitRateInfoAvailable))
    [.yes, .no]

@[req "REQ-29502-6.1.6.2.2-266" "REQ-29502-6.1.6.2.2-267"]
def ueLevelMeasConfig : R :=
  shall .ueLevelMeasConfig (.is .ueLevelMeasTask) [.measurementConfig]

@[req "REQ-29502-6.1.6.2.2-268" "REQ-29502-6.1.6.2.2-269" "REQ-29502-6.1.6.2.2-270"]
def pgwChangeInd : R :=
  shall .pgwChangeInd (.is .pdnRestorationAtAlternativePgw) [.yes]

@[req "REQ-29502-6.1.6.2.2-271" "REQ-29502-6.1.6.2.2-272"]
def localOffloadingMgtAllowedInd : R :=
  shall .localOffloadingMgtAllowedInd (.is .localOffloadingAllowed) [.yes]

@[req "REQ-29502-6.1.6.2.2-273" "REQ-29502-6.1.6.2.2-274"]
def priorityUserInd : R :=
  shall .priorityUserInd (.is .priorityUserAtHrEstablishment) [.yes]

/-- In shared networks the Primary PLMN ID goes in ECGI or NCGI and the Core Network Operator PLMN
  ID
in the TAI and the serving network, when AMF and SMF are of the same PLMN. -/
@[req "REQ-29502-6.1.6.2.2-275" "REQ-29502-6.1.6.2.2-276"]
def sharedNetworkPlmns (samePlmn : Bool) (primary operator : String) : Option (String × String) :=
  if samePlmn then some (primary, operator) else none

/-- What the V-SMF or I-SMF puts in the discovery request for an alternative anchor SMF. -/
structure AlternativeDiscovery where
  /-- DNN query parameter. -/
  dnn : Option String
  /-- `target-plmn-list` query parameter. -/
  targetPlmns : List String
  deriving DecidableEq, Repr

/-- The DNN is forwarded as a query parameter when an alternative anchor SMF is discovered; for a HR
session the target PLMN is the one of the SUPI. -/
@[req "REQ-29502-6.1.6.2.2-277" "REQ-29502-6.1.6.2.2-278"]
def alternativeSmfDiscovery (dnn supiPlmn : String) (homeRouted : Bool) : AlternativeDiscovery :=
  { dnn := some dnn, targetPlmns := if homeRouted then [supiPlmn] else [] }

/-- Each of these flags is true exactly in its case and false (the default) otherwise. -/
def flagDefaults : List R :=
  [(A.unauthenticatedSupi, F.supiInMessageUnauthenticated), (.cpCiotEnabled,
    .ciotSupportedAndEnabled),
    (.cpOnlyInd, .cpOnly), (.invokeNef, .cpCiotAndNef), (.maRequestInd, .maRequested),
    (.ranUnchangedInd, .ngRanUnchanged), (.samePcfSelectionInd, .pcfSelectionSamePcfRequired),
    (.n3gPathSwitchSupportInd, .n3gPathSwitchConditions),
    (.extendedNasSmTimerInd, .ceModeBNotRestricted), (.smfTransferInd, .smfContextTransfer),
    (.onboardingInd, .onboardingRegistered)].map fun p => holds p.1 [.no] (.not (.is p.2))

/-- All rules of the table. -/
def rules : List R :=
  [supi, unauthenticatedSupi, roamingUeInd, peiEmergency, peiAvailable, gpsi, pduSessionId, dnn,
    dnnFullHr, selectedDnn, selectedDnnFullHr, snssaiEstablishment, snssaiEpsIdle, snssaiVsmf,
    snssaiIsmf, snssaiIndirectSharing, altSnssai, hplmnSnssai, hplmnSnssaiSharing, altHplmnSnssai,
    servingNfId, guami, serviceName, servingNetwork, servingNetworkPlain, requestType,
    requestTypeNotMa, requestTypeValue, n1SmMsg, anType, additionalAnTypeValue, additionalAnType,
    ratType, presenceInLadn, perLadnDnnSnssaiInd, ueLocation, ueTimeZone, addUeLocation,
    smContextStatusUri, hSmfUriNoAcscr, hSmfUriAcscr, hSmfId, hSmfSetId, smfUriNoAcscr,
    smfUriAcscr, smfId, smfSetId, oldPduSessionId, pduSessionsActivateList, ueEpsPdnConnection,
    hoState, additionalHsmfUri, additionalHsmfId, additionalHsmfSetIdList, additionalSmfUri,
    additionalSmfId, additionalSmfSetIdList, pcfId, pcfGroupId, pcfSetId, nrfUri,
    supportedFeatures, anchorSmfFeatures, additionalAnchorSmfFeatures, selMode, backupAmfInfo,
    traceData, udmGroupId, routingIndicator, hNwPubKeyId, epsInterworkingInd,
    epsInterworkingIndNone, indirectForwardingFlag, directForwardingFlag, targetId,
    epsBearerCtxStatus, cpCiotEnabled, cpOnlyInd, invokeNef, maRequestInd, maNwUpgradeInd,
    maNwUpgradeExcluded, n3gPathSwitchSupportInd, n2SmInfo, n2SmInfoType, n2SmInfoExt1,
    n2SmInfoTypeExt1, smContextRef, smContextSmfPlmnId, smContextSmfId, smContextSmfSetId,
    smContextSmfServiceSetId, smContextSmfBinding, upCnxState, smallDataRateStatus, apnRateStatus,
    extendedNasSmTimerInd, dlDataWaitingInd, ddnFailureSubs, smfTransferInd, oldSmfId,
    oldSmContextRefTransfer, oldSmContextRefAfCoordination, wAgfInfo, tngfInfo, twifInfo,
    ranUnchangedInd, samePcfSelectionInd, targetDnai, nrfManagementUri, nrfDiscoveryUri,
    nrfAccessTokenUri, nrfOauth2Required, smfBindingInfo, pvsInfo, onboardingInd,
    oldPduSessionRef, smPolicyNotifyInd, pcfUeCallbackInfo, satelliteBackhaulCat, upipSupported,
    disasterRoamingInd, anchorSmfOauth2Required, smContextSmfOauth2Required, geoSatelliteId,
    servingSatelliteId, hrsboAllowedInd, estabRejectionInd, estabRejectionCause,
    sliceAreaRestrictInd, qosMonitoringPdSupported, qosMonitoringPdMethods,
    qosMonitoringCongestionSupported, availBitRateMonSupported, ueLevelMeasConfig, pgwChangeInd,
    localOffloadingMgtAllowedInd, priorityUserInd] ++ flagDefaults ++ smPolicyNotifyValue ++
    pdSupportedValue

/-- A minimal request of a non-roaming UE through an AMF is valid. -/
def basicRequest : Msg A V :=
  msg [(.supi, .subscriberSupi), (.pduSessionId, .pduSessionIdentity), (.dnn, .requestedDnn),
    (.sNssai, .requestedSnssaiServingPlmn), (.servingNfId, .servingNfIdentifier),
    (.guami, .amfGuami), (.n1SmMsg, .n1SmMessageBinary), (.anType, .accessType),
    (.servingNetwork, .servingNetworkPlmn), (.smContextStatusUri, .smContextStatusCallback),
    (.supportedFeatures, .supportedFeatureSet)]

#guard valid rules (ctx [.establishmentProcedure, .consumerIsAmf, .featureSupported]) basicRequest
-- Without the GUAMI the request of an AMF is rejected.
#guard !valid rules (ctx [.establishmentProcedure, .consumerIsAmf, .featureSupported])
  (fun a => if a = .guami then none else basicRequest a)
-- An MA-PDU establishment request must not carry `requestType`.
#guard !valid rules (ctx [.establishmentProcedure, .maPduEstablishment])
  (fun a => if a = .requestType then some .requestTypeNewOrExisting else basicRequest a)
#guard chooseAnchor false true false "h1" ["h2", "h3"] == "h2"
#guard chooseAnchor true false false "h1" ["h2"] == "h1"

/-- `requestType` is never both mandatory and forbidden when the single access condition excludes
MA-PDU establishment, as clause 6.1.6.2.2 words it. -/
theorem requestType_consistent (f : F → Bool) (m : Msg A V)
    (h : f .requestTypeReceivedSingleAccess = true → f .maPduEstablishment = false) :
    ¬(requestType.cond.eval f m = true ∧ requestTypeNotMa.cond.eval f m = true) := by
  simp only [requestType, requestTypeNotMa, shall, shallNot, Cond.eval, Bool.and_eq_true]
  rintro ⟨⟨h1, _⟩, h2⟩
  rw [h h1] at h2
  exact Bool.false_ne_true h2

end FiveGLean.TS29502.Data.SmContextCreate
