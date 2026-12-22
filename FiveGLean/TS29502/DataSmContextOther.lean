/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.6 to 6.1.6.2.8: release, retrieve and status notification

`SmContextReleaseData`, `SmContextRetrieveData` and `SmContextStatusNotification`.
-/

namespace FiveGLean.TS29502.Data.SmContextRelease

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextReleaseData`. -/
inductive A where
  | cause | ngApCause | fiveGMmCauseValue | ueLocation | ueTimeZone | addUeLocation
  | vsmfReleaseOnly | n2SmInfo | n2SmInfoType | ismfReleaseOnly
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | causeAvailable | ngapCauseAvailable | fiveGMmFailureRelease | ueLocationAvailable
  | ueTimeZoneAvailable | previousAnTypeNon3gpp | threeGppLocationAvailable | vsmfReleaseCase
  | n2FromAn | ismfReleaseCase
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.6-001" "REQ-29502-6.1.6.2.6-002"]
def cause : R := shall .cause (.is .causeAvailable) ["NF service consumer cause"]

@[req "REQ-29502-6.1.6.2.6-003" "REQ-29502-6.1.6.2.6-004"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseAvailable) ["NGAP cause"]

@[req "REQ-29502-6.1.6.2.6-005" "REQ-29502-6.1.6.2.6-006"]
def fiveGMmCauseValue : R :=
  shall .fiveGMmCauseValue (.is .fiveGMmFailureRelease) ["5GMM cause received from the UE"]

@[req "REQ-29502-6.1.6.2.6-007" "REQ-29502-6.1.6.2.6-008"]
def ueLocation : R := shall .ueLocation (.is .ueLocationAvailable) ["UE location information"]

@[req "REQ-29502-6.1.6.2.6-009" "REQ-29502-6.1.6.2.6-010"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneAvailable) ["UE time zone"]

@[req "REQ-29502-6.1.6.2.6-011" "REQ-29502-6.1.6.2.6-012"]
def addUeLocation : R :=
  permitted .addUeLocation
    (.and (.is .previousAnTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.6-013" "REQ-29502-6.1.6.2.6-014"]
def vsmfReleaseOnly : R := shall .vsmfReleaseOnly (.is .vsmfReleaseCase) ["true"]
  (.is .vsmfReleaseCase)

@[req "REQ-29502-6.1.6.2.6-015" "REQ-29502-6.1.6.2.6-016"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2FromAn) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.6-017" "REQ-29502-6.1.6.2.6-018"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.6-019" "REQ-29502-6.1.6.2.6-020"]
def ismfReleaseOnly : R := shall .ismfReleaseOnly (.is .ismfReleaseCase) ["true"]
  (.is .ismfReleaseCase)

/-- The PLMN identities of the ECGI or NCGI and of the TAI and serving network in shared networks,
when AMF and SMF are of the same PLMN. -/
@[req "REQ-29502-6.1.6.2.6-021" "REQ-29502-6.1.6.2.6-022"]
def sharedNetworkPlmns (samePlmn : Bool) (primary operator : String) : Option (String × String) :=
  if samePlmn then some (primary, operator) else none

/-- All rules of the table. -/
def rules : List R :=
  [cause, ngApCause, fiveGMmCauseValue, ueLocation, ueTimeZone, addUeLocation, vsmfReleaseOnly,
    n2SmInfo, n2SmInfoType, ismfReleaseOnly,
    holds .vsmfReleaseOnly ["false"] (.not (.is .vsmfReleaseCase)),
    holds .ismfReleaseOnly ["false"] (.not (.is .ismfReleaseCase))]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.vsmfReleaseCase]) (msg [(.vsmfReleaseOnly, "false")])
#guard sharedNetworkPlmns false "p" "o" == none

end FiveGLean.TS29502.Data.SmContextRelease

namespace FiveGLean.TS29502.Data.SmContextRetrieve

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextRetrieveData`. -/
inductive A where
  | targetMmeCap | smContextType | servingNetwork | notToTransferEbiList | ranUnchangedInd
  | hrsboSupportInd | ismfLomSupportInd | storedOffloadIds
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | targetMmeCapAvailable | completeContextRequested | afCoordinationRetrieval
  | newVsmfInterPlmnSupport | ismfInsertion | epsPdnRetrieval | bearersNotToTransfer
  | anTunnelRequired | newVsmfSupportsHrsbo | newIsmfSupportsLom | offloadIdsKnown
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.7-001" "REQ-29502-6.1.6.2.7-002"]
def targetMmeCap : R := shall .targetMmeCap (.is .targetMmeCapAvailable) ["target MME capabilities"]

@[req "REQ-29502-6.1.6.2.7-003" "REQ-29502-6.1.6.2.7-004"]
def smContextType : R :=
  shall .smContextType
    (.or (.is .completeContextRequested) (.is .afCoordinationRetrieval))
    ["SM_CONTEXT", "AF_COORDINATION_INFO"]

@[req "REQ-29502-6.1.6.2.7-005" "REQ-29502-6.1.6.2.7-006" "REQ-29502-6.1.6.2.7-007"]
def servingNetwork : R :=
  shall .servingNetwork (.or (.is .newVsmfInterPlmnSupport) (.is .ismfInsertion))
    ["serving PLMN ID of the new V-SMF or I-SMF"]

@[req "REQ-29502-6.1.6.2.7-008" "REQ-29502-6.1.6.2.7-009"]
def notToTransferEbiList : R :=
  shall .notToTransferEbiList (.and (.is .epsPdnRetrieval) (.is .bearersNotToTransfer))
    ["EBIs not to be transferred"]

@[req "REQ-29502-6.1.6.2.7-010" "REQ-29502-6.1.6.2.7-011"]
def ranUnchangedInd : R := shall .ranUnchangedInd (.is .anTunnelRequired) ["true", "false"]

@[req "REQ-29502-6.1.6.2.7-012" "REQ-29502-6.1.6.2.7-013"]
def hrsboSupportInd : R := shall .hrsboSupportInd (.is .newVsmfSupportsHrsbo) ["true", "false"]

@[req "REQ-29502-6.1.6.2.7-014" "REQ-29502-6.1.6.2.7-015"]
def ismfLomSupportInd : R := shall .ismfLomSupportInd (.is .newIsmfSupportsLom) ["true", "false"]

@[req "REQ-29502-6.1.6.2.7-016" "REQ-29502-6.1.6.2.7-017"]
def storedOffloadIds : R :=
  shall .storedOffloadIds (.is .offloadIdsKnown) ["offload identifiers known by the target"]

/-- All rules of the table. -/
def rules : List R :=
  [targetMmeCap, smContextType, servingNetwork, notToTransferEbiList, ranUnchangedInd,
    hrsboSupportInd, ismfLomSupportInd, storedOffloadIds]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.ismfInsertion]) (msg [])

end FiveGLean.TS29502.Data.SmContextRetrieve

namespace FiveGLean.TS29502.Data.SmContextStatus

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextStatusNotification`. -/
inductive A where
  | statusInfo | smallDataRateStatus | apnRateStatus | ddnFailureStatus
  | notifyCorrelationIdsForddnFailure | newIntermediateSmfId | newSmfId | newSmfSetId | oldSmfId
  | oldSmContextRef | altAnchorSmfUri | altAnchorSmfId | targetDnaiInfo | oldPduSessionRef
  | interPlmnApiRoot | targetDnai | oldGuami
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ciotConsumerAndSmallDataStatus | ciotConsumerAndApnStatus | ddnFailureToReport
  | ismfOrVsmfSession
  | statusUpdated | statusTransferred | statusUnchanged | statusAltAnchorSmf
  | causeChangedIntermediateSmf | causeChangedAnchorSmf | ssc3RuntimeCoordination
  | ssc23ReestablishmentOrDnai | interPlmnInfoChanged | updatedInterPlmnCause
  | dnaiFromHsmf | amfPlannedRemoval
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.8-001"]
def statusInfo : R := shall .statusInfo .always ["status of the SM context"]

@[req "REQ-29502-6.1.6.2.8-002" "REQ-29502-6.1.6.2.8-003"]
def smallDataRateStatus : R :=
  shall .smallDataRateStatus (.is .ciotConsumerAndSmallDataStatus) ["small data rate status"]

@[req "REQ-29502-6.1.6.2.8-004" "REQ-29502-6.1.6.2.8-005"]
def apnRateStatus : R :=
  shall .apnRateStatus (.is .ciotConsumerAndApnStatus) ["APN rate control status"]

@[req "REQ-29502-6.1.6.2.8-006" "REQ-29502-6.1.6.2.8-007"]
def ddnFailureStatus : R := shall .ddnFailureStatus (.is .ddnFailureToReport) ["true"]
  (.is .ddnFailureToReport)

@[req "REQ-29502-6.1.6.2.8-008" "REQ-29502-6.1.6.2.8-009"]
def notifyCorrelationIds : R :=
  shall .notifyCorrelationIdsForddnFailure (.is .ddnFailureToReport)
    ["correlation IDs of the failed subscriptions"]

@[req "REQ-29502-6.1.6.2.8-010" "REQ-29502-6.1.6.2.8-011"]
def newIntermediateSmfId : R :=
  permitted .newIntermediateSmfId (.and (.is .ismfOrVsmfSession)
    (.and (.is .statusUpdated) (.is .causeChangedIntermediateSmf)))
    ["new intermediate SMF instance ID"]

@[req "REQ-29502-6.1.6.2.8-012" "REQ-29502-6.1.6.2.8-013"]
def newSmfId : R := permitted .newSmfId (.is .statusTransferred)

/-- On a transfer the new identifier is the one of the new I-SMF, V-SMF or SMF. -/
def newSmfIdTransferredValue : R :=
  holds .newSmfId ["new I-SMF, V-SMF or SMF instance ID"] (.is .statusTransferred)

/-- NOTE 1 of the table: on a transfer at least one of `newSmfId` and `newSmfSetId` is included. -/
def newSmfOnTransfer : R :=
  shall .newSmfId (.and (.is .statusTransferred) (.not (.has .newSmfSetId)))

@[req "REQ-29502-6.1.6.2.8-014" "REQ-29502-6.1.6.2.8-015"]
def newSmfIdAnchor : R :=
  permitted .newSmfId (.and (.is .statusUpdated) (.is .causeChangedAnchorSmf))

/-- When the anchor SMF changed within a set, the identifier is the one of the new (H-)SMF. -/
def newSmfIdAnchorValue : R :=
  holds .newSmfId ["new H-SMF or SMF instance ID"]
    (.and (.is .statusUpdated) (.is .causeChangedAnchorSmf))

@[req "REQ-29502-6.1.6.2.8-016" "REQ-29502-6.1.6.2.8-017"]
def newSmfSetId : R := permitted .newSmfSetId (.is .statusTransferred) ["new SMF set ID"]

@[req "REQ-29502-6.1.6.2.8-018" "REQ-29502-6.1.6.2.8-019"]
def oldSmfId : R := shall .oldSmfId (.is .statusTransferred) ["old SMF instance ID"]

@[req "REQ-29502-6.1.6.2.8-020" "REQ-29502-6.1.6.2.8-021"]
def oldSmContextRef : R :=
  permitted .oldSmContextRef (.is .statusTransferred) ["URI of the SM context in the old SMF"]

@[req "REQ-29502-6.1.6.2.8-022" "REQ-29502-6.1.6.2.8-023"]
def oldSmContextRefAfCoordination : R :=
  permitted .oldSmContextRef (.and (.is .statusUnchanged) (.is .ssc3RuntimeCoordination))
    ["URI of the SM context in the old SMF"]

@[req "REQ-29502-6.1.6.2.8-024" "REQ-29502-6.1.6.2.8-025"]
def altAnchorSmfUri : R :=
  shall .altAnchorSmfUri (.is .statusAltAnchorSmf) ["API URI of the alternative (H-)SMF"]

@[req "REQ-29502-6.1.6.2.8-026" "REQ-29502-6.1.6.2.8-027"]
def altAnchorSmfId : R :=
  permitted .altAnchorSmfId (.is .statusAltAnchorSmf) ["alternative (H-)SMF instance ID"]

@[req "REQ-29502-6.1.6.2.8-028" "REQ-29502-6.1.6.2.8-029"]
def targetDnaiInfo : R :=
  shall .targetDnaiInfo (.is .ssc23ReestablishmentOrDnai) ["target DNAI information"]

@[req "REQ-29502-6.1.6.2.8-030" "REQ-29502-6.1.6.2.8-031" "REQ-29502-6.1.6.2.8-032"]
def oldPduSessionRef : R :=
  shall .oldPduSessionRef (.and (.is .statusUnchanged) (.is .ssc3RuntimeCoordination))
    ["absolute URI of the PDU session in the old SMF"]

@[req "REQ-29502-6.1.6.2.8-033" "REQ-29502-6.1.6.2.8-034"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.and (.is .interPlmnInfoChanged)
    (.and (.is .statusUpdated) (.is .updatedInterPlmnCause))) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.8-035" "REQ-29502-6.1.6.2.8-036"]
def targetDnai : R := shall .targetDnai (.is .dnaiFromHsmf) ["target DNAI"]

@[req "REQ-29502-6.1.6.2.8-037"]
def oldGuami : R := should .oldGuami (.is .amfPlannedRemoval) ["GUAMI of the unavailable AMF"]

/-- When no H-SMF of the set can serve a Create request, the SCP should answer with
`3gpp-Sbi-Response-Info: no-retry=true`, so that the V-SMF does not try another instance of the
set. -/
@[req "REQ-29502-6.1.6.2.8-038"]
def noRetryResponseInfo (someInstanceCanServe : Bool) : Option (String × String) :=
  if someInstanceCanServe then none else some ("3gpp-Sbi-Response-Info", "no-retry=true")

/-- All rules of the table. -/
def rules : List R :=
  [statusInfo, smallDataRateStatus, apnRateStatus, ddnFailureStatus, notifyCorrelationIds,
    newIntermediateSmfId, newSmfId, newSmfIdTransferredValue, newSmfOnTransfer, newSmfIdAnchor,
    newSmfIdAnchorValue, newSmfSetId, oldSmfId, oldSmContextRef,
    oldSmContextRefAfCoordination, altAnchorSmfUri, altAnchorSmfId, targetDnaiInfo,
    oldPduSessionRef, interPlmnApiRoot, targetDnai, oldGuami]

#guard valid rules (ctx []) (msg [(.statusInfo, "status of the SM context")])
#guard !valid rules (ctx []) (msg [])
#guard (noRetryResponseInfo false).isSome

end FiveGLean.TS29502.Data.SmContextStatus
