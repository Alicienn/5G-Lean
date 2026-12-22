/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.3 and 6.1.6.2.5: replies to Create and Update SM Context

`SmContextCreatedData` and `SmContextUpdatedData`.
-/

namespace FiveGLean.TS29502.Data.SmContextCreated

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextCreatedData`. -/
inductive A where
  | hSmfUri | hSmfInstanceId | smfUri | smfInstanceId | pduSessionId | sNssai | additionalSnssai
  | upCnxState | n2SmInfo | n2SmInfoType | allocatedEbiList | hoState | gpsi
  | smfServiceInstanceId | supportedFeatures | selectedSmfId | selectedOldSmfId | interPlmnApiRoot
  | udmGroupId | pcfGroupId | pduSessionPrio
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | hrRoaming | vsmfUsedAlternativeSmf | vsmfReselectedHsmf | ismfSession | ismfUsedAlternativeSmf
  | ismfReselectedSmf | epsMobilityN26 | homeSnssaiRequired | n26LboRoaming
  | upActivationRequested | n2InfoForAn | amfInterSystemMobility | epsHandoverPreparationRequested
  | gpsiKnownNotProvided | featureSupported | newSmfSelected | otherOldSmfSelected
  | interPlmnMobilityPossible | n26Handover | priorityAssigned
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.3-001" "REQ-29502-6.1.6.2.3-002" "REQ-29502-6.1.6.2.3-003"]
def hSmfUri : R :=
  shall .hSmfUri (.and (.is .hrRoaming) (.is .vsmfUsedAlternativeSmf)) ["API URI of the H-SMF"]

@[req "REQ-29502-6.1.6.2.3-004" "REQ-29502-6.1.6.2.3-005"]
def hSmfInstanceId : R :=
  shall .hSmfInstanceId (.and (.is .hrRoaming) (.is .vsmfReselectedHsmf))
    ["identifier of the reselected H-SMF"]

@[req "REQ-29502-6.1.6.2.3-006" "REQ-29502-6.1.6.2.3-007" "REQ-29502-6.1.6.2.3-008"]
def smfUri : R :=
  shall .smfUri (.and (.is .ismfSession) (.is .ismfUsedAlternativeSmf)) ["API URI of the SMF"]

@[req "REQ-29502-6.1.6.2.3-009" "REQ-29502-6.1.6.2.3-010"]
def smfInstanceId : R :=
  shall .smfInstanceId (.and (.is .ismfSession) (.is .ismfReselectedSmf))
    ["identifier of the reselected anchor SMF"]

@[req "REQ-29502-6.1.6.2.3-011" "REQ-29502-6.1.6.2.3-012"]
def pduSessionId : R := shall .pduSessionId (.is .epsMobilityN26) ["PDU session ID"]

@[req "REQ-29502-6.1.6.2.3-013" "REQ-29502-6.1.6.2.3-014" "REQ-29502-6.1.6.2.3-015"]
def sNssai : R :=
  shall .sNssai (.is .epsMobilityN26) ["S-NSSAI of the PDU session", "S-NSSAI for home PLMN"]

@[req "REQ-29502-6.1.6.2.3-015"]
def sNssaiHome : R := holds .sNssai ["S-NSSAI for home PLMN"] (.is .homeSnssaiRequired)

@[req "REQ-29502-6.1.6.2.3-016" "REQ-29502-6.1.6.2.3-017"]
def additionalSnssai : R :=
  shall .additionalSnssai (.and (.is .epsMobilityN26) (.is .n26LboRoaming)) ["S-NSSAI in HPLMN"]

@[req "REQ-29502-6.1.6.2.3-018" "REQ-29502-6.1.6.2.3-019"]
def upCnxState : R := shall .upCnxState (.is .upActivationRequested)

@[req "REQ-29502-6.1.6.2.3-020"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2InfoForAn) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.3-021" "REQ-29502-6.1.6.2.3-022"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.3-023" "REQ-29502-6.1.6.2.3-024"]
def allocatedEbiList : R :=
  shall .allocatedEbiList (.is .amfInterSystemMobility) ["EBI to ARP mappings"]

@[req "REQ-29502-6.1.6.2.3-025" "REQ-29502-6.1.6.2.3-026"]
def hoState : R := shall .hoState (.is .epsHandoverPreparationRequested)

@[req "REQ-29502-6.1.6.2.3-027" "REQ-29502-6.1.6.2.3-028"]
def gpsi : R := shall .gpsi (.is .gpsiKnownNotProvided) ["GPSI of the PDU session"]

@[req "REQ-29502-6.1.6.2.3-029" "REQ-29502-6.1.6.2.3-030"]
def smfServiceInstanceId : R :=
  permitted .smfServiceInstanceId .always ["serviceInstanceId of the serving SMF instance"]

@[req "REQ-29502-6.1.6.2.3-031"]
def supportedFeatures : R := shall .supportedFeatures (.is .featureSupported)

@[req "REQ-29502-6.1.6.2.3-032" "REQ-29502-6.1.6.2.3-033"]
def selectedSmfId : R := shall .selectedSmfId (.is .newSmfSelected) ["selected SMF instance ID"]

@[req "REQ-29502-6.1.6.2.3-034" "REQ-29502-6.1.6.2.3-035"]
def selectedOldSmfId : R :=
  shall .selectedOldSmfId (.is .otherOldSmfSelected) ["selected old I/V-SMF instance ID"]

@[req "REQ-29502-6.1.6.2.3-036" "REQ-29502-6.1.6.2.3-037"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.is .interPlmnMobilityPossible) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.3-038" "REQ-29502-6.1.6.2.3-039"]
def udmGroupId : R := permitted .udmGroupId (.is .n26Handover) ["UDM group identity"]

@[req "REQ-29502-6.1.6.2.3-040" "REQ-29502-6.1.6.2.3-041"]
def pcfGroupId : R := permitted .pcfGroupId (.is .n26Handover) ["PCF group identity"]

@[req "REQ-29502-6.1.6.2.3-042"]
def pduSessionPrio : R := permitted .pduSessionPrio (.is .priorityAssigned) ["PDU session priority"]

/-- The AMF uses a received priority of the PDU session for the SBI Message Priority of its later
signalling about the session. -/
@[req "REQ-29502-6.1.6.2.3-043"]
def messagePriority (received : Option Nat) (default : Nat) : Nat := received.getD default

/-- All rules of the table. -/
def rules : List R :=
  [hSmfUri, hSmfInstanceId, smfUri, smfInstanceId, pduSessionId, sNssai, sNssaiHome,
    additionalSnssai,
    upCnxState, n2SmInfo, n2SmInfoType, allocatedEbiList, hoState, gpsi, smfServiceInstanceId,
    supportedFeatures, selectedSmfId, selectedOldSmfId, interPlmnApiRoot, udmGroupId, pcfGroupId,
    pduSessionPrio]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.upActivationRequested]) (msg [])
#guard valid rules (ctx [.n2InfoForAn])
  (msg [(.n2SmInfo, "N2 SM information binary data"), (.n2SmInfoType, "NGAP IE type")])

end FiveGLean.TS29502.Data.SmContextCreated

namespace FiveGLean.TS29502.Data.SmContextUpdated

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextUpdatedData`. -/
inductive A where
  | upCnxState | hoState | releaseEbiList | allocatedEbiList | modifiedEbiList | n1SmMsg | n2SmInfo
  | n2SmInfoType | epsBearerSetup | dataForwarding | n3DlForwardingTnlList
  | n3UlForwardingTnlList | n9UlForwardingTunnel | cause | maAcceptedInd | supportedFeatures
  | forwardingFTeid | forwardingBearerContexts | selectedSmfId | selectedOldSmfId
  | interPlmnApiRoot | anchorSmfFeatures | pduSessionPrio
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | upChangeRequested | handoverRequested | unneededEbis | amfInterSystemMobility
  | arpChangedForAllocatedEbi | n1ForUe | n2ForAn | epsHandoverN26 | dataForwardingInRequest
  | indirectForwardingRequested | n9DlInfoInRequest | n9UlInfoInRequest | n9UlTunnelCase
  | upActivationNoResources | maUpgradeAccepted | requestHadFeatures | featureSupported
  | idleN26ForwardingFTeidForMme | idleN26BearerContextsForMme | newSmfSelected
  | otherOldSmfSelected | interPlmnInfoChanged | priorityChanged
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.5-001" "REQ-29502-6.1.6.2.5-002"]
def upCnxState : R :=
  shall .upCnxState (.is .upChangeRequested)

@[req "REQ-29502-6.1.6.2.5-003" "REQ-29502-6.1.6.2.5-004"]
def hoState : R :=
  shall .hoState (.is .handoverRequested)

@[req "REQ-29502-6.1.6.2.5-005" "REQ-29502-6.1.6.2.5-006"]
def releaseEbiList : R := shall .releaseEbiList (.is .unneededEbis) ["EBIs to release"]

@[req "REQ-29502-6.1.6.2.5-007" "REQ-29502-6.1.6.2.5-008"]
def allocatedEbiList : R :=
  shall .allocatedEbiList (.is .amfInterSystemMobility) ["EBI to ARP mappings"]

@[req "REQ-29502-6.1.6.2.5-009"]
def modifiedEbiList : R := shall .modifiedEbiList (.is .arpChangedForAllocatedEbi)

@[req "REQ-29502-6.1.6.2.5-010" "REQ-29502-6.1.6.2.5-011"]
def n1SmMsg : R := shall .n1SmMsg (.is .n1ForUe) ["N1 SM message binary data"]

@[req "REQ-29502-6.1.6.2.5-012" "REQ-29502-6.1.6.2.5-013"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2ForAn) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.5-014" "REQ-29502-6.1.6.2.5-015"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.5-016" "REQ-29502-6.1.6.2.5-017"]
def epsBearerSetup : R :=
  shall .epsBearerSetup (.is .epsHandoverN26) ["EPS bearer contexts handed over to 5GS"]

@[req "REQ-29502-6.1.6.2.5-018" "REQ-29502-6.1.6.2.5-019"]
def dataForwarding : R := shall .dataForwarding (.is .dataForwardingInRequest) ["true", "false"]

@[req "REQ-29502-6.1.6.2.5-020" "REQ-29502-6.1.6.2.5-021"]
def n3DlForwardingTnlList : R :=
  shall .n3DlForwardingTnlList
    (.and (.is .indirectForwardingRequested) (.is .n9DlInfoInRequest))
    ["N3 DL indirect forwarding tunnels of the source UPF"]

@[req "REQ-29502-6.1.6.2.5-022" "REQ-29502-6.1.6.2.5-023"]
def n3UlForwardingTnlList : R :=
  shall .n3UlForwardingTnlList
    (.and (.is .indirectForwardingRequested) (.is .n9UlInfoInRequest))
    ["N3 UL indirect forwarding tunnels of the source UPF"]

@[req "REQ-29502-6.1.6.2.5-024" "REQ-29502-6.1.6.2.5-025"]
def n9UlForwardingTunnel : R :=
  shall .n9UlForwardingTunnel (.is .n9UlTunnelCase) ["N9 UL forwarding tunnel of the source BP"]

@[req "REQ-29502-6.1.6.2.5-026"]
def cause : R := shall .cause (.is .upActivationNoResources) ["insufficient UP resources"]

@[req "REQ-29502-6.1.6.2.5-027" "REQ-29502-6.1.6.2.5-028"]
def maAcceptedInd : R := shall .maAcceptedInd (.is .maUpgradeAccepted) ["true"]
  (.is .maUpgradeAccepted)

@[req "REQ-29502-6.1.6.2.5-029"]
def supportedFeatures : R :=
  shall .supportedFeatures (.and (.is .requestHadFeatures) (.is .featureSupported))

@[req "REQ-29502-6.1.6.2.5-030" "REQ-29502-6.1.6.2.5-031"]
def forwardingFTeid : R :=
  shall .forwardingFTeid (.is .idleN26ForwardingFTeidForMme)
    ["Base64 Forwarding F-TEID for the Context Acknowledge"]

@[req "REQ-29502-6.1.6.2.5-032" "REQ-29502-6.1.6.2.5-033"]
def forwardingBearerContexts : R :=
  shall .forwardingBearerContexts (.is .idleN26BearerContextsForMme)
    ["Bearer Contexts for the Context Acknowledge"]

@[req "REQ-29502-6.1.6.2.5-034" "REQ-29502-6.1.6.2.5-035"]
def selectedSmfId : R := shall .selectedSmfId (.is .newSmfSelected) ["selected SMF instance ID"]

@[req "REQ-29502-6.1.6.2.5-036" "REQ-29502-6.1.6.2.5-037"]
def selectedOldSmfId : R :=
  shall .selectedOldSmfId (.is .otherOldSmfSelected) ["selected old I/V-SMF instance ID"]

@[req "REQ-29502-6.1.6.2.5-038" "REQ-29502-6.1.6.2.5-039"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.is .interPlmnInfoChanged) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.5-040"]
def anchorSmfFeatures : R := permitted .anchorSmfFeatures .always ["features of the (H-)SMF"]

@[req "REQ-29502-6.1.6.2.5-041"]
def pduSessionPrio : R := shall .pduSessionPrio (.is .priorityChanged) ["PDU session priority"]

/-- The AMF uses a received priority for the SBI Message Priority of its later signalling. -/
@[req "REQ-29502-6.1.6.2.5-042"]
def messagePriority (received : Option Nat) (default : Nat) : Nat := received.getD default

/-- All rules of the table. -/
def rules : List R :=
  [upCnxState, hoState, releaseEbiList, allocatedEbiList, modifiedEbiList, n1SmMsg, n2SmInfo,
    n2SmInfoType, epsBearerSetup, dataForwarding, n3DlForwardingTnlList, n3UlForwardingTnlList,
    n9UlForwardingTunnel, cause, maAcceptedInd, supportedFeatures, forwardingFTeid,
    forwardingBearerContexts, selectedSmfId, selectedOldSmfId, interPlmnApiRoot, anchorSmfFeatures,
    pduSessionPrio]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.n1ForUe]) (msg [])
#guard messagePriority (some 3) 10 == 3

end FiveGLean.TS29502.Data.SmContextUpdated
