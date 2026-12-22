/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.12 to 6.1.6.2.14: updated data, release data and update error

`HsmfUpdatedData`, `ReleaseData` and `HsmfUpdateError`.
-/

namespace FiveGLean.TS29502.Data.HsmfUpdated

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `HsmfUpdatedData`. -/
inductive A where
  | n1SmInfoToUe | n4Info | n4InfoExt1 | n4InfoExt2 | dnaiList | supportedFeatures
  | roamingChargingProfile | homeProvidedChargingId | homeProvidedSmfChargingId
  | ipv6MultiHomingInd | upSecurity | maxIntegrityProtectedDataRateUl
  | maxIntegrityProtectedDataRateDl | qosFlowsSetupList | sessionAmbr | epsPdnCnxInfo
  | epsBearerInfo | pti | interPlmnApiRoot | intraPlmnApiRoot | hrsboInfo | localOffloadMgtInfo
  | uliChangeGranularity
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | n1SmNotInterpreted | n4Response | n4ExtraResponse | ismfChangeHandoverN16a | dtssaExt1
  | requestHadFeatures | featureSupported | interPlmnVsmfChange | hplmnToVplmnIsmfMobility
  | scidSupportedByBoth | vsmfChangedScid | ismfChanged16a | multiHomingKnown | upSecurityMismatchXn
  | non3gppTo3gppHandover | ueIntegrityRateReceived | upIntegrityPreferredOrRequired
  | accessHandover | toEpsPossible | epsPdnContextChanged | interPlmnInfoChanged
  | hrsboRequestSupported | hrsboInfoChanged | localOffloadingToSignal | uliGranularityNeeded
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.12-001" "REQ-29502-6.1.6.2.12-002"]
def n1SmInfoToUe : R :=
  shall .n1SmInfoToUe (.is .n1SmNotInterpreted) ["n1SmInfoToUe binary data"]

@[req "REQ-29502-6.1.6.2.12-003"]
def n4Info : R := permitted .n4Info (.is .n4Response)

@[req "REQ-29502-6.1.6.2.12-004"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraResponse)

@[req "REQ-29502-6.1.6.2.12-005"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4ExtraResponse)

@[req "REQ-29502-6.1.6.2.12-006" "REQ-29502-6.1.6.2.12-007"]
def dnaiList : R :=
  shall .dnaiList (.is .ismfChangeHandoverN16a) ["DNAIs of interest for the PDU session"]

/-- With DTSSA-Ext1 the list should be the full list of DNAIs of interest, without those supported
by the anchor SMF. -/
@[req "REQ-29502-6.1.6.2.12-008"]
def dnaiListFull (ofInterest anchorSupported : List String) : List String :=
  ofInterest.filter fun d => !anchorSupported.contains d

@[req "REQ-29502-6.1.6.2.12-009"]
def supportedFeatures : R :=
  shall .supportedFeatures (.and (.is .requestHadFeatures) (.is .featureSupported))

@[req "REQ-29502-6.1.6.2.12-010" "REQ-29502-6.1.6.2.12-011"]
def roamingChargingProfile : R :=
  permitted .roamingChargingProfile (.is .interPlmnVsmfChange) ["HPLMN roaming charging profile"]

@[req "REQ-29502-6.1.6.2.12-012" "REQ-29502-6.1.6.2.12-013"]
def homeProvidedChargingId : R :=
  shall .homeProvidedChargingId (.is .hplmnToVplmnIsmfMobility) ["decimal Charging ID"]

/-- The Charging ID is the decimal representation of a 32-bit unsigned integer. -/
@[req "REQ-29502-6.1.6.2.12-014"]
def encodeChargingId (id : BitVec 32) : String := toString id.toNat

@[req "REQ-29502-6.1.6.2.12-015" "REQ-29502-6.1.6.2.12-016"]
def homeProvidedSmfChargingId : R :=
  shall .homeProvidedSmfChargingId
    (.and (.is .hplmnToVplmnIsmfMobility) (.is .scidSupportedByBoth))
    ["home provided String based Charging ID"]

@[req "REQ-29502-6.1.6.2.12-017"]
def homeProvidedSmfChargingIdVsmfChange : R :=
  shall .homeProvidedSmfChargingId (.is .vsmfChangedScid)

@[req "REQ-29502-6.1.6.2.12-018" "REQ-29502-6.1.6.2.12-019"]
def ipv6MultiHomingInd : R := shall .ipv6MultiHomingInd (.and (.is .ismfChanged16a)
    (.is .multiHomingKnown))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.12-020" "REQ-29502-6.1.6.2.12-021"]
def upSecurityXn : R :=
  shall .upSecurity (.is .upSecurityMismatchXn) ["user plane security policy"]

@[req "REQ-29502-6.1.6.2.12-022"]
def upSecurityNon3gpp : R := permitted .upSecurity (.is .non3gppTo3gppHandover)

@[req "REQ-29502-6.1.6.2.12-023"]
def upSecurityModification : R := permitted .upSecurity (.is .ueIntegrityRateReceived)

@[req "REQ-29502-6.1.6.2.12-024" "REQ-29502-6.1.6.2.12-025"]
def maxIntegrityProtectedDataRateUl : R :=
  shall .maxIntegrityProtectedDataRateUl
    (.and (.has .upSecurity) (.is .upIntegrityPreferredOrRequired))
    ["maximum integrity protected uplink rate"]

@[req "REQ-29502-6.1.6.2.12-026" "REQ-29502-6.1.6.2.12-027"]
def maxIntegrityProtectedDataRateDl : R :=
  shall .maxIntegrityProtectedDataRateDl
    (.and (.has .upSecurity) (.is .upIntegrityPreferredOrRequired))
    ["maximum integrity protected downlink rate"]

@[req "REQ-29502-6.1.6.2.12-028" "REQ-29502-6.1.6.2.12-029"]
def qosFlowsSetupList : R :=
  shall .qosFlowsSetupList (.is .accessHandover) ["QoS flows of the target access type"]

@[req "REQ-29502-6.1.6.2.12-030" "REQ-29502-6.1.6.2.12-031"]
def sessionAmbr : R :=
  shall .sessionAmbr (.is .accessHandover) ["Session AMBR of the target access type"]

@[req "REQ-29502-6.1.6.2.12-032"]
def epsPdnCnxInfo : R :=
  shall .epsPdnCnxInfo (.and (.is .non3gppTo3gppHandover) (.is .toEpsPossible))

@[req "REQ-29502-6.1.6.2.12-033"]
def epsPdnCnxInfoChanged : R := shall .epsPdnCnxInfo (.is .epsPdnContextChanged)

@[req "REQ-29502-6.1.6.2.12-034" "REQ-29502-6.1.6.2.12-035"]
def epsBearerInfo : R :=
  shall .epsBearerInfo (.and (.is .non3gppTo3gppHandover) (.is .toEpsPossible))
    ["complete EPS bearer info of all EBIs"]

@[req "REQ-29502-6.1.6.2.12-036" "REQ-29502-6.1.6.2.12-037"]
def pti : R := shall .pti (.is .accessHandover) ["PTI of the corresponding request"]

@[req "REQ-29502-6.1.6.2.12-038" "REQ-29502-6.1.6.2.12-039"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.is .interPlmnInfoChanged) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.12-040" "REQ-29502-6.1.6.2.12-041"]
def intraPlmnApiRoot : R :=
  should .intraPlmnApiRoot (.is .interPlmnInfoChanged) ["intra-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.12-042" "REQ-29502-6.1.6.2.12-044"]
def hrsboInfo : R := shall .hrsboInfo (.is .hrsboRequestSupported) ["HR-SBO information"]

@[req "REQ-29502-6.1.6.2.12-043"]
def hrsboInfoChanged : R := shall .hrsboInfo (.is .hrsboInfoChanged)

/-- An Update response without `hrsboInfo` to a request for HR-SBO authorization means that HR-SBO
is not allowed. -/
@[req "REQ-29502-6.1.6.2.12-045"]
def hrsboAllowed {I : Type} (requested : Bool) (info : Option I) : Option Bool :=
  if requested then some info.isSome else none

@[req "REQ-29502-6.1.6.2.12-046"]
def localOffloadMgtInfo : R := shall .localOffloadMgtInfo (.is .localOffloadingToSignal)

@[req "REQ-29502-6.1.6.2.12-047" "REQ-29502-6.1.6.2.12-049"]
def uliChangeGranularity : R :=
  permitted .uliChangeGranularity (.is .uliGranularityNeeded) ["ULI change granularity"]

/-- With `uliChangeGranularity`, a ULI change at that granularity is reported immediately. -/
@[req "REQ-29502-6.1.6.2.12-048"]
def reportUliImmediately {G : Type} [BEq G] (needed : Option G) (changedAt : List G) : Bool :=
  match needed with
  | some g => changedAt.contains g
  | none => false

/-- All rules of the table. -/
def rules : List R :=
  [n1SmInfoToUe, n4Info, n4InfoExt1, n4InfoExt2, dnaiList, supportedFeatures,
    roamingChargingProfile, homeProvidedChargingId, homeProvidedSmfChargingId,
    homeProvidedSmfChargingIdVsmfChange, ipv6MultiHomingInd, upSecurityXn, upSecurityNon3gpp,
    upSecurityModification, maxIntegrityProtectedDataRateUl, maxIntegrityProtectedDataRateDl,
    qosFlowsSetupList, sessionAmbr, epsPdnCnxInfo, epsPdnCnxInfoChanged, epsBearerInfo, pti,
    interPlmnApiRoot, intraPlmnApiRoot, hrsboInfo, hrsboInfoChanged, localOffloadMgtInfo,
    uliChangeGranularity]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.accessHandover]) (msg [])
#guard hrsboAllowed true (none : Option Unit) == some false

end FiveGLean.TS29502.Data.HsmfUpdated

namespace FiveGLean.TS29502.Data.Release

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `ReleaseData` (`fiveGMmCauseValue` is `5gMmCauseValue`). -/
inductive A where
  | cause | ngApCause | fiveGMmCauseValue | ueLocation | ueTimeZone | addUeLocation
  | secondaryRatUsageReport | secondaryRatUsageInfo | n4Info | n4InfoExt1 | n4InfoExt2
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | causeAvailable | ngapCauseForwardable | fivegmmCauseForwardable | ueLocationAvailable
  | ueTimeZoneAvailable | previousAnTypeNon3gpp | threeGppLocationAvailable
  | secondaryRatReport | n4TrafficReporting | n4ExtraReporting
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.13-001" "REQ-29502-6.1.6.2.13-002"]
def cause : R := shall .cause (.is .causeAvailable) ["NF service consumer cause"]

@[req "REQ-29502-6.1.6.2.13-003" "REQ-29502-6.1.6.2.13-004"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseForwardable) ["NGAP cause"]

@[req "REQ-29502-6.1.6.2.13-005"]
def fiveGMmCauseValue : R := shall .fiveGMmCauseValue (.is .fivegmmCauseForwardable)

@[req "REQ-29502-6.1.6.2.13-006" "REQ-29502-6.1.6.2.13-007"]
def ueLocation : R := shall .ueLocation (.is .ueLocationAvailable) ["UE location information"]

@[req "REQ-29502-6.1.6.2.13-008" "REQ-29502-6.1.6.2.13-009"]
def ueTimeZone : R := shall .ueTimeZone (.is .ueTimeZoneAvailable) ["UE time zone"]

@[req "REQ-29502-6.1.6.2.13-010" "REQ-29502-6.1.6.2.13-011"]
def addUeLocation : R :=
  permitted .addUeLocation
    (.and (.is .previousAnTypeNon3gpp) (.is .threeGppLocationAvailable))
    ["last 3GPP access location and its timestamp"]

@[req "REQ-29502-6.1.6.2.13-012"]
def secondaryRatUsageReport : R :=
  permitted .secondaryRatUsageReport (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.13-013"]
def secondaryRatUsageInfo : R := permitted .secondaryRatUsageInfo (.is .secondaryRatReport)

@[req "REQ-29502-6.1.6.2.13-014"]
def n4Info : R := permitted .n4Info (.is .n4TrafficReporting)

@[req "REQ-29502-6.1.6.2.13-015"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraReporting)

@[req "REQ-29502-6.1.6.2.13-016"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4ExtraReporting)

/-- All rules of the table. -/
def rules : List R :=
  [cause, ngApCause, fiveGMmCauseValue, ueLocation, ueTimeZone, addUeLocation,
    secondaryRatUsageReport, secondaryRatUsageInfo, n4Info, n4InfoExt1, n4InfoExt2]

#guard valid rules (ctx []) (msg [])
#guard !valid rules (ctx [.ueLocationAvailable]) (msg [])

end FiveGLean.TS29502.Data.Release

namespace FiveGLean.TS29502.Data.HsmfUpdateError

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `HsmfUpdateError`. -/
inductive A where
  | error | pti | n1smCause | n1SmInfoToUe | backOffTimer | recoveryTime
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ueRequestedModification | requestHadN1SmInfoFromUe | n1SmNotInterpreted
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.14-001"]
def error : R := shall .error .always ["ProblemDetails with a cause"]

@[req "REQ-29502-6.1.6.2.14-002" "REQ-29502-6.1.6.2.14-003"]
def pti : R := shall .pti (.is .ueRequestedModification) ["PTI of the corresponding request"]

@[req "REQ-29502-6.1.6.2.14-004" "REQ-29502-6.1.6.2.14-005"]
def n1smCause : R :=
  shall .n1smCause (.is .requestHadN1SmInfoFromUe) ["proposed 5GSM cause"]

/-- The hexadecimal character "0" to "9" or "A" to "F" of a nibble. -/
def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + (n - 10))

/-- A 5GSM cause as two hexadecimal characters of the 8-bit cause value. -/
@[req "REQ-29502-6.1.6.2.14-006"]
def encode5gsmCause (cause : BitVec 8) : List Char :=
  [hexChar (cause.toNat / 16), hexChar (cause.toNat % 16)]

/-- "Invalid mandatory information" (cause 96) is encoded as "60". -/
@[req "REQ-29502-6.1.6.2.14-007"]
theorem encode_invalid_mandatory_information : encode5gsmCause 0x60 = ['6', '0'] := by decide

@[req "REQ-29502-6.1.6.2.14-008" "REQ-29502-6.1.6.2.14-009"]
def n1SmInfoToUe : R :=
  shall .n1SmInfoToUe (.is .n1SmNotInterpreted) ["n1SmInfoToUe binary data"]

@[req "REQ-29502-6.1.6.2.14-010"]
def backOffTimer : R := permitted .backOffTimer .always ["back-off timer in seconds"]

/-- All rules of the table. -/
def rules : List R := [error, pti, n1smCause, n1SmInfoToUe, backOffTimer]

#guard !valid rules (ctx []) (msg [])
#guard encode5gsmCause 0x1A == ['1', 'A']

end FiveGLean.TS29502.Data.HsmfUpdateError
