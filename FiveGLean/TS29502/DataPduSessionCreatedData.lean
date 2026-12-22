/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clause 6.1.6.2.10: `PduSessionCreatedData`

The attribute table of the reply of the H-SMF or SMF to the Create request.
-/

namespace FiveGLean.TS29502.Data.PduSessionCreated

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `PduSessionCreatedData`. -/
inductive A where
  | pduSessionType | sscMode | hcnTunnelInfo | cnTunnelInfo | additionalCnTunnelInfo | sessionAmbr
  | qosFlowsSetupList | hSmfInstanceId | smfInstanceId | pduSessionId | sNssai | additionalSnssai
  | enablePauseCharging | ueIpv4Address | ueIpv6Prefix | n1SmInfoToUe | epsPdnCnxInfo
  | epsBearerInfo | supportedFeatures | maxIntegrityProtectedDataRate
  | maxIntegrityProtectedDataRateDl | alwaysOnGranted | gpsi | upSecurity | roamingChargingProfile
  | hSmfServiceInstanceId | smfServiceInstanceId | recoveryTime | dnaiList | ipv6MultiHomingInd
  | maAcceptedInd | homeProvidedChargingId | homeProvidedSmfChargingId | nefExtBufSupportInd
  | smallDataRateControlEnabled | ueIpv6InterfaceId | ipv6Index | dnAaaAddress
  | redundantPduSessionInfo | nspuSupportInd | interPlmnApiRoot | intraPlmnApiRoot | udmGroupId
  | pcfGroupId | hrsboInfo | localOffloadMgtInfo | pendingUpdateInfoList | uliChangeGranularity
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | hrPduSession | ismfSession | cpCiotWithNef | cpCiot | maRegisteredBothAccesses | epsMobilityN26
  | n26LboRoaming | pauseChargingPolicy | ipv4Assigned | ipv6PrefixAssigned | n1SmNotInterpreted
  | mayMoveToEps | featureSupported | upIntegrityPreferredOrRequired | alwaysOnRequestedOrPolicy
  | gpsiKnownNotProvided | maxIpDataRateKnown | ismfInsertedN16a | multiHomingKnown
  | dnaiAvailable | dtssaExt1
  | maAccepted | chargingEpsMobilityHr | scidSupportedByBoth | nefExtendedBuffering
  | smallDataRateControlApplicable | ipv6InterfaceIdAssigned | ipv6IndexFromPcf
  | redundantUpPaths | rsnReceived | pauseChargingEnabled | nspuSupported
  | interPlmnMobilityPossible | n26Handover | hrsboRequestReceived | localOffloadingToSignal
  | uliGranularityNeeded
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.10-001"]
def pduSessionType : R := shall .pduSessionType .always ["selected PDU session type"]

@[req "REQ-29502-6.1.6.2.10-002" "REQ-29502-6.1.6.2.10-003"]
def sscMode : R := shall .sscMode .always ["one hexadecimal character from 0 to 7"]

/-- The SSC mode is one hexadecimal character "0" to "7" of its three bits; SSC mode 3 is "3". -/
@[req "REQ-29502-6.1.6.2.10-003" "REQ-29502-6.1.6.2.10-004"]
def encodeSscMode (mode : BitVec 3) : String := toString mode.toNat

@[req "REQ-29502-6.1.6.2.10-005" "REQ-29502-6.1.6.2.10-006"]
def hcnTunnelInfo : R :=
  shall .hcnTunnelInfo (.and (.is .hrPduSession) (.not (.is .cpCiotWithNef)))
    ["UL N9 tunnel of the H-UPF"]

@[req "REQ-29502-6.1.6.2.10-007" "REQ-29502-6.1.6.2.10-008"]
def cnTunnelInfo : R :=
  shall .cnTunnelInfo (.and (.is .ismfSession) (.not (.is .cpCiotWithNef)))
    ["UL N9 tunnel of the PSA UPF"]

@[req "REQ-29502-6.1.6.2.10-009" "REQ-29502-6.1.6.2.10-010"]
def additionalCnTunnelInfo : R :=
  shall .additionalCnTunnelInfo (.is .maRegisteredBothAccesses)
    ["additional UL N9 tunnel of the UPF"]

@[req "REQ-29502-6.1.6.2.10-011" "REQ-29502-6.1.6.2.10-012"]
def sessionAmbr : R := shall .sessionAmbr (.not (.is .cpCiot)) ["granted Session AMBR"]

@[req "REQ-29502-6.1.6.2.10-013" "REQ-29502-6.1.6.2.10-014"]
def qosFlowsSetupList : R :=
  shall .qosFlowsSetupList (.not (.is .cpCiot)) ["full set of QoS flows to establish"]

/-- The QoS flow setup list contains at least the flow of the default QoS rule. -/
@[req "REQ-29502-6.1.6.2.10-015"]
def includesDefaultFlow (flows : List Nat) (defaultRuleFlow : Nat) : Bool :=
  flows.contains defaultRuleFlow

/-- When a V-SMF or I-SMF is inserted and no QoS rules can or need to go to the UE, the `qosRules`
of a flow may be empty or the latest rules of the flow. -/
@[req "REQ-29502-6.1.6.2.10-016"]
def qosRulesAllowed (insertionWithoutRules : Bool) (rules : String) (latest : List String) : Bool :=
  latest.contains rules || (insertionWithoutRules && rules == "")

@[req "REQ-29502-6.1.6.2.10-017" "REQ-29502-6.1.6.2.10-018"]
def hSmfInstanceId : R := shall .hSmfInstanceId (.is .hrPduSession) ["H-SMF identifier"]

@[req "REQ-29502-6.1.6.2.10-019" "REQ-29502-6.1.6.2.10-020"]
def smfInstanceId : R := shall .smfInstanceId (.is .ismfSession) ["SMF identifier"]

@[req "REQ-29502-6.1.6.2.10-021" "REQ-29502-6.1.6.2.10-022"]
def pduSessionId : R := shall .pduSessionId (.is .epsMobilityN26) ["PDU session ID"]

@[req "REQ-29502-6.1.6.2.10-023" "REQ-29502-6.1.6.2.10-024"]
def sNssai : R := shall .sNssai (.is .epsMobilityN26) ["S-NSSAI of the PDU session"]

/-- A received S-NSSAI replaces a different one stored in the I-SMF. -/
@[req "REQ-29502-6.1.6.2.10-025"]
def storedSnssai {S : Type} (received : Option S) (stored : S) : S := received.getD stored

@[req "REQ-29502-6.1.6.2.10-026" "REQ-29502-6.1.6.2.10-027"]
def additionalSnssai : R :=
  shall .additionalSnssai (.and (.is .epsMobilityN26) (.is .n26LboRoaming)) ["S-NSSAI in HPLMN"]

@[req "REQ-29502-6.1.6.2.10-028" "REQ-29502-6.1.6.2.10-029"]
def enablePauseCharging : R :=
  shall .enablePauseCharging (.is .pauseChargingPolicy) ["true"] (.is .pauseChargingPolicy)

@[req "REQ-29502-6.1.6.2.10-030"]
def ueIpv4Address : R := shall .ueIpv4Address (.is .ipv4Assigned)

@[req "REQ-29502-6.1.6.2.10-031"]
def ueIpv6Prefix : R := shall .ueIpv6Prefix (.is .ipv6PrefixAssigned)

@[req "REQ-29502-6.1.6.2.10-032" "REQ-29502-6.1.6.2.10-033"]
def n1SmInfoToUe : R :=
  shall .n1SmInfoToUe (.is .n1SmNotInterpreted) ["n1SmInfoToUe binary data"]

@[req "REQ-29502-6.1.6.2.10-034"]
def epsPdnCnxInfo : R := shall .epsPdnCnxInfo (.is .mayMoveToEps)

@[req "REQ-29502-6.1.6.2.10-035"]
def epsBearerInfo : R := shall .epsBearerInfo (.is .mayMoveToEps)

@[req "REQ-29502-6.1.6.2.10-036"]
def supportedFeatures : R := shall .supportedFeatures (.is .featureSupported)

@[req "REQ-29502-6.1.6.2.10-037" "REQ-29502-6.1.6.2.10-038"]
def maxIntegrityProtectedDataRate : R :=
  shall .maxIntegrityProtectedDataRate (.is .upIntegrityPreferredOrRequired)
    ["maximum integrity protected uplink rate"]

@[req "REQ-29502-6.1.6.2.10-039" "REQ-29502-6.1.6.2.10-040"]
def maxIntegrityProtectedDataRateDl : R :=
  permitted .maxIntegrityProtectedDataRateDl (.is .upIntegrityPreferredOrRequired)
    ["maximum integrity protected downlink rate"]

@[req "REQ-29502-6.1.6.2.10-041" "REQ-29502-6.1.6.2.10-042"]
def alwaysOnGranted : R :=
  shall .alwaysOnGranted (.is .alwaysOnRequestedOrPolicy) ["true", "false"]

@[req "REQ-29502-6.1.6.2.10-043" "REQ-29502-6.1.6.2.10-044"]
def gpsi : R := shall .gpsi (.is .gpsiKnownNotProvided) ["GPSI of the PDU session"]

@[req "REQ-29502-6.1.6.2.10-045"]
def upSecurity : R := permitted .upSecurity .always ["user plane security policy"]

/-- Without the maximum integrity protected rate, the security policy does not say that integrity
protection is preferred or required. -/
@[req "REQ-29502-6.1.6.2.10-046"]
def upSecurityNoIntegrityWithoutRate : R :=
  holds .upSecurity ["user plane security policy without integrity preferred or required"]
    (.not (.has .maxIntegrityProtectedDataRate))

@[req "REQ-29502-6.1.6.2.10-047" "REQ-29502-6.1.6.2.10-048"]
def hSmfServiceInstanceId : R :=
  permitted .hSmfServiceInstanceId (.is .hrPduSession) ["serviceInstanceId of the H-SMF"]

@[req "REQ-29502-6.1.6.2.10-049" "REQ-29502-6.1.6.2.10-050"]
def smfServiceInstanceId : R :=
  permitted .smfServiceInstanceId (.is .ismfSession) ["serviceInstanceId of the SMF"]

@[req "REQ-29502-6.1.6.2.10-051" "REQ-29502-6.1.6.2.10-052"]
def dnaiList : R :=
  shall .dnaiList (.and (.is .ismfInsertedN16a) (.is .dnaiAvailable))
    ["DNAIs of interest for local traffic steering at the I-SMF"]

/-- With DTSSA-Ext1, the list should be the full list of DNAIs of interest, without those supported
by the anchor SMF. -/
@[req "REQ-29502-6.1.6.2.10-053"]
def dnaiListFull (ofInterest anchorSupported : List String) : List String :=
  ofInterest.filter fun d => !anchorSupported.contains d

@[req "REQ-29502-6.1.6.2.10-054" "REQ-29502-6.1.6.2.10-055"]
def ipv6MultiHomingInd : R :=
  shall .ipv6MultiHomingInd (.and (.is .ismfInsertedN16a) (.is .multiHomingKnown))
    ["true", "false"]

@[req "REQ-29502-6.1.6.2.10-056" "REQ-29502-6.1.6.2.10-057"]
def maAcceptedInd : R := shall .maAcceptedInd (.is .maAccepted) ["true"] (.is .maAccepted)

@[req "REQ-29502-6.1.6.2.10-058" "REQ-29502-6.1.6.2.10-059"]
def homeProvidedChargingId : R :=
  shall .homeProvidedChargingId (.is .chargingEpsMobilityHr) ["decimal Charging ID"]

/-- The Charging ID is the decimal representation of a 32-bit unsigned integer. -/
@[req "REQ-29502-6.1.6.2.10-060"]
def encodeChargingId (id : BitVec 32) : String := toString id.toNat

@[req "REQ-29502-6.1.6.2.10-061" "REQ-29502-6.1.6.2.10-062"]
def homeProvidedSmfChargingId : R :=
  shall .homeProvidedSmfChargingId
    (.and (.is .chargingEpsMobilityHr) (.is .scidSupportedByBoth))
    ["home provided String based Charging ID"]

@[req "REQ-29502-6.1.6.2.10-063" "REQ-29502-6.1.6.2.10-064"]
def nefExtBufSupportInd : R :=
  shall .nefExtBufSupportInd (.is .nefExtendedBuffering) ["true"] (.is .nefExtendedBuffering)

@[req "REQ-29502-6.1.6.2.10-065" "REQ-29502-6.1.6.2.10-066"]
def smallDataRateControlEnabled : R :=
  shall .smallDataRateControlEnabled (.is .smallDataRateControlApplicable) ["true"]
    (.is .smallDataRateControlApplicable)

@[req "REQ-29502-6.1.6.2.10-067" "REQ-29502-6.1.6.2.10-068"]
def ueIpv6InterfaceId : R :=
  shall .ueIpv6InterfaceId (.is .ipv6InterfaceIdAssigned) ["16 hexadecimal digits"]

@[req "REQ-29502-6.1.6.2.10-069"]
def ipv6Index : R := shall .ipv6Index (.is .ipv6IndexFromPcf)

@[req "REQ-29502-6.1.6.2.10-070"]
def dnAaaAddress : R := permitted .dnAaaAddress .always ["DN-AAA server address from the UDM"]

@[req "REQ-29502-6.1.6.2.10-071"]
def redundantPduSessionInfo : R :=
  shall .redundantPduSessionInfo (.and (.is .ismfSession) (.is .redundantUpPaths))

/-- The RSN and PDU Session Pair ID of the response: those received are returned unchanged, and
the anchor SMF determines the ones it did not receive. -/
@[req "REQ-29502-6.1.6.2.10-072"]
def redundancyIds (rsnIn pairIn : Option Nat) (rsnNew pairNew : Nat) : Nat × Nat :=
  (rsnIn.getD rsnNew, pairIn.getD pairNew)

@[req "REQ-29502-6.1.6.2.10-073" "REQ-29502-6.1.6.2.10-074"]
def nspuSupportInd : R :=
  shall .nspuSupportInd (.and (.is .pauseChargingEnabled) (.is .nspuSupported)) ["true"]

@[req "REQ-29502-6.1.6.2.10-075" "REQ-29502-6.1.6.2.10-076"]
def interPlmnApiRoot : R :=
  should .interPlmnApiRoot (.is .interPlmnMobilityPossible) ["inter-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.10-077" "REQ-29502-6.1.6.2.10-078"]
def intraPlmnApiRoot : R :=
  should .intraPlmnApiRoot (.is .interPlmnMobilityPossible) ["intra-PLMN apiRoot"]

@[req "REQ-29502-6.1.6.2.10-079" "REQ-29502-6.1.6.2.10-080"]
def udmGroupId : R := permitted .udmGroupId (.is .n26Handover) ["UDM group identity"]

@[req "REQ-29502-6.1.6.2.10-081" "REQ-29502-6.1.6.2.10-082"]
def pcfGroupId : R := permitted .pcfGroupId (.is .n26Handover) ["PCF group identity"]

@[req "REQ-29502-6.1.6.2.10-083" "REQ-29502-6.1.6.2.10-084"]
def hrsboInfo : R := shall .hrsboInfo (.is .hrsboRequestReceived) ["HR-SBO information"]

/-- Without `hrsboInfo` in the reply, HR-SBO is not allowed. -/
@[req "REQ-29502-6.1.6.2.10-085"]
def hrsboAllowed {I : Type} (info : Option I) : Bool := info.isSome

@[req "REQ-29502-6.1.6.2.10-086"]
def localOffloadMgtInfo : R := shall .localOffloadMgtInfo (.is .localOffloadingToSignal)

/-- The information that the listed update list names may be piggybacked later: the V-SMF or I-SMF
should not send an Update that carries only changes of listed information. -/
@[req "REQ-29502-6.1.6.2.10-087" "REQ-29502-6.1.6.2.10-088"]
def updateShouldWait (pending changed : List String) : Bool :=
  !changed.isEmpty && changed.all fun c => pending.contains c

@[req "REQ-29502-6.1.6.2.10-089" "REQ-29502-6.1.6.2.10-091"]
def uliChangeGranularity : R :=
  permitted .uliChangeGranularity (.is .uliGranularityNeeded) ["ULI change granularity"]

/-- With `uliChangeGranularity`, a ULI change at that granularity is reported immediately. -/
@[req "REQ-29502-6.1.6.2.10-090"]
def reportUliImmediately {G : Type} [BEq G] (needed : Option G) (changedAt : List G) : Bool :=
  match needed with
  | some g => changedAt.contains g
  | none => false

/-- All rules of the table. -/
def rules : List R :=
  [holds .smallDataRateControlEnabled ["false"] (.not (.is .smallDataRateControlApplicable)),
    pduSessionType, sscMode, hcnTunnelInfo, cnTunnelInfo, additionalCnTunnelInfo, sessionAmbr,
    qosFlowsSetupList, hSmfInstanceId, smfInstanceId, pduSessionId, sNssai, additionalSnssai,
    enablePauseCharging, ueIpv4Address, ueIpv6Prefix, n1SmInfoToUe, epsPdnCnxInfo, epsBearerInfo,
    supportedFeatures, maxIntegrityProtectedDataRate, maxIntegrityProtectedDataRateDl,
    alwaysOnGranted, gpsi, upSecurity, upSecurityNoIntegrityWithoutRate, hSmfServiceInstanceId,
    smfServiceInstanceId, dnaiList, ipv6MultiHomingInd, maAcceptedInd, homeProvidedChargingId,
    homeProvidedSmfChargingId, nefExtBufSupportInd, smallDataRateControlEnabled,
    ueIpv6InterfaceId, ipv6Index, dnAaaAddress, redundantPduSessionInfo, nspuSupportInd,
    interPlmnApiRoot, intraPlmnApiRoot, udmGroupId, pcfGroupId, hrsboInfo, localOffloadMgtInfo,
    uliChangeGranularity,
    holds .enablePauseCharging ["false"] (.not (.is .pauseChargingPolicy)),
    holds .maAcceptedInd ["false"] (.not (.is .maAccepted)),
    holds .nefExtBufSupportInd ["false"] (.not (.is .nefExtendedBuffering))]

#guard encodeSscMode (BitVec.ofNat 3 3) == "3"
#guard redundancyIds (some 1) none 2 7 == (1, 7)
#guard dnaiListFull ["a", "b"] ["b"] == ["a"]
#guard updateShouldWait ["UE_LOCATION"] ["UE_LOCATION"]
#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.PduSessionCreated
