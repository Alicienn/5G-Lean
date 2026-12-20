/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm
import FiveGLean.TS23501.Session

/-!
# TS 23.502 clauses 4.3.2.1 and 4.3.2.2: UE Requested PDU Session Establishment

Computable formalization of the UE Requested PDU Session Establishment procedure
(packet J8-v):

* clause 4.3.2.1: procedure kinds (UE-initiated, access handover, EPS-to-5GS handover,
  network-triggered via Device Trigger) and access association (single-access vs MA PDU);
* clause 4.3.2.2.1: non-roaming and roaming with local breakout (LBO) message flow and
  per-NF step functions for UE, AMF, SMF, UPF, (R)AN, PCF and UDM;
* clause 4.3.2.2.2: home-routed roaming extensions (V-SMF, V-UPF, H-SMF, H-UPF, H-PCF);
* clauses 4.3.2.2.3.2 and 4.3.2.2.3.3: NSSF/NRF SMF discovery for non-roaming, LBO and
  home-routed roaming (including preserving the requesting AMF ID across vNRF-to-hNRF);
* clause 4.3.2.2.4: multiple PDU sessions toward the same DNN and S-NSSAI;
* proofs of the core safety properties: an established session always uses an allowed
  S-NSSAI, allowed DNN, allowed SSC mode, and allowed PDU session type; rejection releases
  all allocated resources and omits the N2 SM container; emergency sessions skip secondary
  authentication and block unauthenticated/roaming UDM registration; home-routed always-on
  requires both H-SMF and V-SMF approval; and per-QoS-flow NG-RAN requests are mutually
  exclusive.

Reuses `PduType`, `SscMode`, `SscSubscription`, `SscRequest`, `SscResult`, `selectSscMode`,
`AlwaysOnRequest` and `alwaysOnDecision` from `FiveGLean.TS23501.Session`, and `Access`,
`RmState`, `CmState`, `DualRmState` and `DualCmState` from `FiveGLean.TS23501.RmCm`.

Waivers: `FiveGLean/TS23502/WaiversPduEstablishment.md`.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Common identifiers and basic types -/

/-- Network slice identifier (S-NSSAI) represented by SST and optional SD. -/
structure PduEstSNssai where
  sst : Nat
  sd : Option Nat := none
  deriving DecidableEq, Repr

/-- Data Network Name (DNN). -/
abbrev PduEstDnn := String

/-- PDU Session ID (0..255 in NAS). -/
abbrev PduEstPduId := Nat

/-- Subscription Permanent Identifier (SUPI). -/
abbrev PduEstSupi := String

/-- Generic Public Subscription Identifier (GPSI). -/
abbrev PduEstGpsi := String

/-- Permanent Equipment Identifier (PEI). -/
abbrev PduEstPei := String

/-- PLMN identifier. -/
abbrev PduEstPlmnId := String

/-- Tracking Area Identity (TAI). -/
abbrev PduEstTai := Nat

/-- Network Function instance identifiers. -/
abbrev PduEstNfId := String

/-- Network Slice Instance identifier (NSI ID). -/
abbrev PduEstNsiId := String

/-- QoS Flow Identifier (QFI). -/
abbrev PduEstQfi := Nat

/-- CN or AN N3 tunnel endpoint identifier. -/
abbrev PduEstTunnelInfo := Nat

/-- Rejection cause value (5GSM / N11 cause abstraction). -/
inductive PduEstCause where
  | dnnNotSupported
  | sliceNotAllowed
  | invalidAlternativeSNssai
  | ladnOutOfArea
  | emergencyOnly
  | smfSelectionFailed
  | pduTypeNotAllowed
  | sscModeNotAllowed
  | redundancyNotAllowed
  | integrityRateTooLow
  | localPolicyReject
  | upResourceSetupFailed
  | upEnforcementRequiredFailed
  | homeRoutedRequired
  | maxNbIotUpResources
  | qosRejectedByVplmn
  | existingSessionNotFound
  | other (code : Nat)
  deriving DecidableEq, Repr

/-- Roaming mode for a PDU session establishment. -/
inductive PduEstRoamMode where
  | nonRoaming
  | localBreakout
  | homeRouted
  deriving DecidableEq, Repr

/-- Request Type carried in the NAS PDU Session Establishment Request. -/
inductive PduEstRequestType where
  | initialRequest
  | existingPduSession
  | emergencyRequest
  | existingEmergencyPduSession
  deriving DecidableEq, Repr

/-- True when the Request Type refers to an emergency PDU session. -/
def PduEstRequestType.isEmergency : PduEstRequestType → Bool
  | .emergencyRequest | .existingEmergencyPduSession => true
  | .initialRequest | .existingPduSession => false

/-- True when the Request Type refers to an existing PDU session. -/
def PduEstRequestType.isExisting : PduEstRequestType → Bool
  | .existingPduSession | .existingEmergencyPduSession => true
  | .initialRequest | .emergencyRequest => false

/-- DNN Selection Mode computed by the AMF for the SMF. -/
inductive PduEstDnnSelectionMode where
  | verified
  | ueOrNetProvidedNotVerified
  | netProvidedNotVerified
  deriving DecidableEq, Repr

/-- Satellite backhaul category reported to the SMF. -/
inductive PduEstSatBackhaul where
  | none
  | geo
  | meo
  | leo
  | other
  deriving DecidableEq, Repr

/-- RAT type abstraction relevant to CIoT / NB-IoT / satellite rules. -/
inductive PduEstRatType where
  | nr
  | eutra
  | nbIot
  | nrSatellite
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- User Plane Integrity Protection enforcement policy. -/
inductive PduEstUpPolicy where
  | notNeeded
  | preferred
  | required
  deriving DecidableEq, Repr

/-- Allowed S-NSSAI mapping entry pairing a Serving PLMN S-NSSAI with an HPLMN S-NSSAI. -/
structure PduEstSliceMapping where
  serving : PduEstSNssai
  hplmn : PduEstSNssai
  deriving DecidableEq, Repr

/-- Alternative S-NSSAI replacement mapping. -/
structure PduEstAltMapping where
  replaced : PduEstSNssai
  alternative : PduEstSNssai
  deriving DecidableEq, Repr

/-- Pair of S-NSSAI values in an establishment message (selected and optional alternative). -/
structure PduEstSliceSelection where
  serving : PduEstSNssai
  hplmn : Option PduEstSNssai := none
  alternative : Option PduEstSNssai := none
  hplmnAlternative : Option PduEstSNssai := none
  deriving DecidableEq, Repr

/-! ## Clause 4.3.2.1: General procedure kinds and access association -/

/-- Reasons a PDU Session establishment procedure may be executed. -/
@[req "REQ-23502-4.3.2.1-001" "REQ-23502-4.3.2.1-002" "REQ-23502-4.3.2.1-003"
  "REQ-23502-4.3.2.1-004" "REQ-23502-4.3.2.1-005"]
inductive PduEstProcedureKind where
  | ueInitiated
  | handoverBetween3gppAndNon3gpp
  | handoverFromEpsTo5gs
  | networkTriggered
  deriving DecidableEq, Repr

/-- Device Trigger message sent by the network to trigger a UE application to establish a
PDU session. -/
@[req "REQ-23502-4.3.2.1-006" "REQ-23502-4.3.2.1-007"]
structure PduEstDeviceTrigger where
  targetAppId : String
  suggestedDnn : Option PduEstDnn := none
  suggestedSNssai : Option PduEstSNssai := none
  deriving DecidableEq, Repr

/-- Trigger outcome on the UE side upon receiving a Device Trigger Request. -/
@[req "REQ-23502-4.3.2.1-008"]
def pduEstTriggerUe (trigger : PduEstDeviceTrigger) (installedApps : List String) :
    Option (PduEstProcedureKind × String) :=
  if installedApps.contains trigger.targetAppId then
    some (.networkTriggered, trigger.targetAppId)
  else
    none

/-- Access association mode of a PDU session: single access or Multi-Access (MA PDU). -/
@[req "REQ-23502-4.3.2.1-009" "REQ-23502-4.3.2.1-010"]
inductive PduEstAccessMode where
  | singleAccess (access : Access)
  | multiAccess (threeGpp : Bool) (nonThreeGpp : Bool)
  deriving DecidableEq, Repr

/-- A Multi-Access PDU session can only be requested by an ATSSS-capable UE. -/
@[req "REQ-23502-4.3.2.1-010"]
def pduEstAccessModeAllowed (atsssCapable : Bool) : PduEstAccessMode → Bool
  | .singleAccess _ => true
  | .multiAccess _ _ => atsssCapable

/-! ## Step 1: UE Request construction and checks (clause 4.3.2.2.1) -/

/-- Header compression configuration for Control Plane CIoT 5GS optimisation. -/
@[req "REQ-23502-4.3.2.2.1-003" "REQ-23502-4.3.2.2.1-004"]
structure PduEstHeaderCompCfg where
  profile : Nat
  contextParams : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Port Management Information Container received from DS-TT. -/
@[req "REQ-23502-4.3.2.2.1-019"]
structure PduEstPortMgmtContainer where
  standardizedCaps : List Nat := []
  deploymentCaps : List Nat := []
  deriving DecidableEq, Repr

/-- Protocol Configuration Options (PCO) populated by the UE. -/
@[req "REQ-23502-4.3.2.2.1-012" "REQ-23502-4.3.2.2.1-015" "REQ-23502-4.3.2.2.1-016"
  "REQ-23502-4.3.2.2.1-018"]
structure PduEstPcoUe where
  pcscfRequested : Bool := false
  psDataOff : Bool := false
  rdsSupported : Bool := false
  ecsAddressViaNas : Bool := false
  edcSupported : Bool := false
  easRediscoverySupported : Bool := false
  deriving DecidableEq, Repr

/-- Redundancy sequence number (RSN) and PDU Session Pair ID for redundant sessions. -/
@[req "REQ-23502-4.3.2.2.1-017"]
structure PduEstRedundancyParams where
  pairId : Option Nat := none
  rsn : Option Nat := none
  deriving DecidableEq, Repr

/-- URSP rule enforcement report supplied by the UE. -/
@[req "REQ-23502-4.3.2.2.1-020"]
structure PduEstUrspReport where
  connectionCapabilities : List String := []
  deriving DecidableEq, Repr

/-- UE-side state and capabilities relevant to building a PDU Session Establishment Request. -/
structure PduEstUeContext where
  rm : DualRmState
  cm : DualCmState
  micoActive : Bool := false
  emergencySessionActive : Bool := false
  allowedNssai : List PduEstSNssai := []
  partiallyAllowedNssai : List PduEstSNssai := []
  mappingOfAllowed : List PduEstSliceMapping := []
  altMappings : List PduEstAltMapping := []
  ladnDnns : List PduEstDnn := []
  inLadnArea : List PduEstDnn := []
  locationValidSlices : List PduEstSNssai := []
  ciotHcNegotiated : Bool := false
  integrityMaxDataRate : Nat := 0
  supportsPmContainer : Bool := false
  ueDsttResidenceTime : Option Nat := none
  dsTtMacAddress : Option Nat := none
  hostsEec : Bool := false
  hostsEdc : Bool := false
  supportsEasRediscovery : Bool := false
  supportsUrspReport : Bool := false
  srtpMuxFilterSupport : Bool := false
  servingPlmnRateControlLimit : Option Nat := none
  deriving DecidableEq, Repr

/-- Intent supplied by upper layers or the application to start a PDU session. -/
structure PduEstUeIntent where
  pduId : PduEstPduId
  access : Access
  requestType : PduEstRequestType
  emergencyRequired : Bool := false
  dnn : Option PduEstDnn := none
  snssai : Option PduEstSNssai := none
  pduType : PduType := .ipv4
  requestedSscMode : Option SscMode := none
  forIms : Bool := false
  pcscfDiscoveryCfg : Bool := false
  forSscMode3 : Bool := false
  oldPduSessionId : Option PduEstPduId := none
  alwaysOnRequested : Bool := false
  dnRequestContainer : Option String := none
  hcCfg : Option PduEstHeaderCompCfg := none
  pmContainer : Option PduEstPortMgmtContainer := none
  redundancy : PduEstRedundancyParams := {}
  urspReportRequested : Bool := false
  urspReport : Option PduEstUrspReport := none
  psDataOff : Bool := false
  rdsSupported : Bool := false
  numberOfPacketFilters : Nat := 0
  deriving DecidableEq, Repr

/-- NAS PDU Session Establishment Request sent from UE to AMF (step 1). -/
structure PduEstUeRequest where
  pduId : PduEstPduId
  requestType : PduEstRequestType
  dnn : Option PduEstDnn := none
  snssai : Option PduEstSNssai := none
  altSNssai : Option PduEstSNssai := none
  hplmnSNssai : Option PduEstSNssai := none
  oldPduSessionId : Option PduEstPduId := none
  pduType : PduType := .ipv4
  requestedSscMode : Option SscMode := none
  integrityMaxDataRate : Nat := 0
  hcCfg : Option PduEstHeaderCompCfg := none
  dnRequestContainer : Option String := none
  pco : PduEstPcoUe := {}
  alwaysOnRequested : Bool := false
  dsTtMacAddress : Option Nat := none
  ueDsttResidenceTime : Option Nat := none
  pmContainer : Option PduEstPortMgmtContainer := none
  redundancy : PduEstRedundancyParams := {}
  urspReport : Option PduEstUrspReport := none
  srtpMuxFilterSupport : Bool := false
  numberOfPacketFilters : Nat := 0
  deriving DecidableEq, Repr

/-- AN encapsulation of the NAS request in an N2 message toward the AMF. -/
@[req "REQ-23502-4.3.2.2.1-005"]
structure PduEstN2Encap where
  nasRequest : PduEstUeRequest
  userLocationInfo : Option Nat
  accessType : Option Access
  deriving DecidableEq, Repr

/-- Check whether the UE is permitted to trigger establishment for the requested DNN and
S-NSSAI: blocks LADN outside its area of availability and S-NSSAIs invalid by location
availability. -/
@[req "REQ-23502-4.3.2.2.1-010" "REQ-23502-4.3.2.2.1-011"]
def pduEstUeCanTrigger (ue : PduEstUeContext) (dnn : Option PduEstDnn)
    (snssai : Option PduEstSNssai) : Bool :=
  let ladnOk := match dnn with
    | some d => !(ue.ladnDnns.contains d) || ue.inLadnArea.contains d
    | none => true
  let locOk := match snssai with
    | some s => ue.locationValidSlices.isEmpty || ue.locationValidSlices.contains s
    | none => true
  ladnOk && locOk

/-- Look up an alternative S-NSSAI replacement for a given S-NSSAI. -/
def pduEstFindAlt (maps : List PduEstAltMapping) (s : PduEstSNssai) : Option PduEstSNssai :=
  (maps.find? (fun m => m.replaced == s)).map (·.alternative)

/-- Look up the HPLMN S-NSSAI mapped to a Serving PLMN S-NSSAI. -/
def pduEstFindHplmnMap (maps : List PduEstSliceMapping) (s : PduEstSNssai) :
    Option PduEstSNssai :=
  (maps.find? (fun m => m.serving == s)).map (·.hplmn)

/-- Build the UE's PDU Session Establishment Request according to clause 4.3.2.2.1 step 1.
Returns `none` if the trigger is forbidden (LADN outside area or invalid S-NSSAI location). -/
@[req "REQ-23502-4.3.2.2.1-001" "REQ-23502-4.3.2.2.1-002" "REQ-23502-4.3.2.2.1-003"
  "REQ-23502-4.3.2.2.1-004" "REQ-23502-4.3.2.2.1-006" "REQ-23502-4.3.2.2.1-007"
  "REQ-23502-4.3.2.2.1-008" "REQ-23502-4.3.2.2.1-009" "REQ-23502-4.3.2.2.1-012"
  "REQ-23502-4.3.2.2.1-013" "REQ-23502-4.3.2.2.1-014" "REQ-23502-4.3.2.2.1-015"
  "REQ-23502-4.3.2.2.1-016" "REQ-23502-4.3.2.2.1-017" "REQ-23502-4.3.2.2.1-018"
  "REQ-23502-4.3.2.2.1-019" "REQ-23502-4.3.2.2.1-020"]
def pduEstBuildUeRequest (ue : PduEstUeContext) (intent : PduEstUeIntent) :
    Option PduEstUeRequest :=
  let reqType :=
    if intent.emergencyRequired && !ue.emergencySessionActive then .emergencyRequest
    else intent.requestType
  if !reqType.isEmergency && !pduEstUeCanTrigger ue intent.dnn intent.snssai then none
  else
    let altS := intent.snssai.bind (pduEstFindAlt ue.altMappings)
    let hplmnS := intent.snssai.bind (pduEstFindHplmnMap ue.mappingOfAllowed)
    let hc :=
      if ue.ciotHcNegotiated && intent.pduType != .unstructured then intent.hcCfg
      else none
    let oldId := if intent.forSscMode3 then intent.oldPduSessionId else none
    let pco : PduEstPcoUe := {
      pcscfRequested := intent.forIms && intent.pcscfDiscoveryCfg
      psDataOff := intent.psDataOff
      rdsSupported := intent.rdsSupported
      ecsAddressViaNas := ue.hostsEec
      edcSupported := ue.hostsEdc
      easRediscoverySupported := ue.supportsEasRediscovery
    }
    let dsTtMac :=
      if ue.supportsPmContainer && intent.pduType == .ethernet then ue.dsTtMacAddress
      else none
    let resTime :=
      if ue.supportsPmContainer && intent.pduType == .ethernet && ue.dsTtMacAddress.isSome then
        ue.ueDsttResidenceTime
      else none
    let ursp :=
      if ue.supportsUrspReport && intent.urspReportRequested then intent.urspReport
      else none
    some {
      pduId := intent.pduId
      requestType := reqType
      dnn := intent.dnn
      snssai := intent.snssai
      altSNssai := altS
      hplmnSNssai := hplmnS
      oldPduSessionId := oldId
      pduType := intent.pduType
      requestedSscMode := intent.requestedSscMode
      integrityMaxDataRate := ue.integrityMaxDataRate
      hcCfg := hc
      dnRequestContainer := intent.dnRequestContainer
      pco := pco
      alwaysOnRequested := intent.alwaysOnRequested
      dsTtMacAddress := dsTtMac
      ueDsttResidenceTime := resTime
      pmContainer := intent.pmContainer
      redundancy := intent.redundancy
      urspReport := ursp
      srtpMuxFilterSupport := ue.srtpMuxFilterSupport
      numberOfPacketFilters := intent.numberOfPacketFilters
    }

/-- UE locally deactivates MICO mode when an Emergency Request is sent. -/
@[req "REQ-23502-4.3.2.2.1-112"]
def pduEstUeDeactivateMico (ue : PduEstUeContext) (reqType : PduEstRequestType) :
    PduEstUeContext :=
  if ue.micoActive && reqType == .emergencyRequest then { ue with micoActive := false }
  else ue

/-- UE stores and applies the Serving PLMN Rate Control limit received in Accept. -/
@[req "REQ-23502-4.3.2.2.1-097"]
def pduEstUeStoreRateControl (ue : PduEstUeContext) (limit : Option Nat) : PduEstUeContext :=
  match limit with
  | some l => { ue with servingPlmnRateControlLimit := some l }
  | none => ue

/-! ## Clauses 4.3.2.2.3 and 4.3.2.2.4: NSSF / NRF SMF Discovery & Selection -/

/-- Request sent by AMF to NSSF for `Nnssf_NSSelection_Get`. -/
@[req "REQ-23502-4.3.2.2.3.2-002"]
structure PduEstNssfReq where
  servingSNssai : PduEstSNssai
  hplmnSNssai : Option PduEstSNssai := none
  supiPlmn : PduEstPlmnId
  tai : PduEstTai
  roamMode : PduEstRoamMode
  deriving DecidableEq, Repr

/-- Response returned by NSSF with selected NRF endpoint and optional NSI ID. -/
@[req "REQ-23502-4.3.2.2.3.2-003" "REQ-23502-4.3.2.2.3.3-002"]
structure PduEstNssfResp where
  nrfId : PduEstNfId
  nsiId : Option PduEstNsiId := none
  deriving DecidableEq, Repr

/-- Query sent to NRF (`Nnrf_NFDiscovery_Request`) for candidate SMF instances. -/
@[req "REQ-23502-4.3.2.2.3.2-004" "REQ-23502-4.3.2.2.3.3-003" "REQ-23502-4.3.2.2.3.3-007"]
structure PduEstNfDiscoveryReq where
  amfId : PduEstNfId
  snssai : PduEstSNssai
  supiPlmn : PduEstPlmnId
  servingPlmn : PduEstPlmnId
  dnn : PduEstDnn
  nsiId : Option PduEstNsiId := none
  hNrfId : Option PduEstNfId := none
  preferredLocality : Option String := none
  deriving DecidableEq, Repr

/-- Configuration for non-roaming / LBO SMF discovery (clause 4.3.2.2.3.2). -/
structure PduEstSmfDiscoveryCfg where
  localSmf : Option PduEstNfId := none
  nssfResult : Option PduEstNssfResp := none
  nrfCandidates : List PduEstNfId := []
  deriving DecidableEq, Repr

/-- Non-roaming / LBO SMF discovery: skips NSSF/NRF if SMF is locally configured. -/
@[req "REQ-23502-4.3.2.2.3.2-001" "REQ-23502-4.3.2.2.3.2-002" "REQ-23502-4.3.2.2.3.2-003"
  "REQ-23502-4.3.2.2.3.2-004"]
def pduEstDiscoverSmfLocalOrLbo (cfg : PduEstSmfDiscoveryCfg) : List PduEstNfId :=
  match cfg.localSmf with
  | some smf => [smf]
  | none => cfg.nrfCandidates

/-- Home-routed vNSSF configuration pointing to hNSSF (clause 4.3.2.2.3.3). -/
@[req "REQ-23502-4.3.2.2.3.3-001"]
structure PduEstVNssfCfg where
  hNssfEndpoint : Option PduEstNfId := none
  cachedResp : Option PduEstNssfResp := none
  deriving DecidableEq, Repr

/-- vNRF forwards an `Nnrf_NFDiscovery_Request` to hNRF without replacing `amfId`. -/
@[req "REQ-23502-4.3.2.2.3.3-004" "REQ-23502-4.3.2.2.3.3-008"]
def pduEstHrVnrfForward (targetHNrf : PduEstNfId) (req : PduEstNfDiscoveryReq) :
    PduEstNfDiscoveryReq :=
  { req with hNrfId := some targetHNrf }

/-- Outcome of hNRF resolution (direct profiles or delegated interrogation of another NRF). -/
@[req "REQ-23502-4.3.2.2.3.3-005" "REQ-23502-4.3.2.2.3.3-006" "REQ-23502-4.3.2.2.3.3-009"]
inductive PduEstHNrfOutcome where
  | direct (hSmfs : List PduEstNfId) (nsiId : Option PduEstNsiId)
  | delegated (otherNrf : PduEstNfId) (hSmfs : List PduEstNfId) (nsiId : Option PduEstNsiId)
  deriving DecidableEq, Repr

/-- hNRF resolves H-SMF candidates directly if cached, else delegates to another HPLMN NRF. -/
@[req "REQ-23502-4.3.2.2.3.3-005" "REQ-23502-4.3.2.2.3.3-006" "REQ-23502-4.3.2.2.3.3-009"]
def pduEstHNrfResolve (directProfiles : List PduEstNfId) (delegateNrf : Option PduEstNfId)
    (delegatedProfiles : List PduEstNfId) (nsiId : Option PduEstNsiId) : PduEstHNrfOutcome :=
  if !directProfiles.isEmpty then .direct directProfiles nsiId
  else match delegateNrf with
    | some other => .delegated other delegatedProfiles nsiId
    | none => .direct [] nsiId

/-- Select an SMF for a PDU session, honoring the same-SMF flag when multiple PDU sessions
target the same DNN and S-NSSAI (clause 4.3.2.2.4). -/
@[req "REQ-23502-4.3.2.2.4-001"]
def pduEstSelectSmf (sameSmfRequired : Bool) (existingForSliceDnn : Option PduEstNfId)
    (candidates : List PduEstNfId) : Option PduEstNfId :=
  if sameSmfRequired then
    match existingForSliceDnn with
    | some smf => some smf
    | none => candidates.head?
  else
    candidates.head?

/-! ## Steps 2-3: AMF decision and N11 message toward SMF (clause 4.3.2.2.1) -/

/-- AMF context for processing a PDU Session Establishment Request. -/
structure PduEstAmfContext where
  amfId : PduEstNfId := "amf-1"
  supi : Option PduEstSupi := none
  supiAuthenticated : Bool := true
  pei : PduEstPei := "pei-1"
  gpsi : Option PduEstGpsi := none
  rm : DualRmState
  cm : DualCmState
  emergencyRegistered : Bool := false
  micoActive : Bool := false
  allowedNssai : List PduEstSNssai := []
  partiallyAllowedNssai : List PduEstSNssai := []
  defaultSNssai : Option PduEstSNssai := none
  altMappings : List PduEstAltMapping := []
  sliceMappings : List PduEstSliceMapping := []
  nsAosRestrictedSlices : List PduEstSNssai := []
  subscribedDnns : List (PduEstSNssai × List PduEstDnn) := []
  defaultDnns : List (PduEstSNssai × PduEstDnn) := []
  wildcardAllowedSlices : List PduEstSNssai := []
  networkSupportedDnns : List PduEstDnn := []
  pcfReplaceDnn : List (PduEstDnn × PduEstDnn) := []
  pcfRejectUnsupportedDnn : Bool := true
  localCfgDnns : List (PduEstSNssai × PduEstDnn) := []
  emergencySNssai : PduEstSNssai := ⟨1, none⟩
  emergencyDnn : PduEstDnn := "sos"
  emergencySmf : Option PduEstNfId := none
  ladnDnns : List PduEstDnn := []
  ueInLadnArea : List PduEstDnn := []
  existingSessionSmf : List (PduEstPduId × PduEstNfId) := []
  smfBySliceDnn : List ((PduEstSNssai × PduEstDnn) × PduEstNfId) := []
  sameSmfRequired : Bool := false
  smfCandidates : List PduEstNfId := []
  pcfSelectionAssist : Option PduEstNfId := none
  operatorPcfId : Option PduEstNfId := none
  ratType : PduEstRatType := .nr
  nbIotActiveUpSessions : Nat := 0
  nbIotMaxUpSessions : Nat := 1
  nbIotRejectWhenMax : Bool := false
  ceModeB : Bool := false
  ceModeBRestricted : Bool := false
  satelliteBackhaul : PduEstSatBackhaul := .none
  geoSatelliteId : Option Nat := none
  disasterRoaming : Bool := false
  roamMode : PduEstRoamMode := .nonRoaming
  verifySatLocation : Bool := false
  deriving DecidableEq, Repr

/-- `Nsmf_PDUSession_CreateSMContext` / `UpdateSMContext` Request built by the AMF (step 3). -/
structure PduEstN11Request where
  isUpdate : Bool
  smfId : PduEstNfId
  pduId : PduEstPduId
  supi : Option PduEstSupi
  supiAuthenticated : Bool
  pei : PduEstPei
  gpsi : Option PduEstGpsi
  selectedDnn : PduEstDnn
  ueRequestedDnn : Option PduEstDnn
  dnnSelectionMode : PduEstDnnSelectionMode
  slices : PduEstSliceSelection
  sliceAreaRestriction : Bool
  requestType : PduEstRequestType
  oldPduSessionId : Option PduEstPduId
  access : Access
  ratType : PduEstRatType
  pcfId : Option PduEstNfId
  samePcfIndication : Bool
  ueInLadnArea : Option Bool
  cpCiotIndication : Bool
  cpOnlyIndicator : Bool
  extendedNasSmTimer : Bool
  satBackhaul : PduEstSatBackhaul
  geoSatelliteId : Option Nat
  disasterRoaming : Bool
  ueReq : PduEstUeRequest
  deriving DecidableEq, Repr

/-- Outcome of AMF step 2-3 processing. -/
inductive PduEstAmfDecision where
  | reject (cause : PduEstCause) (amfAfter : PduEstAmfContext)
  | requestDnnReplacement (oldDnn : PduEstDnn) (newDnn : PduEstDnn) (amfAfter : PduEstAmfContext)
  | proceed (n11 : PduEstN11Request) (amfAfter : PduEstAmfContext)
  deriving DecidableEq, Repr

/-- Combined allowed NSSAI list (Allowed NSSAI plus Partially Allowed NSSAI). -/
def PduEstAmfContext.allAllowedSlices (amf : PduEstAmfContext) : List PduEstSNssai :=
  amf.allowedNssai ++ amf.partiallyAllowedNssai

/-- Select the Serving PLMN S-NSSAI: if absent in the request and `allowedNssai` has a single
entry, that entry is used (REQ-23502-4.3.2.2.1-022). -/
@[req "REQ-23502-4.3.2.2.1-022"]
def pduEstSelectSNssai (amf : PduEstAmfContext) (req : PduEstUeRequest) :
    Option PduEstSliceSelection :=
  if req.requestType.isEmergency then
    some { serving := amf.emergencySNssai }
  else
    match req.snssai with
    | some s =>
      if amf.allAllowedSlices.contains s then
        let alt := match req.altSNssai with
          | some a => some a
          | none => pduEstFindAlt amf.altMappings s
        let hplmn := match req.hplmnSNssai with
          | some h => some h
          | none => pduEstFindHplmnMap amf.sliceMappings s
        some { serving := s, hplmn := hplmn, alternative := alt }
      else
        none
    | none =>
      match amf.allowedNssai with
      | [only] =>
        some { serving := only, hplmn := pduEstFindHplmnMap amf.sliceMappings only }
      | _ =>
        match amf.defaultSNssai with
        | some d =>
          if amf.allowedNssai.contains d then
            some { serving := d, hplmn := pduEstFindHplmnMap amf.sliceMappings d }
          else amf.allowedNssai.head?.map (fun s =>
            { serving := s, hplmn := pduEstFindHplmnMap amf.sliceMappings s })
        | none =>
          amf.allowedNssai.head?.map (fun s =>
            { serving := s, hplmn := pduEstFindHplmnMap amf.sliceMappings s })

/-- Lookup subscribed DNNs for a slice. -/
def pduEstSubscribedDnnsFor (amf : PduEstAmfContext) (s : PduEstSNssai) : List PduEstDnn :=
  match amf.subscribedDnns.find? (fun p => p.1 == s) with
  | some p => p.2
  | none => []

/-- True if a DNN is subscribed for a slice (explicitly or via wildcard). -/
def pduEstDnnSubscribed (amf : PduEstAmfContext) (s : PduEstSNssai) (d : PduEstDnn) : Bool :=
  (pduEstSubscribedDnnsFor amf s).contains d || amf.wildcardAllowedSlices.contains s

/-- Resolve the requested DNN and determine whether to accept, replace via PCF, or reject. -/
@[req "REQ-23502-4.3.2.2.1-023" "REQ-23502-4.3.2.2.1-024" "REQ-23502-4.3.2.2.1-025"
  "REQ-23502-4.3.2.2.1-026"]
inductive PduEstDnnResolution where
  | selected (dnn : PduEstDnn) (mode : PduEstDnnSelectionMode)
  | replaceViaPcf (oldDnn newDnn : PduEstDnn)
  | reject (cause : PduEstCause)
  deriving DecidableEq, Repr

/-- AMF DNN resolution logic covering subscription check, wildcard, replacement policy, and
network support. -/
@[req "REQ-23502-4.3.2.2.1-023" "REQ-23502-4.3.2.2.1-024" "REQ-23502-4.3.2.2.1-025"
  "REQ-23502-4.3.2.2.1-026"]
def pduEstResolveDnn (amf : PduEstAmfContext) (slice : PduEstSNssai)
    (req : PduEstUeRequest) : PduEstDnnResolution :=
  if req.requestType.isEmergency then
    .selected amf.emergencyDnn .netProvidedNotVerified
  else
    let subSlice :=
      match pduEstFindHplmnMap amf.sliceMappings slice with
      | some h => h
      | none => slice
    match req.dnn with
    | none =>
      match (amf.defaultDnns.find? (fun p => p.1 == subSlice)).map (·.2) with
      | some d => .selected d .verified
      | none =>
        match (amf.localCfgDnns.find? (fun p => p.1 == slice)).map (·.2) with
        | some d => .selected d .netProvidedNotVerified
        | none => .reject .dnnNotSupported
    | some d =>
      let inSub := pduEstDnnSubscribed amf subSlice d
      let replacement := (amf.pcfReplaceDnn.find? (fun p => p.1 == d)).map (·.2)
      let netSupported := amf.networkSupportedDnns.contains d
      match replacement with
      | some newD =>
        if inSub then .replaceViaPcf d newD
        else if !amf.pcfRejectUnsupportedDnn then .replaceViaPcf d newD
        else .reject .dnnNotSupported
      | none =>
        if inSub && netSupported then
          .selected d (if (pduEstSubscribedDnnsFor amf subSlice).contains d then .verified
                       else .ueOrNetProvidedNotVerified)
        else
          .reject .dnnNotSupported

/-- AMF step function covering steps 2 and 3 of clause 4.3.2.2.1 (and satellite verification
flag of 4.3.2.2.1-021). -/
@[req "REQ-23502-4.3.2.2.1-021" "REQ-23502-4.3.2.2.1-022" "REQ-23502-4.3.2.2.1-023"
  "REQ-23502-4.3.2.2.1-024" "REQ-23502-4.3.2.2.1-025" "REQ-23502-4.3.2.2.1-026"
  "REQ-23502-4.3.2.2.1-027" "REQ-23502-4.3.2.2.1-028" "REQ-23502-4.3.2.2.1-030"
  "REQ-23502-4.3.2.2.1-031" "REQ-23502-4.3.2.2.1-032" "REQ-23502-4.3.2.2.1-034"
  "REQ-23502-4.3.2.2.1-035" "REQ-23502-4.3.2.2.1-112"]
def pduEstAmfHandleRequest (amf : PduEstAmfContext) (encap : PduEstN2Encap) :
    PduEstAmfDecision :=
  let req := encap.nasRequest
  let access := encap.accessType.getD .threeGpp
  let amf0 :=
    if amf.micoActive && req.requestType == .emergencyRequest then
      { amf with micoActive := false }
    else amf
  let amf1 :=
    if amf0.ratType == .nrSatellite && amf0.verifySatLocation then amf0 else amf0
  if amf1.emergencyRegistered && !req.requestType.isEmergency then
    .reject .emergencyOnly amf1
  else
    match pduEstSelectSNssai amf1 req with
    | none => .reject .sliceNotAllowed amf1
    | some slices =>
      match pduEstResolveDnn amf1 slices.serving req with
      | .reject c => .reject c amf1
      | .replaceViaPcf oldD newD => .requestDnnReplacement oldD newD amf1
      | .selected dnn mode =>
        let nbIotAtMax :=
          amf1.ratType == .nbIot && amf1.nbIotActiveUpSessions ≥ amf1.nbIotMaxUpSessions
        if nbIotAtMax && amf1.nbIotRejectWhenMax then
          .reject .maxNbIotUpResources amf1
        else
          let cpCiot := nbIotAtMax
          let cpOnly := nbIotAtMax && amf1.nbIotMaxUpSessions == 0
          let existingSmf := (amf1.existingSessionSmf.find? (fun p => p.1 == req.pduId)).map (·.2)
          let smfOpt :=
            if req.requestType.isEmergency then
              match amf1.emergencySmf with
              | some s => some s
              | none => amf1.smfCandidates.head?
            else if req.requestType.isExisting then
              existingSmf
            else
              let byPair :=
                (amf1.smfBySliceDnn.find? (fun p => p.1 == (slices.serving, dnn))).map (·.2)
              pduEstSelectSmf amf1.sameSmfRequired byPair amf1.smfCandidates
          match smfOpt with
          | none =>
            .reject (if req.requestType.isExisting then .existingSessionNotFound
                     else .smfSelectionFailed) amf1
          | some smfId =>
            let extTimer := amf1.ceModeB && !amf1.ceModeBRestricted
            let pcfId := match amf1.pcfSelectionAssist with
              | some p => some p
              | none => amf1.operatorPcfId
            let geoId :=
              if amf1.satelliteBackhaul == .geo then amf1.geoSatelliteId else none
            let areaRestricted :=
              amf1.nsAosRestrictedSlices.contains slices.serving ||
              amf1.partiallyAllowedNssai.contains slices.serving
            let inLadn :=
              if amf1.ladnDnns.contains dnn then some (amf1.ueInLadnArea.contains dnn)
              else none
            let n11 : PduEstN11Request := {
              isUpdate := req.requestType.isExisting
              smfId := smfId
              pduId := req.pduId
              supi := amf1.supi
              supiAuthenticated := amf1.supiAuthenticated
              pei := amf1.pei
              gpsi := amf1.gpsi
              selectedDnn := dnn
              ueRequestedDnn := req.dnn
              dnnSelectionMode := mode
              slices := slices
              sliceAreaRestriction := areaRestricted
              requestType := req.requestType
              oldPduSessionId := req.oldPduSessionId
              access := access
              ratType := amf1.ratType
              pcfId := pcfId
              samePcfIndication := amf1.pcfSelectionAssist.isSome
              ueInLadnArea := inLadn
              cpCiotIndication := cpCiot
              cpOnlyIndicator := cpOnly
              extendedNasSmTimer := extTimer
              satBackhaul := amf1.satelliteBackhaul
              geoSatelliteId := geoId
              disasterRoaming := amf1.disasterRoaming
              ueReq := req
            }
            let amfAfter :=
              { amf1 with
                existingSessionSmf := (req.pduId, smfId) :: amf1.existingSessionSmf
                smfBySliceDnn := ((slices.serving, dnn), smfId) :: amf1.smfBySliceDnn }
            .proceed n11 amfAfter

/-! ## Step 4, 16c, 21: UDM subscription query, registration and unsubscription -/

/-- Slice Usage Policy returned by UDM or PCF for non-roaming on-demand slices. -/
@[req "REQ-23502-4.3.2.2.1-037" "REQ-23502-4.3.2.2.1-053"]
structure PduEstSliceUsagePolicy where
  onDemand : Bool := false
  inactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Session Management subscription data retrieved from UDM/UDR. -/
@[req "REQ-23502-4.3.2.2.1-036" "REQ-23502-4.3.2.2.1-037" "REQ-23502-4.3.2.2.1-039"]
structure PduEstSubData where
  allowedSNssais : List PduEstSNssai := []
  allowedDnns : List PduEstDnn := []
  wildcardDnn : Bool := false
  allowedPduTypes : List PduType := [.ipv4, .ipv6, .ipv4v6]
  sscSub : SscSubscription := ⟨[.m1], .m1⟩
  staticIp : Option String := none
  ipIndex : Option Nat := none
  redundancyAllowed : Bool := true
  sliceUsagePolicy : Option PduEstSliceUsagePolicy := none
  deriving Repr

/-- Helper checking whether a DNN is permitted by the subscription data. -/
def PduEstSubData.dnnAllowed (sub : PduEstSubData) (dnn : PduEstDnn) : Bool :=
  sub.allowedDnns.contains dnn || sub.wildcardDnn

/-- Helper checking whether an S-NSSAI is permitted by the subscription data. -/
def PduEstSubData.snssaiAllowed (sub : PduEstSubData) (s : PduEstSNssai) : Bool :=
  sub.allowedSNssais.contains s

/-- Active UDM registration entry for a PDU session. -/
structure PduEstUdmReg where
  supi : PduEstSupi
  pduId : PduEstPduId
  smfId : PduEstNfId
  dnn : PduEstDnn
  snssai : PduEstSNssai
  emergency : Bool := false
  deriving DecidableEq, Repr

/-- UDM state tracking UDR queries, SDM subscriptions, UDR subscriptions and UECM entries. -/
structure PduEstUdmState where
  udrQueried : List (PduEstSupi × PduEstDnn × PduEstSNssai) := []
  udrSubscriptions : List (PduEstSupi × PduEstDnn × PduEstSNssai) := []
  sdmSubscriptions : List (PduEstSupi × PduEstDnn × PduEstSNssai) := []
  uecmRegistrations : List PduEstUdmReg := []
  deriving DecidableEq, Repr

/-- UDM handles `Nudm_SDM_Get` / `Nudm_SDM_Subscribe` by optionally querying and subscribing
to UDR (step 4). -/
@[req "REQ-23502-4.3.2.2.1-036" "REQ-23502-4.3.2.2.1-037" "REQ-23502-4.3.2.2.1-039"]
def pduEstUdmGetSmData (udm : PduEstUdmState) (supi : PduEstSupi) (dnn : PduEstDnn)
    (hplmnSNssai : PduEstSNssai) (subscribe : Bool) : PduEstUdmState :=
  let key := (supi, dnn, hplmnSNssai)
  { udm with
    udrQueried := key :: udm.udrQueried
    udrSubscriptions := if subscribe then key :: udm.udrSubscriptions else udm.udrSubscriptions
    sdmSubscriptions := if subscribe then key :: udm.sdmSubscriptions else udm.sdmSubscriptions }

/-- UDM handles `Nudm_UECM_Registration` (step 16c / 12c). Emergency sessions are registered
only for authenticated non-roaming UEs when configured by the operator. -/
@[req "REQ-23502-4.3.2.2.1-118" "REQ-23502-4.3.2.2.1-119" "REQ-23502-4.3.2.2.1-120"
  "REQ-23502-4.3.2.2.1-121" "REQ-23502-4.3.2.2.2-022"]
def pduEstUdmRegister (udm : PduEstUdmState) (supi : PduEstSupi) (pduId : PduEstPduId)
    (smfId : PduEstNfId) (dnn : PduEstDnn) (hplmnSNssai : PduEstSNssai)
    (isEmergency authenticated isRoaming opCfgEmergencyReg : Bool) :
    PduEstUdmState × Bool :=
  if !authenticated || (isEmergency && isRoaming) then
    (udm, false)
  else if isEmergency && !opCfgEmergencyReg then
    (udm, false)
  else
    let entry : PduEstUdmReg := {
      supi := supi, pduId := pduId, smfId := smfId
      dnn := dnn, snssai := hplmnSNssai, emergency := isEmergency
    }
    ({ udm with uecmRegistrations := entry :: udm.uecmRegistrations }, true)

/-- UDM handles `Nudm_SDM_Unsubscribe` and optionally `Nudr_DM_Unsubscribe` on failure (step 21). -/
@[req "REQ-23502-4.3.2.2.1-126"]
def pduEstUdmUnsubscribe (udm : PduEstUdmState) (supi : PduEstSupi) (dnn : PduEstDnn)
    (hplmnSNssai : PduEstSNssai) : PduEstUdmState :=
  let key := (supi, dnn, hplmnSNssai)
  { udm with
    sdmSubscriptions := udm.sdmSubscriptions.filter (fun k => k != key)
    udrSubscriptions := udm.udrSubscriptions.filter (fun k => k != key) }

/-! ## Steps 7, 9, 20: PCF SM Policy Association -/

/-- Request sent by SMF to PCF during SM Policy Association Establishment. -/
@[req "REQ-23502-4.3.2.2.1-045" "REQ-23502-4.3.2.2.1-046" "REQ-23502-4.3.2.2.1-047"
  "REQ-23502-4.3.2.2.1-048" "REQ-23502-4.3.2.2.1-049"]
structure PduEstPcfReq where
  pcfId : PduEstNfId
  snssai : PduEstSNssai
  altSNssai : Option PduEstSNssai := none
  dnn : PduEstDnn
  dataOffStatus : Option Bool := none
  srtpMuxFilterSupport : Bool := false
  gpsi : Option PduEstGpsi := none
  pvsAddresses : List String := []
  onboardingIndication : Bool := false
  urspReport : Option PduEstUrspReport := none
  deriving DecidableEq, Repr

/-- Default PCC rule returned by PCF. -/
structure PduEstPccRule where
  qfi : PduEstQfi
  moqRequested : Bool := false
  ulProtocolDescription : Option String := none
  deriving DecidableEq, Repr

/-- Response returned by PCF during SM Policy Association Establishment or Modification. -/
@[req "REQ-23502-4.3.2.2.1-050" "REQ-23502-4.3.2.2.1-051" "REQ-23502-4.3.2.2.1-052"
  "REQ-23502-4.3.2.2.1-053" "REQ-23502-4.3.2.2.1-060" "REQ-23502-4.3.2.2.1-061"
  "REQ-23502-4.3.2.2.1-062"]
structure PduEstPcfResp where
  pccRules : List PduEstPccRule := []
  tsnBridgeRouterTrigger : Bool := false
  sliceUsagePolicy : Option PduEstSliceUsagePolicy := none
  urspNotifiedToUePcf : Bool := false
  policyUpdated : Bool := false
  deriving DecidableEq, Repr

/-- PCF SM Policy Association Establishment (step 7b). -/
@[req "REQ-23502-4.3.2.2.1-045" "REQ-23502-4.3.2.2.1-046" "REQ-23502-4.3.2.2.1-047"
  "REQ-23502-4.3.2.2.1-048" "REQ-23502-4.3.2.2.1-049" "REQ-23502-4.3.2.2.1-050"
  "REQ-23502-4.3.2.2.1-051" "REQ-23502-4.3.2.2.1-052" "REQ-23502-4.3.2.2.1-053"]
def pduEstPcfEstablish (req : PduEstPcfReq) (roamMode : PduEstRoamMode)
    (tsnDnn : Bool) (sliceUsageControl : Bool) (onDemand : Bool)
    (inactivityTimer : Option Nat) (defaultRules : List PduEstPccRule) : PduEstPcfResp :=
  { pccRules := defaultRules
    tsnBridgeRouterTrigger := tsnDnn
    sliceUsagePolicy :=
      if roamMode == .nonRoaming && sliceUsageControl then
        some { onDemand := onDemand, inactivityTimer := inactivityTimer }
      else none
    urspNotifiedToUePcf := req.urspReport.isSome
    policyUpdated := true }

/-- PCF SM Policy Association Modification (steps 9 and 20). -/
@[req "REQ-23502-4.3.2.2.1-058" "REQ-23502-4.3.2.2.1-059" "REQ-23502-4.3.2.2.1-060"
  "REQ-23502-4.3.2.2.1-061" "REQ-23502-4.3.2.2.1-062" "REQ-23502-4.3.2.2.1-123"
  "REQ-23502-4.3.2.2.1-124"]
def pduEstPcfModify (prev : PduEstPcfResp) (urspReport : Option PduEstUrspReport)
    (detNetMtu : Option Nat) : PduEstPcfResp × Option Nat :=
  ({ prev with
     urspNotifiedToUePcf := prev.urspNotifiedToUePcf || urspReport.isSome
     policyUpdated := true },
   detNetMtu)

/-! ## Step 10 & 16: UPF state and N4 Session Establishment/Modification -/

/-- UPF candidate descriptor used by SMF during UPF selection (step 8). -/
structure PduEstUpfProfile where
  upfId : PduEstNfId
  supportsNwTt : Bool := false
  supportsPduSetMarking : Bool := false
  supportsMoqRelay : Bool := false
  supportsEventExposure : Bool := false
  deriving DecidableEq, Repr

/-- N4 Session Establishment/Modification Request from SMF to UPF. -/
@[req "REQ-23502-4.3.2.2.1-063" "REQ-23502-4.3.2.2.1-064" "REQ-23502-4.3.2.2.1-065"
  "REQ-23502-4.3.2.2.1-066" "REQ-23502-4.3.2.2.1-067"]
structure PduEstN4Req where
  pduId : PduEstPduId
  servingPlmnRateControl : Option Nat := none
  l4sEcnMarkingQfis : List PduEstQfi := []
  dnn : Option PduEstDnn := none
  snssai : Option PduEstSNssai := none
  networkInstance : Option String := none
  anTunnelInfo : Option PduEstTunnelInfo := none
  deriving DecidableEq, Repr

/-- UPF state for one PDU session. -/
structure PduEstUpfState where
  sessions : List PduEstPduId := []
  cnTunnelMap : List (PduEstPduId × PduEstTunnelInfo) := []
  anTunnelMap : List (PduEstPduId × PduEstTunnelInfo) := []
  rateControlMap : List (PduEstPduId × Nat) := []
  bufferedDlPackets : List (PduEstPduId × Nat) := []
  deliveredDlPackets : List (PduEstPduId × Nat) := []
  deriving DecidableEq, Repr

/-- UPF processes N4 Session Establishment (step 10). -/
@[req "REQ-23502-4.3.2.2.1-063" "REQ-23502-4.3.2.2.1-064" "REQ-23502-4.3.2.2.1-065"
  "REQ-23502-4.3.2.2.1-066" "REQ-23502-4.3.2.2.1-067"]
def pduEstUpfEstablish (upf : PduEstUpfState) (req : PduEstN4Req)
    (allocatedCnTunnel : PduEstTunnelInfo) : PduEstUpfState :=
  { upf with
    sessions := req.pduId :: upf.sessions
    cnTunnelMap := (req.pduId, allocatedCnTunnel) :: upf.cnTunnelMap
    rateControlMap := match req.servingPlmnRateControl with
      | some r => (req.pduId, r) :: upf.rateControlMap
      | none => upf.rateControlMap }

/-- UPF processes N4 Session Modification with AN tunnel info and flushes buffered DL packets
(step 16a/16b). -/
@[req "REQ-23502-4.3.2.2.1-117"]
def pduEstUpfModifyAndFlush (upf : PduEstUpfState) (pduId : PduEstPduId)
    (anTunnel : PduEstTunnelInfo) : PduEstUpfState :=
  let toDeliver := upf.bufferedDlPackets.filter (fun p => p.1 == pduId)
  let remaining := upf.bufferedDlPackets.filter (fun p => p.1 != pduId)
  { upf with
    anTunnelMap := (pduId, anTunnel) :: upf.anTunnelMap
    bufferedDlPackets := remaining
    deliveredDlPackets := toDeliver ++ upf.deliveredDlPackets }

/-- UPF releases an N4 session and removes all associated entries. -/
def pduEstUpfRelease (upf : PduEstUpfState) (pduId : PduEstPduId) : PduEstUpfState :=
  { upf with
    sessions := upf.sessions.filter (· != pduId)
    cnTunnelMap := upf.cnTunnelMap.filter (fun p => p.1 != pduId)
    anTunnelMap := upf.anTunnelMap.filter (fun p => p.1 != pduId)
    rateControlMap := upf.rateControlMap.filter (fun p => p.1 != pduId) }

/-! ## Steps 11-15: N2 SM information, N1 SM Accept/Reject, and (R)AN handling -/

/-- Mutually exclusive per-QoS-flow NG-RAN request (clause 4.3.2.2.1 step 11). -/
@[req "REQ-23502-4.3.2.2.1-079" "REQ-23502-4.3.2.2.1-080" "REQ-23502-4.3.2.2.1-081"
  "REQ-23502-4.3.2.2.1-082"]
inductive PduEstRanQosRequest where
  | none
  | l4sEcnInRan
  | congestionMonitoring
  | l4sEcnInUpfInfo
  deriving DecidableEq, Repr

/-- Per-QoS-flow non-3GPP (N3IWF/TNGF) request. -/
@[req "REQ-23502-4.3.2.2.1-083" "REQ-23502-4.3.2.2.1-084"]
inductive PduEstNon3gppQosRequest where
  | none
  | l4sEcnInNon3gpp
  deriving DecidableEq, Repr

/-- QoS profile entry carried in N2 SM information. -/
structure PduEstQosProfile where
  qfi : PduEstQfi
  redundantTransmission : Bool := false
  ranRequest : PduEstRanQosRequest := .none
  non3gppRequest : PduEstNon3gppQosRequest := .none
  deriving DecidableEq, Repr

/-- N2 SM information forwarded by the AMF to the (R)AN (step 11 -> 12). -/
@[req "REQ-23502-4.3.2.2.1-069" "REQ-23502-4.3.2.2.1-070" "REQ-23502-4.3.2.2.1-071"
  "REQ-23502-4.3.2.2.1-073" "REQ-23502-4.3.2.2.1-074" "REQ-23502-4.3.2.2.1-075"
  "REQ-23502-4.3.2.2.1-076" "REQ-23502-4.3.2.2.1-077" "REQ-23502-4.3.2.2.1-085"]
structure PduEstN2SmInfo where
  pduId : PduEstPduId
  cnTunnelInfo : PduEstTunnelInfo
  qosProfiles : List PduEstQosProfile
  servingSNssai : PduEstSNssai
  hplmnSNssai : Option PduEstSNssai := none
  dnn : PduEstDnn
  upSecurityPolicy : PduEstUpPolicy := .preferred
  redundancy : PduEstRedundancyParams := {}
  tlContainer : Option String := none
  deriving DecidableEq, Repr

/-- N1 SM PDU Session Establishment Accept message (step 11). -/
@[req "REQ-23502-4.3.2.2.1-086" "REQ-23502-4.3.2.2.1-087" "REQ-23502-4.3.2.2.1-088"
  "REQ-23502-4.3.2.2.1-089" "REQ-23502-4.3.2.2.1-090" "REQ-23502-4.3.2.2.1-091"
  "REQ-23502-4.3.2.2.1-092" "REQ-23502-4.3.2.2.1-093" "REQ-23502-4.3.2.2.1-095"
  "REQ-23502-4.3.2.2.1-096" "REQ-23502-4.3.2.2.1-098" "REQ-23502-4.3.2.2.1-099"
  "REQ-23502-4.3.2.2.1-100" "REQ-23502-4.3.2.2.1-101" "REQ-23502-4.3.2.2.1-102"
  "REQ-23502-4.3.2.2.1-103" "REQ-23502-4.3.2.2.1-104" "REQ-23502-4.3.2.2.1-106"]
structure PduEstN1Accept where
  pduId : PduEstPduId
  selectedPduType : PduType
  selectedSscMode : SscMode
  servingSNssai : PduEstSNssai
  hplmnSNssai : Option PduEstSNssai := none
  dnn : PduEstDnn
  allocatedIp : Option String := none
  ipv6Prefix : Option String := none
  qosRuleCount : Nat := 1
  ulProtocolDescriptions : List String := []
  pcscfAddresses : List String := []
  alwaysOnGranted : Option Bool := none
  headerCompCfg : Option PduEstHeaderCompCfg := none
  headerCompContextAck : Bool := false
  controlPlaneOnly : Bool := false
  smallDataRateControl : Option Nat := none
  servingPlmnRateControl : Option Nat := none
  rdsEnabled : Bool := false
  niddMaxPacketSize : Option Nat := none
  ecsAddressInfo : Option String := none
  edcPolicy : Option String := none
  non3gppQosAssist : Option String := none
  deriving DecidableEq, Repr

/-- N1 SM container sent from SMF to AMF (Accept or Reject). -/
inductive PduEstN1Container where
  | accept (msg : PduEstN1Accept)
  | reject (cause : PduEstCause)
  deriving DecidableEq, Repr

/-- `Namf_Communication_N1N2MessageTransfer` payload from SMF to AMF (step 11). -/
@[req "REQ-23502-4.3.2.2.1-105"]
structure PduEstN1N2Transfer where
  pduId : PduEstPduId
  n1 : PduEstN1Container
  n2 : Option PduEstN2SmInfo
  deriving DecidableEq, Repr

/-- Build a reject N1N2 transfer: always includes N1 Reject and omits N2 SM information. -/
@[req "REQ-23502-4.3.2.2.1-105"]
def pduEstBuildRejectTransfer (pduId : PduEstPduId) (cause : PduEstCause) :
    PduEstN1N2Transfer :=
  { pduId := pduId, n1 := .reject cause, n2 := none }

/-- (R)AN response to N2 PDU Session Request (steps 13-14). -/
@[req "REQ-23502-4.3.2.2.1-107" "REQ-23502-4.3.2.2.1-108" "REQ-23502-4.3.2.2.1-111"
  "REQ-23502-4.3.2.2.1-113"]
structure PduEstRanResponse where
  nasForwardedToUe : Bool
  resourceAdditionsIncluded : Bool
  anTunnelInfo : Option PduEstTunnelInfo := none
  acceptedQfis : List PduEstQfi := []
  rejectedQfis : List PduEstQfi := []
  upSetupFailed : Bool := false
  upEnforcementNotFulfilled : Bool := false
  deriving DecidableEq, Repr

/-- (R)AN executes step 13-14: forwards the NAS message to the UE only when AN resource
additions succeeded; optional CN-assisted RAN tuning may be supplied by the AMF. -/
@[req "REQ-23502-4.3.2.2.1-107" "REQ-23502-4.3.2.2.1-108" "REQ-23502-4.3.2.2.1-111"
  "REQ-23502-4.3.2.2.1-113"]
def pduEstRanHandleN2 (n2 : Option PduEstN2SmInfo) (_cnAssistedTuning : Option String)
    (resourcesOk : Bool) (anTunnel : Option PduEstTunnelInfo)
    (rejectedQfis : List PduEstQfi) (upEnforcementNotFulfilled : Bool) : PduEstRanResponse :=
  match n2 with
  | none =>
    { nasForwardedToUe := true
      resourceAdditionsIncluded := false }
  | some info =>
    let allQfis := info.qosProfiles.map (·.qfi)
    let accepted := allQfis.filter (fun q => !rejectedQfis.contains q)
    let fwd := resourcesOk && !upEnforcementNotFulfilled
    { nasForwardedToUe := fwd
      resourceAdditionsIncluded := fwd
      anTunnelInfo := if fwd then anTunnel else none
      acceptedQfis := if fwd then accepted else []
      rejectedQfis := rejectedQfis
      upSetupFailed := !resourcesOk
      upEnforcementNotFulfilled := upEnforcementNotFulfilled }

/-! ## SMF context, validation, selection and cleanup (clause 4.3.2.2.1) -/

/-- Allocated SMF-side context for one PDU session. -/
structure PduEstSmContext where
  pduId : PduEstPduId
  supi : Option PduEstSupi
  servingSNssai : PduEstSNssai
  hplmnSNssai : PduEstSNssai
  dnn : PduEstDnn
  selectedPduType : PduType
  selectedSscMode : SscMode
  alwaysOn : Bool := false
  pcfId : Option PduEstNfId := none
  selectedUpf : Option PduEstNfId := none
  n4SessionActive : Bool := false
  allocatedIp : Option String := none
  ipv6Prefix : Option String := none
  udmSubscribed : Bool := false
  udmRegistered : Bool := false
  secondaryAuthPerformed : Bool := false
  extendedNasSmTimer : Bool := false
  cdrControlPlaneOnly : Bool := false
  qosProfiles : List PduEstQosProfile := []
  established : Bool := false
  released : Bool := false
  mobilityEventSubscribed : Bool := false
  cnAssistedTuningSent : Bool := false
  deriving DecidableEq, Repr

/-- SMF configuration and local policies. -/
structure PduEstSmfConfig where
  smfId : PduEstNfId := "smf-1"
  localSscMode : Option SscMode := none
  localPolicyAccepts : Bool := true
  localAlwaysOnPolicy : Bool := true
  smfForcesAlwaysOn : Bool := false
  acceptWithoutRedundancy : Bool := true
  minIntegrityRateWhenRequired : Nat := 0
  upSecurityPolicy : PduEstUpPolicy := .preferred
  useDynamicPcc : Bool := true
  defaultPcfId : Option PduEstNfId := some "pcf-1"
  existingPcfId : Option PduEstNfId := none
  upfCatalog : List PduEstUpfProfile := []
  needsNwTt : Bool := false
  needsPduSetMarking : Bool := false
  servingPlmnRateControl : Option Nat := none
  smallDataRateControl : Option Nat := none
  rdsEnabled : Bool := false
  niddMaxPacketSize : Option Nat := none
  headerCompSupported : Bool := true
  useLocalInsteadOfSdm : Bool := false
  allocateIpv6ForUnstructured : Bool := false
  ecsAddressInfo : Option String := none
  edcPolicy : Option String := none
  non3gppQosAssist : Option String := none
  enableL4sInUpf : Bool := false
  deriving DecidableEq, Repr

/-- SMF decision on whether to consult UDM subscription data or local configuration using DNN
Selection Mode (REQs 4.3.2.2.1-029 and 4.3.2.2.1-038). -/
@[req "REQ-23502-4.3.2.2.1-029" "REQ-23502-4.3.2.2.1-038"]
def pduEstSmfNeedsSdm (cfg : PduEstSmfConfig) (mode : PduEstDnnSelectionMode) : Bool :=
  match mode with
  | .verified => true
  | .ueOrNetProvidedNotVerified | .netProvidedNotVerified => !cfg.useLocalInsteadOfSdm

/-- SMF UPF selection honoring NW-TT, PDU Set marking, and MoQ relay requirements (step 8). -/
@[req "REQ-23502-4.3.2.2.1-055" "REQ-23502-4.3.2.2.1-056" "REQ-23502-4.3.2.2.1-057"]
def pduEstSmfSelectUpf (cfg : PduEstSmfConfig) (pccRules : List PduEstPccRule) :
    Option PduEstUpfProfile :=
  let moqNeeded := pccRules.any (·.moqRequested)
  let exact := cfg.upfCatalog.find? (fun u =>
    (!moqNeeded || u.supportsMoqRelay) &&
    (!cfg.needsNwTt || u.supportsNwTt) &&
    (!cfg.needsPduSetMarking || u.supportsPduSetMarking))
  match exact with
  | some u => some u
  | none =>
    if moqNeeded then
      cfg.upfCatalog.find? (·.supportsMoqRelay)
        |>.orElse (fun () => cfg.upfCatalog.head?)
    else
      cfg.upfCatalog.head?

/-- PCF selection honoring existing-session rule (reuse existing PCF). -/
@[req "REQ-23502-4.3.2.2.1-043" "REQ-23502-4.3.2.2.1-044"]
def pduEstSmfSelectPcf (cfg : PduEstSmfConfig) (n11 : PduEstN11Request) :
    Option PduEstNfId :=
  if n11.requestType.isExisting then
    cfg.existingPcfId
  else if cfg.useDynamicPcc then
    match n11.pcfId with
    | some p => some p
    | none => cfg.defaultPcfId
  else
    none

/-- Decide whether secondary authentication is performed: never for Emergency sessions. -/
@[req "REQ-23502-4.3.2.2.1-042"]
def pduEstSmfShouldSecondaryAuth (reqType : PduEstRequestType) (dnAuthRequired : Bool) : Bool :=
  !reqType.isEmergency && !reqType.isExisting && dnAuthRequired

/-- Outcome of the SMF create/validate step (steps 4-11). -/
inductive PduEstSmfResult where
  | accepted (ctx : PduEstSmContext) (transfer : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
      (pcfResp : Option PduEstPcfResp)
  | rejected (cause : PduEstCause) (transfer : PduEstN1N2Transfer) (ctx : Option PduEstSmContext)
  deriving DecidableEq, Repr

/-- SMF creates and validates a PDU session (steps 3-11 of clause 4.3.2.2.1). Reuses
`selectSscMode` and `alwaysOnDecision` from `FiveGLean.TS23501.Session`. -/
@[req "REQ-23502-4.3.2.2.1-033" "REQ-23502-4.3.2.2.1-040" "REQ-23502-4.3.2.2.1-041"
  "REQ-23502-4.3.2.2.1-042" "REQ-23502-4.3.2.2.1-043" "REQ-23502-4.3.2.2.1-044"
  "REQ-23502-4.3.2.2.1-054" "REQ-23502-4.3.2.2.1-063" "REQ-23502-4.3.2.2.1-064"
  "REQ-23502-4.3.2.2.1-065" "REQ-23502-4.3.2.2.1-066" "REQ-23502-4.3.2.2.1-067"
  "REQ-23502-4.3.2.2.1-069" "REQ-23502-4.3.2.2.1-070" "REQ-23502-4.3.2.2.1-071"
  "REQ-23502-4.3.2.2.1-073" "REQ-23502-4.3.2.2.1-074" "REQ-23502-4.3.2.2.1-075"
  "REQ-23502-4.3.2.2.1-076" "REQ-23502-4.3.2.2.1-077" "REQ-23502-4.3.2.2.1-085"
  "REQ-23502-4.3.2.2.1-086" "REQ-23502-4.3.2.2.1-087" "REQ-23502-4.3.2.2.1-088"
  "REQ-23502-4.3.2.2.1-089" "REQ-23502-4.3.2.2.1-090" "REQ-23502-4.3.2.2.1-091"
  "REQ-23502-4.3.2.2.1-092" "REQ-23502-4.3.2.2.1-093" "REQ-23502-4.3.2.2.1-094"
  "REQ-23502-4.3.2.2.1-095" "REQ-23502-4.3.2.2.1-096" "REQ-23502-4.3.2.2.1-098"
  "REQ-23502-4.3.2.2.1-099" "REQ-23502-4.3.2.2.1-100" "REQ-23502-4.3.2.2.1-101"
  "REQ-23502-4.3.2.2.1-102" "REQ-23502-4.3.2.2.1-103" "REQ-23502-4.3.2.2.1-104"
  "REQ-23502-4.3.2.2.1-105" "REQ-23502-4.3.2.2.1-106"]
def pduEstSmfCreateSession (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuthRequired : Bool)
    (defaultRules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (allocatedIp : Option String) (pcscfAddrs : List String)
    (tsnDnn : Bool) (sliceUsageControl : Bool) (onDemand : Bool)
    (inactivityTimer : Option Nat) : PduEstSmfResult :=
  let hplmnS := n11.slices.hplmn.getD n11.slices.serving
  let req := n11.ueReq
  let rej := fun (c : PduEstCause) =>
    PduEstSmfResult.rejected c (pduEstBuildRejectTransfer n11.pduId c) none
  if !sub.snssaiAllowed hplmnS then rej .sliceNotAllowed
  else if !sub.dnnAllowed n11.selectedDnn then rej .dnnNotSupported
  else if n11.ueInLadnArea == some false then rej .ladnOutOfArea
  else if !cfg.localPolicyAccepts then rej .localPolicyReject
  else if !sub.allowedPduTypes.contains req.pduType then rej .pduTypeNotAllowed
  else if (req.redundancy.pairId.isSome || req.redundancy.rsn.isSome) &&
          !sub.redundancyAllowed && !cfg.acceptWithoutRedundancy then
    rej .redundancyNotAllowed
  else if cfg.upSecurityPolicy == .required &&
          req.integrityMaxDataRate < cfg.minIntegrityRateWhenRequired then
    rej .integrityRateTooLow
  else
    let sscReq : SscRequest := {
      ueMode := if n11.requestType.isEmergency then some .m1 else req.requestedSscMode
      pduType := req.pduType
      staticIp := sub.staticIp.isSome
      sub := sub.sscSub
      localMode := cfg.localSscMode
    }
    match selectSscMode sscReq with
    | .rejected _ => rej .sscModeNotAllowed
    | .accepted ssc =>
      let secAuth := pduEstSmfShouldSecondaryAuth n11.requestType dnAuthRequired
      let pcfOpt := pduEstSmfSelectPcf cfg n11
      let pcfResp := pcfOpt.map fun pid =>
        pduEstPcfEstablish
          { pcfId := pid
            snssai := n11.slices.serving
            altSNssai := n11.slices.alternative
            dnn := n11.selectedDnn
            dataOffStatus := some req.pco.psDataOff
            srtpMuxFilterSupport := req.srtpMuxFilterSupport
            gpsi := n11.gpsi
            urspReport := req.urspReport }
          roamMode tsnDnn sliceUsageControl onDemand inactivityTimer defaultRules
      let rules := (pcfResp.map (·.pccRules)).getD defaultRules
      let upfOpt := pduEstSmfSelectUpf cfg rules
      let alwaysOnReq : AlwaysOnRequest := {
        ueRequested := req.alwaysOnRequested
        smfPolicyOk := cfg.localAlwaysOnPolicy
        homeRouted := false
        vsmfOk := true
      }
      let alwaysOnAccepted := alwaysOnDecision alwaysOnReq
      let alwaysOnGranted : Option Bool :=
        if req.alwaysOnRequested then some alwaysOnAccepted
        else if cfg.smfForcesAlwaysOn then some true
        else none
      let alwaysOnFinal := alwaysOnAccepted || cfg.smfForcesAlwaysOn
      let hcOut :=
        if n11.cpCiotIndication && cfg.headerCompSupported then req.hcCfg else none
      let hcAck := hcOut.bind (·.contextParams) |>.isSome
      let ipOut :=
        if req.pduType.isIp then
          match sub.staticIp with
          | some s => some s
          | none => allocatedIp
        else none
      let ipv6Pfx :=
        if req.pduType == .unstructured && cfg.allocateIpv6ForUnstructured then
          some "2001:db8:n6::/64"
        else if req.pduType.hasIpv6 then
          some "2001:db8::/64"
        else none
      let qosProfiles : List PduEstQosProfile := rules.map fun r =>
        { qfi := r.qfi
          redundantTransmission := req.redundancy.rsn.isSome && sub.redundancyAllowed
          ranRequest := if cfg.enableL4sInUpf then .l4sEcnInUpfInfo else .none
          non3gppRequest := if n11.access == .nonThreeGpp && cfg.enableL4sInUpf
                            then .l4sEcnInNon3gpp else .none }
      let n2 : Option PduEstN2SmInfo :=
        if n11.cpCiotIndication then none
        else some {
          pduId := n11.pduId
          cnTunnelInfo := cnTunnel
          qosProfiles := qosProfiles
          servingSNssai := n11.slices.alternative.getD n11.slices.serving
          hplmnSNssai := n11.slices.hplmn
          dnn := n11.selectedDnn
          upSecurityPolicy := cfg.upSecurityPolicy
          redundancy := req.redundancy
        }
      let ulDescs := rules.filterMap (·.ulProtocolDescription)
      let n1Accept : PduEstN1Accept := {
        pduId := n11.pduId
        selectedPduType := req.pduType
        selectedSscMode := ssc
        servingSNssai := n11.slices.alternative.getD n11.slices.serving
        hplmnSNssai := n11.slices.hplmn
        dnn := n11.selectedDnn
        allocatedIp := ipOut
        ipv6Prefix := ipv6Pfx
        qosRuleCount := rules.length
        ulProtocolDescriptions := ulDescs
        pcscfAddresses := if req.pco.pcscfRequested then pcscfAddrs else []
        alwaysOnGranted := alwaysOnGranted
        headerCompCfg := hcOut
        headerCompContextAck := hcAck
        controlPlaneOnly := n11.cpOnlyIndicator
        smallDataRateControl := cfg.smallDataRateControl
        servingPlmnRateControl := cfg.servingPlmnRateControl
        rdsEnabled := req.pco.rdsSupported && cfg.rdsEnabled
        niddMaxPacketSize := cfg.niddMaxPacketSize
        ecsAddressInfo := if req.pco.ecsAddressViaNas then cfg.ecsAddressInfo else none
        edcPolicy := if req.pco.edcSupported then cfg.edcPolicy else none
        non3gppQosAssist := cfg.non3gppQosAssist
      }
      let n4 : Option PduEstN4Req :=
        upfOpt.map fun _ =>
          { pduId := n11.pduId
            servingPlmnRateControl := cfg.servingPlmnRateControl
            l4sEcnMarkingQfis := if cfg.enableL4sInUpf then rules.map (·.qfi) else []
            dnn := some n11.selectedDnn
            snssai := some n11.slices.serving }
      let ctx : PduEstSmContext := {
        pduId := n11.pduId
        supi := n11.supi
        servingSNssai := n11.slices.serving
        hplmnSNssai := hplmnS
        dnn := n11.selectedDnn
        selectedPduType := req.pduType
        selectedSscMode := ssc
        alwaysOn := alwaysOnFinal
        pcfId := pcfOpt
        selectedUpf := upfOpt.map (·.upfId)
        n4SessionActive := n4.isSome
        allocatedIp := ipOut
        ipv6Prefix := ipv6Pfx
        udmSubscribed := pduEstSmfNeedsSdm cfg n11.dnnSelectionMode
        udmRegistered := false
        secondaryAuthPerformed := secAuth
        extendedNasSmTimer := n11.extendedNasSmTimer
        cdrControlPlaneOnly := n11.cpOnlyIndicator
        qosProfiles := qosProfiles
        established := false
        released := false
      }
      .accepted ctx { pduId := n11.pduId, n1 := .accept n1Accept, n2 := n2 } n4 pcfResp

/-- Clean up all SMF-allocated resources and UDM subscription on failure after step 4
(steps 18 and 21). -/
@[req "REQ-23502-4.3.2.2.1-125" "REQ-23502-4.3.2.2.1-126"]
def pduEstSmfCleanupOnFailure (ctx : PduEstSmContext) (upf : PduEstUpfState)
    (udm : PduEstUdmState) : PduEstSmContext × PduEstUpfState × PduEstUdmState :=
  let upf' := pduEstUpfRelease upf ctx.pduId
  let udm' := match ctx.supi with
    | some supi => pduEstUdmUnsubscribe udm supi ctx.dnn ctx.hplmnSNssai
    | none => udm
  let ctx' : PduEstSmContext := {
    ctx with
    n4SessionActive := false
    allocatedIp := none
    ipv6Prefix := none
    pcfId := none
    udmSubscribed := false
    udmRegistered := false
    qosProfiles := []
    established := false
    released := true
  }
  (ctx', upf', udm')

/-- SMF handles the N2 PDU Session Response from (R)AN (step 15). -/
@[req "REQ-23502-4.3.2.2.1-114" "REQ-23502-4.3.2.2.1-115" "REQ-23502-4.3.2.2.1-116"]
def pduEstSmfHandleN2Response (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upPolicy : PduEstUpPolicy) (upf : PduEstUpfState) (udm : PduEstUdmState) :
    PduEstSmContext × PduEstUpfState × PduEstUdmState × Option PduEstN1N2Transfer :=
  if ran.upSetupFailed then
    let (c, u, d) := pduEstSmfCleanupOnFailure ctx upf udm
    (c, u, d, some (pduEstBuildRejectTransfer ctx.pduId .upResourceSetupFailed))
  else if ran.upEnforcementNotFulfilled && upPolicy == .required then
    let (c, u, d) := pduEstSmfCleanupOnFailure ctx upf udm
    (c, u, d, some (pduEstBuildRejectTransfer ctx.pduId .upEnforcementRequiredFailed))
  else
    let keptProfiles := ctx.qosProfiles.filter (fun qp => !ran.rejectedQfis.contains qp.qfi)
    let upf' := match ran.anTunnelInfo with
      | some t => pduEstUpfModifyAndFlush upf ctx.pduId t
      | none => upf
    ({ ctx with qosProfiles := keptProfiles, established := true }, upf', udm, none)

/-- Post-establishment SMF notifications: CN-assisted RAN parameters tuning and mobility event
subscription (steps 11 and 17). -/
@[req "REQ-23502-4.3.2.2.1-068" "REQ-23502-4.3.2.2.1-122"]
def pduEstSmfPostEstablish (ctx : PduEstSmContext) (sendTuning subscribeMobility : Bool) :
    PduEstSmContext :=
  { ctx with
    cnAssistedTuningSent := sendTuning
    mobilityEventSubscribed := subscribeMobility }

/-! ## Clause 4.3.2.2.2: Home-routed roaming extensions -/

/-- AMF decision for NR satellite verification and LBO-to-HR fallback (clause 4.3.2.2.2
steps 2-3a). -/
@[req "REQ-23502-4.3.2.2.2-001" "REQ-23502-4.3.2.2.2-002" "REQ-23502-4.3.2.2.2-003"
  "REQ-23502-4.3.2.2.2-004" "REQ-23502-4.3.2.2.2-005"]
structure PduEstHrAmfToVsmf where
  selectedVSmf : PduEstNfId
  selectedHSmf : PduEstNfId
  alternativeHSmfs : List PduEstNfId := []
  hPcfId : Option PduEstNfId := none
  satLocationVerified : Bool := false
  fallbackFromLbo : Bool := false
  deriving DecidableEq, Repr

/-- Select the H-SMF to contact on N16, falling back to an alternative H-SMF on communication
failure when operator policy permits (step 6). -/
@[req "REQ-23502-4.3.2.2.2-009"]
def pduEstHrSelectTargetHSmf (primary : PduEstNfId) (alts : List PduEstNfId)
    (primaryFailed allowAltFallback : Bool) : Option PduEstNfId :=
  if !primaryFailed then some primary
  else if allowAltFallback then alts.head?
  else none

/-- H-SMF decision for a home-routed PDU session (steps 6-13 of clause 4.3.2.2.2). -/
@[req "REQ-23502-4.3.2.2.2-007" "REQ-23502-4.3.2.2.2-008" "REQ-23502-4.3.2.2.2-010"
  "REQ-23502-4.3.2.2.2-011" "REQ-23502-4.3.2.2.2-012" "REQ-23502-4.3.2.2.2-013"
  "REQ-23502-4.3.2.2.2-014" "REQ-23502-4.3.2.2.2-016"]
structure PduEstHrHsmfResp where
  accepted : Bool
  alwaysOnGranted : Option Bool := none
  qosRuleQfis : List PduEstQfi := []
  dataOffReportedToPcf : Bool := false
  hrSboEcsInfo : Option String := none
  pccPolicyApplied : Bool := false
  deriving DecidableEq, Repr

/-- H-SMF processes `Nsmf_PDUSession_Create` from V-SMF (clause 4.3.2.2.2 steps 6-13). -/
@[req "REQ-23502-4.3.2.2.2-007" "REQ-23502-4.3.2.2.2-008" "REQ-23502-4.3.2.2.2-010"
  "REQ-23502-4.3.2.2.2-011" "REQ-23502-4.3.2.2.2-012" "REQ-23502-4.3.2.2.2-013"
  "REQ-23502-4.3.2.2.2-014" "REQ-23502-4.3.2.2.2-016"]
def pduEstHrHsmfCreate (ueRequestedAlwaysOn hsmfPolicyOk hsmfForcesAlwaysOn : Bool)
    (pcfDeployed dataOffTriggerProvisioned : Bool) (hrSboSupported : Bool)
    (visitedEcsInfo : Option String) (qfis : List PduEstQfi) (accept : Bool) :
    PduEstHrHsmfResp :=
  let hAlwaysOn : Option Bool :=
    if ueRequestedAlwaysOn then some hsmfPolicyOk
    else if hsmfForcesAlwaysOn then some true
    else none
  { accepted := accept
    alwaysOnGranted := hAlwaysOn
    qosRuleQfis := if accept then qfis else []
    dataOffReportedToPcf := pcfDeployed && dataOffTriggerProvisioned
    hrSboEcsInfo := if hrSboSupported then visitedEcsInfo else none
    pccPolicyApplied := pcfDeployed }

/-- V-SMF response after applying VPLMN SLA, always-on policy, and V-UPF forwarding rules
(clause 4.3.2.2.2 steps 13a-19b). -/
@[req "REQ-23502-4.3.2.2.2-006" "REQ-23502-4.3.2.2.2-017" "REQ-23502-4.3.2.2.2-018"
  "REQ-23502-4.3.2.2.2-019" "REQ-23502-4.3.2.2.2-020" "REQ-23502-4.3.2.2.2-021"]
structure PduEstHrVsmfResult where
  accepted : Bool
  alwaysOnGranted : Bool
  acceptedQfis : List PduEstQfi
  rejectedQfis : List PduEstQfi
  vupfUlRuleInstalled : Bool
  vupfDlRuleInstalled : Bool
  bufferedDlDelivered : Bool
  deriving DecidableEq, Repr

/-- V-SMF checks H-SMF's QoS flows against VPLMN SLA and checks H-SMF's always-on decision
against V-SMF local policy (reusing `TS23501.alwaysOnDecision`). -/
@[req "REQ-23502-4.3.2.2.2-006" "REQ-23502-4.3.2.2.2-017" "REQ-23502-4.3.2.2.2-018"
  "REQ-23502-4.3.2.2.2-019" "REQ-23502-4.3.2.2.2-020" "REQ-23502-4.3.2.2.2-021"]
def pduEstHrVsmfApply (hResp : PduEstHrHsmfResp) (vplmnAllowedQfis : List PduEstQfi)
    (ueRequestedAlwaysOn vsmfAlwaysOnOk : Bool) : PduEstHrVsmfResult :=
  let hAo := hResp.alwaysOnGranted.getD false
  let aoReq : AlwaysOnRequest := {
    ueRequested := ueRequestedAlwaysOn
    smfPolicyOk := hAo
    homeRouted := true
    vsmfOk := vsmfAlwaysOnOk
  }
  let accQ := hResp.qosRuleQfis.filter (fun q => vplmnAllowedQfis.contains q)
  let rejQ := hResp.qosRuleQfis.filter (fun q => !vplmnAllowedQfis.contains q)
  let ok := hResp.accepted && !accQ.isEmpty
  { accepted := ok
    alwaysOnGranted := ok && alwaysOnDecision aoReq
    acceptedQfis := if ok then accQ else []
    rejectedQfis := rejQ
    vupfUlRuleInstalled := ok
    vupfDlRuleInstalled := ok
    bufferedDlDelivered := ok }

/-! ## Proved properties -/

/-- If `pduEstSelectSNssai` succeeds for a non-emergency request, the serving S-NSSAI is in
AMF's allowed or partially allowed NSSAI. -/
theorem pduEstSelectSNssai_allowed (amf : PduEstAmfContext) (req : PduEstUeRequest)
    (sel : PduEstSliceSelection) (hNonEm : req.requestType.isEmergency = false)
    (h : pduEstSelectSNssai amf req = some sel) :
    sel.serving ∈ amf.allAllowedSlices := by
  unfold pduEstSelectSNssai at h
  simp [hNonEm] at h
  split at h
  · split at h
    · cases h
      rename_i hc
      simpa using hc
    · cases h
  · split at h
    · rename_i only ha
      cases h
      simp [PduEstAmfContext.allAllowedSlices, ha]
    · split at h
      · split at h
        · cases h
          rename_i hc
          simp [PduEstAmfContext.allAllowedSlices] at hc ⊢
          exact Or.inl hc
        · cases ha : amf.allowedNssai with
          | nil => simp [ha] at h
          | cons hd tl =>
            simp [ha] at h
            cases h
            simp [PduEstAmfContext.allAllowedSlices, ha]
      · cases ha : amf.allowedNssai with
        | nil => simp [ha] at h
        | cons hd tl =>
          simp [ha] at h
          cases h
          simp [PduEstAmfContext.allAllowedSlices, ha]

/-- Core inversion lemma for an accepted SMF session creation result. -/
private theorem pduEstSmfCreateSession_inv (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.snssaiAllowed ctx.hplmnSNssai = true ∧
    sub.dnnAllowed ctx.dnn = true ∧
    ctx.selectedPduType ∈ sub.allowedPduTypes ∧
    selectSscMode {
      ueMode := if n11.requestType.isEmergency then some .m1 else n11.ueReq.requestedSscMode
      pduType := n11.ueReq.pduType
      staticIp := sub.staticIp.isSome
      sub := sub.sscSub
      localMode := cfg.localSscMode
    } = .accepted ctx.selectedSscMode := by
  dsimp only [pduEstSmfCreateSession] at h
  cases hsn : sub.snssaiAllowed (n11.slices.hplmn.getD n11.slices.serving)
  · simp only [hsn, Bool.not_false, ↓reduceIte] at h; cases h
  simp only [hsn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hdnn : sub.dnnAllowed n11.selectedDnn
  · simp only [hdnn, Bool.not_false, ↓reduceIte] at h; cases h
  simp only [hdnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hladn : (n11.ueInLadnArea == some false)
  · simp only [hladn, Bool.false_eq_true, ↓reduceIte] at h
    cases hloc : cfg.localPolicyAccepts
    · simp only [hloc, Bool.not_false, ↓reduceIte] at h; cases h
    simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpt : sub.allowedPduTypes.contains n11.ueReq.pduType
    · simp only [hpt, Bool.not_false, ↓reduceIte] at h; cases h
    simp only [hpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hred : ((n11.ueReq.redundancy.pairId.isSome || n11.ueReq.redundancy.rsn.isSome) &&
                  !sub.redundancyAllowed && !cfg.acceptWithoutRedundancy)
    · simp only [hred, Bool.false_eq_true, ↓reduceIte] at h
      cases hint : (cfg.upSecurityPolicy == .required &&
                    decide (n11.ueReq.integrityMaxDataRate < cfg.minIntegrityRateWhenRequired))
      · simp only [hint, Bool.false_eq_true, ↓reduceIte] at h
        cases hssc : selectSscMode {
          ueMode := if n11.requestType.isEmergency then some .m1 else n11.ueReq.requestedSscMode
          pduType := n11.ueReq.pduType
          staticIp := sub.staticIp.isSome
          sub := sub.sscSub
          localMode := cfg.localSscMode
        } with
        | rejected _ => simp only [hssc] at h; cases h
        | accepted ssc =>
          simp only [hssc] at h
          cases h
          refine ⟨hsn, hdnn, ?_, rfl⟩
          exact List.contains_iff_mem.mp hpt
      · simp only [hint, ↓reduceIte] at h; cases h
    · simp only [hred, ↓reduceIte] at h; cases h
  · simp only [hladn, ↓reduceIte] at h; cases h

/-- A session accepted by the SMF always uses an S-NSSAI allowed by the subscription. -/
theorem pduEst_established_snssai_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.snssaiAllowed ctx.hplmnSNssai = true :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf h).1

/-- A session accepted by the SMF always uses a DNN allowed by the subscription. -/
theorem pduEst_established_dnn_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.dnnAllowed ctx.dnn = true :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf h).2.1

/-- A session accepted by the SMF always selects a PDU session type allowed by the
subscription. -/
theorem pduEst_established_pduType_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedPduType ∈ sub.allowedPduTypes :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf h).2.2.1

/-- A session accepted by the SMF always selects an SSC mode allowed by the subscription
(provided static IP implies mode 1 is subscribed), reusing `TS23501.selected_allowed`. -/
theorem pduEst_established_ssc_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (hs : sub.staticIp.isSome = true → SscMode.m1 ∈ sub.sscSub.allowed)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedSscMode ∈ sub.sscSub.allowed :=
  selected_allowed _ _ hs
    (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
      ctx tr n4 pcf h).2.2.2

/-- A non-IP session accepted by the SMF never uses SSC mode 3, reusing
`TS23501.selected_not_mode3_non_ip`. -/
theorem pduEst_established_ssc_not_m3_non_ip (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (hip : n11.ueReq.pduType.isIp = false)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedSscMode ≠ .m3 := by
  have hssc :=
    (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
      ctx tr n4 pcf h).2.2.2
  intro hm3
  rw [hm3] at hssc
  exact selected_not_mode3_non_ip _ hip hssc

/-- Failure cleanup releases every SMF-side resource (N4 session, IP address, IPv6 prefix,
PCF association, UDM subscription/registration, QoS profiles) and removes the PDU session
from the UPF. -/
@[req "REQ-23502-4.3.2.2.1-125"]
theorem pduEst_rejected_releases_all_resources (ctx : PduEstSmContext)
    (upf : PduEstUpfState) (udm : PduEstUdmState) :
    let (c, u, _) := pduEstSmfCleanupOnFailure ctx upf udm
    c.n4SessionActive = false ∧
    c.allocatedIp = none ∧
    c.ipv6Prefix = none ∧
    c.pcfId = none ∧
    c.udmSubscribed = false ∧
    c.udmRegistered = false ∧
    c.qosProfiles = [] ∧
    c.established = false ∧
    c.released = true ∧
    ctx.pduId ∉ u.sessions := by
  simp [pduEstSmfCleanupOnFailure, pduEstUpfRelease]

/-- A rejection transfer from the SMF carries no N2 SM container. -/
@[req "REQ-23502-4.3.2.2.1-105"]
theorem pduEst_rejected_no_n2_container (pduId : PduEstPduId) (cause : PduEstCause) :
    (pduEstBuildRejectTransfer pduId cause).n2 = none := rfl

/-- Emergency sessions never trigger secondary authentication. -/
@[req "REQ-23502-4.3.2.2.1-042"]
theorem pduEst_emergency_no_secondary_auth (reqType : PduEstRequestType)
    (dnAuth : Bool) (h : reqType.isEmergency = true) :
    pduEstSmfShouldSecondaryAuth reqType dnAuth = false := by
  simp [pduEstSmfShouldSecondaryAuth, h]

/-- An Emergency Registered UE is rejected by the AMF for non-emergency requests. -/
@[req "REQ-23502-4.3.2.2.1-027"]
theorem pduEst_emergency_registered_rejects_non_emergency (amf : PduEstAmfContext)
    (encap : PduEstN2Encap) (he : amf.emergencyRegistered = true)
    (hn : encap.nasRequest.requestType.isEmergency = false) :
    ∃ a, pduEstAmfHandleRequest amf encap = .reject .emergencyOnly a := by
  unfold pduEstAmfHandleRequest
  have hne : encap.nasRequest.requestType ≠ .emergencyRequest := by
    intro h; rw [h] at hn; simp [PduEstRequestType.isEmergency] at hn
  simp [he, hn, hne]

/-- Home-routed always-on requires both H-SMF acceptance and V-SMF local policy approval. -/
@[req "REQ-23502-4.3.2.2.2-019"]
theorem pduEst_hr_always_on_needs_vsmf (hResp : PduEstHrHsmfResp) (qfis : List PduEstQfi)
    (ueReq vsmfOk : Bool)
    (h : (pduEstHrVsmfApply hResp qfis ueReq vsmfOk).alwaysOnGranted = true) :
    ueReq = true ∧ vsmfOk = true := by
  unfold pduEstHrVsmfApply at h
  simp only [Bool.and_eq_true] at h
  have hao := alwaysOn_needs_vsmf _ h.2
  exact ⟨hao.1, hao.2 rfl⟩

/-- Unauthenticated UEs and roaming emergency UEs are never registered in UDM. -/
@[req "REQ-23502-4.3.2.2.1-121"]
theorem pduEst_unauth_or_roaming_no_udm_emergency_reg (udm : PduEstUdmState)
    (supi : PduEstSupi) (pduId : PduEstPduId) (smfId : PduEstNfId) (dnn : PduEstDnn)
    (s : PduEstSNssai) (auth roam opCfg : Bool)
    (h : auth = false ∨ roam = true) :
    (pduEstUdmRegister udm supi pduId smfId dnn s true auth roam opCfg).2 = false := by
  rcases h with rfl | rfl <;> simp [pduEstUdmRegister]

/-- vNRF forwarding to hNRF never modifies the requesting AMF ID. -/
@[req "REQ-23502-4.3.2.2.3.3-004" "REQ-23502-4.3.2.2.3.3-008"]
theorem pduEst_hr_vnrf_preserves_amf_id (hNrf : PduEstNfId) (req : PduEstNfDiscoveryReq) :
    (pduEstHrVnrfForward hNrf req).amfId = req.amfId := rfl

/-- (R)AN delivers the NAS message to the UE only when resource additions are included (for
messages that carry N2 SM information). -/
@[req "REQ-23502-4.3.2.2.1-111"]
theorem pduEst_ran_nas_only_with_resources (info : PduEstN2SmInfo) (tuning : Option String)
    (ok : Bool) (anTunnel : Option PduEstTunnelInfo) (rej : List PduEstQfi) (upEnf : Bool)
    (h : (pduEstRanHandleN2 (some info) tuning ok anTunnel rej upEnf).nasForwardedToUe = true) :
    (pduEstRanHandleN2 (some info) tuning ok anTunnel rej upEnf).resourceAdditionsIncluded = true := by
  simpa [pduEstRanHandleN2] using h

/-- User-plane resource setup failure or required UP enforcement failure rejects the session
and releases all resources. -/
@[req "REQ-23502-4.3.2.2.1-115" "REQ-23502-4.3.2.2.1-116"]
theorem pduEst_n2_up_failure_rejects (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upf : PduEstUpfState) (udm : PduEstUdmState)
    (h : ran.upSetupFailed = true) :
    (pduEstSmfHandleN2Response ctx ran .required upf udm).1.released = true ∧
    (pduEstSmfHandleN2Response ctx ran .required upf udm).2.2.2 =
      some (pduEstBuildRejectTransfer ctx.pduId .upResourceSetupFailed) := by
  simp [pduEstSmfHandleN2Response, h, pduEstSmfCleanupOnFailure]

/-- Rejected QFIs returned by the (R)AN are removed from the SMF context's QoS profiles. -/
@[req "REQ-23502-4.3.2.2.1-114"]
theorem pduEst_rejected_qfis_released (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upf : PduEstUpfState) (udm : PduEstUdmState)
    (h1 : ran.upSetupFailed = false) (h2 : ran.upEnforcementNotFulfilled = false)
    (qp : PduEstQosProfile)
    (hm : qp ∈ (pduEstSmfHandleN2Response ctx ran .required upf udm).1.qosProfiles) :
    qp.qfi ∉ ran.rejectedQfis := by
  simp only [pduEstSmfHandleN2Response, h1, h2, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, List.mem_filter] at hm
  simpa using hm.2

/-- Active MICO mode is deactivated at the UE upon an Emergency Request. -/
@[req "REQ-23502-4.3.2.2.1-112"]
theorem pduEst_mico_deactivated_on_emergency (ue : PduEstUeContext) :
    (pduEstUeDeactivateMico ue .emergencyRequest).micoActive = false := by
  unfold pduEstUeDeactivateMico
  cases h : ue.micoActive <;> simp [h]

end FiveGLean.TS23502
