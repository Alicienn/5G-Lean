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
  "REQ-23502-4.3.2.1-004"]
inductive PduEstProcedureKind where
  | ueInitiated
  | handoverBetween3gppAndNon3gpp
  | handoverFromEpsTo5gs
  | networkTriggered
  deriving DecidableEq, Repr

/-- True when the procedure is a Network-triggered PDU Session Establishment. -/
@[req "REQ-23502-4.3.2.1-005"]
def PduEstProcedureKind.isNetworkTriggered : PduEstProcedureKind → Bool
  | .networkTriggered => true
  | _ => false

/-- Device Trigger message sent by the network to trigger a UE application to establish a
PDU session. -/
@[req "REQ-23502-4.3.2.1-007"]
structure PduEstDeviceTrigger where
  targetAppId : String
  suggestedDnn : Option PduEstDnn := none
  suggestedSNssai : Option PduEstSNssai := none
  deriving DecidableEq, Repr

/-- In a Network-triggered PDU Session Establishment the network sends the device trigger
message to the application(s) on the UE side. -/
@[req "REQ-23502-4.3.2.1-006"]
def pduEstDeviceTriggerSent (kind : PduEstProcedureKind) (trigger : PduEstDeviceTrigger) :
    Option PduEstDeviceTrigger :=
  if kind.isNetworkTriggered then some trigger else none

/-- Trigger outcome on the UE side upon receiving a Device Trigger Request. -/
@[req "REQ-23502-4.3.2.1-008"]
def pduEstTriggerUe (trigger : PduEstDeviceTrigger) (installedApps : List String) :
    Option (PduEstProcedureKind × String) :=
  if installedApps.contains trigger.targetAppId then
    some (.networkTriggered, trigger.targetAppId)
  else
    none

/-- Access association mode of a PDU session: single access or Multi-Access (MA PDU). -/
inductive PduEstAccessMode where
  | singleAccess (access : Access)
  | multiAccess (threeGpp : Bool) (nonThreeGpp : Bool)
  deriving DecidableEq, Repr

/-- A PDU Session is associated either with a single access type, or with one 3GPP access and one
non-3GPP access at the same time. -/
@[req "REQ-23502-4.3.2.1-009"]
def pduEstAccessAssociationValid : PduEstAccessMode → Bool
  | .singleAccess _ => true
  | .multiAccess threeGpp nonThreeGpp => threeGpp && nonThreeGpp

/-- A Multi-Access PDU session can only be requested by an ATSSS-capable UE. -/
@[req "REQ-23502-4.3.2.1-010"]
def pduEstAccessModeAllowed (atsssCapable : Bool) : PduEstAccessMode → Bool
  | .singleAccess _ => true
  | .multiAccess _ _ => atsssCapable

/-! ## Step 1: UE Request construction and checks (clause 4.3.2.2.1) -/

/-- Header compression configuration for Control Plane CIoT 5GS optimisation. -/
@[req "REQ-23502-4.3.2.2.1-004"]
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
structure PduEstPcoUe where
  pcscfRequested : Bool := false
  /-- 3GPP PS Data Off status, `none` when the UE sends none. -/
  psDataOff : Option Bool := none
  rdsSupported : Bool := false
  ecsAddressViaNas : Bool := false
  edcSupported : Bool := false
  easRediscoverySupported : Bool := false
  deriving DecidableEq, Repr

/-- Redundancy sequence number (RSN) and PDU Session Pair ID for redundant sessions. -/
structure PduEstRedundancyParams where
  pairId : Option Nat := none
  rsn : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE may include a PDU Session Pair ID, an RSN, or both in the establishment request. -/
@[req "REQ-23502-4.3.2.2.1-017"]
def pduEstUeRedundancyChoice (pairId rsn : Option Nat) (includesPairId includesRsn : Bool) :
    PduEstRedundancyParams :=
  { pairId := if includesPairId then pairId else none
    rsn := if includesRsn then rsn else none }

/-- URSP rule enforcement report supplied by the UE. -/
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
  /-- S-NSSAI location availability information: for each S-NSSAI that has some, whether it is
  valid at the UE's location. -/
  sliceLocationValidity : List (PduEstSNssai × Bool) := []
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
  /-- 3GPP PS Data Off status, `none` when the UE sends none. -/
  psDataOff : Option Bool := none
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
structure PduEstN2Encap where
  nasRequest : PduEstUeRequest
  userLocationInfo : Option Nat
  accessType : Option Access
  deriving DecidableEq, Repr

/-- The AN encapsulates the NAS message of the UE in an N2 message to the AMF, which should include
the User Location Information and the Access Type Information. -/
@[req "REQ-23502-4.3.2.2.1-005"]
def pduEstAnEncapsulate (nasRequest : PduEstUeRequest) (userLocationInfo : Nat)
    (accessType : Access) : PduEstN2Encap :=
  { nasRequest := nasRequest
    userLocationInfo := some userLocationInfo
    accessType := some accessType }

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
    | some s => ((ue.sliceLocationValidity.find? (·.1 == s)).map (·.2)).getD true
    | none => true
  ladnOk && locOk

/-- Look up an alternative S-NSSAI replacement for a given S-NSSAI. -/
def pduEstFindAlt (maps : List PduEstAltMapping) (s : PduEstSNssai) : Option PduEstSNssai :=
  (maps.find? (fun m => m.replaced == s)).map (·.alternative)

/-- Look up the HPLMN S-NSSAI mapped to a Serving PLMN S-NSSAI. -/
def pduEstFindHplmnMap (maps : List PduEstSliceMapping) (s : PduEstSNssai) :
    Option PduEstSNssai :=
  (maps.find? (fun m => m.serving == s)).map (·.hplmn)

/-- When Emergency service is required and no Emergency PDU Session is established, the UE
initiates the UE Requested PDU Session Establishment procedure, with the Request Type returned here.
`none`: this does not make it initiate one. -/
@[req "REQ-23502-4.3.2.2.1-001"]
def pduEstUeEmergencyInitiation (emergencyRequired emergencySessionActive : Bool) :
    Option PduEstRequestType :=
  if emergencyRequired && !emergencySessionActive then some .emergencyRequest else none

#guard pduEstUeEmergencyInitiation true false == some .emergencyRequest
#guard pduEstUeEmergencyInitiation true true == none

/-- Determine the Request Type sent by the UE, upgrading to Emergency Request when emergency
service is required and no Emergency PDU Session is already established. -/
def pduEstUeReqType (ue : PduEstUeContext) (intent : PduEstUeIntent) : PduEstRequestType :=
  if intent.emergencyRequired && !ue.emergencySessionActive then .emergencyRequest
  else intent.requestType

/-- Return the UE Integrity Protection Maximum Data Rate capability independently of the
access type over which the request is sent. -/
@[req "REQ-23502-4.3.2.2.1-002"]
def pduEstUeIntegrityRate (ue : PduEstUeContext) (_access : Access) : Nat :=
  ue.integrityMaxDataRate

/-- Include Header Compression Configuration when CP CIoT header compression was negotiated
and the PDU Session Type is not Unstructured. -/
@[req "REQ-23502-4.3.2.2.1-003"]
def pduEstUeHeaderComp (ue : PduEstUeContext) (pduType : PduType)
    (hcCfg : Option PduEstHeaderCompCfg) : Option PduEstHeaderCompCfg :=
  if ue.ciotHcNegotiated && pduType != .unstructured then hcCfg
  else none

/-- Include the optional SM PDU DN Request Container for external DN authorization. -/
def pduEstUeDnContainer (intent : PduEstUeIntent) : Option String :=
  intent.dnRequestContainer

/-- Provide both the requested S-NSSAI and its Alternative S-NSSAI when a replacement mapping
is present. -/
def pduEstUeAltSlice (ue : PduEstUeContext) (snssai : Option PduEstSNssai) :
    Option PduEstSNssai :=
  snssai.bind (pduEstFindAlt ue.altMappings)

/-- Provide the corresponding HPLMN S-NSSAI from the Mapping of Allowed or Partially Allowed
NSSAI alongside the VPLMN S-NSSAI. -/
def pduEstUeMappedSlice (ue : PduEstUeContext) (snssai : Option PduEstSNssai) :
    Option PduEstSNssai :=
  snssai.bind (pduEstFindHplmnMap ue.mappingOfAllowed)

/-- Include the Old PDU Session ID when the procedure is triggered for SSC mode 3 operation. -/
@[req "REQ-23502-4.3.2.2.1-009"]
def pduEstUeOldPduId (intent : PduEstUeIntent) : Option PduEstPduId :=
  if intent.forSscMode3 then intent.oldPduSessionId else none

/-- Build the UE Protocol Configuration Options (PCO) including P-CSCF discovery, ECS address
via NAS support, EDC support, and EAS re-discovery support indicators. -/
@[req "REQ-23502-4.3.2.2.1-012" "REQ-23502-4.3.2.2.1-016"]
def pduEstUeBuildPco (ue : PduEstUeContext) (intent : PduEstUeIntent) : PduEstPcoUe :=
  { pcscfRequested := intent.forIms && intent.pcscfDiscoveryCfg
    psDataOff := intent.psDataOff
    rdsSupported := intent.rdsSupported
    ecsAddressViaNas := ue.hostsEec
    edcSupported := ue.hostsEdc
    easRediscoverySupported := ue.supportsEasRediscovery }

/-- A UE that hosts an EEC may indicate in the PCO that it can receive ECS addresses via NAS, and a
UE that supports EAS re-discovery may indicate that support. -/
@[req "REQ-23502-4.3.2.2.1-015" "REQ-23502-4.3.2.2.1-018"]
def pduEstUeOptionalPco (ue : PduEstUeContext) (indicatesEcs indicatesEas : Bool)
    (pco : PduEstPcoUe) : PduEstPcoUe :=
  { pco with
    ecsAddressViaNas := ue.hostsEec && indicatesEcs
    easRediscoverySupported := ue.supportsEasRediscovery && indicatesEas }

/-- Include the DS-TT Ethernet port MAC address when the UE supports Port Management
Information Container transfer and the PDU Session Type is Ethernet. -/
@[req "REQ-23502-4.3.2.2.1-013"]
def pduEstUeDsTtMac (ue : PduEstUeContext) (pduType : PduType) : Option Nat :=
  if ue.supportsPmContainer && pduType == .ethernet then ue.dsTtMacAddress else none

/-- Additionally include the UE-DS-TT Residence Time when the UE is aware of it for an
Ethernet PDU session with a DS-TT port MAC address. -/
@[req "REQ-23502-4.3.2.2.1-014"]
def pduEstUeResidenceTime (ue : PduEstUeContext) (pduType : PduType) : Option Nat :=
  if ue.supportsPmContainer && pduType == .ethernet && ue.dsTtMacAddress.isSome then
    ue.ueDsttResidenceTime
  else none

/-- Include the optional PDU Session Pair ID / RSN redundancy parameters. -/
def pduEstUeRedundancy (intent : PduEstUeIntent) : PduEstRedundancyParams :=
  intent.redundancy

/-- Include the optional Port Management Information Container received from DS-TT. -/
def pduEstUePmContainer (intent : PduEstUeIntent) : Option PduEstPortMgmtContainer :=
  intent.pmContainer

/-- Include the URSP rule enforcement report when supported by the UE and requested by the
triggering URSP rule. -/
@[req "REQ-23502-4.3.2.2.1-020"]
def pduEstUeUrspReport (ue : PduEstUeContext) (intent : PduEstUeIntent) :
    Option PduEstUrspReport :=
  if ue.supportsUrspReport && intent.urspReportRequested then intent.urspReport else none

/-- Build the UE's PDU Session Establishment Request according to clause 4.3.2.2.1 step 1: it
carries the DN Request Container, the S-NSSAI together with its Alternative S-NSSAI and with the
corresponding HPLMN S-NSSAI, and the redundancy parameters.
Returns `none` if the trigger is forbidden (LADN outside area or invalid S-NSSAI location). -/
@[req "REQ-23502-4.3.2.2.1-006" "REQ-23502-4.3.2.2.1-007" "REQ-23502-4.3.2.2.1-008"
  "REQ-23502-4.3.2.2.1-017"]
def pduEstBuildUeRequest (ue : PduEstUeContext) (intent : PduEstUeIntent) :
    Option PduEstUeRequest :=
  let reqType := pduEstUeReqType ue intent
  if !reqType.isEmergency && !pduEstUeCanTrigger ue intent.dnn intent.snssai then none
  else
    some {
      pduId := intent.pduId
      requestType := reqType
      dnn := intent.dnn
      snssai := intent.snssai
      altSNssai := pduEstUeAltSlice ue intent.snssai
      hplmnSNssai := pduEstUeMappedSlice ue intent.snssai
      oldPduSessionId := pduEstUeOldPduId intent
      pduType := intent.pduType
      requestedSscMode := intent.requestedSscMode
      integrityMaxDataRate := pduEstUeIntegrityRate ue intent.access
      hcCfg := pduEstUeHeaderComp ue intent.pduType intent.hcCfg
      dnRequestContainer := pduEstUeDnContainer intent
      pco := pduEstUeBuildPco ue intent
      alwaysOnRequested := intent.alwaysOnRequested
      dsTtMacAddress := pduEstUeDsTtMac ue intent.pduType
      ueDsttResidenceTime := pduEstUeResidenceTime ue intent.pduType
      pmContainer := pduEstUePmContainer intent
      redundancy := pduEstUeRedundancy intent
      urspReport := pduEstUeUrspReport ue intent
      srtpMuxFilterSupport := ue.srtpMuxFilterSupport
      numberOfPacketFilters := intent.numberOfPacketFilters
    }

/-- UE locally deactivates MICO mode when an Emergency Request is sent. -/
def pduEstUeDeactivateMico (ue : PduEstUeContext) (reqType : PduEstRequestType) :
    PduEstUeContext :=
  if ue.micoActive && reqType == .emergencyRequest then { ue with micoActive := false }
  else ue

/-- UE stores and applies the Serving PLMN Rate Control limit received in Accept. -/
def pduEstUeStoreRateControl (ue : PduEstUeContext) (limit : Option Nat) : PduEstUeContext :=
  match limit with
  | some l => { ue with servingPlmnRateControlLimit := some l }
  | none => ue

/-- The UE stores the Serving PLMN Rate Control limit and uses it as the maximum of uplink
control plane user data: the next packet is sent only while the count sent in the current period
is below the stored limit. -/
@[req "REQ-23502-4.3.2.2.1-097"]
def pduEstUeStoreAndLimit (ue : PduEstUeContext) (limit : Option Nat) (sentInPeriod : Nat) :
    PduEstUeContext × Bool :=
  let ue' := pduEstUeStoreRateControl ue limit
  (ue', match ue'.servingPlmnRateControlLimit with
    | some l => decide (sentInPeriod < l)
    | none => true)

/-! ## Clauses 4.3.2.2.3 and 4.3.2.2.4: NSSF / NRF SMF Discovery & Selection -/

/-- Request sent by AMF to NSSF for `Nnssf_NSSelection_Get`. -/
structure PduEstNssfReq where
  servingSNssai : PduEstSNssai
  hplmnSNssai : Option PduEstSNssai := none
  supiPlmn : PduEstPlmnId
  tai : PduEstTai
  roamMode : PduEstRoamMode
  deriving DecidableEq, Repr

/-- The AMF invokes `Nnssf_NSSelection_Get` at the NSSF of the serving PLMN with the S-NSSAI
that the UE requested from the (Partially) Allowed NSSAI, the PLMN ID of the SUPI, the TAI and
the indication (non-roaming or local breakout) that this is a PDU Session establishment. -/
def pduEstAmfNssfRequest (allowedOrPartiallyAllowed : List PduEstSNssai)
    (requested : PduEstSNssai) (supiPlmn : PduEstPlmnId) (tai : PduEstTai)
    (roamMode : PduEstRoamMode) : Option PduEstNssfReq :=
  if allowedOrPartiallyAllowed.contains requested && roamMode != .homeRouted then
    some { servingSNssai := requested, supiPlmn := supiPlmn, tai := tai, roamMode := roamMode }
  else none

/-- Step 1 of the SMF discovery for non-roaming and local breakout: an AMF that is already aware of
the appropriate NRF of the Network Slice instance does not ask the NSSF; otherwise it sends the
`Nnssf_NSSelection_Get` request. -/
@[req "REQ-23502-4.3.2.2.3.2-002"]
def pduEstAmfNssfStep (amfAwareOfNrf : Bool) (allowedOrPartiallyAllowed : List PduEstSNssai)
    (requested : PduEstSNssai) (supiPlmn : PduEstPlmnId) (tai : PduEstTai)
    (roamMode : PduEstRoamMode) : Option PduEstNssfReq :=
  if amfAwareOfNrf then none
  else pduEstAmfNssfRequest allowedOrPartiallyAllowed requested supiPlmn tai roamMode

/-- Response returned by NSSF with selected NRF endpoint and optional NSI ID. -/
structure PduEstNssfResp where
  nrfId : PduEstNfId
  nsiId : Option PduEstNsiId := none
  deriving DecidableEq, Repr

/-- The NSSF of the HPLMN may include, if needed, the NSI ID of the slice instance that it selected
for the S-NSSAI of the HPLMN. -/
@[req "REQ-23502-4.3.2.2.3.3-002"]
def pduEstHNssfResponse (nrfId : PduEstNfId) (selectedInstance : PduEstNsiId)
    (needed includes : Bool) : PduEstNssfResp :=
  { nrfId := nrfId, nsiId := if needed && includes then some selectedInstance else none }

/-- The NSSF of the serving PLMN selects the Network Slice instance for the S-NSSAI and returns
the NRF to use in it, with the NSI ID when the instance has one. -/
@[req "REQ-23502-4.3.2.2.3.2-003"]
def pduEstNssfSelect (instances : List (PduEstSNssai × PduEstNfId × Option PduEstNsiId))
    (req : PduEstNssfReq) : Option PduEstNssfResp :=
  (instances.find? (fun i => i.1 == req.servingSNssai)).map
    (fun i => { nrfId := i.2.1, nsiId := i.2.2 })

/-- Query sent to NRF (`Nnrf_NFDiscovery_Request`) for candidate SMF instances. -/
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

/-- Query parameters about the location of the SMF. -/
structure PduEstSmfLocationParams where
  serviceArea : Option String := none
  servingScope : Option String := none
  preferredLocality : Option String := none
  deriving DecidableEq, Repr

/-- With Indirect Network Sharing the AMF may also include query parameters such as the service
area, serving scope or preferred locality of the SMF, based on the UE location. -/
@[req "REQ-23502-4.3.2.2.3.3-003" "REQ-23502-4.3.2.2.3.3-007"]
def pduEstAmfSharingLocationParams (indirectSharing includes : Bool) (ueLocation : Nat)
    (paramsFor : Nat → PduEstSmfLocationParams) : Option PduEstSmfLocationParams :=
  if indirectSharing && includes then some (paramsFor ueLocation) else none

/-- The AMF queries the NRF with `Nnrf_NFDiscovery_Request`, including the Serving PLMN
S-NSSAI, the PLMN ID of the SUPI, the DNN, and the NSI ID if it has stored one for that
S-NSSAI. -/
def pduEstAmfNfDiscoveryReq (amfId : PduEstNfId) (snssai : PduEstSNssai)
    (supiPlmn servingPlmn : PduEstPlmnId) (dnn : PduEstDnn)
    (storedNsiIds : List (PduEstSNssai × PduEstNsiId)) : PduEstNfDiscoveryReq :=
  { amfId := amfId, snssai := snssai, supiPlmn := supiPlmn, servingPlmn := servingPlmn,
    dnn := dnn, nsiId := (storedNsiIds.find? (fun p => p.1 == snssai)).map (·.2) }

/-- The AMF queries the appropriate NRF of the serving PLMN, the one that the NSSF returned for
the slice (the configured NRF when no NSSF selection took place). -/
@[req "REQ-23502-4.3.2.2.3.2-004"]
def pduEstAmfQueryNrf (nssf : Option PduEstNssfResp) (configuredNrf amfId : PduEstNfId)
    (snssai : PduEstSNssai) (supiPlmn servingPlmn : PduEstPlmnId) (dnn : PduEstDnn)
    (storedNsiIds : List (PduEstSNssai × PduEstNsiId)) : PduEstNfId × PduEstNfDiscoveryReq :=
  ((nssf.map (·.nrfId)).getD configuredNrf,
    pduEstAmfNfDiscoveryReq amfId snssai supiPlmn servingPlmn dnn storedNsiIds)

/-- Configuration for non-roaming / LBO SMF discovery (clause 4.3.2.2.3.2). -/
structure PduEstSmfDiscoveryCfg where
  localSmf : Option PduEstNfId := none
  nssfResult : Option PduEstNssfResp := none
  nrfCandidates : List PduEstNfId := []
  deriving DecidableEq, Repr

/-- Non-roaming / LBO SMF discovery: skips NSSF/NRF if SMF is locally configured. -/
def pduEstDiscoverSmfLocalOrLbo (cfg : PduEstSmfDiscoveryCfg) : List PduEstNfId :=
  match cfg.localSmf with
  | some smf => [smf]
  | none => cfg.nrfCandidates

/-- The SMF discovery procedure may be skipped altogether if the AMF has the SMF information by
other means, such as local configuration. -/
@[req "REQ-23502-4.3.2.2.3.2-001"]
def pduEstSmfDiscoveryMaySkip (cfg : PduEstSmfDiscoveryCfg) (skips : Bool) : Bool :=
  cfg.localSmf.isSome && skips

/-- Home-routed vNSSF configuration pointing to hNSSF (clause 4.3.2.2.3.3). -/
@[req "REQ-23502-4.3.2.2.3.3-001"]
structure PduEstVNssfCfg where
  hNssfEndpoints : List PduEstNfId := []
  cachedResp : Option PduEstNssfResp := none
  deriving DecidableEq, Repr

/-- vNRF forwards an `Nnrf_NFDiscovery_Request` to hNRF without replacing `amfId`. -/
@[req "REQ-23502-4.3.2.2.3.3-004" "REQ-23502-4.3.2.2.3.3-008"]
def pduEstHrVnrfForward (targetHNrf : PduEstNfId) (req : PduEstNfDiscoveryReq) :
    PduEstNfDiscoveryReq :=
  { req with hNrfId := some targetHNrf }

/-- Outcome of hNRF resolution (direct profiles or delegated interrogation of another NRF). -/
inductive PduEstHNrfOutcome where
  | direct (hSmfs : List PduEstNfId) (nsiId : Option PduEstNsiId)
  | delegated (otherNrf : PduEstNfId) (hSmfs : List PduEstNfId) (nsiId : Option PduEstNsiId)
  deriving DecidableEq, Repr

/-- hNRF resolves H-SMF candidates directly if cached, else delegates to another HPLMN NRF. -/
@[req "REQ-23502-4.3.2.2.3.3-005"]
def pduEstHNrfResolve (directProfiles : List PduEstNfId) (delegateNrf : Option PduEstNfId)
    (delegatedProfiles : List PduEstNfId) (nsiId : Option PduEstNsiId) : PduEstHNrfOutcome :=
  if !directProfiles.isEmpty then .direct directProfiles nsiId
  else match delegateNrf with
    | some other => .delegated other delegatedProfiles nsiId
    | none => .direct [] nsiId

/-- Depending on the information that it has and on its configuration, the hNRF either executes the
steps in 3(A), answering with the profiles that it holds, or those in 3(B), querying another NRF
(`delegates`) on behalf of the AMF. -/
@[req "REQ-23502-4.3.2.2.3.3-009"]
def pduEstHNrfExecute (delegates : Option PduEstNfId) (heldProfiles delegatedProfiles : List PduEstNfId)
    (nsiId : Option PduEstNsiId) : PduEstHNrfOutcome :=
  match delegates with
  | some other => .delegated other delegatedProfiles nsiId
  | none => .direct heldProfiles nsiId

/-- The vNRF forwards the AMF's discovery request to the hNRF and gives the AMF the hNRF's
answer (H-SMF profiles and possibly an NSI ID). -/
@[req "REQ-23502-4.3.2.2.3.3-006"]
def pduEstHrSmfDiscoveryViaVnrf (hNrf : PduEstNfDiscoveryReq → PduEstHNrfOutcome)
    (targetHNrf : PduEstNfId) (req : PduEstNfDiscoveryReq) : PduEstHNrfOutcome :=
  hNrf (pduEstHrVnrfForward targetHNrf req)

/-- A PDU Session of the UE and the SMF that the AMF selected for it. -/
structure PduEstSessionSmf where
  pduId : PduEstPduId
  dnn : PduEstDnn
  snssai : PduEstSNssai
  smf : PduEstNfId
  deriving DecidableEq, Repr

/-- A UE may establish a further PDU Session with the same DNN and S-NSSAI as an existing one, and
for it the AMF may select the same SMF or a different one among the candidates. Only a PDU Session
ID already in use is refused. -/
@[req "REQ-23502-4.3.2.2.4-001"]
def pduEstAmfAddSession (sessions : List PduEstSessionSmf) (session : PduEstSessionSmf)
    (candidates : List PduEstNfId) : Option (List PduEstSessionSmf) :=
  if candidates.contains session.smf && !sessions.any (·.pduId == session.pduId) then
    some (session :: sessions)
  else none

/-- Select an SMF for a PDU session, honoring the same-SMF flag when multiple PDU sessions
target the same DNN and S-NSSAI (clause 4.3.2.2.4). -/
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
inductive PduEstDnnResolution where
  | selected (dnn : PduEstDnn) (mode : PduEstDnnSelectionMode)
  | replaceViaPcf (oldDnn newDnn : PduEstDnn)
  | reject (cause : PduEstCause)
  deriving DecidableEq, Repr

/-- AMF DNN resolution logic covering subscription check, wildcard, replacement policy, and
network support. -/
@[req "REQ-23502-4.3.2.2.1-023" "REQ-23502-4.3.2.2.1-024" "REQ-23502-4.3.2.2.1-025"]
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

/-- AMF decision on whether to verify the UE location for NR satellite access. -/
@[req "REQ-23502-4.3.2.2.1-021"]
def pduEstAmfShouldVerifySatLocation (amf : PduEstAmfContext) : Bool :=
  amf.ratType == .nrSatellite && amf.verifySatLocation

/-- AMF locally deactivates MICO mode when an Emergency Request is received. -/
def pduEstAmfDeactivateMico (amf : PduEstAmfContext) (reqType : PduEstRequestType) :
    PduEstAmfContext :=
  if amf.micoActive && reqType == .emergencyRequest then { amf with micoActive := false }
  else amf

/-- On an Emergency Request with MICO mode active, the UE and the AMF both deactivate MICO mode
locally. -/
@[req "REQ-23502-4.3.2.2.1-112"]
def pduEstDeactivateMicoBothSides (ue : PduEstUeContext) (amf : PduEstAmfContext)
    (reqType : PduEstRequestType) : PduEstUeContext × PduEstAmfContext :=
  (pduEstUeDeactivateMico ue reqType, pduEstAmfDeactivateMico amf reqType)

/-- AMF rejects requests from an Emergency Registered UE unless the Request Type indicates
an emergency session. -/
@[req "REQ-23502-4.3.2.2.1-027"]
def pduEstAmfEmergencyRegRejects (amf : PduEstAmfContext) (reqType : PduEstRequestType) : Bool :=
  amf.emergencyRegistered && !reqType.isEmergency

/-- A request for an existing PDU Session moved between 3GPP and non-3GPP access proceeds only
if the Serving PLMN S-NSSAI is in the (Partially) Allowed NSSAI of the target access and the SMF
belongs to the AMF's PLMN or to the HPLMN; otherwise the AMF rejects it. -/
def pduEstAmfCheckMovedSession (targetAllowed : List PduEstSNssai)
    (servingSNssai : PduEstSNssai) (smfPlmn amfPlmn hplmn : PduEstPlmnId) :
    Option PduEstCause :=
  if targetAllowed.contains servingSNssai && (smfPlmn == amfPlmn || smfPlmn == hplmn) then none
  else some .smfSelectionFailed

/-- Include GPSI in the N11 request if available at the AMF. -/
def pduEstAmfGpsi (amf : PduEstAmfContext) : Option PduEstGpsi :=
  amf.gpsi

/-- Select PCF ID from UDM PCF Selection Assistance info, falling back to operator policy
when not received from the UDM. -/
@[req "REQ-23502-4.3.2.2.1-030"]
def pduEstAmfSelectPcfId (amf : PduEstAmfContext) : Option PduEstNfId :=
  match amf.pcfSelectionAssist with
  | some p => some p
  | none => amf.operatorPcfId

/-- NB-IoT user-plane resource limit outcome at the AMF. -/
inductive PduEstNbIotOutcome where
  | normal
  | rejectMaxUp
  | continueCpCiot
  | continueCpOnly
  deriving DecidableEq, Repr

/-- Decide NB-IoT handling when the maximum number of supported user-plane resources is
reached: either reject or continue with CP CIoT / Control Plane Only indication. -/
@[req "REQ-23502-4.3.2.2.1-031"]
def pduEstAmfNbIotDecision (amf : PduEstAmfContext) : PduEstNbIotOutcome :=
  if amf.ratType == .nbIot && amf.nbIotActiveUpSessions ≥ amf.nbIotMaxUpSessions then
    if amf.nbIotRejectWhenMax then .rejectMaxUp
    else if amf.nbIotMaxUpSessions == 0 then .continueCpOnly
    else .continueCpCiot
  else
    .normal

/-- Include the extended NAS-SM timer indication when the UE supports CE mode B and it is
not restricted by Enhanced Coverage Restriction information. -/
@[req "REQ-23502-4.3.2.2.1-032"]
def pduEstAmfExtNasSmTimer (amf : PduEstAmfContext) : Bool :=
  amf.ceModeB && !amf.ceModeBRestricted

/-- Include the GEO satellite ID when the UE accesses over a gNB using GEO satellite
backhaul. -/
@[req "REQ-23502-4.3.2.2.1-034"]
def pduEstAmfGeoSatId (amf : PduEstAmfContext) : Option Nat :=
  if amf.satelliteBackhaul == .geo then amf.geoSatelliteId else none

/-- Provide the Disaster Roaming service indication when active in the AMF context. -/
def pduEstAmfDisasterRoaming (amf : PduEstAmfContext) : Bool :=
  amf.disasterRoaming

/-- The AMF may provide (`provides`) the Disaster Roaming service indication to the SMF in its
request, for a UE in Disaster Roaming service. -/
@[req "REQ-23502-4.3.2.2.1-035"]
def pduEstAmfMayProvideDisasterRoaming (amf : PduEstAmfContext) (provides : Bool)
    (n11 : PduEstN11Request) : PduEstN11Request :=
  { n11 with disasterRoaming := provides && amf.disasterRoaming }

/-- AMF step function covering steps 2 and 3 of clause 4.3.2.2.1. -/
@[req "REQ-23502-4.3.2.2.1-028"]
def pduEstAmfHandleRequest (amf : PduEstAmfContext) (encap : PduEstN2Encap) :
    PduEstAmfDecision :=
  let req := encap.nasRequest
  let access := encap.accessType.getD .threeGpp
  let amf0 := pduEstAmfDeactivateMico amf req.requestType
  let amf1 := if pduEstAmfShouldVerifySatLocation amf0 then amf0 else amf0
  if pduEstAmfEmergencyRegRejects amf1 req.requestType then
    .reject .emergencyOnly amf1
  else
    match pduEstSelectSNssai amf1 req with
    | none => .reject .sliceNotAllowed amf1
    | some slices =>
      match pduEstResolveDnn amf1 slices.serving req with
      | .reject c => .reject c amf1
      | .replaceViaPcf oldD newD => .requestDnnReplacement oldD newD amf1
      | .selected dnn mode =>
        match pduEstAmfNbIotDecision amf1 with
        | .rejectMaxUp => .reject .maxNbIotUpResources amf1
        | nbOutcome =>
          let cpCiot := nbOutcome == .continueCpCiot || nbOutcome == .continueCpOnly
          let cpOnly := nbOutcome == .continueCpOnly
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
              gpsi := pduEstAmfGpsi amf1
              selectedDnn := dnn
              ueRequestedDnn := req.dnn
              dnnSelectionMode := mode
              slices := slices
              sliceAreaRestriction := areaRestricted
              requestType := req.requestType
              oldPduSessionId := req.oldPduSessionId
              access := access
              ratType := amf1.ratType
              pcfId := pduEstAmfSelectPcfId amf1
              samePcfIndication := amf1.pcfSelectionAssist.isSome
              ueInLadnArea := inLadn
              cpCiotIndication := cpCiot
              cpOnlyIndicator := cpOnly
              extendedNasSmTimer := pduEstAmfExtNasSmTimer amf1
              satBackhaul := amf1.satelliteBackhaul
              geoSatelliteId := pduEstAmfGeoSatId amf1
              disasterRoaming := pduEstAmfDisasterRoaming amf1
              ueReq := req
            }
            let amfAfter :=
              { amf1 with
                existingSessionSmf := (req.pduId, smfId) :: amf1.existingSessionSmf
                smfBySliceDnn := ((slices.serving, dnn), smfId) :: amf1.smfBySliceDnn }
            .proceed n11 amfAfter

/-- AMF step 2 for a request that may move an existing PDU Session between 3GPP and non-3GPP
access. For such a move, the request is rejected unless the Serving PLMN S-NSSAI of the PDU Session
is in the Allowed NSSAI of the target access or in the Partially Allowed NSSAI, and the SMF belongs
to the AMF's PLMN or to the HPLMN. Every other request gets the normal AMF handling. -/
@[req "REQ-23502-4.3.2.2.1-026"]
def pduEstAmfHandleMovedRequest (amf : PduEstAmfContext) (encap : PduEstN2Encap)
    (movedBetweenAccesses : Bool) (sessionSNssai : PduEstSNssai)
    (smfPlmn amfPlmn hplmn : PduEstPlmnId) : PduEstAmfDecision :=
  if encap.nasRequest.requestType == .existingPduSession && movedBetweenAccesses then
    match pduEstAmfCheckMovedSession amf.allAllowedSlices sessionSNssai smfPlmn amfPlmn hplmn with
    | some cause => .reject cause amf
    | none => pduEstAmfHandleRequest amf encap
  else
    pduEstAmfHandleRequest amf encap

/-! ## Step 4, 16c, 21: UDM subscription query, registration and unsubscription -/

/-- Slice Usage Policy returned by UDM or PCF for non-roaming on-demand slices. -/
structure PduEstSliceUsagePolicy where
  onDemand : Bool := false
  inactivityTimer : Option Nat := none
  deriving DecidableEq, Repr

/-- Session Management subscription data retrieved from UDM/UDR. -/
@[req "REQ-23502-4.3.2.2.1-039"]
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
  /-- Subscribed User Plane Security Policy for the DNN and S-NSSAI, if the UDM holds one. -/
  upSecurityPolicy : Option PduEstUpPolicy := none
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
  udrQueried : List (PduEstSupi × PduEstDnn × PduEstSNssai × PduEstPlmnId) := []
  udrSubscriptions : List (PduEstSupi × PduEstDnn × PduEstSNssai) := []
  sdmSubscriptions : List (PduEstSupi × PduEstDnn × PduEstSNssai) := []
  uecmRegistrations : List PduEstUdmReg := []
  deriving DecidableEq, Repr

/-- UDM handles `Nudm_SDM_Get` / `Nudm_SDM_Subscribe` (step 4). It may get the data from the UDR
with `Nudr_DM_Query` (`queryUdr`) and may subscribe there for its changes (`subscribeUdr`);
`subscribe` is the SMF's own subscription at the UDM. -/
@[req "REQ-23502-4.3.2.2.1-036"]
def pduEstUdmGetSmData (udm : PduEstUdmState) (supi : PduEstSupi) (dnn : PduEstDnn)
    (hplmnSNssai : PduEstSNssai) (servingPlmn : PduEstPlmnId)
    (subscribe queryUdr subscribeUdr : Bool) : PduEstUdmState :=
  let key := (supi, dnn, hplmnSNssai)
  { udm with
    udrQueried :=
      if queryUdr then (supi, dnn, hplmnSNssai, servingPlmn) :: udm.udrQueried else udm.udrQueried
    udrSubscriptions :=
      if subscribeUdr then key :: udm.udrSubscriptions else udm.udrSubscriptions
    sdmSubscriptions := if subscribe then key :: udm.sdmSubscriptions else udm.sdmSubscriptions }

/-- UDM optionally provides Slice Usage Policy for a non-roaming subscriber whose S-NSSAI is
subject to network slice usage control and dedicated to a single AF. -/
def pduEstUdmSliceUsagePolicy (isRoaming usageControl dedicatedToSingleAf onDemand : Bool)
    (inactivityTimer : Option Nat) : Option PduEstSliceUsagePolicy :=
  if !isRoaming && usageControl && dedicatedToSingleAf then
    some { onDemand := onDemand, inactivityTimer := inactivityTimer }
  else none

/-- For a non-roaming subscriber and an S-NSSAI under usage control that is dedicated to a single
AF, the UDM may provide the Slice Usage Policy. -/
@[req "REQ-23502-4.3.2.2.1-037"]
def pduEstUdmMayProvideUsagePolicy (provides isRoaming usageControl dedicatedToSingleAf
    onDemand : Bool) (inactivityTimer : Option Nat) : Option PduEstSliceUsagePolicy :=
  if provides then
    pduEstUdmSliceUsagePolicy isRoaming usageControl dedicatedToSingleAf onDemand inactivityTimer
  else none

/-- Extract the optional static IP address or IP Index present in subscription data. -/
def pduEstSubStaticIpOrIndex (sub : PduEstSubData) : Option String × Option Nat :=
  (sub.staticIp, sub.ipIndex)

/-- Determine whether an emergency PDU session may be registered in the UDM for an
authenticated non-roaming UE when operator configuration enables it. -/
def pduEstUdmShouldRegisterEmergency (authenticated isRoaming opCfgEmergencyReg : Bool) : Bool :=
  authenticated && !isRoaming && opCfgEmergencyReg

/-- UDM handles `Nudm_UECM_Registration` (step 16c / 12c). Emergency sessions are registered
only for authenticated non-roaming UEs when configured by the operator. -/
@[req "REQ-23502-4.3.2.2.1-120" "REQ-23502-4.3.2.2.1-121" "REQ-23502-4.3.2.2.1-119"]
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

/-- The registration of a PDU Session as stored in the UE context in SMF data of the UDR. -/
def pduEstUdmStoreInUdr (udrData : List PduEstUdmReg) (entry : PduEstUdmReg) :
    List PduEstUdmReg :=
  entry :: udrData.filter (fun e => !(e.supi == entry.supi && e.pduId == entry.pduId))

/-- The UDM may further store (`stores`) the information of the registration in the UDR by
`Nudr_DM_Update`, in the UE context in SMF data. -/
@[req "REQ-23502-4.3.2.2.1-118"]
def pduEstUdmMayStoreInUdr (stores : Bool) (udrData : List PduEstUdmReg)
    (entry : PduEstUdmReg) : List PduEstUdmReg :=
  if stores then pduEstUdmStoreInUdr udrData entry else udrData

/-- The UE context in SMF data of the UDR without the PDU Session that was deregistered. -/
def pduEstUdmRemoveFromUdr (udrData : List PduEstUdmReg) (supi : PduEstSupi) (dnn : PduEstDnn)
    (pduId : PduEstPduId) : List PduEstUdmReg :=
  udrData.filter (fun e => !(e.supi == supi && e.dnn == dnn && e.pduId == pduId))

/-- After a deregistration the UDM may update (`updates`) the corresponding UE context in SMF data
of the UDR by `Nudr_DM_Update`. -/
@[req "REQ-23502-4.3.2.2.2-022"]
def pduEstUdmMayRemoveFromUdr (updates : Bool) (udrData : List PduEstUdmReg)
    (supi : PduEstSupi) (dnn : PduEstDnn) (pduId : PduEstPduId) : List PduEstUdmReg :=
  if updates then pduEstUdmRemoveFromUdr udrData supi dnn pduId else udrData

/-- UDM handles `Nudm_SDM_Unsubscribe` and optionally `Nudr_DM_Unsubscribe` on failure (step 21). -/
def pduEstUdmUnsubscribe (udm : PduEstUdmState) (supi : PduEstSupi) (dnn : PduEstDnn)
    (hplmnSNssai : PduEstSNssai) : PduEstUdmState :=
  let key := (supi, dnn, hplmnSNssai)
  { udm with
    sdmSubscriptions := udm.sdmSubscriptions.filter (fun k => k != key)
    udrSubscriptions := udm.udrSubscriptions.filter (fun k => k != key) }

/-- Once the SMF has unsubscribed, the UDM may unsubscribe at the UDR from the modification
notifications for the session management subscription data of the SUPI, DNN and S-NSSAI of the
HPLMN. -/
@[req "REQ-23502-4.3.2.2.1-126"]
def pduEstUdmMayUnsubscribeUdr (smfUnsubscribed unsubscribes : Bool) (udm : PduEstUdmState)
    (supi : PduEstSupi) (dnn : PduEstDnn) (hplmnSNssai : PduEstSNssai) : PduEstUdmState :=
  if smfUnsubscribed && unsubscribes then
    { udm with
      udrSubscriptions := udm.udrSubscriptions.filter (fun k => k != (supi, dnn, hplmnSNssai)) }
  else udm

/-! ## Steps 7, 9, 20: PCF SM Policy Association -/

/-- Request sent by SMF to PCF during SM Policy Association Establishment. -/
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

/-- In an ON-SNPN the SMF includes in the request to the PCF the GPSI, the PVS addresses and the
Onboarding Indication that are available to it. The SMF step function does not call this yet
(its N11 request carries neither the PVS addresses nor the Onboarding Indication), so no
requirement is linked here. -/
def pduEstPcfReqOnSnpn (isOnSnpn : Bool) (req : PduEstPcfReq) (gpsi : Option PduEstGpsi)
    (pvsAddresses : List String) (onboarding : Bool) : PduEstPcfReq :=
  if isOnSnpn then
    { req with gpsi := gpsi, pvsAddresses := pvsAddresses, onboardingIndication := onboarding }
  else req

/-- Default PCC rule returned by PCF. -/
structure PduEstPccRule where
  qfi : PduEstQfi
  moqRequested : Bool := false
  ulProtocolDescription : Option String := none
  deriving DecidableEq, Repr

/-- Response returned by PCF during SM Policy Association Establishment or Modification. -/
structure PduEstPcfResp where
  pccRules : List PduEstPccRule := []
  tsnBridgeRouterTrigger : Bool := false
  sliceUsagePolicy : Option PduEstSliceUsagePolicy := none
  urspNotifiedToUePcf : Bool := false
  policyUpdated : Bool := false
  deriving DecidableEq, Repr

/-- Notify PCF for UE about URSP rule enforcement when a report was supplied. -/
def pduEstPcfNotifyUePcf (urspReport : Option PduEstUrspReport) : Bool :=
  urspReport.isSome

/-- Provide Slice Usage Policy for non-roaming PDU sessions when slice usage control applies. -/
def pduEstPcfSliceUsagePolicy (roamMode : PduEstRoamMode) (sliceUsageControl onDemand : Bool)
    (inactivityTimer : Option Nat) : Option PduEstSliceUsagePolicy :=
  if roamMode == .nonRoaming && sliceUsageControl then
    some { onDemand := onDemand, inactivityTimer := inactivityTimer }
  else none

/-- For a non-roaming UE and an S-NSSAI under usage control, the PCF may provide the Slice Usage
Policy during the SM Policy Association Establishment. -/
@[req "REQ-23502-4.3.2.2.1-053"]
def pduEstPcfMayProvideUsagePolicy (provides : Bool) (roamMode : PduEstRoamMode)
    (sliceUsageControl onDemand : Bool) (inactivityTimer : Option Nat) :
    Option PduEstSliceUsagePolicy :=
  if provides then pduEstPcfSliceUsagePolicy roamMode sliceUsageControl onDemand inactivityTimer
  else none

/-- PCF SM Policy Association Establishment (step 7b). -/
@[req "REQ-23502-4.3.2.2.1-050"]
def pduEstPcfEstablish (req : PduEstPcfReq) (roamMode : PduEstRoamMode)
    (tsnDnn : Bool) (sliceUsageControl : Bool) (onDemand : Bool)
    (inactivityTimer : Option Nat) (defaultRules : List PduEstPccRule) : PduEstPcfResp :=
  { pccRules := defaultRules
    tsnBridgeRouterTrigger := tsnDnn
    sliceUsagePolicy := pduEstPcfSliceUsagePolicy roamMode sliceUsageControl onDemand inactivityTimer
    urspNotifiedToUePcf := pduEstPcfNotifyUePcf req.urspReport
    policyUpdated := true }

/-- The SMF may perform the SM Policy Association Establishment with the PCF and so get the default
PCC rules of the PDU Session. -/
@[req "REQ-23502-4.3.2.2.1-045"]
def pduEstSmfMayEstablishPolicy (performs : Bool) (pcfAnswer : PduEstPcfReq → PduEstPcfResp)
    (req : PduEstPcfReq) : Option (List PduEstPccRule) :=
  if performs then some (pcfAnswer req).pccRules else none

/-- If the PCF detects, from its local configuration, that the DNN and S-NSSAI call for Time
Sensitive or Deterministic Networking, it may provide the trigger for 5GS Bridge/Router
information. -/
@[req "REQ-23502-4.3.2.2.1-052"]
def pduEstPcfMayProvideBridgeTrigger (localConfig : PduEstDnn → PduEstSNssai → Bool)
    (dnn : PduEstDnn) (snssai : PduEstSNssai) (provides : Bool) : Bool :=
  localConfig dnn snssai && provides

/-- Include the URSP rule enforcement report in SM Policy Association Modification only when
the PCF subscribed to the corresponding Policy Control Request Trigger and the report was
received from the UE. -/
def pduEstPcfModifyUrspReport (pcrtSubscribed : Bool) (urspReport : Option PduEstUrspReport) :
    Option PduEstUrspReport :=
  if pcrtSubscribed then urspReport else none

/-- If the PCF subscribed to the trigger and the SMF received the URSP rule enforcement report from
the UE, the SMF may include the report. -/
@[req "REQ-23502-4.3.2.2.1-059"]
def pduEstSmfMayIncludeUrspReport (includes pcrtSubscribed : Bool)
    (urspReport : Option PduEstUrspReport) : Option PduEstUrspReport :=
  if includes then pduEstPcfModifyUrspReport pcrtSubscribed urspReport else none

/-- Mark policy decision awareness of URSP rule enforcement. -/
def pduEstPcfUrspAwareDecision (prevNotified : Bool) (urspReport : Option PduEstUrspReport) :
    Bool :=
  prevNotified || urspReport.isSome

/-- The 5GS Bridge/Router information trigger is armed and the information is available. -/
def pduEstPcfBridgeRouterArmed (resp : PduEstPcfResp) (bridgeInfoAvailable : Bool) : Bool :=
  resp.tsnBridgeRouterTrigger && bridgeInfoAvailable

/-- Provide the optional IPv4/IPv6 MTU size in the Deterministic Networking case. -/
@[req "REQ-23502-4.3.2.2.1-124"]
def pduEstPcfDetNetMtu (isDetNet : Bool) (mtu : Option Nat) : Option Nat :=
  if isDetNet then mtu else none

/-- PCF SM Policy Association Modification (steps 9 and 20). -/
def pduEstPcfModify (prev : PduEstPcfResp) (urspReport : Option PduEstUrspReport)
    (detNetMtu : Option Nat) : PduEstPcfResp × Option Nat :=
  ({ prev with
     urspNotifiedToUePcf := pduEstPcfUrspAwareDecision prev.urspNotifiedToUePcf urspReport
     policyUpdated := true },
   detNetMtu)

/-- The PCF may answer the SMF with updated policy information: the new PCC rules replace the
previous ones. -/
@[req "REQ-23502-4.3.2.2.1-060"]
def pduEstPcfUpdatedPolicy (prev : PduEstPcfResp) (newRules : Option (List PduEstPccRule)) :
    PduEstPcfResp :=
  { prev with pccRules := newRules.getD prev.pccRules, policyUpdated := newRules.isSome }

/-- Policy Control Request Trigger conditions that the SMF reports to the PCF. -/
inductive PduEstPcrt where
  | ueIpAllocated
  | urspConnectionCapabilities
  | bridgeRouterInfoAvailable
  deriving DecidableEq, Repr

/-- Policy related to the PDU Session as a whole, decided by the PCF. -/
structure PduEstSessionPolicy where
  authorizedSessionAmbr : Nat
  authorizedDefaultFiveQi : Nat
  deriving DecidableEq, Repr

/-- The policy information that the SMF holds for an SM Policy Association. -/
structure PduEstSmPolicy where
  sessionPolicy : Option PduEstSessionPolicy := none
  pccRules : List PduEstPccRule := []
  triggers : List PduEstPcrt := []
  deriving DecidableEq, Repr

/-- The PCF may provide policy information to the SMF: PDU Session related policy, PCC rules and
Policy Control Request Triggers. What it does not provide stays unchanged. -/
@[req "REQ-23502-4.3.2.2.1-061"]
def pduEstPcfProvidePolicy (held : PduEstSmPolicy) (sessionPolicy : Option PduEstSessionPolicy)
    (pccRules : Option (List PduEstPccRule)) (triggers : Option (List PduEstPcrt)) :
    PduEstSmPolicy :=
  { sessionPolicy := sessionPolicy.or held.sessionPolicy,
    pccRules := pccRules.getD held.pccRules,
    triggers := triggers.getD held.triggers }

/-- `Npcf_SMPolicyControl_Update` request from the SMF to the PCF, the SMF initiated SM Policy
Association Modification of clause 4.16.5.1. -/
structure PduEstSmPolicyUpdateReq where
  metTriggers : List PduEstPcrt
  deriving DecidableEq, Repr

/-- The SMF may perform (`performs`) an SMF initiated SM Policy Association Modification to tell the
PCF which of the Policy Control Request Trigger conditions that the PCF set have been met. -/
@[req "REQ-23502-4.3.2.2.1-058"]
def pduEstSmfPolicyModification (performs : Bool) (set met : List PduEstPcrt) :
    Option PduEstSmPolicyUpdateReq :=
  let report := met.filter (fun t => set.contains t)
  if performs && !report.isEmpty then some { metTriggers := report } else none

/-- When the trigger for 5GS Bridge/Router information available is armed, the SMF may initiate
(`initiates`) the SM Policy Association Modification. -/
@[req "REQ-23502-4.3.2.2.1-123"]
def pduEstSmfBridgeModification (armed initiates : Bool) : Option PduEstSmPolicyUpdateReq :=
  if armed && initiates then some { metTriggers := [.bridgeRouterInfoAvailable] } else none

/-- `Npcf_PolicyAuthorization_Notify` from the PCF for the PDU Session to the PCF for the UE. -/
structure PduEstUrspNotify where
  connectionCapabilities : List String
  dnn : PduEstDnn
  snssai : PduEstSNssai
  deriving DecidableEq, Repr

/-- The PCF for the session may notify (`notifies`) the PCF for the UE of the URSP rule
enforcement together with the parameters of the PDU Session that the application is associated
with. -/
@[req "REQ-23502-4.3.2.2.1-051"]
def pduEstPcfUrspNotify (req : PduEstPcfReq) (notifies : Bool) : Option PduEstUrspNotify :=
  if notifies then
    req.urspReport.map fun r =>
      { connectionCapabilities := r.connectionCapabilities, dnn := req.dnn, snssai := req.snssai }
  else none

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
structure PduEstN4Req where
  pduId : PduEstPduId
  servingPlmnRateControl : Option Nat := none
  l4sEcnMarkingQfis : List PduEstQfi := []
  dnn : Option PduEstDnn := none
  snssai : Option PduEstSNssai := none
  networkInstance : Option String := none
  anTunnelInfo : Option PduEstTunnelInfo := none
  deriving DecidableEq, Repr

/-- Build the optional BH-SMF N4 Session Establishment info (network instance, DNN, S-NSSAI)
towards BH-UPF. -/
@[req "REQ-23502-4.3.2.2.1-066"]
def pduEstBhSmfN4Info (pduId : PduEstPduId) (networkInstance : Option String)
    (dnn : PduEstDnn) (snssai : PduEstSNssai) : PduEstN4Req :=
  { pduId := pduId, networkInstance := networkInstance, dnn := some dnn, snssai := some snssai }

/-- The QoS Flows for which the SMF sets the ECN marking for L4S indicator. -/
def pduEstSmfN4L4s (enableL4s : Bool) (rules : List PduEstPccRule) : List PduEstQfi :=
  if enableL4s then rules.map (·.qfi) else []

/-- When the SMF decides to enable ECN marking for L4S by the PSA UPF for the QoS Flows `flows`,
its N4 request to the PSA UPF carries the QoS Flow level ECN marking for L4S indicator for them. -/
@[req "REQ-23502-4.3.2.2.1-064"]
def pduEstSmfN4L4sRequest (enableL4s : Bool) (flows : List PduEstQfi) (req : PduEstN4Req) :
    PduEstN4Req :=
  if enableL4s then { req with l4sEcnMarkingQfis := flows } else req

/-- If the selected PSA UPF supports the `Nupf_EventExposure` service, the SMF includes the DNN and
the S-NSSAI in the N4 Session Establishment Request to it. -/
@[req "REQ-23502-4.3.2.2.1-065"]
def pduEstSmfN4EventExposureRequest (psaUpf : PduEstUpfProfile) (dnn : PduEstDnn)
    (snssai : PduEstSNssai) (req : PduEstN4Req) : PduEstN4Req :=
  if psaUpf.supportsEventExposure then { req with dnn := some dnn, snssai := some snssai }
  else req

/-- The N4 Session Establishment Request of the SMF: the Serving PLMN Rate Control parameters
when the Serving PLMN enforces it, the QoS Flows marked for L4S, and the network instance, DNN
and S-NSSAI for the UPF. -/
@[req "REQ-23502-4.3.2.2.1-063"]
def pduEstSmfN4Request (pduId : PduEstPduId) (servingPlmnRateControl : Option Nat)
    (l4sQfis : List PduEstQfi) (networkInstance : Option String) (dnn : PduEstDnn)
    (snssai : PduEstSNssai) : PduEstN4Req :=
  { pduId := pduId, servingPlmnRateControl := servingPlmnRateControl,
    l4sEcnMarkingQfis := l4sQfis, networkInstance := networkInstance, dnn := some dnn,
    snssai := some snssai }

/-- Besides the network instance already in the N4 request, the SMF may also provide (`provides`)
the DNN and S-NSSAI, for the UPF to respond with the user-plane Node ID based on pre-configuration
information. -/
@[req "REQ-23502-4.3.2.2.1-067"]
def pduEstSmfN4NodeIdInfo (provides : Bool) (dnn : PduEstDnn) (snssai : PduEstSNssai)
    (req : PduEstN4Req) : PduEstN4Req :=
  if provides then { req with dnn := some dnn, snssai := some snssai } else req

/-- UPF state for one PDU session. -/
structure PduEstUpfState where
  sessions : List PduEstPduId := []
  cnTunnelMap : List (PduEstPduId × PduEstTunnelInfo) := []
  anTunnelMap : List (PduEstPduId × PduEstTunnelInfo) := []
  rateControlMap : List (PduEstPduId × Nat) := []
  bufferedDlPackets : List (PduEstPduId × Nat) := []
  deliveredDlPackets : List (PduEstPduId × Nat) := []
  deriving DecidableEq, Repr

/-- UPF processes N4 Session Establishment (step 10), storing the CN tunnel and optional
Serving PLMN Rate Control limit. -/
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
@[req "REQ-23502-4.3.2.2.1-117" "REQ-23502-4.3.2.2.2-021"]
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
inductive PduEstRanQosRequest where
  | none
  | l4sEcnInRan
  | congestionMonitoring
  | l4sEcnInUpfInfo
  deriving DecidableEq, Repr

/-- What the SMF asks the NG-RAN for a QoS Flow: at most one of ECN marking for L4S at the
NG-RAN, congestion information monitoring, and information for ECN marking at the UPF. -/
@[req "REQ-23502-4.3.2.2.1-079" "REQ-23502-4.3.2.2.1-080" "REQ-23502-4.3.2.2.1-081"
  "REQ-23502-4.3.2.2.1-082"]
def pduEstSmfRanQosRequest (access : Access) (l4sInRan congestionMonitoring l4sInUpf : Bool) :
    PduEstRanQosRequest :=
  if access == .nonThreeGpp then .none
  else if l4sInRan then .l4sEcnInRan
  else if congestionMonitoring then .congestionMonitoring
  else if l4sInUpf then .l4sEcnInUpfInfo
  else .none

/-- Per-QoS-flow non-3GPP (N3IWF/TNGF) request. -/
inductive PduEstNon3gppQosRequest where
  | none
  | l4sEcnInNon3gpp
  deriving DecidableEq, Repr

/-- What the SMF may ask the N3IWF or TNGF for a QoS Flow: ECN marking for L4S in non-3GPP
access. -/
@[req "REQ-23502-4.3.2.2.1-083" "REQ-23502-4.3.2.2.1-084"]
def pduEstSmfNon3gppQosRequest (access : Access) (l4sInNon3gpp : Bool) :
    PduEstNon3gppQosRequest :=
  if access == .nonThreeGpp && l4sInNon3gpp then .l4sEcnInNon3gpp else .none

/-- QoS profile entry carried in N2 SM information. -/
structure PduEstQosProfile where
  qfi : PduEstQfi
  redundantTransmission : Bool := false
  ranRequest : PduEstRanQosRequest := .none
  non3gppRequest : PduEstNon3gppQosRequest := .none
  deriving DecidableEq, Repr

/-- The QoS profiles and QFIs that the SMF provides to the (R)AN, one per PCC rule, each with
its redundant transmission indicator. -/
@[req "REQ-23502-4.3.2.2.1-071" "REQ-23502-4.3.2.2.1-073"]
def pduEstSmfQosProfiles (rules : List PduEstPccRule) (redundant : PduEstQfi → Bool)
    (ran : PduEstRanQosRequest) (non3gpp : PduEstNon3gppQosRequest) : List PduEstQosProfile :=
  rules.map fun r =>
    { qfi := r.qfi, redundantTransmission := redundant r.qfi, ranRequest := ran,
      non3gppRequest := non3gpp }

/-- N2 SM information forwarded by the AMF to the (R)AN (step 11 -> 12). -/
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

/-- Return the slice and DNN association carried in N2 SM information. -/
def pduEstN2SliceAssoc (info : PduEstN2SmInfo) :
    PduEstSNssai × Option PduEstSNssai × PduEstDnn :=
  (info.servingSNssai, info.hplmnSNssai, info.dnn)

/-- Select the Serving PLMN S-NSSAI provided to the (R)AN: the alternative S-NSSAI if present,
otherwise the Serving PLMN S-NSSAI (VPLMN S-NSSAI in LBO, HPLMN S-NSSAI otherwise). -/
@[req "REQ-23502-4.3.2.2.1-076"]
def pduEstN2ServingSNssai (slices : PduEstSliceSelection) : PduEstSNssai :=
  slices.alternative.getD slices.serving

/-- The SMF determines the User Plane Security Enforcement information: the subscribed User Plane
Security Policy of the UDM, and the local configuration for the DNN and S-NSSAI only when there is
none. -/
def pduEstSmfDetermineUpPolicy (subscribed : Option PduEstUpPolicy)
    (localForDnnSlice : PduEstUpPolicy) : PduEstUpPolicy :=
  subscribed.getD localForDnnSlice

/-- The N2 SM information that the SMF sends for the AMF to forward to the (R)AN: among it the
CN Tunnel Info (the core network address of the N3 tunnel), the User Plane Security Enforcement
information that the SMF determines, and the TL-Container. -/
@[req "REQ-23502-4.3.2.2.1-085"]
def pduEstSmfN2SmInfo (pduId : PduEstPduId) (cnTunnel : PduEstTunnelInfo)
    (qosProfiles : List PduEstQosProfile) (slices : PduEstSliceSelection) (dnn : PduEstDnn)
    (upPolicy : PduEstUpPolicy) (redundancy : PduEstRedundancyParams)
    (tlContainer : Option String) : PduEstN2SmInfo :=
  { pduId := pduId, cnTunnelInfo := cnTunnel, qosProfiles := qosProfiles,
    servingSNssai := pduEstN2ServingSNssai slices, hplmnSNssai := slices.hplmn, dnn := dnn,
    upSecurityPolicy := upPolicy, redundancy := redundancy, tlContainer := tlContainer }

/-- Use of the Edge DNS Client functionality that the SMF indicates to the UE. -/
inductive PduEstEdcUse where
  | allowed
  | required
  deriving DecidableEq, Repr

/-- N1 SM PDU Session Establishment Accept message (step 11). -/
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
  ulProtocolDescriptions : List (PduEstQfi × String) := []
  pcscfAddresses : List String := []
  alwaysOnGranted : Option Bool := none
  headerCompCfg : Option PduEstHeaderCompCfg := none
  headerCompContextAck : Bool := false
  controlPlaneOnly : Bool := false
  smallDataRateControl : Option Nat := none
  smallDataRateControlStatus : Option Nat := none
  servingPlmnRateControl : Option Nat := none
  rdsEnabled : Bool := false
  niddMaxPacketSize : Option Nat := none
  ecsAddressInfo : Option String := none
  edcPolicy : Option PduEstEdcUse := none
  non3gppQosAssist : List (PduEstQfi × String) := []
  deriving DecidableEq, Repr

/-- Include P-CSCF IP address(es) in Accept when requested by the UE. -/
@[req "REQ-23502-4.3.2.2.1-087"]
def pduEstN1Pcscf (pcscfRequested : Bool) (pcscfAddrs : List String) : List String :=
  if pcscfRequested then pcscfAddrs else []

/-- The UL Protocol Descriptions of the PCC rules, each with its QoS rule. -/
def pduEstN1UlProtocolDescs (rules : List PduEstPccRule) : List (PduEstQfi × String) :=
  rules.filterMap (fun r => r.ulProtocolDescription.map (fun d => (r.qfi, d)))

/-- If the PCF provided PCC rules with UL Protocol Descriptions (step 7b or 9), the SMF may
additionally provide (`provides`) each of them with the associated QoS rule in the Accept. -/
@[req "REQ-23502-4.3.2.2.1-088"]
def pduEstN1MayProvideUlDescs (provides : Bool) (rules : List PduEstPccRule) :
    List (PduEstQfi × String) :=
  if provides then pduEstN1UlProtocolDescs rules else []

/-- Compute the Always-on PDU Session Granted indication: present when requested by the UE or
when forced by SMF local policy. -/
@[req "REQ-23502-4.3.2.2.1-089" "REQ-23502-4.3.2.2.1-090"]
def pduEstN1AlwaysOnGranted (ueRequested accepted smfForces : Bool) : Option Bool :=
  if ueRequested then some accepted
  else if smfForces then some true
  else none

/-- Include Header Compression Configuration in Accept when CP CIoT is enabled and supported,
and acknowledge context parameters if provided. -/
@[req "REQ-23502-4.3.2.2.1-091"]
def pduEstN1HeaderComp (cpCiot supported : Bool) (hcCfg : Option PduEstHeaderCompCfg) :
    Option PduEstHeaderCompCfg × Bool :=
  let hcOut := if cpCiot && supported then hcCfg else none
  let hcAck := (hcOut.bind (·.contextParams)).isSome
  (hcOut, hcAck)

/-- A header compression context established by the SMF. -/
structure PduEstHcContext where
  params : List Nat
  /-- Whether the SMF acknowledges the Header Compression context parameters to the UE. -/
  acknowledged : Bool
  deriving DecidableEq, Repr

/-- When the UE included context parameters in an accepted Header Compression Configuration, the
SMF establishes the header compression context, and may acknowledge (`acknowledges`) the
parameters. -/
@[req "REQ-23502-4.3.2.2.1-092"]
def pduEstSmfHcContext (cpCiot supported acknowledges : Bool)
    (hcCfg : Option PduEstHeaderCompCfg) : Option PduEstHcContext :=
  ((pduEstN1HeaderComp cpCiot supported hcCfg).1.bind (·.contextParams)).map fun p =>
    { params := p, acknowledged := acknowledges }

/-- Echo the Control Plane Only Indicator in Accept and record it on the SMF CDR. -/
def pduEstSmfCpOnly (cpOnlyIndicator : Bool) : Bool × Bool :=
  (cpOnlyIndicator, cpOnlyIndicator)

/-- Include Small Data Rate Control parameters when configured in SMF. -/
def pduEstN1SmallDataRateControl (cfg : Option Nat) : Option Nat :=
  cfg

/-- Include Serving PLMN Rate Control parameters when enforced by the Serving PLMN. -/
def pduEstN1ServingPlmnRateControl (cfg : Option Nat) : Option Nat :=
  cfg

/-- Inform the UE that RDS is enabled when requested in PCO and enabled by SMF. -/
@[req "REQ-23502-4.3.2.2.1-098"]
def pduEstN1RdsEnabled (ueSupports rdsEnabled : Bool) : Bool :=
  ueSupports && rdsEnabled

/-- Include NIDD parameters (such as maximum packet size) when received from NEF. -/
def pduEstN1NiddParams (niddMaxPacketSize : Option Nat) : Option Nat :=
  niddMaxPacketSize

/-- Derive optional ECS Address Configuration Information for the PCO when the UE supports
receiving ECS addresses via NAS: from local configuration, else from the subscription
information, else, in non-roaming scenarios only, from the UE's location. -/
@[req "REQ-23502-4.3.2.2.1-100" "REQ-23502-4.3.2.2.1-101" "REQ-23502-4.3.2.2.1-102"]
def pduEstSmfDeriveEcsInfo (ueSupportsEcs : Bool) (roamMode : PduEstRoamMode)
    (cfgInfo : Option String) (subscriptionInfo : Option String := none)
    (locationInfo : Option String := none) : Option String :=
  if ueSupportsEcs then
    (cfgInfo.or subscriptionInfo).or (if roamMode == .nonRoaming then locationInfo else none)
  else none

/-- Indicate whether EDC functionality is allowed or required when the UE supports EDC. -/
@[req "REQ-23502-4.3.2.2.1-103"]
def pduEstN1EdcPolicy (ueSupportsEdc : Bool) (policy : Option PduEstEdcUse) :
    Option PduEstEdcUse :=
  if ueSupportsEdc then policy else none

/-- Return the number of QoS rules included in the PDU Session Establishment Accept. -/
def pduEstN1QosRuleCount (rules : List PduEstPccRule) : Nat :=
  rules.length

/-- Include per QoS Flow Non-3GPP QoS Assistance Information when the S-NSSAI and DNN of the
PDU Session are those of a PIN. -/
@[req "REQ-23502-4.3.2.2.1-106"]
def pduEstN1Non3gppQosAssist (pinSliceDnn : Bool) (info : List (PduEstQfi × String)) :
    List (PduEstQfi × String) :=
  if pinSliceDnn then info else []

/-- The SMF also puts in the PDU Session Establishment Accept the configured Small Data Rate
Control parameters and the Small Data Rate Control Status received from the AMF. -/
@[req "REQ-23502-4.3.2.2.1-095"]
def pduEstSmfN1AcceptSdrc (msg : PduEstN1Accept) (configured statusFromAmf : Option Nat) :
    PduEstN1Accept :=
  { msg with
    smallDataRateControl := configured
    smallDataRateControlStatus := if configured.isSome then statusFromAmf else none }

/-- N1 SM container sent from SMF to AMF (Accept or Reject). -/
inductive PduEstN1Container where
  | accept (msg : PduEstN1Accept)
  | reject (cause : PduEstCause)
  deriving DecidableEq, Repr

/-- The N1 SM container with the PDU Session Establishment Accept that the AMF provides to the
UE: it carries the Control Plane Only Indicator received in step 3, the Serving PLMN Rate
Control parameters when the Serving PLMN enforces it, and the NIDD parameters received from the
NEF. -/
@[req "REQ-23502-4.3.2.2.1-093" "REQ-23502-4.3.2.2.1-096"
  "REQ-23502-4.3.2.2.1-099"]
def pduEstSmfN1Accept (base : PduEstN1Accept) (cpOnlyIndicator : Bool)
    (servingPlmnRateControl niddFromNef : Option Nat) : PduEstN1Container :=
  .accept { base with
    controlPlaneOnly := cpOnlyIndicator
    servingPlmnRateControl := servingPlmnRateControl
    niddMaxPacketSize := niddFromNef }

/-- `Namf_Communication_N1N2MessageTransfer` payload from SMF to AMF (step 11). -/
structure PduEstN1N2Transfer where
  pduId : PduEstPduId
  n1 : PduEstN1Container
  n2 : Option PduEstN2SmInfo
  deriving DecidableEq, Repr

/-- N2 PDU Session Request from the AMF to the (R)AN (step 12): the N2 SM information of the SMF,
and the NAS message for the UE with the N1 SM container. -/
structure PduEstN2PduSessionReq where
  n2SmInfo : Option PduEstN2SmInfo
  nasToUe : PduEstN1Container
  deriving DecidableEq, Repr

/-- The AMF forwards the N2 SM information to the (R)AN and provides to the UE, in a NAS message,
the N1 SM container that carries the PDU Session Establishment Accept. -/
@[req "REQ-23502-4.3.2.2.1-069" "REQ-23502-4.3.2.2.1-086"]
def pduEstAmfForwardToRan (transfer : PduEstN1N2Transfer) : PduEstN2PduSessionReq :=
  { n2SmInfo := transfer.n2, nasToUe := transfer.n1 }

/-- An N3 tunnel on the core network side: the PDU Session that it corresponds to and its Core
Network address. -/
structure PduEstN3Tunnel where
  pduId : PduEstPduId
  coreAddress : String
  deriving DecidableEq, Repr

/-- The CN Tunnel Info of a PDU Session: the Core Network address(es) of the N3 tunnel(s)
corresponding to it. -/
@[req "REQ-23502-4.3.2.2.1-070"]
def pduEstCnTunnelAddresses (tunnels : List PduEstN3Tunnel) (pduId : PduEstPduId) : List String :=
  (tunnels.filter (·.pduId == pduId)).map (·.coreAddress)

/-- Build a reject N1N2 transfer: always includes N1 Reject and omits N2 SM information. -/
@[req "REQ-23502-4.3.2.2.1-105"]
def pduEstBuildRejectTransfer (pduId : PduEstPduId) (cause : PduEstCause) :
    PduEstN1N2Transfer :=
  { pduId := pduId, n1 := .reject cause, n2 := none }

/-- (R)AN response to N2 PDU Session Request (steps 13-14). -/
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
@[req "REQ-23502-4.3.2.2.1-111" "REQ-23502-4.3.2.2.1-113"]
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
    -- an unfulfilled "Preferred" policy is only notified: the resources are still set up
    let fwd := resourcesOk && !(upEnforcementNotFulfilled && info.upSecurityPolicy == .required)
    { nasForwardedToUe := fwd
      resourceAdditionsIncluded := fwd
      anTunnelInfo := if fwd then anTunnel else none
      acceptedQfis := if fwd then accepted else []
      rejectedQfis := rejectedQfis
      upSetupFailed := !resourcesOk
      upEnforcementNotFulfilled := upEnforcementNotFulfilled }

/-- CN assisted RAN parameters tuning that the AMF sends to the (R)AN. -/
structure PduEstRanTuning where
  ranNode : String
  tuning : String
  deriving DecidableEq, Repr

/-- The AMF may derive an updated tuning from the SMF derived tunings that are stored for the
activated PDU Sessions, and provides it to the (R)AN. Nothing is sent when the AMF does not derive
one or when none is stored. -/
@[req "REQ-23502-4.3.2.2.1-107"]
def pduEstAmfProvideTuning (derives : Bool) (ranNode : String)
    (stored : List (PduEstPduId × String)) (activated : List PduEstPduId)
    (derive : List String → String) : Option PduEstRanTuning :=
  let relevant := (stored.filter (fun p => activated.contains p.1)).map (·.2)
  if derives && !relevant.isEmpty then some { ranNode := ranNode, tuning := derive relevant }
  else none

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
  /-- The SMF handles another PDU session of the UE for the same DNN and S-NSSAI. -/
  otherSessionSameDnn : Bool := false
  deriving DecidableEq, Repr

/-- SMF configuration and local policies. -/
structure PduEstSmfConfig where
  smfId : PduEstNfId := "smf-1"
  localSscMode : Option SscMode := none
  /-- DNNs that the SMF knows to be Local Area Data Networks. -/
  ladnDnns : List PduEstDnn := []
  localPolicyAccepts : Bool := true
  localAlwaysOnPolicy : Bool := true
  smfForcesAlwaysOn : Bool := false
  acceptWithoutRedundancy : Bool := true
  minIntegrityRateWhenRequired : Nat := 0
  upSecurityPolicy : PduEstUpPolicy := .preferred
  useDynamicPcc : Bool := true
  defaultPcfId : Option PduEstNfId := some "pcf-1"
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
  edcPolicy : Option PduEstEdcUse := none
  non3gppQosAssist : List (PduEstQfi × String) := []
  enableL4sInUpf : Bool := false
  enableL4sInRan : Bool := false
  congestionMonitoring : Bool := false
  enableL4sInNon3gpp : Bool := false
  redundancyPossible : Bool := true
  tlContainer : Option String := none
  /-- S-NSSAI and DNN pairs that serve a PIN. -/
  pinSliceDnns : List (PduEstSNssai × PduEstDnn) := []
  deriving DecidableEq, Repr

/-- SMF decision on whether to accept a request based on DNN Selection Mode. -/
def pduEstSmfAcceptsDnnMode (mode : PduEstDnnSelectionMode) (allowUnverified : Bool) : Bool :=
  match mode with
  | .verified => true
  | .ueOrNetProvidedNotVerified | .netProvidedNotVerified => allowUnverified

/-- The SMF, or the H-SMF in home-routed roaming, may use the DNN Selection Mode when it decides
whether to accept or reject the request of the UE. -/
@[req "REQ-23502-4.3.2.2.1-029" "REQ-23502-4.3.2.2.2-008"]
def pduEstSmfDecision (usesMode : Bool) (byMode : PduEstDnnSelectionMode → Bool)
    (withoutMode : Bool) (mode : PduEstDnnSelectionMode) : Bool :=
  if usesMode then byMode mode else withoutMode

/-- SMF decision on whether to consult UDM subscription data or local configuration using DNN
Selection Mode (REQ-23502-4.3.2.2.1-038). -/
def pduEstSmfNeedsSdm (cfg : PduEstSmfConfig) (mode : PduEstDnnSelectionMode) : Bool :=
  match mode with
  | .verified => true
  | .ueOrNetProvidedNotVerified | .netProvidedNotVerified => !cfg.useLocalInsteadOfSdm

/-- The SMF may use the DNN Selection Mode when it decides whether to retrieve the session
management subscription data; for instance, when the DNN and S-NSSAI are not explicitly
subscribed, it may use its local configuration instead. -/
@[req "REQ-23502-4.3.2.2.1-038"]
def pduEstSmfRetrievalDecision (usesMode : Bool) (byMode : PduEstDnnSelectionMode → Bool)
    (mode : PduEstDnnSelectionMode) (explicitlySubscribed usesLocalConfig : Bool) : Bool :=
  if !explicitlySubscribed && usesLocalConfig then false
  else if usesMode then byMode mode
  else true

/-- SMF applies the extended NAS-SM timer setting based on the AMF indication. -/
def pduEstSmfUseExtTimer (extendedNasSmTimer : Bool) : Bool :=
  extendedNasSmTimer

/-- The NAS-SM timer value that the SMF uses for the UE: the extended setting of TS 24.501 when
the AMF included the extended NAS-SM timer indication. -/
@[req "REQ-23502-4.3.2.2.1-033"]
def pduEstSmfNasSmTimer (extendedIndication : Bool) (normal extended : Nat) : Nat :=
  if extendedIndication then extended else normal

/-- Decide whether to reject a session requesting redundancy when not allowed by subscription
or local policy. -/
def pduEstSmfRedundancyRejected (redundancy : PduEstRedundancyParams)
    (subAllowed possible acceptWithoutRedundancy : Bool) : Bool :=
  (redundancy.pairId.isSome || redundancy.rsn.isSome) && !(subAllowed && possible) &&
    !acceptWithoutRedundancy

/-- Outcome of the SMF redundancy check: rejection, or acceptance with the given redundancy
handling (none when both parameters are absent). -/
inductive PduEstRedundancyDecision where
  | reject
  | accept (handling : PduEstRedundancyParams)
  deriving DecidableEq, Repr

/-- When redundant handling is not allowed or not possible, the SMF either rejects the PDU Session
or accepts it without redundancy handling, as its local policy says. -/
@[req "REQ-23502-4.3.2.2.1-040"]
def pduEstSmfRedundancyDecision (requested : PduEstRedundancyParams)
    (subAllowed possible acceptWithoutRedundancy : Bool) : PduEstRedundancyDecision :=
  if subAllowed && possible then .accept requested
  else if acceptWithoutRedundancy then .accept {}
  else .reject

/-- Decide whether to reject a session whose UP Security Policy requires Integrity Protection
when the UE's maximum integrity protection data rate is below the configured minimum. -/
@[req "REQ-23502-4.3.2.2.1-041"]
def pduEstSmfIntegrityRejected (policy : PduEstUpPolicy) (ueRate minRate : Nat) : Bool :=
  policy == .required && ueRate < minRate

/-- Allocate an IPv6 prefix for Unstructured (N6 point-to-point tunnelling) or IPv6 PDU
sessions. -/
@[req "REQ-23502-4.3.2.2.1-054"]
def pduEstSmfAllocateIpv6Prefix (pduType : PduType) (allocForUnstructured : Bool) :
    Option String :=
  if pduType == .unstructured && allocForUnstructured then
    some "2001:db8:n6::/64"
  else if pduType.hasIpv6 then
    some "2001:db8::/64"
  else none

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
@[req "REQ-23502-4.3.2.2.1-043"]
def pduEstSmfSelectPcf (cfg : PduEstSmfConfig) (n11 : PduEstN11Request)
    (sessionPcf : Option PduEstNfId) : Option PduEstNfId :=
  if n11.requestType.isExisting then
    sessionPcf
  else if cfg.useDynamicPcc then
    match n11.pcfId with
    | some p => some p
    | none => cfg.defaultPcfId
  else
    none

/-- The PCC rules in force: those of the PCF when dynamic PCC is used, otherwise those of the
SMF's local policy. -/
@[req "REQ-23502-4.3.2.2.1-044"]
def pduEstSmfPccRules (pcfResp : Option PduEstPcfResp) (localRules : List PduEstPccRule) :
    List PduEstPccRule :=
  (pcfResp.map (·.pccRules)).getD localRules

/-- The SM Policy Association request of the SMF: it includes the 3GPP Data Off status, the UE's
(S)RTP multiplexing capability, and both the S-NSSAI and the Alternative S-NSSAI. -/
@[req "REQ-23502-4.3.2.2.1-046" "REQ-23502-4.3.2.2.1-047" "REQ-23502-4.3.2.2.1-049"]
def pduEstSmfPcfReq (pcfId : PduEstNfId) (n11 : PduEstN11Request) : PduEstPcfReq :=
  { pcfId := pcfId
    snssai := n11.slices.serving
    altSNssai := n11.slices.alternative
    dnn := n11.selectedDnn
    dataOffStatus := n11.ueReq.pco.psDataOff
    srtpMuxFilterSupport := n11.ueReq.srtpMuxFilterSupport
    gpsi := n11.gpsi
    urspReport := n11.ueReq.urspReport }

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

/-- Whether the SMF considers the UE outside the LADN service area: the AMF says so, or the
AMF gives no presence indication for a DNN that the SMF knows to be a LADN (clause
4.3.2.2.1, step 4). -/
def pduEstSmfOutOfLadn (cfg : PduEstSmfConfig) (n11 : PduEstN11Request) : Bool :=
  n11.ueInLadnArea == some false ||
    (n11.ueInLadnArea.isNone && cfg.ladnDnns.contains n11.selectedDnn)

/-- SMF creates and validates a PDU session (steps 3-11 of clause 4.3.2.2.1). Reuses
`selectSscMode` and `alwaysOnDecision` from `FiveGLean.TS23501.Session`. An Emergency
Request is served from the Emergency Configuration Data: it is not checked against, nor
subscribes to, subscription data, and it uses SSC mode 1. For an existing PDU session
(`existing` is the stored SM context, identified by the PDU session ID) no new context is made
up: the SSC mode, the PDU session type, the anchor UPF, the address, the prefix and the PCF are
those of the stored context, and a request naming no stored context is rejected. -/
@[req "REQ-23502-4.3.2.2.1-075" "REQ-23502-4.3.2.2.1-077" "REQ-23502-4.3.2.2.1-094"]
def pduEstSmfCreateSession (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuthRequired : Bool)
    (defaultRules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (allocatedIp : Option String) (pcscfAddrs : List String)
    (tsnDnn : Bool) (sliceUsageControl : Bool) (onDemand : Bool)
    (inactivityTimer : Option Nat) (existing : Option PduEstSmContext := none)
    (sdrcStatus : Option Nat := none) : PduEstSmfResult :=
  let kept := if n11.requestType.isExisting then
    existing.filter (fun k => k.pduId == n11.pduId && !k.released) else none
  let hplmnS := n11.slices.hplmn.getD n11.slices.serving
  let req := n11.ueReq
  let rej := fun (c : PduEstCause) =>
    PduEstSmfResult.rejected c (pduEstBuildRejectTransfer n11.pduId c) none
  let em := n11.requestType.isEmergency
  let upPolicy := pduEstSmfDetermineUpPolicy sub.upSecurityPolicy cfg.upSecurityPolicy
  if n11.requestType.isExisting && kept.isNone then rej .existingSessionNotFound
  else if !em && !sub.snssaiAllowed hplmnS then rej .sliceNotAllowed
  else if !em && !sub.dnnAllowed n11.selectedDnn then rej .dnnNotSupported
  else if pduEstSmfOutOfLadn cfg n11 then rej .ladnOutOfArea
  else if !cfg.localPolicyAccepts then rej .localPolicyReject
  else if !em && !sub.allowedPduTypes.contains req.pduType then rej .pduTypeNotAllowed
  else if pduEstSmfRedundancyRejected req.redundancy sub.redundancyAllowed
            cfg.redundancyPossible cfg.acceptWithoutRedundancy then
    rej .redundancyNotAllowed
  else if pduEstSmfIntegrityRejected upPolicy req.integrityMaxDataRate
            cfg.minIntegrityRateWhenRequired then
    rej .integrityRateTooLow
  else
    let sscReq : SscRequest := {
      ueMode := req.requestedSscMode
      pduType := req.pduType
      staticIp := sub.staticIp.isSome
      sub := sub.sscSub
      localMode := cfg.localSscMode
    }
    match (match kept with
      | some k => SscResult.accepted k.selectedSscMode
      | none => if em then .accepted .m1 else selectSscMode sscReq) with
    | .rejected _ => rej .sscModeNotAllowed
    | .accepted ssc =>
      let secAuth := pduEstSmfShouldSecondaryAuth n11.requestType dnAuthRequired
      let pcfOpt := pduEstSmfSelectPcf cfg n11 (kept.bind (·.pcfId))
      let pcfResp := pcfOpt.map fun pid =>
        pduEstPcfEstablish (pduEstSmfPcfReq pid n11)
          roamMode tsnDnn sliceUsageControl onDemand inactivityTimer defaultRules
      let rules := pduEstSmfPccRules pcfResp defaultRules
      let upfOpt := match kept with
        | some k => k.selectedUpf
        | none => (pduEstSmfSelectUpf cfg rules).map (·.upfId)
      let pduType := (kept.map (·.selectedPduType)).getD req.pduType
      let alwaysOnReq : AlwaysOnRequest := {
        ueRequested := req.alwaysOnRequested
        smfPolicyOk := cfg.localAlwaysOnPolicy
        homeRouted := false
        vsmfOk := true
      }
      let alwaysOnAccepted := alwaysOnDecision alwaysOnReq
      let alwaysOnGranted :=
        pduEstN1AlwaysOnGranted req.alwaysOnRequested alwaysOnAccepted cfg.smfForcesAlwaysOn
      let alwaysOnFinal := alwaysOnAccepted || cfg.smfForcesAlwaysOn
      let (hcOut, hcAck) :=
        pduEstN1HeaderComp n11.cpCiotIndication cfg.headerCompSupported req.hcCfg
      let (cpOnlyN1, cpOnlyCdr) := pduEstSmfCpOnly n11.cpOnlyIndicator
      let ipOut := match kept with
        | some k => k.allocatedIp
        | none =>
          if req.pduType.isIp then
            match sub.staticIp with
            | some s => some s
            | none => allocatedIp
          else none
      let ipv6Pfx := match kept with
        | some k => k.ipv6Prefix
        | none => pduEstSmfAllocateIpv6Prefix req.pduType cfg.allocateIpv6ForUnstructured
      let redundant := sub.redundancyAllowed && cfg.redundancyPossible
      let qosProfiles := pduEstSmfQosProfiles rules
        (fun _ => req.redundancy.rsn.isSome && redundant)
        (pduEstSmfRanQosRequest n11.access cfg.enableL4sInRan cfg.congestionMonitoring
          cfg.enableL4sInUpf)
        (pduEstSmfNon3gppQosRequest n11.access cfg.enableL4sInNon3gpp)
      let n2Serving := pduEstN2ServingSNssai n11.slices
      let n2 : Option PduEstN2SmInfo :=
        if n11.cpCiotIndication then none
        else some (pduEstSmfN2SmInfo n11.pduId cnTunnel qosProfiles n11.slices n11.selectedDnn
          upPolicy (if redundant then req.redundancy else {}) cfg.tlContainer)
      let ulDescs := pduEstN1UlProtocolDescs rules
      let n1Accept : PduEstN1Accept := {
        pduId := n11.pduId
        selectedPduType := pduType
        selectedSscMode := ssc
        servingSNssai := n2Serving
        hplmnSNssai := n11.slices.hplmn
        dnn := n11.selectedDnn
        allocatedIp := ipOut
        ipv6Prefix := ipv6Pfx
        qosRuleCount := pduEstN1QosRuleCount rules
        ulProtocolDescriptions := ulDescs
        pcscfAddresses := pduEstN1Pcscf req.pco.pcscfRequested pcscfAddrs
        alwaysOnGranted := alwaysOnGranted
        headerCompCfg := hcOut
        headerCompContextAck := hcAck
        rdsEnabled := pduEstN1RdsEnabled req.pco.rdsSupported cfg.rdsEnabled
        ecsAddressInfo := pduEstSmfDeriveEcsInfo req.pco.ecsAddressViaNas roamMode cfg.ecsAddressInfo
        edcPolicy := pduEstN1EdcPolicy req.pco.edcSupported cfg.edcPolicy
        non3gppQosAssist := pduEstN1Non3gppQosAssist
          (cfg.pinSliceDnns.contains (n11.slices.serving, n11.selectedDnn)) cfg.non3gppQosAssist
      }
      let n1 := pduEstSmfN1Accept
        (pduEstSmfN1AcceptSdrc n1Accept cfg.smallDataRateControl sdrcStatus)
        cpOnlyN1 cfg.servingPlmnRateControl cfg.niddMaxPacketSize
      let n4 : Option PduEstN4Req :=
        upfOpt.map fun _ =>
          pduEstSmfN4Request n11.pduId cfg.servingPlmnRateControl
            (pduEstSmfN4L4s cfg.enableL4sInUpf rules) none n11.selectedDnn n11.slices.serving
      let ctx : PduEstSmContext := {
        pduId := n11.pduId
        supi := n11.supi
        servingSNssai := n11.slices.serving
        hplmnSNssai := hplmnS
        dnn := n11.selectedDnn
        selectedPduType := pduType
        selectedSscMode := ssc
        alwaysOn := alwaysOnFinal
        pcfId := pcfOpt
        selectedUpf := upfOpt
        n4SessionActive := n4.isSome
        allocatedIp := ipOut
        ipv6Prefix := ipv6Pfx
        udmSubscribed := !em && pduEstSmfNeedsSdm cfg n11.dnnSelectionMode
        udmRegistered := false
        secondaryAuthPerformed := secAuth
        extendedNasSmTimer := pduEstSmfUseExtTimer n11.extendedNasSmTimer
        cdrControlPlaneOnly := cpOnlyCdr
        qosProfiles := qosProfiles
        established := false
        released := false
      }
      .accepted ctx { pduId := n11.pduId, n1 := n1, n2 := n2 } n4 pcfResp

/-- Clean up all SMF-allocated resources and UDM subscription on failure after step 4
(steps 18 and 21). -/
@[req "REQ-23502-4.3.2.2.1-125"]
def pduEstSmfCleanupOnFailure (ctx : PduEstSmContext) (upf : PduEstUpfState)
    (udm : PduEstUdmState) : PduEstSmContext × PduEstUpfState × PduEstUdmState :=
  let upf' := pduEstUpfRelease upf ctx.pduId
  let udm' := match ctx.supi with
    | some supi =>
      -- unsubscribe only when no other session needs the subscription data
      if ctx.otherSessionSameDnn then udm
      else pduEstUdmUnsubscribe udm supi ctx.dnn ctx.hplmnSNssai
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

/-- `Nsmf_PDUSession_UpdateSMContext` Response of step 17 that rejects the establishment: it carries
the N1 SM container. -/
structure PduEstSmContextUpdateReject where
  n1 : PduEstN1Container
  deriving DecidableEq, Repr

/-- If the N2 SM information indicates a failure of the user plane resource setup, or that no user
plane resources could be established while the User Plane Enforcement Policy indicated
"required", the SMF rejects the PDU Session establishment with a PDU Session Establishment Reject
in the `Nsmf_PDUSession_UpdateSMContext` Response of step 17. -/
@[req "REQ-23502-4.3.2.2.1-115" "REQ-23502-4.3.2.2.1-116"]
def pduEstSmfUpdateSmContextReject (ran : PduEstRanResponse) (upPolicy : PduEstUpPolicy) :
    Option PduEstSmContextUpdateReject :=
  if ran.upSetupFailed then some { n1 := .reject .upResourceSetupFailed }
  else if ran.upEnforcementNotFulfilled && upPolicy == .required then
    some { n1 := .reject .upEnforcementRequiredFailed }
  else none

/-- SMF handles the N2 PDU Session Response from (R)AN (step 15). -/
@[req "REQ-23502-4.3.2.2.1-114"]
def pduEstSmfHandleN2Response (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upPolicy : PduEstUpPolicy) (upf : PduEstUpfState) (udm : PduEstUdmState) :
    PduEstSmContext × PduEstUpfState × PduEstUdmState × Option PduEstSmContextUpdateReject :=
  match pduEstSmfUpdateSmContextReject ran upPolicy with
  | some reject =>
    let (c, u, d) := pduEstSmfCleanupOnFailure ctx upf udm
    (c, u, d, some reject)
  | none =>
    let keptProfiles := ctx.qosProfiles.filter (fun qp => !ran.rejectedQfis.contains qp.qfi)
    let upf' := match ran.anTunnelInfo with
      | some t => pduEstUpfModifyAndFlush upf ctx.pduId t
      | none => upf
    ({ ctx with qosProfiles := keptProfiles, established := true }, upf', udm, none)

/-- Post-establishment SMF notifications: CN-assisted RAN parameters tuning and mobility event
subscription (steps 11 and 17). -/
def pduEstSmfPostEstablish (ctx : PduEstSmContext) (sendTuning subscribeMobility : Bool) :
    PduEstSmContext :=
  { ctx with
    cnAssistedTuningSent := sendTuning
    mobilityEventSubscribed := subscribeMobility }

/-- `Nsmf_PDUSession_SMContextStatusNotify` with the CN assisted RAN parameters tuning. -/
structure PduEstTuningNotify where
  pduId : PduEstPduId
  tuning : String
  deriving DecidableEq, Repr

/-- The SMF provides the tuning that it derived to the AMF, to be stored in the PDU Session
context. -/
@[req "REQ-23502-4.3.2.2.1-068"]
def pduEstSmfTuningNotify (pduId : PduEstPduId) (derived : Option String) :
    Option PduEstTuningNotify :=
  derived.map (fun t => { pduId := pduId, tuning := t })

/-- `Namf_EventExposure_Subscribe` for UE mobility events, with the LADN DNN as the indicator of
the Area Of Interest for a LADN. -/
structure PduEstMobilitySubscription where
  supi : PduEstSupi
  ladnDnn : Option PduEstDnn := none
  deriving DecidableEq, Repr

/-- The SMF subscribes to UE mobility event notifications from the AMF when it wants them. -/
@[req "REQ-23502-4.3.2.2.1-122"]
def pduEstSmfMobilitySubscribe (wanted : Bool) (supi : PduEstSupi) (ladnDnn : Option PduEstDnn) :
    Option PduEstMobilitySubscription :=
  if wanted then some { supi := supi, ladnDnn := ladnDnn } else none

/-! ## Clause 4.3.2.2.2: Home-routed roaming extensions -/

/-- AMF decision for NR satellite verification and LBO-to-HR fallback (clause 4.3.2.2.2
steps 2-3a). -/
structure PduEstHrAmfToVsmf where
  selectedVSmf : PduEstNfId
  selectedHSmf : PduEstNfId
  alternativeHSmfs : List PduEstNfId := []
  hPcfId : Option PduEstNfId := none
  satLocationVerified : Bool := false
  fallbackFromLbo : Bool := false
  deriving DecidableEq, Repr

/-- The H-SMF that the AMF selected from the discovery result of the NRF, and the alternative H-SMFs
that the NRF also returned. -/
structure PduEstHrHSmfChoice where
  selected : PduEstNfId
  alternativeHSmfs : List PduEstNfId
  deriving DecidableEq, Repr

/-- Besides the H-SMF that it selects, the AMF may also receive alternative H-SMFs from the NRF. -/
@[req "REQ-23502-4.3.2.2.2-002"]
def pduEstHrHSmfSelection (nrfHSmfs : List PduEstNfId) : Option PduEstHrHSmfChoice :=
  match nrfHSmfs with
  | [] => none
  | h :: alternatives => some { selected := h, alternativeHSmfs := alternatives }

/-- How the AMF goes on after the V-SMF refused local breakout. -/
structure PduEstHrLboFallback where
  roamMode : PduEstRoamMode
  vSmf : PduEstNfId
  deriving DecidableEq, Repr

/-- Local breakout: when the V-SMF answers that it cannot process part of the N1 SM
information, the AMF continues with home routed roaming and may select (`selectsOther`) a V-SMF
different from the one selected earlier. -/
@[req "REQ-23502-4.3.2.2.2-003"]
def pduEstHrAmfAfterLboRefusal (cannotProcessN1 selectsOther : Bool) (earlier : PduEstNfId)
    (vplmnSmfs : List PduEstNfId) : Option PduEstHrLboFallback :=
  if cannotProcessN1 then
    let other := (vplmnSmfs.find? (fun s => s != earlier)).getD earlier
    some { roamMode := .homeRouted, vSmf := if selectsOther then other else earlier }
  else none

/-- H-PCF identity that the V-SMF passes to the H-SMF in step 6. -/
structure PduEstHrVsmfToHsmf where
  hPcfId : Option PduEstNfId := none
  deriving DecidableEq, Repr

/-- Step 3a toward the V-SMF, with the alternative H-SMFs received in step 2 and the H-PCF ID,
which the V-SMF passes on to the H-SMF. -/
@[req "REQ-23502-4.3.2.2.2-004" "REQ-23502-4.3.2.2.2-005"]
def pduEstHrStep3a (vSmf hSmf : PduEstNfId) (alternatives : List PduEstNfId)
    (hPcfId : Option PduEstNfId) : PduEstHrAmfToVsmf × PduEstHrVsmfToHsmf :=
  let toVsmf : PduEstHrAmfToVsmf :=
    { selectedVSmf := vSmf, selectedHSmf := hSmf, alternativeHSmfs := alternatives,
      hPcfId := hPcfId }
  (toVsmf, { hPcfId := toVsmf.hPcfId })

/-- AMF decision to verify the UE location for NR satellite access in home-routed roaming. -/
@[req "REQ-23502-4.3.2.2.2-001"]
def pduEstHrAmfVerifySat (ratType : PduEstRatType) (verifyFlag : Bool) : Bool :=
  ratType == .nrSatellite && verifyFlag

/-- Select the H-SMF to contact on N16, falling back to an alternative H-SMF on communication
failure when operator policy permits (step 6). -/
@[req "REQ-23502-4.3.2.2.2-009"]
def pduEstHrSelectTargetHSmf (primary : PduEstNfId) (alts : List PduEstNfId)
    (primaryFailed allowAltFallback : Bool) : Option PduEstNfId :=
  if !primaryFailed then some primary
  else if allowAltFallback then alts.head?
  else none

/-- Extract optional PCO info (SSC mode or DN request container) forwarded to the H-SMF. -/
def pduEstHrHsmfPcoOption (ueReq : PduEstUeRequest) : Option SscMode × Option String :=
  (ueReq.requestedSscMode, ueReq.dnRequestContainer)

/-- H-SMF decision on whether to accept a home-routed request based on DNN Selection Mode. -/
def pduEstHrHsmfCheckDnnMode (mode : PduEstDnnSelectionMode) (allowUnverified : Bool) : Bool :=
  match mode with
  | .verified => true
  | .ueOrNetProvidedNotVerified | .netProvidedNotVerified => allowUnverified

/-- H-SMF decision for a home-routed PDU session (steps 6-13 of clause 4.3.2.2.2). -/
structure PduEstHrHsmfResp where
  accepted : Bool
  alwaysOnGranted : Option Bool := none
  qosRuleQfis : List PduEstQfi := []
  dataOffReportedToPcf : Bool := false
  hrSboEcsInfo : Option String := none
  pccPolicyApplied : Bool := false
  deriving DecidableEq, Repr

/-- Apply H-SMF policy and charging control per roaming agreement when PCF is deployed. -/
def pduEstHrHsmfApplyPcc (pcfDeployed : Bool) : Bool :=
  pcfDeployed

/-- Compute the Always-on PDU Session Granted indication sent from H-SMF to V-SMF. -/
@[req "REQ-23502-4.3.2.2.2-013" "REQ-23502-4.3.2.2.2-014"]
def pduEstHrHsmfAlwaysOn (ueRequestedAlwaysOn hsmfPolicyOk hsmfForcesAlwaysOn : Bool) :
    Option Bool :=
  if ueRequestedAlwaysOn then some hsmfPolicyOk
  else if hsmfForcesAlwaysOn then some true
  else none

/-- H-SMF processes `Nsmf_PDUSession_Create` from V-SMF (clause 4.3.2.2.2 steps 6-13). -/
def pduEstHrHsmfCreate (ueRequestedAlwaysOn hsmfPolicyOk hsmfForcesAlwaysOn : Bool)
    (pcfDeployed dataOffTriggerProvisioned : Bool) (hrSboSupported : Bool)
    (visitedEcsInfo : Option String) (qfis : List PduEstQfi) (accept : Bool) :
    PduEstHrHsmfResp :=
  { accepted := accept
    alwaysOnGranted := pduEstHrHsmfAlwaysOn ueRequestedAlwaysOn hsmfPolicyOk hsmfForcesAlwaysOn
    qosRuleQfis := if accept then qfis else []
    dataOffReportedToPcf := pcfDeployed && dataOffTriggerProvisioned
    hrSboEcsInfo := if hrSboSupported then visitedEcsInfo else none
    pccPolicyApplied := pduEstHrHsmfApplyPcc pcfDeployed }

/-- V-SMF applies policy and charging control per roaming agreement when enabled. -/
def pduEstHrVsmfApplyPcc (roamingAgreementAllows : Bool) : Bool :=
  roamingAgreementAllows

/-- V-SMF and H-SMF apply policy and charging control based on the Disaster Roaming service
indication when the roaming agreement says so. -/
@[req "REQ-23502-4.3.2.2.2-006" "REQ-23502-4.3.2.2.2-011"]
def pduEstHrDisasterPolicyApplies (disasterRoamingIndication agreementApplies : Bool) : Bool :=
  disasterRoamingIndication && agreementApplies

/-- ECS Address Configuration Information of the visited network, provided only when HR-SBO is
supported for roamers of the HPLMN. -/
@[req "REQ-23502-4.3.2.2.2-010"]
def pduEstHrVisitedEcsInfo (hrSboSupported : Bool) (info : Option String) : Option String :=
  if hrSboSupported then info else none

/-- The SMF reports the PS Data Off status to the PCF when a PCF is deployed and the PS Data Off
event trigger is provisioned. -/
@[req "REQ-23502-4.3.2.2.2-012"]
def pduEstHrDataOffReport (pcfDeployed triggerProvisioned status : Bool) : Option Bool :=
  if pcfDeployed && triggerProvisioned then some status else none

/-- N4 rules that the V-SMF provides to the V-UPF for a PDU Session. -/
structure PduEstVupfRule where
  pduId : PduEstPduId
  uplinkToHUpf : Option PduEstTunnelInfo := none
  downlinkToAn : Option PduEstTunnelInfo := none
  deriving DecidableEq, Repr

/-- N4 rule of the V-SMF that forwards uplink traffic to the H-UPF. -/
def pduEstHrVupfUlRule (pduId : PduEstPduId) (hUpfTunnel : PduEstTunnelInfo) : PduEstVupfRule :=
  { pduId := pduId, uplinkToHUpf := some hUpfTunnel }

/-- N4 rule of the V-SMF that forwards downlink traffic to the AN. -/
def pduEstHrVupfDlRule (pduId : PduEstPduId) (anTunnel : PduEstTunnelInfo) : PduEstVupfRule :=
  { pduId := pduId, downlinkToAn := some anTunnel }

/-- N4 rules that the V-SMF provides to the V-UPF in an N4 Session Modification. -/
structure PduEstVsmfN4Rules where
  rules : List PduEstVupfRule
  deriving DecidableEq, Repr

/-- The V-SMF may provide (`provides`) N4 rules to the V-UPF for this PDU Session, including rules
to forward uplink traffic to the H-UPF. -/
@[req "REQ-23502-4.3.2.2.2-018"]
def pduEstHrVsmfProvideUlRules (provides : Bool) (pduId : PduEstPduId)
    (hUpfTunnel : PduEstTunnelInfo) : Option PduEstVsmfN4Rules :=
  if provides then some { rules := [pduEstHrVupfUlRule pduId hUpfTunnel] } else none

/-- The V-SMF may provide (`provides`) N4 rules to the V-UPF for this PDU Session, including rules
to forward downlink traffic to the AN. -/
@[req "REQ-23502-4.3.2.2.2-020"]
def pduEstHrVsmfProvideDlRules (provides : Bool) (pduId : PduEstPduId)
    (anTunnel : PduEstTunnelInfo) : Option PduEstVsmfN4Rules :=
  if provides then some { rules := [pduEstHrVupfDlRule pduId anTunnel] } else none

/-- V-SMF response after applying VPLMN SLA, always-on policy, and V-UPF forwarding rules
(clause 4.3.2.2.2 steps 13a-19b). -/
structure PduEstHrVsmfResult where
  accepted : Bool
  alwaysOnGranted : Bool
  acceptedQfis : List PduEstQfi
  rejectedQfis : List PduEstQfi
  vupfUlRuleInstalled : Bool
  vupfDlRuleInstalled : Bool
  bufferedDlDelivered : Bool
  deriving DecidableEq, Repr

/-- V-SMF checks H-SMF's QoS flows against VPLMN SLA and checks H-SMF's always-on indication
against V-SMF local policy. The H-SMF may give that indication for a PDU Session the UE did
not request to be always-on. -/
@[req "REQ-23502-4.3.2.2.2-017" "REQ-23502-4.3.2.2.2-019"]
def pduEstHrVsmfApply (hResp : PduEstHrHsmfResp) (vplmnAllowedQfis : List PduEstQfi)
    (vsmfAlwaysOnOk : Bool) : PduEstHrVsmfResult :=
  let accQ := hResp.qosRuleQfis.filter (fun q => vplmnAllowedQfis.contains q)
  let rejQ := hResp.qosRuleQfis.filter (fun q => !vplmnAllowedQfis.contains q)
  let ok := hResp.accepted && !accQ.isEmpty
  { accepted := ok
    alwaysOnGranted := ok && hResp.alwaysOnGranted.getD false && vsmfAlwaysOnOk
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
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.snssaiAllowed ctx.hplmnSNssai = true ∧
    sub.dnnAllowed ctx.dnn = true ∧
    ctx.selectedPduType ∈ sub.allowedPduTypes ∧
    selectSscMode {
      ueMode := n11.ueReq.requestedSscMode
      pduType := n11.ueReq.pduType
      staticIp := sub.staticIp.isSome
      sub := sub.sscSub
      localMode := cfg.localSscMode
    } = .accepted ctx.selectedSscMode := by
  dsimp only [pduEstSmfCreateSession] at h
  simp only [hne, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hex : n11.requestType.isExisting
  case true => simp [hex] at h
  simp only [hex, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hsn : sub.snssaiAllowed (n11.slices.hplmn.getD n11.slices.serving)
  · simp only [hsn, Bool.not_false, ↓reduceIte] at h; cases h
  simp only [hsn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hdnn : sub.dnnAllowed n11.selectedDnn
  · simp only [hdnn, Bool.not_false, ↓reduceIte] at h; cases h
  simp only [hdnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hladn : pduEstSmfOutOfLadn cfg n11
  · simp only [hladn, Bool.false_eq_true, ↓reduceIte] at h
    cases hloc : cfg.localPolicyAccepts
    · simp only [hloc, Bool.not_false, ↓reduceIte] at h; cases h
    simp only [hloc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hpt : sub.allowedPduTypes.contains n11.ueReq.pduType
    · simp only [hpt, Bool.not_false, ↓reduceIte] at h; cases h
    simp only [hpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hred : (pduEstSmfRedundancyRejected n11.ueReq.redundancy sub.redundancyAllowed
                  cfg.redundancyPossible cfg.acceptWithoutRedundancy)
    · simp only [hred, Bool.false_eq_true, ↓reduceIte] at h
      cases hint : (pduEstSmfIntegrityRejected
                    (pduEstSmfDetermineUpPolicy sub.upSecurityPolicy cfg.upSecurityPolicy)
                    n11.ueReq.integrityMaxDataRate cfg.minIntegrityRateWhenRequired)
      · simp only [hint, Bool.false_eq_true, ↓reduceIte] at h
        cases hssc : selectSscMode {
          ueMode := n11.ueReq.requestedSscMode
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

/-- **An existing PDU session keeps what it had.** A request with an existing request type is
accepted only for a stored context of the same PDU session, whose SSC mode, anchor UPF, address
and prefix are unchanged, and no secondary authentication is run. -/
theorem pduEst_existing_session_kept (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (existing : Option PduEstSmContext) (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer)
    (n4 : Option PduEstN4Req) (pcf : Option PduEstPcfResp)
    (hex : n11.requestType.isExisting = true)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         existing = .accepted ctx tr n4 pcf) :
    ∃ k, existing = some k ∧ k.pduId = ctx.pduId ∧ ctx.selectedSscMode = k.selectedSscMode ∧
      ctx.selectedUpf = k.selectedUpf ∧ ctx.allocatedIp = k.allocatedIp ∧
      ctx.ipv6Prefix = k.ipv6Prefix ∧ ctx.secondaryAuthPerformed = false := by
  dsimp only [pduEstSmfCreateSession] at h
  simp only [hex, Bool.true_and, ↓reduceIte] at h
  cases hk : existing.filter (fun k => k.pduId == n11.pduId && !k.released) with
  | none => simp [hk] at h
  | some k =>
    obtain ⟨he, hp⟩ := Option.filter_eq_some_iff.mp hk
    simp only [hk, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨k, he, ?_⟩
    iterate 7 (split at h; · cases h)
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp [hp.1, pduEstSmfShouldSecondaryAuth, hex]

/-- A non-emergency session accepted by the SMF always uses an S-NSSAI allowed by the subscription. -/
theorem pduEst_established_snssai_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.snssaiAllowed ctx.hplmnSNssai = true :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf hne h).1

/-- A non-emergency session accepted by the SMF always uses a DNN allowed by the subscription. -/
theorem pduEst_established_dnn_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    sub.dnnAllowed ctx.dnn = true :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf hne h).2.1

/-- A non-emergency session accepted by the SMF always selects a PDU session type allowed by the
subscription. -/
theorem pduEst_established_pduType_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedPduType ∈ sub.allowedPduTypes :=
  (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
    ctx tr n4 pcf hne h).2.2.1

/-- A non-emergency session accepted by the SMF always selects an SSC mode allowed by the subscription
(provided static IP implies mode 1 is subscribed), reusing `TS23501.selected_allowed`. -/
theorem pduEst_established_ssc_allowed (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (hs : sub.staticIp.isSome = true → SscMode.m1 ∈ sub.sscSub.allowed)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedSscMode ∈ sub.sscSub.allowed :=
  selected_allowed _ _ hs
    (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
      ctx tr n4 pcf hne h).2.2.2

/-- A non-emergency, non-IP session accepted by the SMF never uses SSC mode 3, reusing
`TS23501.selected_not_mode3_non_ip`. -/
theorem pduEst_established_ssc_not_m3_non_ip (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (hip : n11.ueReq.pduType.isIp = false)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hne : n11.requestType.isEmergency = false)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedSscMode ≠ .m3 := by
  have hssc :=
    (pduEstSmfCreateSession_inv cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
      ctx tr n4 pcf hne h).2.2.2
  intro hm3
  rw [hm3] at hssc
  exact selected_not_mode3_non_ip _ hip hssc

/-- An accepted Emergency Request never depends on a subscription: it uses SSC mode 1 and
the SMF does not subscribe to subscription data for it. -/
theorem pduEst_emergency_uses_no_subscription (cfg : PduEstSmfConfig)
    (roamMode : PduEstRoamMode) (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) (hem : n11.requestType.isEmergency = true)
    (h : pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
         = .accepted ctx tr n4 pcf) :
    ctx.selectedSscMode = .m1 ∧ ctx.udmSubscribed = false := by
  dsimp only [pduEstSmfCreateSession] at h
  simp only [hem, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hex : n11.requestType.isExisting
  case true => simp [hex] at h
  simp only [hex, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact ⟨rfl, rfl⟩

/-- Outside the LADN service area, or with no presence indication for a LADN DNN, the SMF
never accepts the session. -/
theorem pduEst_ladn_out_of_area_rejected (cfg : PduEstSmfConfig) (roamMode : PduEstRoamMode)
    (sub : PduEstSubData) (n11 : PduEstN11Request) (dnAuth : Bool)
    (rules : List PduEstPccRule) (cnTunnel : PduEstTunnelInfo)
    (ip : Option String) (pcscf : List String) (tsn suc od : Bool) (timer : Option Nat)
    (hl : pduEstSmfOutOfLadn cfg n11 = true)
    (ctx : PduEstSmContext) (tr : PduEstN1N2Transfer) (n4 : Option PduEstN4Req)
    (pcf : Option PduEstPcfResp) :
    pduEstSmfCreateSession cfg roamMode sub n11 dnAuth rules cnTunnel ip pcscf tsn suc od timer
      ≠ .accepted ctx tr n4 pcf := by
  intro h
  dsimp only [pduEstSmfCreateSession] at h
  simp only [hl, ↓reduceIte] at h
  repeat' split at h
  all_goals cases h

/-- A session that the AMF forwards for a non-emergency request and that the SMF accepts is
on an S-NSSAI of the UE Allowed (or Partially Allowed) NSSAI. -/
theorem pduEst_end_to_end_slice_allowed (amf amf' : PduEstAmfContext) (encap : PduEstN2Encap)
    (n11 : PduEstN11Request)
    (hne : encap.nasRequest.requestType.isEmergency = false)
    (h : pduEstAmfHandleRequest amf encap = .proceed n11 amf') :
    n11.slices.serving ∈ amf.allAllowedSlices := by
  unfold pduEstAmfHandleRequest at h
  dsimp only at h
  have hmico : (pduEstAmfDeactivateMico amf encap.nasRequest.requestType).allAllowedSlices =
      amf.allAllowedSlices := by
    unfold pduEstAmfDeactivateMico
    split <;> rfl
  simp only [ite_self] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i slices hsel
      have hs := pduEstSelectSNssai_allowed _ _ _ hne hsel
      rw [hmico] at hs
      split at h
      · cases h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            exact hs

/-- Failure cleanup releases every SMF-side resource (N4 session, IP address, IPv6 prefix,
PCF association, UDM subscription/registration, QoS profiles) and removes the PDU session
from the UPF. -/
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
theorem pduEst_rejected_no_n2_container (pduId : PduEstPduId) (cause : PduEstCause) :
    (pduEstBuildRejectTransfer pduId cause).n2 = none := rfl

/-- Emergency sessions never trigger secondary authentication. -/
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
  unfold pduEstAmfHandleRequest pduEstAmfEmergencyRegRejects pduEstAmfDeactivateMico
  have hne : encap.nasRequest.requestType ≠ .emergencyRequest := by
    intro h; rw [h] at hn; simp [PduEstRequestType.isEmergency] at hn
  simp [he, hn, hne]

/-- Home-routed always-on requires both the H-SMF indication and V-SMF local policy
approval. -/
@[req "REQ-23502-4.3.2.2.2-019"]
theorem pduEst_hr_always_on_needs_vsmf (hResp : PduEstHrHsmfResp) (qfis : List PduEstQfi)
    (vsmfOk : Bool)
    (h : (pduEstHrVsmfApply hResp qfis vsmfOk).alwaysOnGranted = true) :
    hResp.alwaysOnGranted = some true ∧ vsmfOk = true := by
  unfold pduEstHrVsmfApply at h
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, h.2⟩
  cases ha : hResp.alwaysOnGranted <;> simp_all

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
@[req "REQ-23502-4.3.2.2.1-115"]
theorem pduEst_n2_up_failure_rejects (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upPolicy : PduEstUpPolicy) (upf : PduEstUpfState) (udm : PduEstUdmState)
    (h : ran.upSetupFailed = true) :
    (pduEstSmfHandleN2Response ctx ran upPolicy upf udm).1.released = true ∧
    (pduEstSmfHandleN2Response ctx ran upPolicy upf udm).2.2.2 =
      some { n1 := .reject .upResourceSetupFailed } := by
  simp [pduEstSmfHandleN2Response, pduEstSmfUpdateSmContextReject, h,
    pduEstSmfCleanupOnFailure]

/-- Rejected QFIs returned by the (R)AN are removed from the SMF context's QoS profiles. -/
@[req "REQ-23502-4.3.2.2.1-114"]
theorem pduEst_rejected_qfis_released (ctx : PduEstSmContext) (ran : PduEstRanResponse)
    (upPolicy : PduEstUpPolicy) (upf : PduEstUpfState) (udm : PduEstUdmState)
    (h1 : ran.upSetupFailed = false)
    (h2 : (ran.upEnforcementNotFulfilled && upPolicy == .required) = false)
    (qp : PduEstQosProfile)
    (hm : qp ∈ (pduEstSmfHandleN2Response ctx ran upPolicy upf udm).1.qosProfiles) :
    qp.qfi ∉ ran.rejectedQfis := by
  simp only [pduEstSmfHandleN2Response, pduEstSmfUpdateSmContextReject, h1, h2,
    Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hm
  simpa using hm.2

/-- Active MICO mode is deactivated at the UE upon an Emergency Request. -/
theorem pduEst_mico_deactivated_on_emergency (ue : PduEstUeContext) :
    (pduEstUeDeactivateMico ue .emergencyRequest).micoActive = false := by
  unfold pduEstUeDeactivateMico
  cases h : ue.micoActive <;> simp [h]

/-- Active MICO mode is deactivated at the AMF upon an Emergency Request. -/
theorem pduEst_amf_mico_deactivated_on_emergency (amf : PduEstAmfContext) :
    (pduEstAmfDeactivateMico amf .emergencyRequest).micoActive = false := by
  unfold pduEstAmfDeactivateMico
  cases h : amf.micoActive <;> simp [h]

/-- Clause 4.3.2.1: a Multi-Access PDU session requires an ATSSS-capable UE. -/
theorem pduEst_multi_access_requires_atsss (atsss : Bool) (t g : Bool)
    (h : pduEstAccessModeAllowed atsss (.multiAccess t g) = true) :
    atsss = true := by
  simpa [pduEstAccessModeAllowed] using h

/-- Clause 4.3.2.1: a Device Trigger initiates a network-triggered procedure only for an
installed application. -/
theorem pduEst_trigger_ue_installed_app (trigger : PduEstDeviceTrigger)
    (apps : List String) (kind : PduEstProcedureKind) (app : String)
    (h : pduEstTriggerUe trigger apps = some (kind, app)) :
    kind = .networkTriggered ∧ app = trigger.targetAppId ∧ trigger.targetAppId ∈ apps := by
  unfold pduEstTriggerUe at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, rfl, List.contains_iff_mem.mp hc⟩
  · cases h

/-- Clause 4.3.2.2.1: UE integrity protection max data rate is independent of access type. -/
theorem pduEst_ue_integrity_rate_access_indep (ue : PduEstUeContext) (a1 a2 : Access) :
    pduEstUeIntegrityRate ue a1 = pduEstUeIntegrityRate ue a2 := rfl

/-- Clause 4.3.2.2.1: Header Compression Configuration is omitted for Unstructured sessions. -/
theorem pduEst_ue_header_comp_unstructured_none (ue : PduEstUeContext)
    (hcCfg : Option PduEstHeaderCompCfg) :
    pduEstUeHeaderComp ue .unstructured hcCfg = none := by
  simp [pduEstUeHeaderComp]

/-- Clause 4.3.2.2.1: an authenticated emergency session is stored in the UDM when operator
configuration enables emergency registration. -/
theorem pduEst_udm_stores_emergency_session (udm : PduEstUdmState)
    (supi : PduEstSupi) (pduId : PduEstPduId) (smfId : PduEstNfId) (dnn : PduEstDnn)
    (s : PduEstSNssai) :
    (pduEstUdmRegister udm supi pduId smfId dnn s true true false true).2 = true := by
  simp [pduEstUdmRegister]

/-- Clause 4.3.2.2.2: H-SMF responds with always-on granted only when requested or forced. -/
theorem pduEst_hr_hsmf_always_on_none_when_unrequested (ok : Bool) :
    pduEstHrHsmfAlwaysOn false ok false = none := rfl

/-- Clause 4.3.2.2.3.2: locally configured SMF skips NRF discovery candidates. -/
theorem pduEst_discover_local_skips_nrf (smf : PduEstNfId) (nssf : Option PduEstNssfResp)
    (cands : List PduEstNfId) :
    pduEstDiscoverSmfLocalOrLbo { localSmf := some smf, nssfResult := nssf, nrfCandidates := cands } =
      [smf] := rfl

/-- Clause 4.3.2.2.3.3: hNRF resolves directly when candidate H-SMF profiles are non-empty. -/
theorem pduEst_hnrf_resolve_direct_when_nonempty (hd : PduEstNfId) (tl : List PduEstNfId)
    (delegate : Option PduEstNfId) (delegated : List PduEstNfId) (nsiId : Option PduEstNsiId) :
    pduEstHNrfResolve (hd :: tl) delegate delegated nsiId = .direct (hd :: tl) nsiId := rfl

/-- Clause 4.3.2.2.4: when same-SMF selection is required, an existing SMF for the same
DNN and S-NSSAI is reused. -/
theorem pduEst_select_smf_reuses_existing_when_required (smf : PduEstNfId)
    (cands : List PduEstNfId) :
    pduEstSelectSmf true (some smf) cands = some smf := rfl

end FiveGLean.TS23502
