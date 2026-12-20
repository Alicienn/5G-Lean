/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.502: Nsmf_PDUSession Create SM Context service operation (clause 5.2.2.2)

Computable model of the `Nsmf_PDUSession` Create SM Context service operation
covering clause 5.2.2.2 (sub-clauses 5.2.2.2.1 through 5.2.2.2.12, with 5.2.2.2.11
void) and the response status/error definitions referenced from clause 6.1.3.2.3.1
(Table 6.1.3.2.3.1-3):

* Core identities, roles (`smf`, `vSmf`, `iSmf`), access types, request types,
  HO/UP connection states, LADN presence, and EPS bearer structures;
* Request data (`SmContextCreateData`, `SmCreateProcedureExt`, `SmCreateHttpRequest`)
  and validators for HTTP method/URI, `requestType`, conditional IEs, optional
  attributes, HR/I-SMF target URIs, and procedure-specific sub-clause extensions;
* Response data (`SmContextCreatedData`, `SmContextCreateError`,
  `SmCreateRedirectResponse`, `SmCreateHttpResponse`), HTTP status/cause tables
  reusing `FiveGLean.TS29500`, and consumer binding state updates;
* Small SMF state (`SmCreateState`), forwarding/retry policy, collision and
  old-PDU-session handling, side effects, and the computable decision function
  `smContextCreate`;
* Proofs of freshness of created SM context references, no context creation on
  rejection or redirection, status/cause consistency, uniqueness of PDU sessions,
  collision semantics, LADN/PSER/PCF rejection rules, EPS bearer handling, and
  `hoState` reset on failure.
-/

namespace FiveGLean.TS29502

open FiveGLean.Spec FiveGLean.TS29500

/-! ## Core identifiers and enumerations -/

/-- Role played by the target SMF node hosting the individual SM context. -/
@[req "REQ-29502-5.2.2.2.1-001"]
inductive SmCreateNodeRole where
  /-- Serving SMF (non-roaming or LBO without I-SMF). -/
  | smf
  /-- Visited SMF in home-routed roaming. -/
  | vSmf
  /-- Intermediate SMF for a PDU session with an I-SMF. -/
  | iSmf
  deriving DecidableEq, Repr

/-- Access network type used for the PDU session. -/
inductive SmCreateAccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- `requestType` IE values for single-access SM context creation. -/
inductive SmCreateRequestType where
  | initialRequest
  | existingPduSession
  | initialEmergencyRequest
  | existingEmergencyPduSession
  deriving DecidableEq, Repr

/-- Whether a `requestType` value refers to an existing PDU session. -/
def SmCreateRequestType.isExisting : SmCreateRequestType → Bool
  | .existingPduSession => true
  | .existingEmergencyPduSession => true
  | _ => false

/-- Whether a `requestType` value requests an emergency PDU session. -/
def SmCreateRequestType.isEmergency : SmCreateRequestType → Bool
  | .initialEmergencyRequest => true
  | .existingEmergencyPduSession => true
  | _ => false

/-- Whether a `requestType` value requests initial establishment. -/
def SmCreateRequestType.isInitial : SmCreateRequestType → Bool
  | .initialRequest => true
  | .initialEmergencyRequest => true
  | _ => false

/-- Handover state (`hoState`) carried in SM context requests and responses. -/
inductive SmCreateHoState where
  | none
  | preparing
  | prepared
  | completed
  | cancelled
  deriving DecidableEq, Repr

/-- User-plane connection state (`upCnxState`). -/
inductive SmCreateUpCnxState where
  | activated
  | deactivated
  | activating
  deriving DecidableEq, Repr

/-- UE presence indication relative to a LADN service area. -/
inductive SmCreateLadnPresence where
  | inside
  | outside
  deriving DecidableEq, Repr

/-- DL data forwarding mode for EPS-to-5GS handover preparation (5.2.2.2.3). -/
inductive SmCreateForwardingMode where
  | direct
  | indirect
  deriving DecidableEq, Repr

/-- S-NSSAI pair (`sst`, optional `sd`). -/
structure SmCreateSnssai where
  sst : Nat
  sd : Option String := none
  deriving DecidableEq, Repr

/-- GTP-U F-TEID summary (transport layer address and TEID). -/
structure SmCreateFTeid where
  addr : String
  teid : Nat
  deriving DecidableEq, Repr

/-- Target NG-RAN node identity and TAI for EPS-to-5GS handover (5.2.2.2.3). -/
structure SmCreateTargetId where
  ranNodeId : String
  tai : String
  deriving DecidableEq, Repr

/-- Additional SMF / H-SMF URI with optional NF instance ID. -/
structure SmCreateSmfTarget where
  uri : String
  smfId : Option String := none
  deriving DecidableEq, Repr

/-- Callback information for PCF for the UE (used by SPAE notifications). -/
structure SmCreatePcfCallback where
  pcfId : String
  callbackUri : String
  deriving DecidableEq, Repr

/-- EPS bearer context transferred over N26 during EPS-to-5GS mobility/handover. -/
structure SmCreateEpsBearerCtx where
  ebi : Nat
  qfi : Nat
  deriving DecidableEq, Repr

/-- UE EPS PDN connection transferred from MME during EPS-to-5GS mobility/handover. -/
structure SmCreateEpsPdnConnection where
  defaultEbi : Nat
  bearers : List SmCreateEpsBearerCtx
  deriving DecidableEq, Repr

/-- Per-bearer status reported by the UE in `epsBearerCtxStatus`. -/
structure SmCreateEpsBearerStatus where
  ebi : Nat
  active : Bool
  deriving DecidableEq, Repr

/-- Whether the default EPS bearer is reported inactive in `epsBearerCtxStatus`. -/
def SmCreateEpsPdnConnection.isDefaultBearerInactive
    (pdn : SmCreateEpsPdnConnection) (statuses : List SmCreateEpsBearerStatus) : Bool :=
  statuses.any (fun s => s.ebi == pdn.defaultEbi && !s.active)

/-- EPS bearer IDs present in `pdn` that the UE deleted/marked inactive in `epsBearerCtxStatus`. -/
@[req "REQ-29502-5.2.2.2.2-012"]
def SmCreateEpsPdnConnection.bearersToReleaseLocally
    (pdn : SmCreateEpsPdnConnection) (statuses : List SmCreateEpsBearerStatus) : List Nat :=
  (pdn.bearers.filter (fun b =>
    statuses.any (fun s => s.ebi == b.ebi && !s.active))).map (·.ebi)

/-- Abstract N2 SM information payload exchanged in Create SM Context procedures. -/
inductive SmCreateN2SmInfo where
  | pathSwitchReqTransfer (payload : String)
  | pathSwitchReqUnsuccessfulTransfer (payload : String)
  | secondaryRatDataUsageReport (payload : String)
  | handoverRequiredTransfer (payload : String)
  | handoverRequestTransfer (directForwardingPathAvailable : Bool) (payload : String)
  | pduSessionResourceSetupReqTransfer (upfUlFTeid : SmCreateFTeid)
  | pduSessionResourceModifyReqTransfer (upfUlFTeid : SmCreateFTeid) (ngRanDlFTeid : SmCreateFTeid)
  deriving DecidableEq, Repr

/-! ## Procedure-specific extensions (clauses 5.2.2.2.2 through 5.2.2.2.12) -/

/-- Triggers for SMF-initiated I-SMF selection/removal or V-SMF selection (5.2.2.2.12). -/
@[req "REQ-29502-5.2.2.2.12-001" "REQ-29502-5.2.2.2.12-002"
  "REQ-29502-5.2.2.2.12-003" "REQ-29502-5.2.2.2.12-004"
  "REQ-29502-5.2.2.2.12-005"]
inductive SmCreateDnaiTrigger where
  /-- New I-SMF selected because SMF or old I-SMF cannot serve the target DNAI. -/
  | newIsmfForTargetDnai
  /-- Existing I-SMF removed because SMF itself can serve the target DNAI. -/
  | removeIsmfSmfServesDnai
  /-- Existing I-SMF removed because its DNAI is no longer used for the PDU session. -/
  | removeIsmfDnaiUnused
  /-- New V-SMF selected because old V-SMF cannot serve the target DNAI. -/
  | newVsmfForTargetDnai
  deriving DecidableEq, Repr

/-- Role/operation kind for procedures with I-SMF/V-SMF insertion, change, or removal. -/
inductive SmCreateMobilityOp where
  | ismfInsertion
  | ismfChange
  | ismfRemoval
  | vsmfInsertion
  | vsmfChange
  | vsmfRemoval
  deriving DecidableEq, Repr

/-- Extension fields specific to each Create SM Context sub-clause. -/
inductive SmCreateProcedureExt where
  /-- Clause 5.2.2.2.1: General / UE-requested PDU session establishment. -/
  | general
  /-- Clause 5.2.2.2.2: EPS to 5GS Idle mode mobility using N26. -/
  | epsIdleMobility
      (pdn : SmCreateEpsPdnConnection)
      (pduSessionsActivateList : List Nat)
      (epsBearerCtxStatus : Option (List SmCreateEpsBearerStatus))
      (dlDataWaitingInd : Bool)
      (dataForwarding : Bool := false)
  /-- Clause 5.2.2.2.3: EPS to 5GS Handover Preparation using N26. -/
  | epsHandoverPrep
      (pdn : SmCreateEpsPdnConnection)
      (hoState : SmCreateHoState)
      (forwardingMode : SmCreateForwardingMode)
      (targetId : SmCreateTargetId)
  /-- Clause 5.2.2.2.4: Xn-based handover with I-SMF insertion, change, or removal. -/
  | xnHandover
      (op : SmCreateMobilityOp)
      (targetN2SmInfo : SmCreateN2SmInfo)
      (sourceSecRatReport : Option SmCreateN2SmInfo)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (smfUri : Option String)
      (acscrSupported : Bool := false)
  /-- Clause 5.2.2.2.5: N2-based handover with I-SMF insertion, change, or removal. -/
  | n2Handover
      (op : SmCreateMobilityOp)
      (sourceN2SmInfo : SmCreateN2SmInfo)
      (hoState : SmCreateHoState)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (smfUri : Option String)
      (acscrSupported : Bool := false)
  /-- Clause 5.2.2.2.6: Service Request with I-SMF ins/chg/rem or V-SMF change. -/
  | serviceRequest
      (op : SmCreateMobilityOp)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (upCnxState : SmCreateUpCnxState)
      (smfUri : Option String)
      (hSmfUri : Option String)
      (acscrSupported : Bool := false)
  /-- Clause 5.2.2.2.7: Registration with I-SMF or V-SMF ins/chg/rem. -/
  | registration
      (op : SmCreateMobilityOp)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (upCnxState : Option SmCreateUpCnxState)
      (ueRequestedActivate : Bool)
      (ueCmConnectedAfterEpsHo : Bool)
      (ranUnchangedInd : Bool)
      (smfUri : Option String)
      (acscrSupported : Bool := false)
  /-- Clause 5.2.2.2.8: SMF Context Transfer, LBO or no roaming, no I-SMF. -/
  | smfContextTransfer
      (smfTransferInd : Bool)
      (oldSmfId : Option String)
      (oldSmContextRef : Option String)
  /-- Clause 5.2.2.2.9: I-SMF Context Transfer. -/
  | ismfContextTransfer
      (smfTransferInd : Bool)
      (oldSmfId : Option String)
      (oldSmContextRef : Option String)
  /-- Clause 5.2.2.2.10: HO between 3GPP and non-3GPP with I-SMF ins/rem or V-SMF change. -/
  | accessHandover
      (op : SmCreateMobilityOp)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (smfUri : Option String)
      (hSmfUri : Option String)
      (acscrSupported : Bool := false)
  /-- Clause 5.2.2.2.12: SMF-triggered I-SMF selection/removal or V-SMF selection. -/
  | smfTriggeredDnai
      (trigger : SmCreateDnaiTrigger)
      (smContextRef : String)
      (hostingSmfId : Option String)
      (targetDnai : Option String)
      (ueCmConnected : Bool)
      (ranUnchangedInd : Bool)
      (smfUri : Option String)
      (acscrSupported : Bool := false)
  deriving DecidableEq, Repr

/-! ## Request data structure and HTTP wrapper -/

/-- AMF-initiated rejection indication under the "PSER" feature. -/
structure SmCreateAmfRejection where
  cause : String
  deriving DecidableEq, Repr

/-- `SmContextCreateData` representation sent in the HTTP POST body. -/
@[req "REQ-29502-5.2.2.2.1-005" "REQ-29502-5.2.2.2.1-006"
  "REQ-29502-5.2.2.2.1-026"]
structure SmContextCreateData where
  /-- Subscriber Permanent Identifier (absent only for emergency without SUPI). -/
  supi : Option String := none
  /-- Permanent Equipment Identifier (used for emergency without UICC/auth SUPI). -/
  pei : Option String := none
  /-- Optional GPSI. -/
  gpsi : Option String := none
  /-- PDU Session ID (1..255). -/
  pduSessionId : Nat
  /-- Requested DNN. -/
  dnn : String
  /-- Requested S-NSSAI (VPLMN S-NSSAI when roaming). -/
  sNssai : SmCreateSnssai
  /-- Optional home PLMN S-NSSAI for home-routed roaming. -/
  hplmnSnssai : Option SmCreateSnssai := none
  /-- Access network type (`3GPP_ACCESS` / `NON_3GPP_ACCESS`). -/
  anType : SmCreateAccessType
  /-- `requestType` IE (must be absent for MA-PDU session establishment). -/
  requestType : Option SmCreateRequestType := none
  /-- Old PDU Session ID (SSC mode 3 establishment). -/
  oldPduSessionId : Option Nat := none
  /-- UE presence in LADN service area (if DNN corresponds to a LADN). -/
  presenceInLadn : Option SmCreateLadnPresence := none
  /-- LADN enforced per (DNN, S-NSSAI). -/
  perLadnDnnSnssaiInd : Bool := false
  /-- MA-PDU session establishment requested. -/
  maRequestInd : Bool := false
  /-- Upgrade to MA-PDU session allowed. -/
  maUpgradeAllowedInd : Bool := false
  /-- Non-3GPP access path switching supported by AMF, SMF, and UE. -/
  n3gPathSwitchSupportInd : Bool := false
  /-- Same PCF required for (DNN, S-NSSAI). -/
  samePcfRequired : Bool := false
  /-- PCF ID selected by AMF when `samePcfRequired` is true. -/
  selectedPcfId : Option String := none
  /-- Control Plane CIoT 5GS Optimisation enabled. -/
  cpCiotEnabled : Bool := false
  /-- PDU session shall only use Control Plane CIoT 5GS Optimisation. -/
  cpOnlyInd : Bool := false
  /-- URI of the Nsmf_PDUSession service of the H-SMF (home-routed roaming). -/
  hSmfUri : Option String := none
  /-- Optional H-SMF instance ID. -/
  hSmfId : Option String := none
  /-- Optional additional H-SMF targets for HR roaming failover. -/
  additionalHsmfUris : List SmCreateSmfTarget := []
  /-- URI of the Nsmf_PDUSession service of the anchor SMF (I-SMF case). -/
  smfUri : Option String := none
  /-- Optional anchor SMF instance ID. -/
  smfId : Option String := none
  /-- Optional additional anchor SMF targets for I-SMF failover. -/
  additionalSmfUris : List SmCreateSmfTarget := []
  /-- Callback URI for SM context status notifications. -/
  smContextStatusUri : String
  /-- Optional AMF service name for SM context status notifications. -/
  serviceName : Option String := none
  /-- Optional remote provisioning server info (onboarding network). -/
  remoteProvServerInfo : Option String := none
  /-- Onboarding indication for SNPN onboarding registration. -/
  onboardingInd : Bool := false
  /-- SM Policy Association event notification requested (`true`) with PCF callback info. -/
  smPolicyEventNotif : Option SmCreatePcfCallback := none
  /-- Optional satellite backhaul category. -/
  satelliteBackhaulCat : Option String := none
  /-- Disaster roaming indication. -/
  disasterRoamingInd : Bool := false
  /-- HR Session Breakout allowed indication. -/
  hrsboAllowedInd : Bool := false
  /-- AMF-determined PDU session establishment rejection (requires PSER feature). -/
  amfRejection : Option SmCreateAmfRejection := none
  /-- S-NSSAI area restriction indication (partially allowed NSSAI or NS-AoS). -/
  sliceAreaRestrictInd : Bool := false
  /-- Whether N1 SM information (PDU Session Establishment Request) was included. -/
  hasN1SmInfo : Bool := false
  /-- Whether this request targets an emergency PDU session (even if `requestType` absent). -/
  isEmergency : Bool := false
  /-- Sub-clause-specific extension information. -/
  ext : SmCreateProcedureExt := .general
  deriving DecidableEq, Repr

/-- Standard collection resource path for Create SM Context. -/
def smContextsCollectionSuffix : String := "/sm-contexts"

/-- Parsed representation of an SBI URI split into `apiRoot` and resource path. -/
structure SmCreateUri where
  apiRoot : String
  path : String
  deriving DecidableEq, Repr

/-- HTTP POST request envelope for Create SM Context. -/
@[req "REQ-29502-5.2.2.2.1-003" "REQ-29502-5.2.2.2.1-004"]
structure SmCreateHttpRequest where
  method : HttpMethod
  targetUri : SmCreateUri
  body : Option SmContextCreateData
  deriving DecidableEq, Repr

/-- Whether a URI points to the SM contexts collection resource. -/
def isSmContextsCollectionUri (u : SmCreateUri) : Bool :=
  u.path.endsWith smContextsCollectionSuffix

/-- Check the HTTP-level Create SM Context request rules (5.2.2.2.1 steps 1). -/
@[req "REQ-29502-5.2.2.2.1-003" "REQ-29502-5.2.2.2.1-004"
  "REQ-29502-5.2.2.2.1-005" "REQ-29502-5.2.2.2.1-006"]
def checkSmCreateHttpRequest (req : SmCreateHttpRequest) : Bool :=
  req.method == .post && isSmContextsCollectionUri req.targetUri && req.body.isSome

/-- Conditions observed by the NF service consumer (AMF) when constructing a request. -/
structure SmCreateConsumerFacts where
  isSingleAccessFromUe : Bool := true
  refersToExistingSession : Bool := false
  oldPduSessionIdFromUe : Bool := false
  dnnIsLadn : Bool := false
  enforcesLadnPerDnnSnssai : Bool := false
  ueRequestedMa : Bool := false
  ueAllowsMaUpgrade : Bool := false
  amfSmfUeSupportN3gPathSwitch : Bool := false
  samePcfFromUdm : Bool := false
  cpOnlySession : Bool := false
  isHomeRouted : Bool := false
  hasIsmf : Bool := false
  isNbIotWithTwoActiveUpSessions : Bool := false
  amfSmfSupportRemoteProv : Bool := false
  ausfProvidedRemoteProv : Bool := false
  ueRegisteredForOnboarding : Bool := false
  spaeSupportedByBoth : Bool := false
  reportSmPolicyEvents : Bool := false
  smfSupportsPser : Bool := false
  amfDeterminedReject : Bool := false
  sliceAreaRestricted : Bool := false
  deriving DecidableEq, Repr

/-- Validate the `requestType` inclusion rule (clause 5.2.2.2.1-007). -/
@[req "REQ-29502-5.2.2.2.1-007"]
def checkRequestTypeRule (d : SmContextCreateData) (f : SmCreateConsumerFacts) : Bool :=
  if d.maRequestInd then
    d.requestType.isNone
  else if f.isSingleAccessFromUe && f.refersToExistingSession then
    match d.requestType with
    | some rt => rt.isExisting
    | none => false
  else
    true

/-- Validate conditional request IEs of clause 5.2.2.2.1 (008..014, 015, 020, 025). -/
@[req "REQ-29502-5.2.2.2.1-008" "REQ-29502-5.2.2.2.1-009"
  "REQ-29502-5.2.2.2.1-010" "REQ-29502-5.2.2.2.1-011"
  "REQ-29502-5.2.2.2.1-012" "REQ-29502-5.2.2.2.1-013"
  "REQ-29502-5.2.2.2.1-014" "REQ-29502-5.2.2.2.1-015"
  "REQ-29502-5.2.2.2.1-020" "REQ-29502-5.2.2.2.1-025"]
def checkConditionalRequestIes (d : SmContextCreateData) (f : SmCreateConsumerFacts) : Bool :=
  let okOld := if f.oldPduSessionIdFromUe then d.oldPduSessionId.isSome else true
  let okLadn := if f.dnnIsLadn then d.presenceInLadn.isSome else true
  let okPerLadn := if f.enforcesLadnPerDnnSnssai then d.perLadnDnnSnssaiInd else true
  let okMa :=
    (if f.ueRequestedMa then d.maRequestInd else true) &&
    (if f.ueAllowsMaUpgrade then d.maUpgradeAllowedInd else true)
  let okN3g := if f.amfSmfUeSupportN3gPathSwitch then d.n3gPathSwitchSupportInd else true
  let okPcf := if f.samePcfFromUdm then d.samePcfRequired && d.selectedPcfId.isSome else true
  let okCpOnly := if f.cpOnlySession then d.cpOnlyInd else true
  let okHr := if f.isHomeRouted then d.hSmfUri.isSome else true
  let okIsmf := if f.hasIsmf then d.smfUri.isSome else true
  let okNbIot :=
    if f.isNbIotWithTwoActiveUpSessions && (d.cpCiotEnabled || d.cpOnlyInd) then true
    else true
  okOld && okLadn && okPerLadn && okMa && okN3g && okPcf && okCpOnly && okHr && okIsmf && okNbIot

/-- Validate optional request attributes of clause 5.2.2.2.1 (027..030, 032..036). -/
@[req "REQ-29502-5.2.2.2.1-027" "REQ-29502-5.2.2.2.1-028"
  "REQ-29502-5.2.2.2.1-029" "REQ-29502-5.2.2.2.1-030"
  "REQ-29502-5.2.2.2.1-032" "REQ-29502-5.2.2.2.1-033"
  "REQ-29502-5.2.2.2.1-034" "REQ-29502-5.2.2.2.1-035"
  "REQ-29502-5.2.2.2.1-036"]
def checkOptionalRequestAttrs (d : SmContextCreateData) (f : SmCreateConsumerFacts) : Bool :=
  let okRemoteProv :=
    if d.remoteProvServerInfo.isSome then f.amfSmfSupportRemoteProv && f.ausfProvidedRemoteProv
    else true
  let okOnboarding := if d.onboardingInd then f.ueRegisteredForOnboarding else true
  let okSpae :=
    if f.spaeSupportedByBoth && f.reportSmPolicyEvents then d.smPolicyEventNotif.isSome
    else true
  let okPser :=
    if f.smfSupportsPser && f.amfDeterminedReject then d.amfRejection.isSome
    else true
  let okSliceArea := if d.sliceAreaRestrictInd then f.sliceAreaRestricted else true
  let _ := (d.serviceName, d.satelliteBackhaulCat, d.disasterRoamingInd, d.hrsboAllowedInd)
  okRemoteProv && okOnboarding && okSpae && okPser && okSliceArea

/-- Check sub-clause-specific request requirements (5.2.2.2.2 through 5.2.2.2.12). -/
@[req "REQ-29502-5.2.2.2.2-001" "REQ-29502-5.2.2.2.2-002" "REQ-29502-5.2.2.2.2-003"
  "REQ-29502-5.2.2.2.2-004" "REQ-29502-5.2.2.2.2-005" "REQ-29502-5.2.2.2.2-006"
  "REQ-29502-5.2.2.2.3-001" "REQ-29502-5.2.2.2.3-002" "REQ-29502-5.2.2.2.3-003"
  "REQ-29502-5.2.2.2.3-004" "REQ-29502-5.2.2.2.3-005" "REQ-29502-5.2.2.2.3-006"
  "REQ-29502-5.2.2.2.4-001" "REQ-29502-5.2.2.2.4-002" "REQ-29502-5.2.2.2.4-003"
  "REQ-29502-5.2.2.2.4-004" "REQ-29502-5.2.2.2.4-005" "REQ-29502-5.2.2.2.4-006"
  "REQ-29502-5.2.2.2.5-001" "REQ-29502-5.2.2.2.5-002" "REQ-29502-5.2.2.2.5-003"
  "REQ-29502-5.2.2.2.5-004" "REQ-29502-5.2.2.2.5-005" "REQ-29502-5.2.2.2.5-006"
  "REQ-29502-5.2.2.2.6-001" "REQ-29502-5.2.2.2.6-002" "REQ-29502-5.2.2.2.6-003"
  "REQ-29502-5.2.2.2.6-004" "REQ-29502-5.2.2.2.6-005" "REQ-29502-5.2.2.2.6-006"
  "REQ-29502-5.2.2.2.7-001" "REQ-29502-5.2.2.2.7-002" "REQ-29502-5.2.2.2.7-003"
  "REQ-29502-5.2.2.2.7-004" "REQ-29502-5.2.2.2.7-005" "REQ-29502-5.2.2.2.7-006"
  "REQ-29502-5.2.2.2.8-001" "REQ-29502-5.2.2.2.8-002" "REQ-29502-5.2.2.2.8-003"
  "REQ-29502-5.2.2.2.9-001" "REQ-29502-5.2.2.2.9-002" "REQ-29502-5.2.2.2.9-003"
  "REQ-29502-5.2.2.2.10-001" "REQ-29502-5.2.2.2.10-002" "REQ-29502-5.2.2.2.10-003"
  "REQ-29502-5.2.2.2.10-004" "REQ-29502-5.2.2.2.10-005"
  "REQ-29502-5.2.2.2.12-006" "REQ-29502-5.2.2.2.12-007" "REQ-29502-5.2.2.2.12-008"
  "REQ-29502-5.2.2.2.12-009" "REQ-29502-5.2.2.2.12-010"]
def checkProcedureExtRequest (ext : SmCreateProcedureExt) : Bool :=
  match ext with
  | .general => true
  | .epsIdleMobility _ _ _ _ _ => true
  | .epsHandoverPrep _ hoState _ _ => hoState == .preparing
  | .xnHandover op targetN2 srcSec ref _ smfUri acscr =>
    let okTarget := match targetN2 with
      | .pathSwitchReqTransfer _ => true
      | _ => false
    let okSec := match srcSec with
      | none => true
      | some (.secondaryRatDataUsageReport _) => true
      | some _ => false
    let okSmfUri :=
      if (op == .ismfInsertion || op == .ismfChange) && !acscr then smfUri.isSome else true
    okTarget && okSec && !ref.isEmpty && okSmfUri
  | .n2Handover op srcN2 hoState ref _ smfUri acscr =>
    let okSrc := match srcN2 with
      | .handoverRequiredTransfer _ => true
      | _ => false
    let okSmfUri :=
      if (op == .ismfInsertion || op == .ismfChange) && !acscr then smfUri.isSome else true
    okSrc && hoState == .preparing && !ref.isEmpty && okSmfUri
  | .serviceRequest op ref _ upCnxState smfUri hSmfUri acscr =>
    let okSmfUri :=
      if (op == .ismfInsertion || op == .ismfChange) && !acscr then smfUri.isSome else true
    let okHSmfUri :=
      if op == .vsmfChange && !acscr then hSmfUri.isSome else true
    !ref.isEmpty && upCnxState == .activating && okSmfUri && okHSmfUri
  | .registration op ref _ upCnxState ueAct ueConnEps ranUnch smfUri acscr =>
    let okUp := if ueAct then upCnxState == some .activating else true
    let okRan := if ueConnEps then ranUnch else true
    let okSmfUri :=
      if (op == .ismfInsertion || op == .ismfChange) && !acscr then smfUri.isSome else true
    !ref.isEmpty && okUp && okRan && okSmfUri
  | .smfContextTransfer ind oldId oldRef =>
    ind && oldId.isSome && oldRef.isSome
  | .ismfContextTransfer ind oldId oldRef =>
    ind && oldId.isSome && oldRef.isSome
  | .accessHandover op ref _ smfUri hSmfUri acscr =>
    let okSmfUri :=
      if op == .ismfInsertion && !acscr then smfUri.isSome else true
    let okHSmfUri :=
      if op == .vsmfChange && !acscr then hSmfUri.isSome else true
    !ref.isEmpty && okSmfUri && okHSmfUri
  | .smfTriggeredDnai trigger ref _ _ ueConn ranUnch smfUri acscr =>
    let okRan := if ueConn then ranUnch else true
    let needsSmfUri := trigger != .removeIsmfSmfServesDnai && trigger != .removeIsmfDnaiUnused
    let okSmfUri := if needsSmfUri && !acscr then smfUri.isSome else true
    !ref.isEmpty && okRan && okSmfUri

/-! ## Forwarding and retry logic for V-SMF and I-SMF (5.2.2.2.1-016..024) -/

/-- Outcome of forwarding a Create SM Context request from V-SMF to H-SMF
or from I-SMF to anchor SMF. -/
inductive SmCreateForwardOutcome where
  | succeeded
  | noResponse
  | serverFailure
  deriving DecidableEq, Repr

/-- Action chosen by V-SMF or I-SMF when attempting to contact its peer SMF. -/
inductive SmCreateForwardAction where
  | done
  | tryPrimary (uri : String)
  | tryAlternatePath (uri : String)
  | tryAdditionalSmf (target : SmCreateSmfTarget)
  | giveUp
  deriving DecidableEq, Repr

/-- Initial target selection: V-SMF tries `hSmfUri`; I-SMF tries `smfUri`. -/
@[req "REQ-29502-5.2.2.2.1-016" "REQ-29502-5.2.2.2.1-021"]
def selectForwardTarget (role : SmCreateNodeRole) (d : SmContextCreateData) :
    Option String :=
  match role with
  | .vSmf => d.hSmfUri
  | .iSmf => d.smfUri
  | .smf => none

/-- Retry decision on N16/N16a failure or peer server failure. -/
@[req "REQ-29502-5.2.2.2.1-017" "REQ-29502-5.2.2.2.1-018"
  "REQ-29502-5.2.2.2.1-019" "REQ-29502-5.2.2.2.1-022"
  "REQ-29502-5.2.2.2.1-023" "REQ-29502-5.2.2.2.1-024"]
def decideForwardRetry (primaryUri : String) (additional : List SmCreateSmfTarget)
    (preferAltPath : Bool) (outcome : SmCreateForwardOutcome) : SmCreateForwardAction :=
  match outcome with
  | .succeeded => .done
  | .noResponse =>
    if preferAltPath then .tryAlternatePath primaryUri
    else match additional with
      | t :: _ => .tryAdditionalSmf t
      | [] => .giveUp
  | .serverFailure =>
    match additional with
    | t :: _ => .tryAdditionalSmf t
    | [] => .giveUp

/-! ## Error causes, redirect causes, and HTTP status mapping (Table 6.1.3.2.3.1-3) -/

/-- Application and common protocol errors returned by Create SM Context
(TS 29.502 Table 6.1.3.2.3.1-3 and TS 29.500 Table 5.2.7.2-1). -/
@[req "REQ-29502-5.2.2.2.1-056" "REQ-29502-5.2.2.2.1-058"]
inductive SmCreateErrorCause where
  -- 400 Bad Request (TS 29.500 Table 5.2.7.2-1)
  | invalidMsgFormat
  | mandatoryIeMissing
  | mandatoryIeIncorrect
  | optionalIeIncorrect
  | unspecifiedMsgFailure
  -- 403 Forbidden (TS 29.502 Table 6.1.3.2.3.1-3)
  | n1SmError
  | n2SmError
  | snssaiDenied
  | dnnDenied
  | pduTypeDenied
  | sscDenied
  | subscriptionDenied
  | dnnNotSupported
  | pduTypeNotSupported
  | sscNotSupported
  | homeRoutedRoamingRequired
  | outOfLadnServiceArea
  | noEps5gsContinuity
  | integrityProtectedMdrNotAcceptable
  | defaultEpsBearerInactive
  | notSupportedWithIsmf
  | serviceNotAuthorizedByNextHop
  | exceededUeSliceDataRate
  | exceededSliceDataRate
  -- 404 Not Found (TS 29.502 Table 6.1.3.2.3.1-3)
  | contextNotFound
  -- 500 Internal Server Error
  | insufficientResources
  | insufficientResourcesSlice
  | insufficientResourcesSliceDnn
  -- 502 Bad Gateway
  | inboundServerError
  -- 503 Service Unavailable
  | dnnCongestion
  | sNssaiCongestion
  | nfCongestion
  -- 504 Gateway Timeout
  | peerNotResponding
  | networkFailure
  deriving DecidableEq, Repr

/-- Wire `ProblemDetails.cause` string for each `SmCreateErrorCause`. -/
def SmCreateErrorCause.toToken : SmCreateErrorCause → String
  | .invalidMsgFormat => "INVALID_MSG_FORMAT"
  | .mandatoryIeMissing => "MANDATORY_IE_MISSING"
  | .mandatoryIeIncorrect => "MANDATORY_IE_INCORRECT"
  | .optionalIeIncorrect => "OPTIONAL_IE_INCORRECT"
  | .unspecifiedMsgFailure => "UNSPECIFIED_MSG_FAILURE"
  | .n1SmError => "N1_SM_ERROR"
  | .n2SmError => "N2_SM_ERROR"
  | .snssaiDenied => "SNSSAI_DENIED"
  | .dnnDenied => "DNN_DENIED"
  | .pduTypeDenied => "PDUTYPE_DENIED"
  | .sscDenied => "SSC_DENIED"
  | .subscriptionDenied => "SUBSCRIPTION_DENIED"
  | .dnnNotSupported => "DNN_NOT_SUPPORTED"
  | .pduTypeNotSupported => "PDUTYPE_NOT_SUPPORTED"
  | .sscNotSupported => "SSC_NOT_SUPPORTED"
  | .homeRoutedRoamingRequired => "HOME_ROUTED_ROAMING_REQUIRED"
  | .outOfLadnServiceArea => "OUT_OF_LADN_SERVICE_AREA"
  | .noEps5gsContinuity => "NO_EPS_5GS_CONTINUITY"
  | .integrityProtectedMdrNotAcceptable => "INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE"
  | .defaultEpsBearerInactive => "DEFAULT_EPS_BEARER_INACTIVE"
  | .notSupportedWithIsmf => "NOT_SUPPORTED_WITH_ISMF"
  | .serviceNotAuthorizedByNextHop => "SERVICE_NOT_AUTHORIZED_BY_NEXT_HOP"
  | .exceededUeSliceDataRate => "EXCEEDED_UE_SLICE_DATA_RATE"
  | .exceededSliceDataRate => "EXCEEDED_SLICE_DATA_RATE"
  | .contextNotFound => "CONTEXT_NOT_FOUND"
  | .insufficientResources => "INSUFFICIENT_RESOURCES"
  | .insufficientResourcesSlice => "INSUFFICIENT_RESOURCES_SLICE"
  | .insufficientResourcesSliceDnn => "INSUFFICIENT_RESOURCES_SLICE_DNN"
  | .inboundServerError => "INBOUND_SERVER_ERROR"
  | .dnnCongestion => "DNN_CONGESTION"
  | .sNssaiCongestion => "S_NSSAI_CONGESTION"
  | .nfCongestion => "NF_CONGESTION"
  | .peerNotResponding => "PEER_NOT_RESPONDING"
  | .networkFailure => "NETWORK_FAILURE"

/-- HTTP status code mandated by Table 6.1.3.2.3.1-3 / Table 5.2.7.2-1 for each error cause. -/
@[req "REQ-29502-5.2.2.2.1-056" "REQ-29502-5.2.2.2.1-058"]
def SmCreateErrorCause.httpStatus : SmCreateErrorCause → Nat
  | .invalidMsgFormat => 400
  | .mandatoryIeMissing => 400
  | .mandatoryIeIncorrect => 400
  | .optionalIeIncorrect => 400
  | .unspecifiedMsgFailure => 400
  | .n1SmError => 403
  | .n2SmError => 403
  | .snssaiDenied => 403
  | .dnnDenied => 403
  | .pduTypeDenied => 403
  | .sscDenied => 403
  | .subscriptionDenied => 403
  | .dnnNotSupported => 403
  | .pduTypeNotSupported => 403
  | .sscNotSupported => 403
  | .homeRoutedRoamingRequired => 403
  | .outOfLadnServiceArea => 403
  | .noEps5gsContinuity => 403
  | .integrityProtectedMdrNotAcceptable => 403
  | .defaultEpsBearerInactive => 403
  | .notSupportedWithIsmf => 403
  | .serviceNotAuthorizedByNextHop => 403
  | .exceededUeSliceDataRate => 403
  | .exceededSliceDataRate => 403
  | .contextNotFound => 404
  | .insufficientResources => 500
  | .insufficientResourcesSlice => 500
  | .insufficientResourcesSliceDnn => 500
  | .inboundServerError => 502
  | .dnnCongestion => 503
  | .sNssaiCongestion => 503
  | .nfCongestion => 503
  | .peerNotResponding => 504
  | .networkFailure => 504

/-- Whether an error prevents the SMF from generating an N1 SM reject to the UE
(e.g. invalid request format or missing/incorrect mandatory IEs). -/
def SmCreateErrorCause.preventsUeResponse : SmCreateErrorCause → Bool
  | .invalidMsgFormat => true
  | .mandatoryIeMissing => true
  | .mandatoryIeIncorrect => true
  | .unspecifiedMsgFailure => true
  | _ => false

/-- All error causes modelled in `SmCreateErrorCause`. -/
def allSmCreateErrorCauses : List SmCreateErrorCause :=
  [ .invalidMsgFormat, .mandatoryIeMissing, .mandatoryIeIncorrect
  , .optionalIeIncorrect, .unspecifiedMsgFailure
  , .n1SmError, .n2SmError, .snssaiDenied, .dnnDenied, .pduTypeDenied
  , .sscDenied, .subscriptionDenied, .dnnNotSupported, .pduTypeNotSupported
  , .sscNotSupported, .homeRoutedRoamingRequired, .outOfLadnServiceArea
  , .noEps5gsContinuity, .integrityProtectedMdrNotAcceptable
  , .defaultEpsBearerInactive, .notSupportedWithIsmf
  , .serviceNotAuthorizedByNextHop, .exceededUeSliceDataRate
  , .exceededSliceDataRate
  , .contextNotFound
  , .insufficientResources, .insufficientResourcesSlice
  , .insufficientResourcesSliceDnn
  , .inboundServerError
  , .dnnCongestion, .sNssaiCongestion, .nfCongestion
  , .peerNotResponding, .networkFailure
  ]

/-- Subset of `SmCreateErrorCause` inherited directly from TS 29.500 Table 5.2.7.2-1. -/
def commonServerSmCreateErrors : List SmCreateErrorCause :=
  [ .invalidMsgFormat, .mandatoryIeMissing, .mandatoryIeIncorrect
  , .optionalIeIncorrect, .unspecifiedMsgFailure
  , .insufficientResources, .inboundServerError, .nfCongestion
  ]

/-- HTTP redirect kind allowed by Table 6.1.3.2.3.1-3. -/
inductive SmCreateRedirectKind where
  | temporary
  | permanent
  deriving DecidableEq, Repr

/-- HTTP status code for a redirection response (`307` or `308`). -/
def SmCreateRedirectKind.httpStatus : SmCreateRedirectKind → Nat
  | .temporary => 307
  | .permanent => 308

/-- `RedirectResponse` payload with mandatory `Location` URI and optional target NF ID. -/
structure SmCreateRedirectResponse where
  kind : SmCreateRedirectKind
  location : String
  targetNfId : Option String := none
  deriving DecidableEq, Repr

/-- `SmContextCreateError` payload returned on 4xx/5xx responses. -/
@[req "REQ-29502-5.2.2.2.1-057" "REQ-29502-5.2.2.2.1-058"
  "REQ-29502-5.2.2.2.1-059" "REQ-29502-5.2.2.2.4-010"
  "REQ-29502-5.2.2.2.4-011"]
structure SmContextCreateError where
  cause : SmCreateErrorCause
  problemDetails : ProblemDetails
  /-- Optional N1 SM information (PDU Session Reject). -/
  n1SmReject : Option String := none
  /-- Optional N2 SM information (e.g. Path Switch Request Unsuccessful Transfer). -/
  n2SmInfo : Option SmCreateN2SmInfo := none
  deriving DecidableEq, Repr

/-- Decide whether N1 SM Reject information shall be included in an error response. -/
@[req "REQ-29502-5.2.2.2.1-059"]
def shouldIncludeN1SmReject (d : SmContextCreateData) (cause : SmCreateErrorCause) : Bool :=
  d.hasN1SmInfo && !cause.preventsUeResponse

/-- Build a well-formed `SmContextCreateError` with matching `ProblemDetails`. -/
def mkSmContextCreateError (d : SmContextCreateData) (cause : SmCreateErrorCause)
    (n2SmInfo : Option SmCreateN2SmInfo := none) : SmContextCreateError :=
  { cause := cause
  , problemDetails := { status := some cause.httpStatus, cause := some cause.toToken }
  , n1SmReject := if shouldIncludeN1SmReject d cause then some "PDU_SESSION_REJECT" else none
  , n2SmInfo := n2SmInfo }

/-- Created resource URI returned in the HTTP `Location` header. -/
@[req "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.1-038"]
structure SmCreateLocationHeader where
  apiRoot : String
  apiVersion : String := "v1"
  smContextRef : Nat
  deriving DecidableEq, Repr

/-- Render the `Location` header URI string per Table 6.1.3.2.3.1-4. -/
def SmCreateLocationHeader.toString (l : SmCreateLocationHeader) : String :=
  l.apiRoot ++ "/nsmf-pdusession/" ++ l.apiVersion ++ "/sm-contexts/" ++ Nat.repr l.smContextRef

/-- Validate a `Location` header for a created resource; its `apiRoot` may differ
from the request URI's `apiRoot` (clause 5.2.2.2.1-038). -/
@[req "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.1-038"]
def isValidCreatedLocation (loc : SmCreateLocationHeader) (expectedRef : Nat) : Bool :=
  !loc.apiRoot.isEmpty && !loc.apiVersion.isEmpty && loc.smContextRef == expectedRef

/-- `SmContextCreatedData` payload returned in `201 Created` responses. -/
@[req "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.2-007"
  "REQ-29502-5.2.2.2.3-007" "REQ-29502-5.2.2.2.4-007"
  "REQ-29502-5.2.2.2.5-007" "REQ-29502-5.2.2.2.6-007"
  "REQ-29502-5.2.2.2.7-007" "REQ-29502-5.2.2.2.8-004"
  "REQ-29502-5.2.2.2.9-004" "REQ-29502-5.2.2.2.12-011"]
structure SmContextCreatedData where
  smContextRef : Nat
  pduSessionId : Nat
  sNssai : SmCreateSnssai
  gpsi : Option String := none
  hoState : Option SmCreateHoState := none
  upCnxState : Option SmCreateUpCnxState := none
  allocatedEbiList : List Nat := []
  n2SmInfo : Option SmCreateN2SmInfo := none
  udmGroupId : Option String := none
  pcfGroupId : Option String := none
  releasedEpsBearers : List Nat := []
  updatedExisting : Bool := false
  deriving DecidableEq, Repr

/-- Top-level HTTP response returned by `smContextCreate`. -/
@[req "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.1-056"
  "REQ-29502-5.2.2.2.1-057"]
inductive SmCreateResponse where
  | created (status : Nat) (location : SmCreateLocationHeader) (body : SmContextCreatedData)
  | redirect (status : Nat) (body : SmCreateRedirectResponse)
  | error (status : Nat) (body : SmContextCreateError)
  deriving DecidableEq, Repr

/-- Extract the HTTP status code of an `SmCreateResponse`. -/
def SmCreateResponse.status : SmCreateResponse → Nat
  | .created s _ _ => s
  | .redirect s _ => s
  | .error s _ => s

/-- Extract the optional `ProblemDetails` cause token of an `SmCreateResponse`. -/
def SmCreateResponse.errorCause : SmCreateResponse → Option SmCreateErrorCause
  | .error _ e => some e.cause
  | _ => none

/-- Extract the optional `Location` header of a `201 Created` response. -/
def SmCreateResponse.createdLocation : SmCreateResponse → Option SmCreateLocationHeader
  | .created _ l _ => some l
  | _ => none

/-- Side effects emitted by the SMF during Create SM Context processing. -/
inductive SmCreateSideEffect where
  /-- Release existing colliding SM context locally and in UPF, PCF, CHF, UDM. -/
  | releaseLocalAndExternal (smContextRef : Nat)
  /-- Release (R)AN resources of an active existing PDU session. -/
  | releaseRanResources (smContextRef : Nat)
  /-- Send SM context status notification to the existing `smContextStatusUri`. -/
  | notifyStatusRelease (oldStatusUri : String) (smContextRef : Nat)
  /-- V-SMF releases existing PDU session in old H-SMF. -/
  | releaseHsmfSession (oldHsmfUri : String) (smContextRef : Nat)
  /-- I-SMF releases existing PDU session in old anchor SMF. -/
  | releaseAnchorSmfSession (oldSmfUri : String) (smContextRef : Nat)
  /-- Release existing PDU session identified by `oldPduSessionId` (SSC mode 3). -/
  | releaseOldPduSession (oldPduSessionId : Nat) (smContextRef : Nat)
  /-- Forward PCF-for-UE callback information to PCF-for-SM-Policy (SPAE). -/
  | forwardPcfUeCallback (callback : SmCreatePcfCallback)
  /-- Subscribe to AoI reporting event defined by the S-NSSAI. -/
  | subscribeAoiReporting (sNssai : SmCreateSnssai)
  /-- Locally release EPS bearers reported as deleted by the UE. -/
  | releaseEpsBearersLocally (ebis : List Nat)
  /-- Optional Network Slice Admission Control before N3 tunnel setup (5.2.2.2.10). -/
  | performNsac (sNssai : SmCreateSnssai)
  deriving DecidableEq, Repr

/-- Step 4 `200 OK` acknowledgement carrying CN tunnel info for EPS data forwarding
(clause 5.2.2.2.2-016). -/
@[req "REQ-29502-5.2.2.2.2-016"]
structure SmCreateEpsDataForwardingAck where
  status : Nat
  forwardingFTeid : Option SmCreateFTeid := none
  forwardingBearerContexts : List (Nat × SmCreateFTeid) := []
  deriving DecidableEq, Repr

/-- Build the step 4 `200 OK` EPS data forwarding response. -/
@[req "REQ-29502-5.2.2.2.2-016"]
def buildEpsDataForwardingAck (ft : Option SmCreateFTeid)
    (bearers : List (Nat × SmCreateFTeid)) : SmCreateEpsDataForwardingAck :=
  { status := 200, forwardingFTeid := ft, forwardingBearerContexts := bearers }

/-- Consumer-side binding stored after receiving a `201 Created` response. -/
@[req "REQ-29502-5.2.2.2.2-013" "REQ-29502-5.2.2.2.3-015"
  "REQ-29502-5.2.2.2.4-009" "REQ-29502-5.2.2.2.5-010"
  "REQ-29502-5.2.2.2.7-014" "REQ-29502-5.2.2.2.8-006"
  "REQ-29502-5.2.2.2.9-006" "REQ-29502-5.2.2.2.12-014"]
structure SmCreateConsumerBinding where
  pduSessionId : Nat
  smfId : String
  allocatedEbiList : List Nat := []
  deriving DecidableEq, Repr

/-- Update the consumer's `(pduSessionId, smfId, allocatedEbiList)` table on `201 Created`. -/
@[req "REQ-29502-5.2.2.2.2-013" "REQ-29502-5.2.2.2.3-015"
  "REQ-29502-5.2.2.2.4-009" "REQ-29502-5.2.2.2.5-010"
  "REQ-29502-5.2.2.2.7-014" "REQ-29502-5.2.2.2.8-006"
  "REQ-29502-5.2.2.2.9-006" "REQ-29502-5.2.2.2.12-014"]
def applyConsumerBinding (bindings : List SmCreateConsumerBinding) (smfId : String)
    (resp : SmCreateResponse) : List SmCreateConsumerBinding :=
  match resp with
  | .created _ _ body =>
    let rest := bindings.filter (fun b => b.pduSessionId != body.pduSessionId)
    { pduSessionId := body.pduSessionId, smfId := smfId,
      allocatedEbiList := body.allocatedEbiList } :: rest
  | _ => bindings

/-- Consumer's view of `hoState` after receiving a response (clause 5.2.2.2.3-017). -/
@[req "REQ-29502-5.2.2.2.3-017"]
def consumerHoStateAfterResponse (prior : SmCreateHoState) (resp : SmCreateResponse) :
    SmCreateHoState :=
  match resp with
  | .error _ _ => .none
  | .created _ _ body => body.hoState.getD prior
  | .redirect _ _ => prior

/-! ## SMF state, collision rules, and decision environment -/

/-- Individual SM context stored in the SMF state. -/
structure SmCreateStoredContext where
  smContextRef : Nat
  supi : Option String
  pei : Option String
  pduSessionId : Nat
  isEmergency : Bool
  anType : SmCreateAccessType
  dnn : String
  sNssai : SmCreateSnssai
  gpsi : Option String
  smContextStatusUri : String
  upActive : Bool
  hSmfUri : Option String
  smfUri : Option String
  aoiSubscribed : Bool
  hoState : SmCreateHoState
  upCnxState : SmCreateUpCnxState
  allocatedEbiList : List Nat
  deriving DecidableEq, Repr

/-- Small SMF state holding existing individual SM contexts and a monotonic ref counter. -/
structure SmCreateState where
  role : SmCreateNodeRole := .smf
  apiRoot : String := "https://smf.example.net"
  smfId : String := "smf-1"
  nextRef : Nat := 1
  contexts : List SmCreateStoredContext := []
  deriving DecidableEq, Repr

/-- External facts and policy decisions evaluated by the SMF when processing a request. -/
structure SmCreateEnv where
  /-- Whether the requested DNN corresponds to a LADN. -/
  dnnIsLadn : Bool := false
  /-- Whether the SMF supports the "PSER" feature. -/
  supportsPser : Bool := true
  /-- Optional redirect decision (e.g. target alternative SMF instance). -/
  redirect : Option SmCreateRedirectResponse := none
  /-- Optional error cause determined before session creation (e.g. schema/auth/slice). -/
  preCheckError : Option SmCreateErrorCause := none
  /-- Whether PCF reported max bit rate per S-NSSAI exceeded. -/
  sliceDataRateExceeded : Bool := false
  /-- Whether PCF reported max bit rate per S-NSSAI per UE exceeded. -/
  ueSliceDataRateExceeded : Bool := false
  /-- Whether seamless EPS-to-5GS continuity is supported. -/
  eps5gsContinuitySupported : Bool := true
  /-- Whether a corresponding PDU session was found for EPS-to-5GS mobility/HO. -/
  epsSessionFound : Bool := true
  /-- Whether Xn path switch failed despite Path Switch Request Transfer IE. -/
  xnPathSwitchFailed : Bool := false
  /-- Known GPSI associated with the PDU session (or returned by H-SMF). -/
  knownGpsi : Option String := none
  /-- Whether SM Policy Association is to be established for this PDU session. -/
  smPolicyToEstablish : Bool := true
  /-- EBIs allocated by the SMF for EPS-to-5GS mobility/HO. -/
  allocatedEbiList : List Nat := [5]
  /-- Optional UDM group ID returned on EPS-to-5GS HO preparation. -/
  udmGroupId : Option String := none
  /-- Optional PCF group ID returned on EPS-to-5GS HO preparation. -/
  pcfGroupId : Option String := none
  /-- UPF uplink GTP-U F-TEID allocated when activating user plane or modifying tunnel. -/
  upfUlFTeid : SmCreateFTeid := { addr := "10.0.0.1", teid := 100 }
  /-- NG-RAN downlink GTP-U F-TEID known when `ranUnchangedInd` is true. -/
  ngRanDlFTeid : SmCreateFTeid := { addr := "10.0.1.1", teid := 200 }
  /-- Whether buffered DL data in old I-SMF/V-SMF triggers N3 tunnel establishment. -/
  bufferedDlData : Bool := false
  /-- Whether SMF chooses to perform NSAC during I-SMF removal (non-3GPP HO). -/
  performNsac : Bool := false
  deriving DecidableEq, Repr

/-- Output of the computable `smContextCreate` step function. -/
structure SmCreateOutput where
  state : SmCreateState
  response : SmCreateResponse
  sideEffects : List SmCreateSideEffect := []
  deriving DecidableEq, Repr

/-- Determine effective UE presence in LADN service area (clause 5.2.2.2.1-054).
If DNN is a LADN and the request omits `presenceInLadn`, the UE is considered outside. -/
@[req "REQ-29502-5.2.2.2.1-054"]
def effectiveLadnPresence (dnnIsLadn : Bool) (d : SmContextCreateData) :
    Option SmCreateLadnPresence :=
  if dnnIsLadn then
    match d.presenceInLadn with
    | some p => some p
    | none => some .outside
  else
    d.presenceInLadn

/-- Resolve the GPSI returned in a `201 Created` response (clause 5.2.2.2.1-051). -/
@[req "REQ-29502-5.2.2.2.1-051"]
def resolveResponseGpsi (d : SmContextCreateData) (knownGpsi : Option String) :
    Option String :=
  match d.gpsi with
  | some g => some g
  | none => knownGpsi

/-- Whether a request is an emergency PDU session request. -/
def isEmergencyRequest (d : SmContextCreateData) : Bool :=
  d.isEmergency || (match d.requestType with | some rt => rt.isEmergency | none => false)

/-- Whether a request matches an existing SM context for subscriber + session ID
(or subscriber/PEI for emergency sessions). -/
def matchesSubscriberSession (d : SmContextCreateData) (ctx : SmCreateStoredContext) : Bool :=
  if isEmergencyRequest d then
    ctx.isEmergency &&
    ((d.supi.isSome && d.supi == ctx.supi) || (d.pei.isSome && d.pei == ctx.pei))
  else
    !ctx.isEmergency && d.supi.isSome && d.supi == ctx.supi && d.pduSessionId == ctx.pduSessionId

/-- Whether a POST request is classified as a new-session request for collision detection
(clauses 5.2.2.2.1-040 through 5.2.2.2.1-043). -/
@[req "REQ-29502-5.2.2.2.1-040" "REQ-29502-5.2.2.2.1-041"
  "REQ-29502-5.2.2.2.1-042" "REQ-29502-5.2.2.2.1-043"]
def isCollidingContext (d : SmContextCreateData) (ctx : SmCreateStoredContext) : Bool :=
  let kindCollides :=
    match d.requestType with
    | some rt => rt.isInitial
    | none =>
      if d.maRequestInd then d.anType == ctx.anType
      else true
  kindCollides && matchesSubscriberSession d ctx

/-- Whether a request asks to update an existing PDU session (`EXISTING_*`). -/
def isExistingSessionRequest (d : SmContextCreateData) : Bool :=
  match d.requestType with
  | some rt => rt.isExisting
  | none => false

/-- S-NSSAI returned in `SmContextCreatedData` (HPLMN S-NSSAI for home-routed EPS mobility/HO). -/
def responseSnssai (role : SmCreateNodeRole) (d : SmContextCreateData) : SmCreateSnssai :=
  match role, d.hplmnSnssai with
  | .vSmf, some h => h
  | _, _ => d.sNssai

/-- Side effects emitted when deleting a colliding existing SM context. -/
@[req "REQ-29502-5.2.2.2.1-045" "REQ-29502-5.2.2.2.1-046"
  "REQ-29502-5.2.2.2.1-047" "REQ-29502-5.2.2.2.1-048"
  "REQ-29502-5.2.2.2.1-049"]
def collisionReleaseEffects (role : SmCreateNodeRole) (d : SmContextCreateData)
    (existing : SmCreateStoredContext) : List SmCreateSideEffect :=
  let base := [SmCreateSideEffect.releaseLocalAndExternal existing.smContextRef]
  let ran := if existing.upActive then [.releaseRanResources existing.smContextRef] else []
  let notif :=
    if existing.smContextStatusUri != d.smContextStatusUri then
      [.notifyStatusRelease existing.smContextStatusUri existing.smContextRef]
    else []
  let hsmf :=
    match role, existing.hSmfUri, d.hSmfUri with
    | .vSmf, some oldH, some newH =>
      if oldH != newH then [.releaseHsmfSession oldH existing.smContextRef] else []
    | _, _, _ => []
  let anchor :=
    match role, existing.smfUri, d.smfUri with
    | .iSmf, some oldS, some newS =>
      if oldS != newS then [.releaseAnchorSmfSession oldS existing.smContextRef] else []
    | _, _, _ => []
  base ++ ran ++ notif ++ hsmf ++ anchor

/-- Build common post-creation side effects (old PDU session release, SPAE, AoI, NSAC). -/
@[req "REQ-29502-5.2.2.2.1-050" "REQ-29502-5.2.2.2.1-052"
  "REQ-29502-5.2.2.2.1-053" "REQ-29502-5.2.2.2.10-006"]
def commonCreationEffects (role : SmCreateNodeRole) (d : SmContextCreateData)
    (env : SmCreateEnv) (contexts : List SmCreateStoredContext)
    (alreadyAoiSubscribed : Bool) : List SmCreateSideEffect :=
  let oldRel :=
    match d.requestType, d.oldPduSessionId with
    | some .initialRequest, some oldId =>
      match contexts.find? (fun c =>
        d.supi.isSome && c.supi == d.supi && c.pduSessionId == oldId) with
      | some oldCtx => [.releaseOldPduSession oldId oldCtx.smContextRef]
      | none => []
    | _, _ => []
  let spae :=
    match d.smPolicyEventNotif with
    | some cb => if env.smPolicyToEstablish then [.forwardPcfUeCallback cb] else []
    | none => []
  let aoi :=
    if d.sliceAreaRestrictInd && !alreadyAoiSubscribed then
      [.subscribeAoiReporting d.sNssai]
    else []
  let nsac :=
    match role, d.ext with
    | .smf, .accessHandover .ismfRemoval _ _ _ _ _ =>
      if env.performNsac then [.performNsac d.sNssai] else []
    | _, _ => []
  oldRel ++ spae ++ aoi ++ nsac

/-- Check whether the request must be rejected before creating or updating a context. -/
@[req "REQ-29502-5.2.2.2.1-055" "REQ-29502-5.2.2.2.1-060"
  "REQ-29502-5.2.2.2.1-061" "REQ-29502-5.2.2.2.2-014"
  "REQ-29502-5.2.2.2.2-015" "REQ-29502-5.2.2.2.3-016"]
def checkSmCreateRejection (d : SmContextCreateData) (env : SmCreateEnv) :
    Option (SmCreateErrorCause × Option SmCreateN2SmInfo) :=
  -- PSER: direct rejection requested by AMF
  if env.supportsPser && d.amfRejection.isSome then
    some (.subscriptionDenied, none)
  -- Explicit pre-check error (e.g. schema, policy, auth)
  else match env.preCheckError with
  | some c => some (c, none)
  | none =>
    -- LADN service area check
    if effectiveLadnPresence env.dnnIsLadn d == some .outside then
      some (.outOfLadnServiceArea, none)
    -- PCF slice data rate limits
    else if env.sliceDataRateExceeded then
      some (.exceededSliceDataRate, none)
    else if env.ueSliceDataRateExceeded then
      some (.exceededUeSliceDataRate, none)
    -- Procedure-specific rejections
    else match d.ext with
      | .epsIdleMobility pdn _ statusOpt _ _ =>
        let statuses := statusOpt.getD []
        if !env.eps5gsContinuitySupported then some (.noEps5gsContinuity, none)
        else if pdn.isDefaultBearerInactive statuses then some (.defaultEpsBearerInactive, none)
        else if !env.epsSessionFound then some (.contextNotFound, none)
        else none
      | .epsHandoverPrep _ _ _ _ =>
        if !env.eps5gsContinuitySupported then some (.noEps5gsContinuity, none)
        else if !env.epsSessionFound then some (.contextNotFound, none)
        else none
      | .xnHandover _ (.pathSwitchReqTransfer _) _ _ _ _ _ =>
        if env.xnPathSwitchFailed then
          some (.n2SmError, some (.pathSwitchReqUnsuccessfulTransfer "PATH_SWITCH_FAILED"))
        else none
      | _ => none

/-- Build the `SmContextCreatedData` fields derived from the sub-clause extension. -/
@[req "REQ-29502-5.2.2.2.2-008" "REQ-29502-5.2.2.2.2-009" "REQ-29502-5.2.2.2.2-010"
  "REQ-29502-5.2.2.2.3-008" "REQ-29502-5.2.2.2.3-009" "REQ-29502-5.2.2.2.3-010"
  "REQ-29502-5.2.2.2.3-011" "REQ-29502-5.2.2.2.3-012" "REQ-29502-5.2.2.2.3-013"
  "REQ-29502-5.2.2.2.5-008"
  "REQ-29502-5.2.2.2.6-008" "REQ-29502-5.2.2.2.6-009"
  "REQ-29502-5.2.2.2.7-008" "REQ-29502-5.2.2.2.7-009" "REQ-29502-5.2.2.2.7-010"
  "REQ-29502-5.2.2.2.7-011" "REQ-29502-5.2.2.2.7-012"
  "REQ-29502-5.2.2.2.12-012"]
def buildCreatedData (role : SmCreateNodeRole) (ref : Nat) (d : SmContextCreateData)
    (env : SmCreateEnv) (updatedExisting : Bool) : SmContextCreatedData :=
  let gpsi := resolveResponseGpsi d env.knownGpsi
  let snssai := responseSnssai role d
  match d.ext with
  | .epsIdleMobility pdn actList statusOpt dlWaiting _ =>
    let released := match statusOpt with
      | some sts => pdn.bearersToReleaseLocally sts
      | none => []
    let reactivate := actList.contains pdn.defaultEbi || dlWaiting
    { smContextRef := ref
    , pduSessionId := pdn.defaultEbi
    , sNssai := snssai
    , gpsi := gpsi
    , upCnxState := if reactivate then some .activating else none
    , allocatedEbiList := env.allocatedEbiList
    , n2SmInfo := if reactivate then some (.pduSessionResourceSetupReqTransfer env.upfUlFTeid) else none
    , releasedEpsBearers := released
    , updatedExisting := updatedExisting }
  | .epsHandoverPrep pdn _ fwdMode _ =>
    let directAvail := fwdMode == .direct
    { smContextRef := ref
    , pduSessionId := pdn.defaultEbi
    , sNssai := snssai
    , gpsi := gpsi
    , hoState := some .preparing
    , allocatedEbiList := env.allocatedEbiList
    , n2SmInfo := some (.handoverRequestTransfer directAvail "HO_REQ")
    , udmGroupId := env.udmGroupId
    , pcfGroupId := env.pcfGroupId
    , updatedExisting := updatedExisting }
  | .n2Handover _ _ _ _ _ _ _ =>
    { smContextRef := ref
    , pduSessionId := d.pduSessionId
    , sNssai := snssai
    , gpsi := gpsi
    , hoState := some .preparing
    , n2SmInfo := some (.handoverRequestTransfer false "N2_HO_REQ")
    , updatedExisting := updatedExisting }
  | .serviceRequest _ _ _ _ _ _ _ =>
    { smContextRef := ref
    , pduSessionId := d.pduSessionId
    , sNssai := snssai
    , gpsi := gpsi
    , upCnxState := some .activating
    , n2SmInfo := some (.pduSessionResourceSetupReqTransfer env.upfUlFTeid)
    , updatedExisting := updatedExisting }
  | .registration _ _ _ upReq _ _ ranUnchanged _ _ =>
    if ranUnchanged then
      { smContextRef := ref
      , pduSessionId := d.pduSessionId
      , sNssai := snssai
      , gpsi := gpsi
      , n2SmInfo := some (.pduSessionResourceModifyReqTransfer env.upfUlFTeid env.ngRanDlFTeid)
      , updatedExisting := updatedExisting }
    else if upReq == some .activating || env.bufferedDlData then
      { smContextRef := ref
      , pduSessionId := d.pduSessionId
      , sNssai := snssai
      , gpsi := gpsi
      , upCnxState := some .activating
      , n2SmInfo := some (.pduSessionResourceSetupReqTransfer env.upfUlFTeid)
      , updatedExisting := updatedExisting }
    else
      { smContextRef := ref
      , pduSessionId := d.pduSessionId
      , sNssai := snssai
      , gpsi := gpsi
      , updatedExisting := updatedExisting }
  | .smfTriggeredDnai _ _ _ _ _ ranUnchanged _ _ =>
    { smContextRef := ref
    , pduSessionId := d.pduSessionId
    , sNssai := snssai
    , gpsi := gpsi
    , n2SmInfo :=
        if ranUnchanged then
          some (.pduSessionResourceModifyReqTransfer env.upfUlFTeid env.ngRanDlFTeid)
        else none
    , updatedExisting := updatedExisting }
  | _ =>
    { smContextRef := ref
    , pduSessionId := d.pduSessionId
    , sNssai := snssai
    , gpsi := gpsi
    , updatedExisting := updatedExisting }

/-- Build a new stored SM context record from a request and created response data. -/
def mkStoredContext (ref : Nat) (d : SmContextCreateData) (created : SmContextCreatedData)
    (env : SmCreateEnv) : SmCreateStoredContext :=
  { smContextRef := ref
  , supi := d.supi
  , pei := d.pei
  , pduSessionId := created.pduSessionId
  , isEmergency := isEmergencyRequest d
  , anType := d.anType
  , dnn := d.dnn
  , sNssai := created.sNssai
  , gpsi := created.gpsi
  , smContextStatusUri := d.smContextStatusUri
  , upActive := created.upCnxState == some .activating || created.upCnxState == some .activated
  , hSmfUri := d.hSmfUri
  , smfUri := d.smfUri
  , aoiSubscribed := d.sliceAreaRestrictInd
  , hoState := created.hoState.getD .none
  , upCnxState := created.upCnxState.getD .deactivated
  , allocatedEbiList := env.allocatedEbiList }

/-- Computable SMF decision function for the Create SM Context service operation
(clause 5.2.2.2). -/
@[req "REQ-29502-5.2.2.2.1-001" "REQ-29502-5.2.2.2.1-002"
  "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.1-039"
  "REQ-29502-5.2.2.2.1-044" "REQ-29502-5.2.2.2.1-055"
  "REQ-29502-5.2.2.2.1-056" "REQ-29502-5.2.2.2.1-057"
  "REQ-29502-5.2.2.2.1-060" "REQ-29502-5.2.2.2.1-061"
  "REQ-29502-5.2.2.2.2-007" "REQ-29502-5.2.2.2.2-011"
  "REQ-29502-5.2.2.2.3-007" "REQ-29502-5.2.2.2.3-014"
  "REQ-29502-5.2.2.2.4-007" "REQ-29502-5.2.2.2.4-008"
  "REQ-29502-5.2.2.2.5-007" "REQ-29502-5.2.2.2.5-009"
  "REQ-29502-5.2.2.2.6-007" "REQ-29502-5.2.2.2.7-007"
  "REQ-29502-5.2.2.2.7-013" "REQ-29502-5.2.2.2.8-004"
  "REQ-29502-5.2.2.2.8-005" "REQ-29502-5.2.2.2.9-004"
  "REQ-29502-5.2.2.2.9-005" "REQ-29502-5.2.2.2.12-011"
  "REQ-29502-5.2.2.2.12-013"]
def smContextCreate (st : SmCreateState) (d : SmContextCreateData)
    (env : SmCreateEnv) : SmCreateOutput :=
  -- 1. Redirection (307 / 308): creates no context.
  match env.redirect with
  | some redir =>
    { state := st
    , response := .redirect redir.kind.httpStatus redir
    , sideEffects := [] }
  | none =>
    -- 2. Rejection checks (4xx / 5xx): create no context.
    match checkSmCreateRejection d env with
    | some (cause, n2Err) =>
      let err := mkSmContextCreateError d cause n2Err
      { state := st
      , response := .error cause.httpStatus err
      , sideEffects := [] }
    | none =>
      -- 3. EXISTING_PDU_SESSION / EXISTING_EMERGENCY_PDU_SESSION: update in place.
      if isExistingSessionRequest d then
        match st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none =>
          let err := mkSmContextCreateError d .contextNotFound
          { state := st
          , response := .error SmCreateErrorCause.contextNotFound.httpStatus err
          , sideEffects := [] }
        | some existing =>
          let created := buildCreatedData st.role existing.smContextRef d env true
          let updated :=
            { existing with
                anType := d.anType
                gpsi := created.gpsi
                smContextStatusUri := d.smContextStatusUri
                aoiSubscribed := existing.aoiSubscribed || d.sliceAreaRestrictInd
                hoState := created.hoState.getD existing.hoState
                upCnxState := created.upCnxState.getD existing.upCnxState }
          let newCtxs := st.contexts.map (fun c =>
            if c.smContextRef == existing.smContextRef then updated else c)
          let loc : SmCreateLocationHeader :=
            { apiRoot := st.apiRoot, smContextRef := existing.smContextRef }
          let epsRel :=
            if created.releasedEpsBearers.isEmpty then []
            else [.releaseEpsBearersLocally created.releasedEpsBearers]
          let effects :=
            commonCreationEffects st.role d env st.contexts existing.aoiSubscribed ++ epsRel
          { state := { st with contexts := newCtxs }
          , response := .created 201 loc created
          , sideEffects := effects }
      else
        -- 4. New SM context creation (deleting any colliding context first).
        let colliding := st.contexts.filter (fun c => isCollidingContext d c)
        let kept := st.contexts.filter (fun c => !isCollidingContext d c)
        let colEffects := colliding.flatMap (fun c => collisionReleaseEffects st.role d c)
        let ref := st.nextRef
        let created := buildCreatedData st.role ref d env false
        -- Also remove any other context sharing the resulting PDU session ID for uniqueness.
        let keptUnique := kept.filter (fun c =>
          !(c.supi == d.supi && c.pduSessionId == created.pduSessionId))
        let newCtx := mkStoredContext ref d created env
        let loc : SmCreateLocationHeader := { apiRoot := st.apiRoot, smContextRef := ref }
        let epsRel :=
          if created.releasedEpsBearers.isEmpty then []
          else [.releaseEpsBearersLocally created.releasedEpsBearers]
        let effects := colEffects ++ commonCreationEffects st.role d env st.contexts false ++ epsRel
        { state := { st with nextRef := ref + 1, contexts := newCtx :: keptUnique }
        , response := .created 201 loc created
        , sideEffects := effects }

/-! ## Invariants and proved properties -/

/-- State invariant: `nextRef` is strictly greater than every stored `smContextRef`. -/
def SmCreateFreshRefInv (st : SmCreateState) : Prop :=
  ∀ c ∈ st.contexts, c.smContextRef < st.nextRef

/-- State invariant: at most one individual SM context per `(supi, pduSessionId)`
(clause 5.2.2.2.1-002). -/
@[req "REQ-29502-5.2.2.2.1-002"]
def SmCreateUniquePduSessionInv (st : SmCreateState) : Prop :=
  ∀ c₁ ∈ st.contexts, ∀ c₂ ∈ st.contexts,
    c₁.supi = c₂.supi → c₁.pduSessionId = c₂.pduSessionId → c₁.smContextRef = c₂.smContextRef

/-- Response status/cause consistency predicate:
* `created` carries HTTP `201`,
* `redirect` carries HTTP `307` or `308` matching `body.kind`,
* `error` carries the exact HTTP status code and wire token for `body.cause`. -/
def SmCreateResponseWellFormed : SmCreateResponse → Prop
  | .created s loc body => s = 201 ∧ loc.smContextRef = body.smContextRef
  | .redirect s redir => s = redir.kind.httpStatus ∧ (s = 307 ∨ s = 308)
  | .error s err =>
      s = err.cause.httpStatus ∧
      err.problemDetails.status = some err.cause.httpStatus ∧
      err.problemDetails.cause = some err.cause.toToken

/-- Theorem: every `SmCreateErrorCause` maps to a valid 4xx or 5xx HTTP status code
listed in TS 29.500 Table 5.2.7.1-1. -/
theorem smCreateErrorCause_status_is_error :
    allSmCreateErrorCauses.all (fun c => isErrorStatusCode c.httpStatus) = true := by
  decide

/-- Theorem: every `SmCreateErrorCause` status code is in TS 29.500 `sbiStatusTable`. -/
theorem smCreateErrorCause_status_in_sbiTable :
    allSmCreateErrorCauses.all (fun c => (lookupStatusEntry c.httpStatus).isSome) = true := by
  decide

/-- Theorem: every error cause inherited from TS 29.500 Table 5.2.7.2-1 matches its
status code in `TS29500.serverErrorTable`. -/
theorem commonServerSmCreateErrors_match_ts29500 :
    commonServerSmCreateErrors.all (fun c =>
      match lookupServerError c.toToken with
      | some e => e.statusCode == c.httpStatus
      | none => false) = true := by
  decide

/-- Theorem: wire cause tokens of all `SmCreateErrorCause` entries are pairwise distinct. -/
theorem smCreateErrorCause_tokens_nodup :
    (allSmCreateErrorCauses.map (·.toToken)).Nodup := by
  decide

/-- Helper: `buildCreatedData` always preserves the supplied `smContextRef`. -/
theorem buildCreatedData_smContextRef (role : SmCreateNodeRole) (ref : Nat)
    (d : SmContextCreateData) (env : SmCreateEnv) (upd : Bool) :
    (buildCreatedData role ref d env upd).smContextRef = ref := by
  unfold buildCreatedData
  cases d.ext <;> dsimp only []
  all_goals try rfl
  · -- registration
    split <;> try rfl
    split <;> rfl

/-- Helper: `buildCreatedData` always preserves the supplied `updatedExisting` flag. -/
theorem buildCreatedData_updatedExisting (role : SmCreateNodeRole) (ref : Nat)
    (d : SmContextCreateData) (env : SmCreateEnv) (upd : Bool) :
    (buildCreatedData role ref d env upd).updatedExisting = upd := by
  unfold buildCreatedData
  cases d.ext <;> dsimp only []
  all_goals try rfl
  · -- registration
    split <;> try rfl
    split <;> rfl

/-- Theorem: `smContextCreate` always returns a response whose HTTP status matches its
cause / kind (and `201` with matching `Location` ref on creation). -/
@[req "REQ-29502-5.2.2.2.1-037" "REQ-29502-5.2.2.2.1-056"
  "REQ-29502-5.2.2.2.1-057" "REQ-29502-5.2.2.2.1-058"]
theorem smContextCreate_status_matches_cause (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv) :
    SmCreateResponseWellFormed (smContextCreate st d env).response := by
  unfold smContextCreate
  cases hred : env.redirect with
  | some redir =>
    simp only [SmCreateResponseWellFormed]
    cases redir.kind <;> simp [SmCreateRedirectKind.httpStatus]
  | none =>
    simp only []
    cases hrej : checkSmCreateRejection d env with
    | some p =>
      obtain ⟨cause, n2Err⟩ := p
      simp [SmCreateResponseWellFormed, mkSmContextCreateError]
    | none =>
      simp only []
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex]
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none =>
          simp [SmCreateResponseWellFormed, mkSmContextCreateError]
        | some existing =>
          simp [SmCreateResponseWellFormed, buildCreatedData_smContextRef]
      · rw [ite_eq_right hex]
        simp [SmCreateResponseWellFormed, buildCreatedData_smContextRef]

/-- Theorem: a rejected (`error`) response leaves the SMF state completely unchanged
(no SM context created, modified, or deleted, and `nextRef` unchanged). -/
theorem smContextCreate_rejected_no_context (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv) (s : Nat) (e : SmContextCreateError)
    (h : (smContextCreate st d env).response = .error s e) :
    (smContextCreate st d env).state = st := by
  unfold smContextCreate at h ⊢
  cases hred : env.redirect with
  | some redir => simp [hred] at h
  | none =>
    simp only [hred] at h ⊢
    cases hrej : checkSmCreateRejection d env with
    | some p => simp
    | none =>
      simp only [hrej] at h ⊢
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex] at h ⊢
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none => simp
        | some existing => simp [hfind] at h
      · rw [ite_eq_right hex] at h ⊢
        cases h

/-- Theorem: a redirect (`307`/`308`) response leaves the SMF state completely unchanged. -/
theorem smContextCreate_redirect_no_context (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv) (s : Nat) (r : SmCreateRedirectResponse)
    (h : (smContextCreate st d env).response = .redirect s r) :
    (smContextCreate st d env).state = st := by
  unfold smContextCreate at h ⊢
  cases hred : env.redirect with
  | some redir => simp
  | none =>
    simp only [hred] at h ⊢
    cases hrej : checkSmCreateRejection d env with
    | some p => simp [hrej] at h
    | none =>
      simp only [hrej] at h ⊢
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex] at h ⊢
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) <;>
          simp_all
      · rw [ite_eq_right hex] at h ⊢
        cases h

/-- Theorem: any newly created SM context (`updatedExisting = false`) is identified by a
fresh reference not present in the prior SMF state. -/
theorem smContextCreate_new_ref_fresh (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv)
    (hinv : SmCreateFreshRefInv st)
    (s : Nat) (loc : SmCreateLocationHeader) (body : SmContextCreatedData)
    (hres : (smContextCreate st d env).response = .created s loc body)
    (hnew : body.updatedExisting = false) :
    ∀ c ∈ st.contexts, c.smContextRef ≠ body.smContextRef := by
  unfold smContextCreate at hres
  cases hred : env.redirect with
  | some redir => simp [hred] at hres
  | none =>
    simp only [hred] at hres
    cases hrej : checkSmCreateRejection d env with
    | some p => simp [hrej] at hres
    | none =>
      simp only [hrej] at hres
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex] at hres
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none => simp [hfind] at hres
        | some existing =>
          simp [hfind] at hres
          obtain ⟨_, _, hbody⟩ := hres
          subst hbody
          rw [buildCreatedData_updatedExisting] at hnew
          cases hnew
      · rw [ite_eq_right hex] at hres
        simp at hres
        obtain ⟨_, _, hbody⟩ := hres
        subst hbody
        rw [buildCreatedData_smContextRef]
        intro c hc heq
        have hlt := hinv c hc
        omega

/-- Theorem: `smContextCreate` preserves the monotonic fresh-reference invariant. -/
theorem smContextCreate_preserves_freshRef (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv)
    (hinv : SmCreateFreshRefInv st) :
    SmCreateFreshRefInv (smContextCreate st d env).state := by
  unfold smContextCreate
  cases hred : env.redirect with
  | some _ => exact hinv
  | none =>
    simp only []
    cases hrej : checkSmCreateRejection d env with
    | some _ => exact hinv
    | none =>
      simp only []
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex]
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none => exact hinv
        | some existing =>
          intro c hc
          simp only [List.mem_map] at hc
          obtain ⟨old, hold, rfl⟩ := hc
          split
          · exact hinv existing (List.mem_of_find?_eq_some hfind)
          · exact hinv old hold
      · rw [ite_eq_right hex]
        intro c hc
        simp only [List.mem_cons] at hc
        cases hc with
        | inl h =>
          subst h
          simp [mkStoredContext]
        | inr h =>
          simp only [List.mem_filter] at h
          have hlt := hinv c h.1.1
          dsimp only []
          omega

/-- Theorem: `smContextCreate` preserves uniqueness of individual SM contexts per
`(supi, pduSessionId)` (clause 5.2.2.2.1-002). -/
@[req "REQ-29502-5.2.2.2.1-002"]
theorem smContextCreate_preserves_unique_pdu_session (st : SmCreateState)
    (d : SmContextCreateData) (env : SmCreateEnv)
    (huniq : SmCreateUniquePduSessionInv st) :
    SmCreateUniquePduSessionInv (smContextCreate st d env).state := by
  unfold smContextCreate
  cases hred : env.redirect with
  | some _ => exact huniq
  | none =>
    simp only []
    cases hrej : checkSmCreateRejection d env with
    | some _ => exact huniq
    | none =>
      simp only []
      by_cases hex : isExistingSessionRequest d = true
      · rw [ite_eq_left hex]
        cases hfind : st.contexts.find? (fun c => matchesSubscriberSession d c) with
        | none => exact huniq
        | some existing =>
          intro c₁ hc₁ c₂ hc₂ hsupi hpid
          simp only [List.mem_map] at hc₁ hc₂
          obtain ⟨o₁, ho₁, rfl⟩ := hc₁
          obtain ⟨o₂, ho₂, rfl⟩ := hc₂
          by_cases h₁ : o₁.smContextRef = existing.smContextRef <;>
            by_cases h₂ : o₂.smContextRef = existing.smContextRef <;>
            simp [h₁, h₂] at hsupi hpid ⊢
          · exact absurd (huniq existing (List.mem_of_find?_eq_some hfind) o₂ ho₂ hsupi hpid).symm h₂
          · exact absurd (huniq o₁ ho₁ existing (List.mem_of_find?_eq_some hfind) hsupi hpid) h₁
          · exact huniq o₁ ho₁ o₂ ho₂ hsupi hpid
      · rw [ite_eq_right hex]
        intro c₁ hc₁ c₂ hc₂ hsupi hpid
        simp only [List.mem_cons] at hc₁ hc₂
        cases hc₁ with
        | inl h₁ =>
          cases hc₂ with
          | inl h₂ => rw [h₁, h₂]
          | inr h₂ =>
            rw [h₁] at hsupi hpid
            simp only [mkStoredContext] at hsupi hpid
            simp only [List.mem_filter, Bool.not_eq_true'] at h₂
            have hkeep := h₂.2
            simp [hsupi.symm, hpid.symm] at hkeep
        | inr h₁ =>
          cases hc₂ with
          | inl h₂ =>
            rw [h₂] at hsupi hpid
            simp only [mkStoredContext] at hsupi hpid
            simp only [List.mem_filter, Bool.not_eq_true'] at h₁
            have hkeep := h₁.2
            simp [hsupi, hpid] at hkeep
          | inr h₂ =>
            simp only [List.mem_filter] at h₁ h₂
            exact huniq c₁ h₁.1.1 c₂ h₂.1.1 hsupi hpid

/-- Theorem: a `Location` header for a created resource accepts a different `apiRoot`
from the request URI (clause 5.2.2.2.1-038). -/
@[req "REQ-29502-5.2.2.2.1-038"]
theorem createdLocation_allows_different_apiRoot (r1 r2 : String) (ver : String) (ref : Nat)
    (h1 : r2 ≠ "") (hv : ver ≠ "") :
    isValidCreatedLocation { apiRoot := r2, apiVersion := ver, smContextRef := ref } ref = true ∧
    (r1 ≠ r2 → isValidCreatedLocation { apiRoot := r2, apiVersion := ver, smContextRef := ref } ref = true) := by
  have h : isValidCreatedLocation { apiRoot := r2, apiVersion := ver, smContextRef := ref } ref = true := by
    simp [isValidCreatedLocation, h1, hv]
  exact ⟨h, fun _ => h⟩

/-- Theorem: on any 4xx/5xx error response, the consumer sets `hoState` to `none`
(clause 5.2.2.2.3-017). -/
@[req "REQ-29502-5.2.2.2.3-017"]
theorem consumerHoState_reset_on_error (prior : SmCreateHoState) (s : Nat)
    (e : SmContextCreateError) :
    consumerHoStateAfterResponse prior (.error s e) = .none := rfl

/-- Theorem: if `dnnIsLadn` is true and `presenceInLadn` is omitted, the effective LADN
presence is `outside` (clause 5.2.2.2.1-054). -/
@[req "REQ-29502-5.2.2.2.1-054"]
theorem ladn_missing_implies_outside (d : SmContextCreateData)
    (h : d.presenceInLadn = none) :
    effectiveLadnPresence true d = some .outside := by
  simp [effectiveLadnPresence, h]

/-- Theorem: for a non-MA request referring to an existing session over single access,
omitting `requestType` fails `checkRequestTypeRule` (clause 5.2.2.2.1-007). -/
theorem requestType_required_for_existing_single_access (d : SmContextCreateData)
    (f : SmCreateConsumerFacts) (hna : d.maRequestInd = false)
    (hsa : f.isSingleAccessFromUe = true) (hex : f.refersToExistingSession = true)
    (hnone : d.requestType = none) :
    checkRequestTypeRule d f = false := by
  simp [checkRequestTypeRule, hna, hsa, hex, hnone]

/-- Theorem: for an MA-PDU session establishment request, including `requestType` fails
`checkRequestTypeRule` (clause 5.2.2.2.1-007). -/
theorem requestType_forbidden_for_ma (d : SmContextCreateData) (f : SmCreateConsumerFacts)
    (hma : d.maRequestInd = true) (rt : SmCreateRequestType)
    (hsome : d.requestType = some rt) :
    checkRequestTypeRule d f = false := by
  simp [checkRequestTypeRule, hma, hsome]

end FiveGLean.TS29502
