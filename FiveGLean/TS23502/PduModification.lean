/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm
import FiveGLean.TS23501.Session
import FiveGLean.TS24501.IE.SmB
import FiveGLean.TS24501.IE.SmD

/-!
# TS 23.502 clauses 4.3.3.1, 4.3.3.2, 4.3.3.3: PDU Session Modification

Computable model of the UE- or network-requested PDU Session Modification procedure
(packet J8-z):

* clause 4.3.3.2: non-roaming and roaming with local breakout (LBO) message flow and
  per-NF step functions for UE, (R)AN, AMF, SMF, UPF and PCF;
* clause 4.3.3.3: home-routed roaming extensions with V-SMF and H-SMF coordination,
  access-type change forwarding, and partial QoS flow acceptance;
* reused repository types: `PduType`, `SscMode`, `AccessType`, `AlwaysOnRequest`,
  `alwaysOnDecision` (`FiveGLean/TS23501/Session.lean`), `CmState`
  (`FiveGLean/TS23501/RmCm.lean`), and `FlowOp`, `RuleOp`
  (`FiveGLean/TS24501/IE/SmB.lean`, `FiveGLean/TS24501/IE/SmD.lean`).

Proved properties include:

* a modification never changes the PDU session ID or PDU session type (both non-roaming/LBO
  and home-routed procedures);
* QoS flows rejected by (R)AN or V-SMF are removed from the active session context (and
  flagged for UE synchronization when needed);
* every QoS rule change (add, modify, remove) is reported to the UE in the N1 SM container,
  and rejections after step 3 schedule a follow-up NAS PDU Session Modification;
* normative guards: LADN availability check, PS Data Off PCO inclusion and PCF reporting,
  EDC capability indication on EPS-to-5GS move, CE mode B extended NAS-SM timer handling,
  N6 traffic measurement DL periodicity inclusion, always-on granted indication, mutual
  exclusivity of per-flow NG-RAN L4S/congestion requests, Non-3GPP device rejection, ULI
  DC PSCell inclusion, redundant transmission AN tunnel allocation, whole-N2 failure
  rejection, PSA UPF L4S indicator, and home-routed V-SMF/H-SMF invariants.

All top-level declarations use the `Mod` / `mod_` prefix to avoid clashes with other
modules in `FiveGLean.TS23502`.

Waivers: `FiveGLean/TS23502/WaiversPduModification.md`.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501 FiveGLean.TS24501.IE.Sm

/-! ## Core session, QoS and protocol types -/

/-- QoS profile parameters associated with a QoS flow (abstracted from TS 23.501 clause 5.7). -/
structure ModQosProfile where
  fiveQi : Nat
  gfbr : Option Nat := none
  mfbr : Option Nat := none
  cnPdb : Option Nat := none
  priorityLevel : Nat := 8
  deriving DecidableEq, Repr

/-- A QoS flow stored in the PDU session context. -/
structure ModQosFlow where
  qfi : Nat
  profile : ModQosProfile
  defaultFlow : Bool := false
  redundantTx : Bool := false
  pduSetMarking : Bool := false
  ecnL4sUpf : Bool := false
  deriving DecidableEq, Repr

/-- A QoS rule stored in the UE/SMF context. -/
structure ModQosRule where
  qri : Nat
  qfi : Nat
  isDefault : Bool := false
  precedence : Nat := 1
  packetFilters : List Nat := []
  ulProtocolDesc : Option Nat := none
  deriving DecidableEq, Repr

/-- A change requested or applied to a single QoS rule, reusing `RuleOp` from TS 24.501. -/
structure ModQosRuleChange where
  op : RuleOp
  rule : ModQosRule
  ulProtocolDesc : Option Nat := none
  flowParams : Option ModQosProfile := none
  deriving DecidableEq, Repr

/-- A change requested or applied to a single QoS flow, reusing `FlowOp` from TS 24.501. -/
structure ModQosFlowChange where
  op : FlowOp
  qfi : Nat
  profile : Option ModQosProfile := none
  redundantTx : Bool := false
  distinctN3Tunnel : Option Bool := none
  deriving DecidableEq, Repr

/-- Core PDU session state tracked across a modification procedure. -/
structure ModSessionContext where
  pduSessionId : Nat
  pduType : PduType
  sscMode : SscMode
  accessType : AccessType
  sNssai : Nat
  dnn : Nat
  isLadn : Bool := false
  alwaysOn : Bool := false
  sessionAmbr : Nat := 1000
  extendedNasSmTimer : Bool := false
  redundantTxActive : Bool := false
  areaRestricted : Bool := false
  mobilityEventSubscribed : Bool := false
  cmState : CmState := .connected
  atcActive : Bool := false
  flows : List ModQosFlow := []
  rules : List ModQosRule := []
  pendingSyncDeletedQfis : List Nat := []
  deriving DecidableEq, Repr

/-- Helper: remove a QoS flow by QFI. -/
def modRemoveFlowByQfi (flows : List ModQosFlow) (qfi : Nat) : List ModQosFlow :=
  flows.filter (fun f => f.qfi != qfi)

/-- Helper: remove a QoS rule by QRI. -/
def modRemoveRuleByQri (rules : List ModQosRule) (qri : Nat) : List ModQosRule :=
  rules.filter (fun r => r.qri != qri)

/-- Helper: apply a single QoS flow change to the context's flow list. -/
def modApplyFlowChange (flows : List ModQosFlow) (chg : ModQosFlowChange) : List ModQosFlow :=
  match chg.op with
  | .create =>
    match chg.profile with
    | some p => ⟨chg.qfi, p, false, chg.redundantTx, false, false⟩ :: modRemoveFlowByQfi flows chg.qfi
    | none => flows
  | .modify =>
    flows.map fun f =>
      if f.qfi == chg.qfi then
        { f with
          profile := chg.profile.getD f.profile
          redundantTx := chg.redundantTx }
      else f
  | .delete =>
    modRemoveFlowByQfi flows chg.qfi

/-- Helper: apply a list of QoS flow changes in order. -/
def modApplyFlowChanges (flows : List ModQosFlow) (chgs : List ModQosFlowChange) :
    List ModQosFlow :=
  chgs.foldl modApplyFlowChange flows

/-- Helper: apply a single QoS rule change to the context's rule list. -/
def modApplyRuleChange (rules : List ModQosRule) (chg : ModQosRuleChange) : List ModQosRule :=
  match chg.op with
  | .create => chg.rule :: modRemoveRuleByQri rules chg.rule.qri
  | .delete => modRemoveRuleByQri rules chg.rule.qri
  | .modifyAdd | .modifyReplace | .modifyDelete | .modifyKeep =>
    { chg.rule with ulProtocolDesc := chg.ulProtocolDesc <|> chg.rule.ulProtocolDesc } ::
      modRemoveRuleByQri rules chg.rule.qri

/-- Helper: apply a list of QoS rule changes in order. -/
def modApplyRuleChanges (rules : List ModQosRule) (chgs : List ModQosRuleChange) :
    List ModQosRule :=
  chgs.foldl modApplyRuleChange rules

/-! ## Common signalling information elements -/

/-- Protocol Configuration Options (PCO) subset relevant to PDU Session Modification. -/
structure ModPco where
  psDataOffStatus : Option Bool := none
  easRediscoveryCap : Bool := false
  edcCap : Bool := false
  newDnsServer : Option Nat := none
  deriving DecidableEq, Repr

/-- Decision returned by the network regarding EDC functionality for the PDU session. -/
inductive ModEdcDecision where
  | none
  | allowed
  | required
  deriving DecidableEq, Repr

/-- If the UE indicated in the PCO that it supports EDC, the SMF may indicate that its use is
allowed, or that it is required, for the PDU Session. -/
@[req "REQ-23502-4.3.3.2-055"]
def modSmfEdcIndication (ueSupports indicates required : Bool) : Option ModEdcDecision :=
  if ueSupports && indicates then some (if required then .required else .allowed) else none

/-- Per-flow mutually exclusive NG-RAN request for L4S / congestion monitoring (step 3b). -/
inductive ModRanFlowFeature where
  | ecnL4sAtNgRan
  | congestionInfoMonitoring
  | ecnL4sAtUpfInfo
  deriving DecidableEq, Repr

/-- For each QoS Flow the SMF may request at most one feature of the NG-RAN, the one it chooses:
the ECN marking for L4S indicator only when marking is done in the RAN, congestion information
monitoring, or the information for ECN marking at the UPF only when the PSA UPF marks. -/
@[req "REQ-23502-4.3.3.2-059" "REQ-23502-4.3.3.2-060" "REQ-23502-4.3.3.2-061"
  "REQ-23502-4.3.3.2-062"]
def modRanFlowRequest (choice : Option ModRanFlowFeature) (l4sInRan l4sByPsaUpf : Bool) :
    Option ModRanFlowFeature :=
  choice.filter fun feature => match feature with
    | .ecnL4sAtNgRan => l4sInRan
    | .congestionInfoMonitoring => true
    | .ecnL4sAtUpfInfo => l4sByPsaUpf

/-- Per-flow request sent to N3IWF or TNGF for non-3GPP access (step 3b). -/
inductive ModNon3gppRanFeature where
  | ecnL4sAtNon3gpp
  deriving DecidableEq, Repr

/-- For a QoS Flow the SMF may request the N3IWF or TNGF to mark ECN for L4S, when marking is
done in non-3GPP access. -/
@[req "REQ-23502-4.3.3.2-063" "REQ-23502-4.3.3.2-064"]
def modSmfNon3gppRequest (requests l4sInNon3gppAccess : Bool) : Option ModNon3gppRanFeature :=
  if requests && l4sInNon3gppAccess then some .ecnL4sAtNon3gpp else none

/-- Network segregation handling decision for a UE segregation request. -/
inductive ModSegregationDecision where
  | dedicatedFlow (qfi : Nat)
  | bindExistingFlow (qfi : Nat)
  deriving DecidableEq, Repr

/-- For a segregation request of the UE the network should bind the SDFs on a dedicated QoS
Flow, but may proceed with an existing one. -/
@[req "REQ-23502-4.3.3.2-002"]
def modNetworkSegregation (ueRequests usesExisting : Bool) (dedicatedQfi existingQfi : Nat) :
    Option ModSegregationDecision :=
  if ueRequests then
    some (if usesExisting then .bindExistingFlow existingQfi else .dedicatedFlow dedicatedQfi)
  else none

/-- Reasons for (R)AN rejecting a QFI in N2 PDU Session Ack (step 6). -/
inductive ModQfiRejectReason where
  | upSecurityEnforcement
  | sliceMbr
  | radioResources
  deriving DecidableEq, Repr

/-- NG-RAN may reject a QFI whose User Plane Security Enforcement it cannot fulfil, such as when
the UE Integrity Protection Maximum Data Rate would be exceeded. -/
@[req "REQ-23502-4.3.3.2-077"]
def modRanRejectForSecurity (rejects canFulfilSecurity : Bool) (qfi : Nat) :
    Option (Nat × ModQfiRejectReason) :=
  if !canFulfilSecurity && rejects then some (qfi, .upSecurityEnforcement) else none

/-- The (R)AN may reject the addition or modification of a QoS Flow, for instance because of the
UE-Slice-MBR. -/
@[req "REQ-23502-4.3.3.2-079"]
def modRanRejectFlow (rejects : Bool) (cause : ModQfiRejectReason) (qfi : Nat) :
    Option (Nat × ModQfiRejectReason) :=
  if rejects then some (qfi, cause) else none

/-- Cause code returned when rejecting a PDU Session Modification Request. -/
inductive ModRejectCause where
  | non3gppDeviceUnavailable
  | n2SmFailure
  | ladnUnavailable
  | policyRejected
  | vsmfRejected
  deriving DecidableEq, Repr

/-- Dual Connectivity tunnel update reported by Master RAN node (step 6). -/
structure ModDcTunnelChange where
  addedNodeTunnel : Option Nat := none
  removedNodeTunnel : Option Nat := none
  deriving DecidableEq, Repr

/-- With Dual Connectivity, the Master RAN node may assign some of the added QFIs (`chosen`) to a
node not involved in the PDU Session before: the AN tunnels then list that node with those
flows. -/
@[req "REQ-23502-4.3.3.2-075"]
def modMasterAssignQfis (dualConnectivity : Bool) (node : Nat) (added chosen : List Nat)
    (tunnels : List (Nat × List Nat)) : List (Nat × List Nat) :=
  let assigned := added.filter chosen.contains
  if dualConnectivity && !assigned.isEmpty && !(tunnels.map Prod.fst).contains node then
    tunnels ++ [(node, assigned)]
  else tunnels

/-- When QFIs are removed, a node left with none may no longer be involved in the PDU Session,
and its tunnel endpoint is then removed from the AN Tunnel Info. -/
@[req "REQ-23502-4.3.3.2-076"]
def modRemoveQfis (releasesNode : Bool) (removed : List Nat)
    (tunnels : List (Nat × List Nat)) : List (Nat × List Nat) :=
  let remaining := tunnels.map fun t => (t.1, t.2.filter fun q => !removed.contains q)
  if releasesNode then remaining.filter fun t => !t.2.isEmpty else remaining

/-- User Location Information included by (R)AN in step 6. -/
structure ModUserLocationInfo where
  servingCellId : Nat
  psCellId : Option Nat := none
  deriving DecidableEq, Repr

/-- Build User Location Information: includes serving cell ID, and PSCell ID iff DC is active. -/
@[req "REQ-23502-4.3.3.2-081"]
def modRanBuildUli (servingCellId : Nat) (dcActive : Bool) (psCellId : Nat) :
    ModUserLocationInfo :=
  { servingCellId := servingCellId
    psCellId := if dcActive then some psCellId else none }

/-- Non-3GPP Device Connection Information reported by UE or updated via UDR. -/
structure ModNon3gppDevInfo where
  deviceId : Nat
  differentiate : Bool
  deriving DecidableEq, Repr

/-- Action taken by the SMF for network slice replacement (step 1h / 3a). -/
inductive ModSliceReplaceAction where
  | retain (altSNssai : Nat)
  | reestablishSsc3 (altSNssai : Nat)
  | initiateRelease
  deriving DecidableEq, Repr

/-- Triggers initiating the PDU Session Modification procedure (step 1d). -/
inductive ModSmfTrigger where
  | localPolicy
  | ranTriggered
  | syncDeletedFlows
  | mobilityPduSetUpdate
  | tnCncStatusGroup
  | ecsAddressUpdate (addr : Nat)
  | dnsAddressUpdate (addr : Nat)
  | easRediscoveryInd
  | udmSubscriptionUpdate
  | nwdafIdUpdate
  deriving DecidableEq, Repr

/-- The SMF may decide to modify the PDU Session. -/
@[req "REQ-23502-4.3.3.2-017"]
def modSmfDecidesModification (decides : Bool) (pduSessionId : Nat) (reason : ModSmfTrigger) :
    Option (Nat × ModSmfTrigger) :=
  if decides then some (pduSessionId, reason) else none

/-- The modification may also be triggered when the user plane is activated and QoS Flows marked
deleted in the 5GC are not yet synchronised with the UE. -/
@[req "REQ-23502-4.3.3.2-019"]
def modSyncTrigger (triggers upActivated : Bool) (unsyncedDeletedFlows : List Nat) :
    Option ModSmfTrigger :=
  if upActivated && !unsyncedDeletedFlows.isEmpty && triggers then some .syncDeletedFlows
  else none

/-- Upon completion of a mobility procedure the modification may be triggered, to update the QoS
profile in NG-RAN and the PDU Set marking in the PSA UPF. -/
@[req "REQ-23502-4.3.3.2-020"]
def modMobilityTrigger (triggers mobilityCompleted : Bool) : Option ModSmfTrigger :=
  if mobilityCompleted && triggers then some .mobilityPduSetUpdate else none

/-- True when the SMF-initiated trigger delivers updated ECS address, DNS server address, or
EAS rediscovery indication to the UE. -/
def modSmfIsUeConfigTrigger : ModSmfTrigger → Bool
  | .ecsAddressUpdate _ | .dnsAddressUpdate _ | .easRediscoveryInd => true
  | _ => false

/-- The information a PDU Session Modification Command carries to configure the UE. -/
structure ModUeConfigCommand where
  pduSessionId : Nat
  ecsAddress : Option Nat := none
  dnsServerAddress : Option Nat := none
  easRediscovery : Bool := false
  deriving DecidableEq, Repr

/-- The SMF may decide to modify the PDU Session to send the UE an updated ECS address, an updated
DNS server address or the EAS rediscovery indication. -/
@[req "REQ-23502-4.3.3.2-022" "REQ-23502-4.3.3.2-023" "REQ-23502-4.3.3.2-024"]
def modSmfSendsUeConfig (decides : Bool) (pduSessionId : Nat) :
    ModSmfTrigger → Option ModUeConfigCommand
  | .ecsAddressUpdate a =>
    if decides then some { pduSessionId := pduSessionId, ecsAddress := some a } else none
  | .dnsAddressUpdate a =>
    if decides then some { pduSessionId := pduSessionId, dnsServerAddress := some a } else none
  | .easRediscoveryInd =>
    if decides then some { pduSessionId := pduSessionId, easRediscovery := true } else none
  | _ => none

/-- Classify step-1 trigger source to decide whether step 2 (PCF update) may be skipped. -/
inductive ModTriggerKind where
  | ueInitiated          -- step 1a
  | pcfInitiated         -- step 1b
  | udmInitiated         -- step 1c
  | smfInitiated (t : ModSmfTrigger) -- step 1d
  | anInitiated          -- step 1e
  | amfInitiated         -- steps 1f, 1g, 1h
  deriving DecidableEq, Repr

/-- Sub-reasons that trigger a PCF-initiated SM Policy Association Modification (step 1b). -/
inductive ModPcfTrigger where
  | policyDecision
  | afTrafficRouting
  | afPortMgmt
  | udrNon3gppDeviceUpdate (devId : Nat)
  | qosMonitoringPolicy
  | n6TrafficMeasurement
  deriving DecidableEq, Repr

/-! ## UE step function (step 1a) -/

/-- Inputs driving the UE decision to build a PDU Session Modification Request (step 1a). -/
structure ModUeTriggerInput where
  inLadnArea : Bool := true
  psDataOffChanged : Bool := false
  psDataOffEnabled : Bool := false
  urspReportSupported : Bool := false
  newAppMatchedUrspReport : Bool := false
  firstMoveFromEps : Bool := false
  supportsEasRediscovery : Bool := false
  hostsEdc : Bool := false
  portMgmtInfoFromDstt : Option Nat := none
  non3gppDevQosSupported : Bool := false
  non3gppDevConnInfo : Option ModNon3gppDevInfo := none
  requestAlwaysOn : Bool := false
  segregationRecommended : Bool := false
  requestedFlowChanges : List ModQosFlowChange := []
  deriving DecidableEq, Repr

/-- UE-originated PDU Session Modification Request message (step 1a). -/
structure ModUeRequest where
  pduSessionId : Nat
  pco : ModPco
  urspReport : Bool := false
  portMgmtInfo : Option Nat := none
  non3gppDevConnInfo : Option ModNon3gppDevInfo := none
  alwaysOnRequested : Bool := false
  segregation : Bool := false
  requestedFlowChanges : List ModQosFlowChange := []
  deriving DecidableEq, Repr

/-- True when the UE is allowed to trigger a modification (blocks LADN outside its area). -/
@[req "REQ-23502-4.3.3.2-003"]
def modUeCanTrigger (ctx : ModSessionContext) (inLadnArea : Bool) : Bool :=
  !ctx.isLadn || inLadnArea

/-- Build UE PCO including changed PS Data Off status and EPS-to-5GS move capabilities. -/
@[req "REQ-23502-4.3.3.2-004" "REQ-23502-4.3.3.2-008"
  "REQ-23502-4.3.3.3-002"]
def modUeBuildPco (inp : ModUeTriggerInput) : ModPco :=
  { psDataOffStatus := if inp.psDataOffChanged then some inp.psDataOffEnabled else none
    easRediscoveryCap := inp.firstMoveFromEps && inp.supportsEasRediscovery
    edcCap := inp.firstMoveFromEps && inp.hostsEdc }

/-- Moving from EPS to 5GS for the first time, a UE that supports EAS re-discovery may indicate
it in the PCO. -/
@[req "REQ-23502-4.3.3.2-007"]
def modUeIndicatesEasRediscovery (indicates : Bool) (inp : ModUeTriggerInput) (pco : ModPco) :
    ModPco :=
  if inp.firstMoveFromEps && inp.supportsEasRediscovery && indicates then
    { pco with easRediscoveryCap := true }
  else pco

/-- Include the URSP rule enforcement report when supported and triggered by a new app match. -/
def modUeUrspReport (inp : ModUeTriggerInput) : Bool :=
  inp.urspReportSupported && inp.newAppMatchedUrspReport

/-- A UE that supports it, having associated a new application to the PDU Session by a URSP rule
with the reporting indication, may initiate a PDU Session Modification carrying the URSP rule
enforcement report. -/
@[req "REQ-23502-4.3.3.2-005"]
def modUeUrspReportRequest (initiates : Bool) (inp : ModUeTriggerInput) (pduSessionId : Nat)
    (pco : ModPco) : Option ModUeRequest :=
  if modUeUrspReport inp && initiates then
    some { pduSessionId := pduSessionId, pco := pco, urspReport := true }
  else none

/-- Include Non-3GPP Device Connection Information when supported by the UE. -/
@[req "REQ-23502-4.3.3.2-010"]
def modUeNon3gppDevInfo (inp : ModUeTriggerInput) : Option ModNon3gppDevInfo :=
  if inp.non3gppDevQosSupported then inp.non3gppDevConnInfo else none

/-- UE step function building a PDU Session Modification Request (step 1a).
Returns `none` if the session is a LADN session and the UE is outside its availability area. -/
def modUeBuildRequest (ctx : ModSessionContext) (inp : ModUeTriggerInput) : Option ModUeRequest :=
  if !modUeCanTrigger ctx inp.inLadnArea then none
  else
    some {
      pduSessionId := ctx.pduSessionId
      pco := modUeBuildPco inp
      urspReport := modUeUrspReport inp
      portMgmtInfo := inp.portMgmtInfoFromDstt
      non3gppDevConnInfo := modUeNon3gppDevInfo inp
      alwaysOnRequested := inp.requestAlwaysOn
      segregation := inp.segregationRecommended
      requestedFlowChanges := inp.requestedFlowChanges
    }

/-! ## PCF step function (step 1b and policy evaluation in step 2) -/

/-- A PCC rule provisioned or updated by the PCF. -/
structure ModPccRule where
  ruleId : Nat
  qfi : Nat
  profile : ModQosProfile
  dlPeriodicity : Option Nat := none
  n6TrafficMeasRequested : Bool := false
  pduSetControlInfo : Option Nat := none
  protocolDescDl : Option Nat := none
  protocolDescUl : Option Nat := none
  onPathN6Info : Option Nat := none
  dataBurstHandlingInfo : Option Nat := none
  expeditedTransfer : Option Bool := none
  non3gppDeviceId : Option Nat := none
  ranUlBitrateRec : Bool := false
  tscAssistance : Bool := false
  updatedByUdr : Bool := false
  deriving DecidableEq, Repr

/-- What the PCF provisions for data bursts. -/
structure ModDataBurstProvision where
  dataBurstHandlingInfo : Option Nat := none
  protocolDescription : Option Nat := none
  onPathN6Signalling : Option Nat := none
  deriving DecidableEq, Repr

/-- One item of a PCC rule that the PCF provisions from the information of the AF and/or the local
operator policies: the value of the AF when it gives one, else that of the local policy, else what
the rule already has. -/
def modPccItem (fromAf localPolicy current : Option Nat) : Option Nat :=
  (fromAf.or localPolicy).or current

/-- From the information of the AF and/or the local operator policies, the PCF may provision Data
Burst Handling Information, the DL Protocol Description and On-path N6 Signalling Information in a
PCC rule. Each item is taken separately, so the two sources combine. -/
@[req "REQ-23502-4.3.3.2-013"]
def modPcfProvisionDataBurst (provisions : Bool)
    (fromAf localPolicy : Option ModDataBurstProvision) (rule : ModPccRule) : ModPccRule :=
  if provisions then
    let item (get : ModDataBurstProvision → Option Nat) :=
      modPccItem (fromAf.bind get) (localPolicy.bind get)
    { rule with
      dataBurstHandlingInfo := item (·.dataBurstHandlingInfo) rule.dataBurstHandlingInfo
      protocolDescDl := item (·.protocolDescription) rule.protocolDescDl
      onPathN6Info := item (·.onPathN6Signalling) rule.onPathN6Info }
  else rule

/-- The PCF may provision the RAN-controlled UL Bitrate Recommendation Indication for the service
data flow of a rule. -/
@[req "REQ-23502-4.3.3.2-016"]
def modPcfProvisionUlRateRecommendation (provisions : Bool) (rule : ModPccRule) : ModPccRule :=
  if provisions then { rule with ranUlBitrateRec := true } else rule

/-- What the PCF provisions for PDU Set handling. -/
structure ModPduSetProvision where
  pduSetControlInfo : Option Nat := none
  protocolDescription : Option Nat := none
  onPathN6Signalling : Option Nat := none
  deriving DecidableEq, Repr

/-- From the information of the AF and/or the local operator policies, the PCF may provision PDU
Set Control Information, Protocol Description and On-path N6 Signalling Information in a PCC
rule. Each item is taken separately, so the two sources combine. -/
@[req "REQ-23502-4.3.3.2-012"]
def modPcfProvisionPduSet (provisions : Bool) (fromAf localPolicy : Option ModPduSetProvision)
    (rule : ModPccRule) : ModPccRule :=
  if provisions then
    let item (get : ModPduSetProvision → Option Nat) :=
      modPccItem (fromAf.bind get) (localPolicy.bind get)
    { rule with
      pduSetControlInfo := item (·.pduSetControlInfo) rule.pduSetControlInfo
      protocolDescDl := item (·.protocolDescription) rule.protocolDescDl
      onPathN6Info := item (·.onPathN6Signalling) rule.onPathN6Info }
  else rule

/-- A change of the Non-3GPP Device Identifier Information notified by the UDR. -/
inductive ModNon3gppDeviceChange where
  | updated (profile : ModQosProfile)
  | deleted
  deriving DecidableEq, Repr

/-- Inputs to the PCF decision step. -/
structure ModPcfInput where
  trigger : ModPcfTrigger
  rules : List ModPccRule := []
  urspEnforcementReported : Bool := false
  psDataOffEventReported : Option Bool := none
  non3gppDeviceAvailable : Bool := true
  targetAccessType : Option AccessType := none
  deriving DecidableEq, Repr

/-- PCF policy decision returned to the SMF. -/
structure ModPcfDecision where
  rules : List ModPccRule
  non3gppDeviceAvailable : Bool
  urspPolicyApplied : Bool
  psDataOffHandled : Bool
  targetAccessRecorded : Option AccessType
  afReconfigRequired : Bool
  deriving DecidableEq, Repr

/-- Helper to mark PCC rules associated with a given Non-3GPP Device Identifier as updated. -/
def modUpdateNon3gppRules (rules : List ModPccRule) (devId : Nat) : List ModPccRule :=
  rules.map fun r =>
    if r.non3gppDeviceId == some devId then { r with updatedByUdr := true } else r

/-- When the UDR notifies that the Non-3GPP Device Identifier Information was updated or deleted,
the PCF updates the PCC rules associated with that identifier: with the new information, or by
removing the association. -/
@[req "REQ-23502-4.3.3.2-015"]
def modPcfApplyDeviceChange (change : ModNon3gppDeviceChange) (deviceId : Nat)
    (rules : List ModPccRule) : List ModPccRule :=
  rules.map fun r =>
    if r.non3gppDeviceId == some deviceId then
      match change with
      | .updated profile => { r with profile := profile, updatedByUdr := true }
      | .deleted => { r with non3gppDeviceId := none, updatedByUdr := true }
    else r

/-- PCF step function producing updated PCC rules and policy indicators. -/
def modPcfStep (inp : ModPcfInput) : ModPcfDecision :=
  let updatedRules :=
    match inp.trigger with
    | .udrNon3gppDeviceUpdate devId => modUpdateNon3gppRules inp.rules devId
    | _ => inp.rules
  { rules := updatedRules
    non3gppDeviceAvailable := inp.non3gppDeviceAvailable
    urspPolicyApplied := inp.urspEnforcementReported
    psDataOffHandled := inp.psDataOffEventReported.isSome
    targetAccessRecorded := inp.targetAccessType
    afReconfigRequired := inp.trigger == .afTrafficRouting }

/-- The PCF may make policy control decisions from its awareness of the URSP rule whose
enforcement was reported. -/
@[req "REQ-23502-4.3.3.2-032"]
def modPcfDecideFromUrsp (reportedUrspRule : Option Nat)
    (decideFor : Nat → List ModPccRule → List ModPccRule) (rules : List ModPccRule) :
    List ModPccRule :=
  match reportedUrspRule with
  | some u => decideFor u rules
  | none => rules

/-- Build a pair of PCC rules with distinct QoS profiles for Expedited Transfer Indication. -/
def modPcfExpeditedRules (idLow idHigh qfiLow qfiHigh : Nat)
    (pLow pHigh : ModQosProfile) : ModPccRule × ModPccRule :=
  ({ ruleId := idLow, qfi := qfiLow, profile := pLow, expeditedTransfer := some false },
   { ruleId := idHigh, qfi := qfiHigh, profile := pHigh, expeditedTransfer := some true })

/-- The information of the AF on two service data flows with different Expedited Transfer
Indication values: the QoS parameters that each needs. -/
structure ModAfExpeditedInfo where
  normal : ModQosProfile
  expedited : ModQosProfile
  deriving DecidableEq, Repr

/-- Based on the information provided by the AF, the PCF may provision (`provisions`) two PCC rules
with different QoS parameters for the two service data flows with different Expedited Transfer
Indication values. -/
@[req "REQ-23502-4.3.3.2-014"]
def modPcfProvisionExpedited (provisions : Bool) (afInfo : Option ModAfExpeditedInfo)
    (idLow idHigh qfiLow qfiHigh : Nat) : Option (ModPccRule × ModPccRule) :=
  if provisions then
    (afInfo.filter (fun i => i.normal != i.expedited)).map (fun i =>
      modPcfExpeditedRules idLow idHigh qfiLow qfiHigh i.normal i.expedited)
  else none

/-- For Expedited Transfer with Reflective QoS the PCF may provide two PCC rules with the
Expedited Transfer Indication in their service data flow descriptions. -/
@[req "REQ-23502-4.3.3.2-041"]
def modPcfReflectiveExpedited (reflectiveQos provides : Bool) (idLow idHigh qfiLow qfiHigh : Nat)
    (pLow pHigh : ModQosProfile) : Option (ModPccRule × ModPccRule) :=
  if reflectiveQos && provides then
    some (modPcfExpeditedRules idLow idHigh qfiLow qfiHigh pLow pHigh)
  else none

/-! ## (R)AN-initiated release & AMF-initiated indications (steps 1e, 1f, 1h) -/

/-- AN-initiated QoS flow release notification sent to SMF regardless of notification control. -/
structure ModAnReleaseInd where
  pduSessionId : Nat
  qfi : Nat
  uli : ModUserLocationInfo
  deriving DecidableEq, Repr

/-- (R)AN always notifies the SMF when AN resources for a QoS flow are released. -/
@[req "REQ-23502-4.3.3.2-025"]
def modRanReleaseFlow (pduSessionId qfi : Nat) (uli : ModUserLocationInfo) :
    ModAnReleaseInd :=
  { pduSessionId := pduSessionId, qfi := qfi, uli := uli }

/-- AMF-initiated modification indication toward the SMF (steps 1f, 1g, 1h). -/
structure ModAmfIndication where
  pduSessionId : Nat
  extendedNasSmTimer : Option Bool := none
  geoSatelliteId : Option Nat := none
  accessTypeCanChange : Bool := false
  alternativeSNssai : Option Nat := none
  areaRestricted : Option Bool := none
  deriving DecidableEq, Repr

/-- AMF Enhanced Coverage Restriction change event for CE mode B (step 1f). -/
structure ModCeModeBChange where
  supportsCeModeB : Bool
  previousRestricted : Bool
  currentRestricted : Bool
  nasSmTimerUpdateNeeded : Bool
  deriving DecidableEq, Repr

/-- AMF decision for CE mode B restriction changes (step 1f).
Includes the extended NAS-SM timer indication only when CE mode B becomes unrestricted. -/
def modAmfCeModeB (pduSessionId : Nat) (ce : ModCeModeBChange)
    (geoSatConfigured : Bool) (geoSatId : Option Nat) : Option ModAmfIndication :=
  let changed := ce.supportsCeModeB && (ce.previousRestricted != ce.currentRestricted) &&
                 ce.nasSmTimerUpdateNeeded
  let satField := if geoSatConfigured then geoSatId else none
  if changed then
    some {
      pduSessionId := pduSessionId
      extendedNasSmTimer := some (!ce.currentRestricted)
      geoSatelliteId := satField
    }
  else if satField.isSome then
    some {
      pduSessionId := pduSessionId
      extendedNasSmTimer := none
      geoSatelliteId := satField
    }
  else none

/-- The PDU session modification that the AMF triggers toward the SMF of a PDU Session because the
NAS-SM timer changes with the use of CE mode B. -/
structure ModAmfNasSmTimerUpdate where
  pduSessionId : Nat
  /-- Whether the extended NAS-SM indication is included. -/
  includesExtendedTimerIndication : Bool
  deriving DecidableEq, Repr

/-- If the UE supports CE mode B, its use changes between restricted and unrestricted, and the AMF
determines that the NAS-SM timer is to be updated, the AMF triggers a PDU session modification to
the SMFs of the established PDU Sessions, and includes the extended NAS-SM indication only if the
use of CE mode B is now unrestricted. -/
@[req "REQ-23502-4.3.3.2-026"]
def modAmfNasSmTimerTrigger (ce : ModCeModeBChange) (establishedSessions : List Nat) :
    List ModAmfNasSmTimerUpdate :=
  if ce.supportsCeModeB && (ce.previousRestricted != ce.currentRestricted) &&
      ce.nasSmTimerUpdateNeeded then
    establishedSessions.map fun id =>
      { pduSessionId := id, includesExtendedTimerIndication := !ce.currentRestricted }
  else []

/-- If the AMF knows from its configuration that the UE is accessing over a gNB using GEO satellite
backhaul, and the GEO Satellite ID needs to be updated to the SMF, the AMF may, based on
configuration (`includes`), include the latest GEO Satellite ID. -/
@[req "REQ-23502-4.3.3.2-027"]
def modAmfGeoSatUpdate (pduSessionId : Nat) (geoBackhaul needsUpdate includes : Bool)
    (latestGeoSatId : Nat) : Option ModAmfIndication :=
  if geoBackhaul && needsUpdate && includes then
    some { pduSessionId := pduSessionId, geoSatelliteId := some latestGeoSatId }
  else none

/-! ## SMF step functions: step 1h/2, N4 (steps 2a/2b), N1/N2 (steps 3a/3b/3c) -/

/-- Apply an AMF indication to the SMF session context (extended NAS-SM timer and area restriction). -/
@[req "REQ-23502-4.3.3.2-028"]
def modSmfApplyAmfInd (ctx : ModSessionContext) (ind : ModAmfIndication) : ModSessionContext :=
  { ctx with
    extendedNasSmTimer :=
      match ind.extendedNasSmTimer with
      | some ext => ext
      | none => ctx.extendedNasSmTimer
    areaRestricted :=
      match ind.areaRestricted with
      | some ar => ar
      | none => ctx.areaRestricted }

/-- Update SMF subscription to the AMF UE mobility event notification based on area restriction. -/
def modSmfAreaSubscription (ctx : ModSessionContext) (subjectToAreaRestriction : Bool) :
    ModSessionContext :=
  { ctx with
    areaRestricted := subjectToAreaRestriction
    mobilityEventSubscribed := subjectToAreaRestriction }

/-- An SMF that no longer receives the area restriction indication and had subscribed to the UE
mobility event at the AMF may unsubscribe it. -/
@[req "REQ-23502-4.3.3.2-057"]
def modSmfAreaUnsubscribe (unsubscribes subjectToAreaRestriction : Bool)
    (ctx : ModSessionContext) : ModSessionContext :=
  if !subjectToAreaRestriction && ctx.mobilityEventSubscribed && unsubscribes then
    { ctx with mobilityEventSubscribed := false }
  else ctx

/-- Determine whether step 2 (SMF-initiated SM Policy Association Modification) is needed.
It may be skipped for triggers from step 1b (PCF) or step 1d (SMF). -/
def modSmfNeedsPcfUpdate (dynamicPcc : Bool) (trigger : ModTriggerKind) : Bool :=
  if !dynamicPcc then false
  else
    match trigger with
    | .pcfInitiated | .smfInitiated _ => false
    | _ => true

/-- The SM Policy Association step may be skipped when the modification was triggered by the PCF
(step 1b) or by the SMF (step 1d). -/
@[req "REQ-23502-4.3.3.2-030"]
def modSmfSkipsPolicyStep (skips : Bool) (trigger : ModTriggerKind) : Bool :=
  skips && match trigger with
    | .pcfInitiated | .smfInitiated _ => true
    | _ => false

/-- SMF policy association update request sent to PCF in step 2. -/
structure ModSmfPolicyUpdateReq where
  pduSessionId : Nat
  psDataOffStatus : Option Bool := none
  urspReport : Bool := false
  targetAccessType : Option AccessType := none
  deriving DecidableEq, Repr

/-- SMF builds the step-2 policy update request toward the PCF (non-roaming/LBO and home-routed). -/
@[req "REQ-23502-4.3.3.2-006" "REQ-23502-4.3.3.2-029" "REQ-23502-4.3.3.3-003"]
def modSmfPolicyUpdate (pcfDeployed psDataOffEventProvisioned : Bool)
    (pduSessionId : Nat) (pco : ModPco) (urspReport : Bool) :
    Option ModSmfPolicyUpdateReq :=
  if !pcfDeployed then none
  else
    let psReport := if psDataOffEventProvisioned then pco.psDataOffStatus else none
    if psReport.isSome || urspReport then
      some { pduSessionId := pduSessionId, psDataOffStatus := psReport, urspReport := urspReport }
    else none

/-- Local policy QoS profile decision when dynamic PCC is not deployed (step 2). -/
def modSmfLocalPolicy (dynamicPcc : Bool) (requested : ModQosProfile) (allowChange : Bool) :
    Option ModQosProfile :=
  if !dynamicPcc && allowChange then some requested else none

/-- Without dynamic PCC the SMF may apply local policy, which decides the QoS profile: the current
one or another. -/
@[req "REQ-23502-4.3.3.2-031"]
def modSmfApplyLocalQosPolicy (dynamicPcc applies : Bool)
    (localPolicy : ModQosProfile → ModQosProfile) (current : ModQosProfile) : ModQosProfile :=
  if !dynamicPcc && applies then localPolicy current else current

/-- SMF decision on whether to honor a UE segregation recommendation. -/
@[req "REQ-23502-4.3.3.2-002"]
def modSmfBindSegregation (honorSegregation : Bool) (newQfi existingQfi : Nat) :
    ModSegregationDecision :=
  if honorSegregation then .dedicatedFlow newQfi else .bindExistingFlow existingQfi

/-- SMF decision on redundant transmission using NWDAF experience analytics (step 2a). -/
def modSmfDecideRedundantTx (analytics : Option Bool) (currentlyActive : Bool)
    (policyAllows : Bool) : Bool :=
  policyAllows && analytics.getD currentlyActive

/-- When the SMF decides to perform or to stop redundant transmission, it may make use of the
Redundant Transmission Experience analytics of the NWDAF. -/
@[req "REQ-23502-4.3.3.2-042"]
def modSmfRedundantTxDecision (uses : Bool) (analytics : Option Bool) (decideWith : Bool → Bool)
    (decideWithout : Bool) : Bool :=
  match analytics with
  | some a => if uses then decideWith a else decideWithout
  | none => decideWithout

/-- SMF adjustment of dynamic CN PDB using Requested Non-3GPP Delay Budget (step 3a). -/
def modSmfAdjustCnPdb (basePdb : Nat) (reqNon3gppDelayBudget : Option Nat) : Nat :=
  basePdb + reqNon3gppDelayBudget.getD 0

/-- If the SMF received from the PEGC a Requested Non-3GPP Delay Budget for a QoS flow, it may
adjust the dynamic CN PDB signalled to the NG-RAN. -/
@[req "REQ-23502-4.3.3.2-049"]
def modSmfMayAdjustCnPdb (adjusts : Bool) (basePdb : Nat) (reqNon3gppDelayBudget : Option Nat)
    (adjusted : Nat → Nat → Nat) : Nat :=
  match reqNon3gppDelayBudget with
  | some budget => if adjusts then adjusted basePdb budget else basePdb
  | none => basePdb

/-- SMF decision on network slice replacement for a PDU session (step 3a). -/
@[req "REQ-23502-4.3.3.2-053"]
def modSmfSliceReplaceAction (ssc : SscMode) (retain : Bool) (altSNssai : Nat) :
    ModSliceReplaceAction :=
  if retain then .retain altSNssai
  else
    match ssc with
    | .m3 => .reestablishSsc3 altSNssai
    | .m1 | .m2 => .initiateRelease

/-- N4 Session Modification Rule sent from SMF to UPF (step 2a, 8, or 12). -/
structure ModN4Rule where
  qfi : Nat
  op : FlowOp
  n6TrafficMeas : Bool := false
  dlPeriodicity : Option Nat := none
  pduSetMarking : Bool := false
  stopPduSetMarking : Bool := false
  protocolDesc : Option Nat := none
  onPathN6Info : Option Nat := none
  endOfBurstMarking : Bool := false
  timeToNextBurstMarking : Bool := false
  dataBurstSizeMarking : Bool := false
  distinctN3Tunnel : Option Bool := none
  ecnL4sUpf : Bool := false
  ethernetFilterSetUpdate : Bool := false
  deriving DecidableEq, Repr

/-- N4 Session Modification Request sent to UPF. -/
structure ModN4Request where
  pduSessionId : Nat
  rules : List ModN4Rule
  anTunnelInfo : Option Nat := none
  redundantAnTunnelInfo : Option Nat := none
  portMgmtInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- N4 Session Modification Response from UPF (step 2b). -/
structure ModN4Response where
  pduSessionId : Nat
  additionalCnTunnelInfo : Option Nat := none
  n6TrafficParams : Option Nat := none
  deriving DecidableEq, Repr

/-- Assign or remove a distinct N3 tunnel endpoint for a PCC rule carrying TSC Assistance
Information. -/
def modSmfN4DistinctN3 (pcc : ModPccRule) (tsnDistinctN3 : Option Bool) : Option Bool :=
  if pcc.tscAssistance then tsnDistinctN3 else none

/-- After a PCF initiated modification that added a rule with a TSC Assistance Container, and
with TSN interworking supported, the SMF may instruct the UPF to assign (`true`) or remove
(`false`) a distinct N3 tunnel end point address for the flow. -/
@[req "REQ-23502-4.3.3.2-034"]
def modSmfInstructDistinctN3 (trigger : ModTriggerKind) (tsnInterworking : Bool)
    (assignOrRemove : Option Bool) (pcc : ModPccRule) : Option (Nat × Bool) :=
  if trigger == .pcfInitiated && pcc.tscAssistance && tsnInterworking then
    assignOrRemove.map fun assign => (pcc.qfi, assign)
  else none

/-- Extract N6 Traffic Parameter measurement flag and DL periodicity for N4. -/
def modSmfN4N6Meas (pcc : ModPccRule) : Bool × Option Nat :=
  (pcc.n6TrafficMeasRequested, pcc.dlPeriodicity)

/-- Determine PDU Set marking enable/stop flags for the UPF N4 rule. -/
def modSmfN4PduSetMarking (enable stop : Bool) (protocolDescDl : Option Nat) : Bool × Bool :=
  (enable && protocolDescDl.isSome, stop)

/-- What the SMF provides to the UPF for PDU Set based Handling. -/
structure ModPduSetMarkingRequest where
  qfi : Nat
  protocolDescription : Option Nat
  onPathN6Info : Option Nat
  markPduSetInformation : Bool
  deriving DecidableEq, Repr

/-- With a Protocol Description and DL PDU Set QoS parameters in the PCC rule, an SMF that decides
to enable marking provides the description, the On-path N6 information if available and the PDU
Set Marking indication to the UPF. -/
@[req "REQ-23502-4.3.3.2-036"]
def modSmfRequestPduSetMarking (enables : Bool) (dlPduSetQos : Option Nat) (pcc : ModPccRule) :
    Option ModPduSetMarkingRequest :=
  if enables && pcc.protocolDescDl.isSome && dlPduSetQos.isSome then
    some ⟨pcc.qfi, pcc.protocolDescDl, pcc.onPathN6Info, true⟩
  else none

/-- The indications on which the SMF may stop the PDU Set marking. -/
inductive ModStopMarkingIndication where
  | targetRanWithoutPduSetHandling
  | fromRan
  | fromPcf
  deriving DecidableEq, Repr

/-- With the marking activated for a flow, the SMF may request the UPF to stop it on an indication
from the RAN or the PCF. The result is the QFI whose marking stops. -/
@[req "REQ-23502-4.3.3.2-040"]
def modSmfRequestStopMarking (activated requests : Bool)
    (indication : Option ModStopMarkingIndication) (qfi : Nat) : Option Nat :=
  if activated && indication.isSome && requests then some qfi else none

/-- Determine Data Burst marking flags (End of Burst, Time to Next Burst, Data Burst Size). -/
def modSmfN4BurstMarking (endOfBurst timeToNext dataBurstSize : Bool) : Bool × Bool × Bool :=
  (endOfBurst, timeToNext, dataBurstSize)

/-- The data burst markings the SMF asks of the PSA UPF for a flow. -/
structure ModBurstMarkingRequest where
  qfi : Nat
  endOfDataBurst : Bool := false
  timeToNextBurst : Bool := false
  dataBurstSize : Bool := false
  deriving DecidableEq, Repr

/-- An SMF that decides to enable End of Data Burst marking, Time to Next Burst marking or both
requests the UPF to mark them. -/
@[req "REQ-23502-4.3.3.2-037"]
def modSmfRequestBurstMarking (endOfDataBurst timeToNextBurst : Bool) (qfi : Nat) :
    Option ModBurstMarkingRequest :=
  if endOfDataBurst || timeToNextBurst then
    some { qfi := qfi, endOfDataBurst := endOfDataBurst, timeToNextBurst := timeToNextBurst }
  else none

/-- The SMF may instruct the UPF to identify and mark the Data Burst Size. -/
@[req "REQ-23502-4.3.3.2-038"]
def modSmfInstructBurstSize (instructs : Bool) (qfi : Nat) : Option ModBurstMarkingRequest :=
  if instructs then some { qfi := qfi, dataBurstSize := true } else none

/-- Forward Protocol Description and On-path N6 Signalling Information to the UPF. -/
def modSmfN4ProtocolAndN6Info (pcc : ModPccRule) : Option Nat × Option Nat :=
  (pcc.protocolDescDl, pcc.onPathN6Info)

/-- Build an N4 rule for a PCC rule in step 2a. -/
@[req "REQ-23502-4.3.3.2-039"]
def modSmfBuildN4Rule (pcc : ModPccRule) (op : FlowOp)
    (enablePduSetMarking stopPduSetMarking : Bool)
    (enableEndOfBurst enableTimeToNext enableDataBurstSize : Bool)
    (tsnDistinctN3 : Option Bool) : ModN4Rule :=
  let (meas, dlPer) := modSmfN4N6Meas pcc
  let (pduSet, stopPduSet) := modSmfN4PduSetMarking enablePduSetMarking stopPduSetMarking pcc.protocolDescDl
  let (eob, ttn, dbs) := modSmfN4BurstMarking enableEndOfBurst enableTimeToNext enableDataBurstSize
  let (protoDesc, n6Info) := modSmfN4ProtocolAndN6Info pcc
  { qfi := pcc.qfi
    op := op
    n6TrafficMeas := meas
    dlPeriodicity := dlPer
    pduSetMarking := pduSet
    stopPduSetMarking := stopPduSet
    protocolDesc := protoDesc
    onPathN6Info := n6Info
    endOfBurstMarking := eob
    timeToNextBurstMarking := ttn
    dataBurstSizeMarking := dbs
    distinctN3Tunnel := modSmfN4DistinctN3 pcc tsnDistinctN3 }

/-- SMF builds the step-2a N4 Session Modification Request. -/
def modSmfBuildN4Update (pduSessionId : Nat) (rules : List ModN4Rule) : ModN4Request :=
  { pduSessionId := pduSessionId, rules := rules }

/-- The SMF may update (`updates`) the UPF with N4 Rules related to new or modified QoS Flows. -/
@[req "REQ-23502-4.3.3.2-033"]
def modSmfMayUpdateUpf (updates : Bool) (pduSessionId : Nat) (rules : List ModN4Rule) :
    Option ModN4Request :=
  if updates then
    some (modSmfBuildN4Update pduSessionId (rules.filter (fun r => r.op != .delete)))
  else none

/-- UPF step function responding to an N4 Session Modification Request (step 2b). -/
def modUpfStep (req : ModN4Request) (allocateRedundantCnTunnel : Bool)
    (availableN6Params : Option Nat) : ModN4Response :=
  { pduSessionId := req.pduSessionId
    additionalCnTunnelInfo := if allocateRedundantCnTunnel then some (req.pduSessionId + 100) else none
    n6TrafficParams := availableN6Params }

/-- With N6 Traffic Parameters available, the response of the UPF to the SMF may include them. -/
@[req "REQ-23502-4.3.3.2-043"]
def modUpfIncludeN6Params (includes : Bool) (available : Option Nat) (response : ModN4Response) :
    ModN4Response :=
  { response with n6TrafficParams := if includes then available else none }

/-- Per-flow information included in N2 SM information toward (R)AN (steps 3a/3b). -/
structure ModN2FlowRequest where
  qfi : Nat
  op : FlowOp
  /-- Present for add/modify; omitted for removal (only QFI sent). -/
  profile : Option ModQosProfile := none
  redundantTx : Bool := false
  distinctN3Tunnel : Option Bool := none
  ngRanFeature : Option ModRanFlowFeature := none
  non3gppFeature : Option ModNon3gppRanFeature := none
  deriving DecidableEq, Repr

/-- N2 SM information carried by AMF to (R)AN (steps 3a/3b/4). -/
structure ModN2SmInfo where
  pduSessionId : Nat
  flows : List ModN2FlowRequest
  sessionAmbr : Nat
  dlPduSetMarkingSupport : Bool := false
  additionalCnTunnelInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- Per-flow redundant transmission indicator sent to (R)AN (false for deleted flows). -/
def modSmfN2RedundantTx (op : FlowOp) (redundantTx : Bool) : Bool :=
  match op with
  | .delete => false
  | _ => redundantTx

/-- The SMF may indicate, for each QoS flow, whether redundant transmission shall be performed, by
a redundant transmission indicator; a flow for which it indicates nothing carries none. -/
@[req "REQ-23502-4.3.3.2-067"]
def modSmfRedundantTxIndicators (qfis : List Nat) (indicates : Nat → Option Bool) :
    List (Nat × Bool) :=
  qfis.filterMap fun q => (indicates q).map (q, ·)

/-- The SMF may indicate for a QoS flow, with a redundant transmission indicator, whether
redundant transmission shall be performed. The result is the flow and the indicator. -/
@[req "REQ-23502-4.3.3.2-048"]
def modSmfIndicateRedundantTx (indicates perform : Bool) (qfi : Nat) : Option (Nat × Bool) :=
  if indicates then some (qfi, perform) else none

/-- Per-flow distinct N3 tunnel instruction sent to NG-RAN for TSC Assistance Containers. -/
def modSmfN2DistinctN3Tunnel (chg : ModQosFlowChange) : Option Bool :=
  chg.distinctN3Tunnel

/-- A distinct N3 tunnel end point instruction of the SMF to the NG-RAN. -/
structure ModRanDistinctN3Instruction where
  qfi : Nat
  assign : Bool
  deriving DecidableEq, Repr

/-- After a PCF initiated modification that added a rule with a TSC Assistance Container, and
with TSN interworking supported, the SMF may instruct the NG-RAN to assign or remove a distinct
N3 tunnel end point address for the flow. -/
@[req "REQ-23502-4.3.3.2-065"]
def modSmfInstructRanDistinctN3 (trigger : ModTriggerKind) (tsnInterworking : Bool)
    (assignOrRemove : Option Bool) (pcc : ModPccRule) : Option ModRanDistinctN3Instruction :=
  if trigger == .pcfInitiated && pcc.tscAssistance && tsnInterworking then
    assignOrRemove.map fun assign => ⟨pcc.qfi, assign⟩
  else none

/-- Build N2 SM info from flow changes: profiles included for create/modify, omitted for delete. -/
@[req "REQ-23502-4.3.3.2-046" "REQ-23502-4.3.3.2-047" "REQ-23502-4.3.3.2-059"
  "REQ-23502-4.3.3.2-066"]
def modSmfBuildN2Info (pduSessionId : Nat) (ambr : Nat) (chgs : List ModQosFlowChange)
    (dlPduSetSupport : Bool) (addCnTunnel : Option Nat)
    (ngRanFeat : Nat → Option ModRanFlowFeature)
    (non3gppFeat : Nat → Option ModNon3gppRanFeature) : ModN2SmInfo :=
  { pduSessionId := pduSessionId
    sessionAmbr := ambr
    dlPduSetMarkingSupport := dlPduSetSupport
    additionalCnTunnelInfo := addCnTunnel
    flows := chgs.map fun c =>
      match c.op with
      | .delete =>
        { qfi := c.qfi, op := .delete, profile := none,
          redundantTx := modSmfN2RedundantTx .delete c.redundantTx,
          distinctN3Tunnel := modSmfN2DistinctN3Tunnel c,
          ngRanFeature := none, non3gppFeature := none }
      | op =>
        { qfi := c.qfi, op := op, profile := c.profile,
          redundantTx := modSmfN2RedundantTx op c.redundantTx,
          distinctN3Tunnel := modSmfN2DistinctN3Tunnel c,
          ngRanFeature := ngRanFeat c.qfi, non3gppFeature := non3gppFeat c.qfi } }

/-- N1 SM container carrying the PDU Session Modification Command to the UE (steps 3a/3b). -/
structure ModN1SmCommand where
  pduSessionId : Nat
  ruleChanges : List ModQosRuleChange
  sessionAmbr : Nat
  alwaysOnGranted : Option Bool := none
  edcDecision : ModEdcDecision := .none
  non3gppQosAssist : List (Nat × Nat) := []
  portMgmtInfo : Option Nat := none
  easRediscoveryInd : Bool := false
  deriving DecidableEq, Repr

/-- Compute Always-on PDU Session Granted indication for the Modification Command. -/
@[req "REQ-23502-4.3.3.2-044"]
def modSmfN1AlwaysOnGranted (ueRequested alwaysOnPolicyOk homeRouted vsmfOk : Bool) :
    Option Bool :=
  if ueRequested then
    some (alwaysOnDecision {
      ueRequested := true
      smfPolicyOk := alwaysOnPolicyOk
      homeRouted := homeRouted
      vsmfOk := vsmfOk
    })
  else none

/-- Attach or strip UL Protocol Descriptions on QoS rule changes per operator policy. -/
@[req "REQ-23502-4.3.3.2-052" "REQ-23502-4.3.3.2-068"]
def modSmfN1AttachUlProtoDesc (provideUlProtoDesc : Bool) (rc : ModQosRuleChange) :
    ModQosRuleChange :=
  if provideUlProtoDesc then rc else { rc with ulProtocolDesc := none }

/-- Determine the EDC decision returned to the UE based on its PCO EDC capability. -/
@[req "REQ-23502-4.3.3.2-055"]
def modSmfN1EdcDecision (ueEdcCap : Bool) (edcDecision : ModEdcDecision) : ModEdcDecision :=
  if ueEdcCap then edcDecision else .none

/-- Forward per-QoS-flow Non-3GPP QoS Assistance Information for PIN PDU sessions. -/
def modSmfN1Non3gppQosAssist (info : List (Nat × Nat)) : List (Nat × Nat) :=
  info

/-- Build the N1 SM PDU Session Modification Command, attaching UL Protocol Descriptions
according to operator policy and Always-on Granted when requested by the UE. -/
def modSmfBuildN1Command (ctx : ModSessionContext) (ruleChanges : List ModQosRuleChange)
    (ueRequestedAlwaysOn alwaysOnPolicyOk homeRouted vsmfOk : Bool)
    (provideUlProtoDesc : Bool) (ueEdcCap : Bool) (edcDecision : ModEdcDecision)
    (non3gppQosAssist : List (Nat × Nat)) (portMgmtInfo : Option Nat) : ModN1SmCommand :=
  { pduSessionId := ctx.pduSessionId
    ruleChanges := ruleChanges.map (modSmfN1AttachUlProtoDesc provideUlProtoDesc)
    sessionAmbr := ctx.sessionAmbr
    alwaysOnGranted := modSmfN1AlwaysOnGranted ueRequestedAlwaysOn alwaysOnPolicyOk homeRouted vsmfOk
    edcDecision := modSmfN1EdcDecision ueEdcCap edcDecision
    non3gppQosAssist := modSmfN1Non3gppQosAssist non3gppQosAssist
    portMgmtInfo := portMgmtInfo }

/-- What the PDU Session Modification Command says about one QoS rule. -/
structure ModRuleNotification where
  ruleOperation : RuleOp
  rule : ModQosRule
  ulProtocolDescription : Option Nat
  flowParameters : Option (RuleOp × ModQosProfile)
  deriving DecidableEq, Repr

/-- The command may include the QoS rule, its UL Protocol Description if available, the QoS Flow
level parameters if needed for the flow of the rule, and the operations on the rule and on the
parameters, to tell the UE that the rule was added, removed or modified. -/
@[req "REQ-23502-4.3.3.2-051"]
def modSmfNotifyRuleChange (includes parametersNeeded : Bool) (parametersOperation : RuleOp)
    (change : ModQosRuleChange) : Option ModRuleNotification :=
  if includes then
    some
      { ruleOperation := change.op
        rule := change.rule
        ulProtocolDescription := change.ulProtocolDesc
        flowParameters :=
          if parametersNeeded then change.flowParams.map (parametersOperation, ·) else none }
  else none

/-- Based on the S-NSSAI and DNN for PIN, the SMF may provide in the N1 SM container the
Non-3GPP QoS Assistance Information of each QoS flow. -/
@[req "REQ-23502-4.3.3.2-056"]
def modSmfProvideNon3gppAssist (sNssaiAndDnnForPin provides : Bool) (qfis : List Nat)
    (assistanceOf : Nat → Option Nat) (command : ModN1SmCommand) : ModN1SmCommand :=
  { command with
    non3gppQosAssist :=
      if sNssaiAndDnnForPin && provides then
        qfis.filterMap fun qfi => (assistanceOf qfi).map (qfi, ·)
      else [] }

/-- Transparent PDU Session Modification Command sent without N2 SM info after QoS Notification
Control (step 3a). -/
def modSmfTransparentCommand (ctx : ModSessionContext) (ruleChanges : List ModQosRuleChange) :
    Option ModN2SmInfo × ModN1SmCommand :=
  (none,
   { pduSessionId := ctx.pduSessionId
     ruleChanges := ruleChanges
     sessionAmbr := ctx.sessionAmbr })

/-- A command the SMF sends transparently through the NG-RAN about the 5QI, GFBR and MFBR that
the NG-RAN currently fulfils. -/
structure ModFulfilledQosCommand where
  pduSessionId : Nat
  qfi : Nat
  fiveQi : Nat
  gfbr : Option Nat
  mfbr : Option Nat
  deriving DecidableEq, Repr

/-- After a QoS Notification Control, the SMF may need to send the UE, transparently through the
NG-RAN, a PDU Session Modification Command with the changed QoS parameters. -/
@[req "REQ-23502-4.3.3.2-054"]
def modSmfInformUeOfFulfilledQos (notificationReceived needed : Bool)
    (signalled fulfilled : ModQosProfile) (pduSessionId qfi : Nat) :
    Option ModFulfilledQosCommand :=
  let changed := signalled.fiveQi != fulfilled.fiveQi || signalled.gfbr != fulfilled.gfbr ||
    signalled.mfbr != fulfilled.mfbr
  if notificationReceived && needed && changed then
    some ⟨pduSessionId, qfi, fulfilled.fiveQi, fulfilled.gfbr, fulfilled.mfbr⟩
  else none

/-- SMF-to-AMF status notification carrying CN-assisted RAN parameters tuning (step 3c). -/
structure ModNsmfStatusNotify where
  pduSessionId : Nat
  cnAssistedRanParams : Option Nat := none
  deriving DecidableEq, Repr

/-- SMF builds step-3c CN-assisted RAN parameter tuning notification for UDM updates. -/
def modSmfNotifyCnTuning (pduSessionId : Nat) (tuning : Option Nat) : ModNsmfStatusNotify :=
  { pduSessionId := pduSessionId, cnAssistedRanParams := tuning }

/-- In an SMF requested modification due to SMF-Associated parameters updated by the UDM, the SMF
may provide the AMF with the CN assisted RAN parameters tuning that it derived. -/
@[req "REQ-23502-4.3.3.2-069"]
def modSmfProvideCnTuning (trigger : ModSmfTrigger) (provides : Bool) (derived : Option Nat)
    (pduSessionId : Nat) : Option ModNsmfStatusNotify :=
  if trigger == .udmSubscriptionUpdate && provides && derived.isSome then
    some (modSmfNotifyCnTuning pduSessionId derived)
  else none

/-- Outcome of the SMF handling a UE-initiated request in step 3a. -/
inductive ModSmfUeOutcome where
  | proceed (n2 : Option ModN2SmInfo) (n1 : ModN1SmCommand)
  | reject (cause : ModRejectCause)
  deriving DecidableEq, Repr

/-- SMF step handling a UE-initiated request: rejects if Non-3GPP Device Identifier is
unavailable according to PCF; otherwise produces N2 and N1 payloads. -/
@[req "REQ-23502-4.3.3.2-058"]
def modSmfHandleUeRequest (ctx : ModSessionContext) (req : ModUeRequest)
    (pcf : ModPcfDecision) (flowChanges : List ModQosFlowChange)
    (ruleChanges : List ModQosRuleChange) (alwaysOnPolicyOk : Bool)
    (provideUlProtoDesc : Bool) (edcDecision : ModEdcDecision) : ModSmfUeOutcome :=
  if req.non3gppDevConnInfo.isSome && !pcf.non3gppDeviceAvailable then
    .reject .non3gppDeviceUnavailable
  else
    let n2 := modSmfBuildN2Info ctx.pduSessionId ctx.sessionAmbr flowChanges
      false none (fun _ => none) (fun _ => none)
    let n1 := modSmfBuildN1Command ctx ruleChanges req.alwaysOnRequested alwaysOnPolicyOk
      false true provideUlProtoDesc req.pco.edcCap edcDecision [] req.portMgmtInfo
    .proceed (some n2) n1

/-! ## AMF forwarding and (R)AN processing (steps 4, 5, 6) -/

/-- N2 message sent by AMF to (R)AN in step 4. -/
structure ModAmfToRanMsg where
  pduSessionId : Nat
  n2Info : Option ModN2SmInfo
  n1Command : ModN1SmCommand
  deriving DecidableEq, Repr

/-- AMF step forwarding N2/N1 to (R)AN; buffers N1 when UE is CM-IDLE with ATC activated. -/
@[req "REQ-23502-4.3.3.2-045" "REQ-23502-4.3.3.2-050"]
def modAmfForwardToRan (ctx : ModSessionContext) (n2 : Option ModN2SmInfo)
    (n1 : ModN1SmCommand) : Option ModAmfToRanMsg × Option ModN1SmCommand :=
  if ctx.cmState == .idle && ctx.atcActive then
    (none, some n1)
  else
    (some { pduSessionId := ctx.pduSessionId, n2Info := n2, n1Command := n1 }, none)

/-- The AMF may send (`sends`) to the (R)AN the N2 message of step 4, with the N2 SM information
received from the SMF and the NAS message carrying the PDU Session Modification Command. No message
is built for a UE in CM-IDLE with ATC activated. -/
@[req "REQ-23502-4.3.3.2-070"]
def modAmfMaySendToRan (sends : Bool) (ctx : ModSessionContext) (n2 : Option ModN2SmInfo)
    (n1 : ModN1SmCommand) : Option ModAmfToRanMsg :=
  if sends then (modAmfForwardToRan ctx n2 n1).1 else none

/-- N2 PDU Session Ack returned by (R)AN to AMF in step 6. -/
structure ModN2Ack where
  pduSessionId : Nat
  wholeN2Failed : Bool := false
  acceptedQfis : List Nat := []
  rejectedQfis : List (Nat × ModQfiRejectReason) := []
  additionalAnTunnelInfo : Option Nat := none
  dcTunnelChange : ModDcTunnelChange := {}
  qosMonitoringRejected : Bool := false
  secondaryRatUsage : Option Nat := none
  pduSetHandlingSupported : Bool := false
  uli : ModUserLocationInfo
  n1Transported : Bool := true
  asReconfigured : Bool := false
  deriving DecidableEq, Repr

/-- Build the N2 Ack for an N1-only transparent transfer (no N2 SM info received). -/
def modRanN1OnlyAck (pduSessionId : Nat) (uli : ModUserLocationInfo)
    (secRatConfigured : Bool) (secRatUsage : Nat)
    (pduSetSupport hasCnTuning : Bool) : ModN2Ack :=
  { pduSessionId := pduSessionId
    wholeN2Failed := false
    acceptedQfis := []
    rejectedQfis := []
    additionalAnTunnelInfo := none
    dcTunnelChange := {}
    qosMonitoringRejected := false
    secondaryRatUsage := if secRatConfigured then some secRatUsage else none
    pduSetHandlingSupported := pduSetSupport
    uli := uli
    n1Transported := true
    asReconfigured := hasCnTuning }

/-- Partition requested QoS flows into accepted and rejected QFIs based on (R)AN checks. A
release cannot fail: TS 38.413 clause 8.2.3.2 reports failures only for flows to add or modify. -/
@[req "REQ-23502-4.3.3.2-079"]
def modRanPartitionFlows (flows : List ModN2FlowRequest)
    (rejectFn : Nat → Option ModQfiRejectReason) : List Nat × List (Nat × ModQfiRejectReason) :=
  let verdict := fun (f : ModN2FlowRequest) =>
    if f.op == .delete then none else rejectFn f.qfi
  let accepted := flows.filterMap fun f =>
    if (verdict f).isNone then some f.qfi else none
  let rejected := flows.filterMap fun f =>
    match verdict f with
    | some r => some (f.qfi, r)
    | none => none
  (accepted, rejected)

/-- Allocate an additional AN tunnel info when redundant transmission was not already active
and at least one flow requests redundant transmission. -/
@[req "REQ-23502-4.3.3.2-082"]
def modRanRedundantTunnel (pduSessionId : Nat) (redundantTxAlreadyActive : Bool)
    (flows : List ModN2FlowRequest) : Option Nat :=
  if !redundantTxAlreadyActive && flows.any (·.redundantTx) then some (pduSessionId + 200)
  else none

/-- Determine whether AS reconfiguration occurs from AN-specific signalling or CN-assisted
RAN parameters tuning. -/
def modRanAsReconfigured (hasN2Info hasCnTuning : Bool) : Bool :=
  hasN2Info || hasCnTuning

/-- (R)AN step function processing step 4 and generating the RRC action and step-6 N2 Ack. -/
def modRanProcessN2 (msg : ModAmfToRanMsg) (redundantTxAlreadyActive : Bool)
    (wholeN2Failed : Bool) (rejectFn : Nat → Option ModQfiRejectReason)
    (dcActive : Bool) (servingCellId psCellId : Nat)
    (dcChange : ModDcTunnelChange) (qosMonReject : Bool)
    (secRatConfigured : Bool) (secRatUsage : Nat)
    (pduSetSupport : Bool) (hasCnTuning : Bool) : ModN2Ack :=
  let uli := modRanBuildUli servingCellId dcActive psCellId
  match msg.n2Info with
  | none =>
    modRanN1OnlyAck msg.pduSessionId uli secRatConfigured secRatUsage pduSetSupport hasCnTuning
  | some n2 =>
    if wholeN2Failed then
      { pduSessionId := msg.pduSessionId
        wholeN2Failed := true
        acceptedQfis := []
        rejectedQfis := n2.flows.map (fun f => (f.qfi, .radioResources))
        additionalAnTunnelInfo := none
        dcTunnelChange := dcChange
        qosMonitoringRejected := qosMonReject
        secondaryRatUsage := if secRatConfigured then some secRatUsage else none
        pduSetHandlingSupported := pduSetSupport
        uli := uli
        n1Transported := false
        asReconfigured := modRanAsReconfigured false hasCnTuning }
    else
      let (accepted, rejected) := modRanPartitionFlows n2.flows rejectFn
      { pduSessionId := msg.pduSessionId
        wholeN2Failed := false
        acceptedQfis := accepted
        rejectedQfis := rejected
        additionalAnTunnelInfo := modRanRedundantTunnel msg.pduSessionId redundantTxAlreadyActive n2.flows
        dcTunnelChange := dcChange
        qosMonitoringRejected := qosMonReject
        secondaryRatUsage := if secRatConfigured then some secRatUsage else none
        pduSetHandlingSupported := pduSetSupport
        uli := uli
        n1Transported := true
        asReconfigured := modRanAsReconfigured true hasCnTuning }

/-- An established QoS flow status reported by the (R)AN, for congestion information monitoring or
ECN marking for L4S. -/
structure ModQosFlowStatus where
  qfi : Nat
  active : Bool
  deriving DecidableEq, Repr

/-- The content of the N2 PDU Session Ack that the (R)AN sends to the AMF. -/
structure ModRanSessionAck where
  pduSessionId : Nat
  acceptedQfis : List Nat
  rejectedQfis : List (Nat × ModQfiRejectReason)
  anTunnelInfo : Option Nat
  secondaryRatUsage : Option Nat
  tlContainers : List Nat
  batOffset : Option Nat
  periodicity : Option Nat
  qosFlowStatus : List ModQosFlowStatus
  pduSetHandlingSupport : Option Bool
  uli : ModUserLocationInfo
  deriving DecidableEq, Repr

/-- The items of the acknowledgement that come from the (R)AN itself. -/
structure ModRanAckItems where
  anTunnelInfo : Option Nat := none
  secondaryRatUsage : Option Nat := none
  tlContainers : List Nat := []
  batOffset : Option Nat := none
  periodicity : Option Nat := none
  qosFlowStatus : List ModQosFlowStatus := []
  pduSetHandlingSupport : Option Bool := none
  deriving DecidableEq, Repr

/-- The (R)AN may acknowledge the N2 PDU Session Request with an N2 PDU Session Ack listing the
accepted and rejected flows and carrying its own items and the user location. -/
@[req "REQ-23502-4.3.3.2-074"]
def modRanAcknowledge (acknowledges : Bool) (msg : ModAmfToRanMsg)
    (rejectFn : Nat → Option ModQfiRejectReason) (items : ModRanAckItems)
    (uli : ModUserLocationInfo) : Option ModRanSessionAck :=
  match msg.n2Info, acknowledges with
  | some n2, true =>
    let (accepted, rejected) := modRanPartitionFlows n2.flows rejectFn
    some ⟨msg.pduSessionId, accepted, rejected, items.anTunnelInfo, items.secondaryRatUsage,
      items.tlContainers, items.batOffset, items.periodicity, items.qosFlowStatus,
      items.pduSetHandlingSupport, uli⟩
  | _, _ => none

/-- Asked for QoS Monitoring, the (R)AN may indicate that it rejects to perform it. -/
@[req "REQ-23502-4.3.3.2-078"]
def modRanRejectQosMonitoring (requested rejects : Bool) (ack : ModN2Ack) : ModN2Ack :=
  { ack with qosMonitoringRejected := requested && rejects }

/-- With secondary RAT usage reporting configured by the PLMN, the NG-RAN node may provide the RAN
usage data report. -/
@[req "REQ-23502-4.3.3.2-080"]
def modRanProvideUsageReport (configured provides : Bool) (report : Nat) (ack : ModN2Ack) :
    ModN2Ack :=
  { ack with secondaryRatUsage := if configured && provides then some report else none }

/-- What the (R)AN sends to the UE after step 4. -/
structure ModRanToUeMsg where
  n1Command : ModN1SmCommand
  anReconfiguration : Option Nat
  deriving DecidableEq, Repr

/-- The (R)AN passes the N1 SM container to the UE. With N2 SM information it may also carry out an
AN specific reconfiguration (`reconfiguration` gives none when it needs none). When only the N1 SM
container was received, only it is sent. -/
@[req "REQ-23502-4.3.3.2-072"]
def modRanSendToUe (msg : ModAmfToRanMsg) (reconfiguration : ModN2SmInfo → Option Nat) :
    ModRanToUeMsg :=
  { n1Command := msg.n1Command, anReconfiguration := msg.n2Info.bind reconfiguration }

/-- The (R)AN may issue AN specific signalling with the UE related to the information received
from the SMF. -/
@[req "REQ-23502-4.3.3.2-071"]
def modRanIssueAnSignalling (issues : Bool) (n2 : Option ModN2SmInfo)
    (signallingFor : ModN2SmInfo → Nat) : Option Nat :=
  if issues then n2.map signallingFor else none

/-- The (R)AN may consider the updated CN assisted RAN parameters tuning to reconfigure the AS
parameters. -/
@[req "REQ-23502-4.3.3.2-073"]
def modRanReconfigureFromTuning (considers : Bool) (tuning : Option Nat)
    (reconfigure : Nat → Nat → Nat) (asParameters : Nat) : Nat :=
  match considers, tuning with
  | true, some t => reconfigure t asParameters
  | _, _ => asParameters

/-! ## SMF handling of N2 Ack and post-RAN N4 updates (steps 7, 8, 12, 13) -/

/-- Result of SMF processing the step-6 N2 Ack in step 7. -/
structure ModStep7Result where
  updatedContext : ModSessionContext
  rejectUeWithCause : Option ModRejectCause
  skipStep8 : Bool
  scheduleUeSyncMod : Bool
  rejectedQfis : List Nat
  deriving DecidableEq, Repr

/-- SMF step 7: handles whole-N2 failure; for a partial failure applies only the changes the
(R)AN accepted and schedules a separate NAS PDU Session Modification. A rejected QFI keeps the
configuration it had before the request, because the NG-RAN node falls back to it
(TS 38.413 clause 8.2.3.2): a rejected new flow is not added, an existing flow is not removed. -/
@[req "REQ-23502-4.3.3.2-083" "REQ-23502-4.3.3.2-084"]
def modSmfHandleN2Ack (ctx : ModSessionContext) (ueTriggered : Bool)
    (requestedFlows : List ModQosFlowChange) (requestedRules : List ModQosRuleChange)
    (ack : ModN2Ack) : ModStep7Result :=
  if ack.wholeN2Failed then
    { updatedContext := ctx
      rejectUeWithCause := if ueTriggered then some .n2SmFailure else none
      skipStep8 := true
      scheduleUeSyncMod := false
      rejectedQfis := ack.rejectedQfis.map (·.1) }
  else
    let rejQfis := ack.rejectedQfis.map (·.1)
    let acceptedFlowChgs := requestedFlows.filter (fun c => !rejQfis.contains c.qfi)
    let acceptedRuleChgs := requestedRules.filter (fun r => !rejQfis.contains r.rule.qfi)
    let flows := modApplyFlowChanges ctx.flows acceptedFlowChgs
    let rules := modApplyRuleChanges ctx.rules acceptedRuleChgs
    let newCtx : ModSessionContext :=
      { ctx with
        flows := flows
        rules := rules
        redundantTxActive := ctx.redundantTxActive || ack.additionalAnTunnelInfo.isSome }
    { updatedContext := newCtx
      rejectUeWithCause := none
      skipStep8 := false
      scheduleUeSyncMod := !rejQfis.isEmpty
      rejectedQfis := rejQfis }

/-- SMF step 8: the SMF may update (`updates`) the UPF with the rules of the new, modified or
removed QoS flows. The rules of new and modified flows are not sent again if step 2a already did
it. The flow-level ECN marking for L4S indicator is sent whenever marking at the PSA UPF is
enabled. -/
@[req "REQ-23502-4.3.3.2-085" "REQ-23502-4.3.3.2-086" "REQ-23502-4.3.3.2-087"]
def modSmfStep8N4 (pduSessionId : Nat) (updates alreadyUpdatedIn2a : Bool)
    (rules : List ModN4Rule) (enableEcnL4sAtUpf : Bool) (l4sQfi : Nat)
    (ack : ModN2Ack) (portMgmtInfo : Option Nat) : Option ModN4Request :=
  let baseRules :=
    if !updates then []
    else if alreadyUpdatedIn2a then rules.filter (fun r => r.op == .delete)
    else rules
  let finalRules :=
    if enableEcnL4sAtUpf then
      { qfi := l4sQfi, op := .modify, ecnL4sUpf := true } :: baseRules
    else baseRules
  if finalRules.isEmpty && ack.additionalAnTunnelInfo.isNone && portMgmtInfo.isNone then none
  else
    some {
      pduSessionId := pduSessionId
      rules := finalRules
      redundantAnTunnelInfo := ack.additionalAnTunnelInfo
      portMgmtInfo := portMgmtInfo
    }

/-- SMF step 12: optional N4 session modification, including Ethernet Packet Filter Set updates. -/
@[req "REQ-23502-4.3.3.2-088"]
def modSmfStep12N4 (ctx : ModSessionContext) (updateNeeded : Bool)
    (ethernetFilterUpdate : Bool) (qfi : Nat) : Option ModN4Request :=
  if !updateNeeded && !(ctx.pduType == .ethernet && ethernetFilterUpdate) then none
  else
    let ethRules :=
      if ctx.pduType == .ethernet && ethernetFilterUpdate then
        [{ qfi := qfi, op := .modify, ethernetFilterSetUpdate := true }]
      else []
    some { pduSessionId := ctx.pduSessionId, rules := ethRules }

/-- A change of the Ethernet Packet Filter Sets and forwarding rules of a PDU session. -/
structure ModEthernetFilterNotification where
  pduSessionId : Nat
  add : Bool
  packetFilterSets : List Nat
  forwardingRules : List Nat
  deriving DecidableEq, Repr

/-- For an Ethernet PDU Session, the SMF may notify the UPF to add (`add`) or remove Ethernet
Packet Filter Sets and forwarding rules. -/
@[req "REQ-23502-4.3.3.2-089"]
def modSmfNotifyEthernetFilters (ctx : ModSessionContext) (notifies add : Bool)
    (packetFilterSets forwardingRules : List Nat) : Option ModEthernetFilterNotification :=
  if ctx.pduType == .ethernet && notifies then
    some ⟨ctx.pduSessionId, add, packetFilterSets, forwardingRules⟩
  else none

/-- SMF step 13: notifies PCF of policy enforcement status and triggers user-plane
reconfiguration when step 1b was initiated by AF influence on traffic routing. -/
structure ModStep13Outcome where
  notifyPcf : Bool
  policyEnforced : Bool
  reconfigureUpForAf : Bool
  deriving DecidableEq, Repr

/-- SMF step 13 transition after step 12. -/
def modSmfStep13 (interactedWithPcf : Bool) (enforced : Bool)
    (afTrafficRoutingTrigger : Bool) : ModStep13Outcome :=
  { notifyPcf := interactedWithPcf
    policyEnforced := enforced
    reconfigureUpForAf := afTrafficRoutingTrigger }

/-- When step 1b was triggered to perform AF influence on traffic routing, the SMF may reconfigure
the User Plane of the PDU Session. -/
@[req "REQ-23502-4.3.3.2-090"]
def modSmfReconfigureUpForAf (trigger : ModPcfTrigger) (reconfigures : Bool)
    (reconfigure : List ModN4Rule → List ModN4Rule) (userPlane : List ModN4Rule) :
    List ModN4Rule :=
  if trigger == .afTrafficRouting && reconfigures then reconfigure userPlane else userPlane

/-- UE step 9: acknowledges PDU Session Modification Command and updates local QoS rules. -/
structure ModUeAck where
  pduSessionId : Nat
  appliedRuleChanges : List ModQosRuleChange
  portMgmtInfo : Option Nat := none
  deriving DecidableEq, Repr

/-- Apply received N1 SM command at the UE (step 9). -/
def modUeHandleCommand (ctx : ModSessionContext) (cmd : ModN1SmCommand) :
    ModSessionContext × ModUeAck :=
  let updated := { ctx with
    sessionAmbr := cmd.sessionAmbr
    alwaysOn := cmd.alwaysOnGranted.getD ctx.alwaysOn
    rules := modApplyRuleChanges ctx.rules cmd.ruleChanges }
  (updated,
   { pduSessionId := ctx.pduSessionId
     appliedRuleChanges := cmd.ruleChanges
     portMgmtInfo := cmd.portMgmtInfo })

/-- SMF step 11: marks deleted QoS flows (excluding the default QoS flow) as needing
synchronization when no UE response is received. -/
def modSmfHandleUeTimeout (ctx : ModSessionContext) (deletedNonDefaultQfis : List Nat)
    (ueResponded : Bool) : ModSessionContext :=
  if ueResponded then ctx
  else { ctx with pendingSyncDeletedQfis := ctx.pendingSyncDeletedQfis ++ deletedNonDefaultQfis }

/-! ## Home-routed roaming: V-SMF and H-SMF steps (clause 4.3.3.3) -/

/-- Request sent from V-SMF to H-SMF via `Nsmf_PDUSession_Update` (clause 4.3.3.3 step 1a). -/
structure ModVsmfToHsmfReq where
  pduSessionId : Nat
  pco : ModPco
  accessTypeCanChange : Bool
  targetAccessType : Option AccessType
  alwaysOnRequested : Bool
  requestedFlowChanges : List ModQosFlowChange
  deriving DecidableEq, Repr

/-- V-SMF step 1a: forwards UE request to H-SMF, preserving the access-type-can-change flag
received from AMF. -/
@[req "REQ-23502-4.3.3.3-001"]
def modVsmfHandleUeRequest (req : ModUeRequest) (amfAccessTypeCanChange : Bool)
    (targetAccess : Option AccessType) : ModVsmfToHsmfReq :=
  { pduSessionId := req.pduSessionId
    pco := req.pco
    accessTypeCanChange := amfAccessTypeCanChange
    targetAccessType := if amfAccessTypeCanChange then targetAccess else none
    alwaysOnRequested := req.alwaysOnRequested
    requestedFlowChanges := req.requestedFlowChanges }

/-- H-SMF step 1b/2: prepares `Npcf_SMPolicyControl_Update` Request including target access
type when access type can change. -/
@[req "REQ-23502-4.3.3.3-004"]
def modHsmfPolicyUpdate (pcfDeployed psDataOffEventProvisioned : Bool)
    (vreq : ModVsmfToHsmfReq) : Option ModSmfPolicyUpdateReq :=
  if !pcfDeployed then none
  else
    let psReport := if psDataOffEventProvisioned then vreq.pco.psDataOffStatus else none
    let targetAcc := if vreq.accessTypeCanChange then vreq.targetAccessType else none
    if psReport.isSome || targetAcc.isSome then
      some {
        pduSessionId := vreq.pduSessionId
        psDataOffStatus := psReport
        targetAccessType := targetAcc
      }
    else none

/-- Result of V-SMF evaluating QoS flow changes from H-SMF in step 3 of clause 4.3.3.3. -/
structure ModVsmfFilterResult where
  accepted : List ModQosFlowChange
  rejectedQfis : List Nat
  deriving DecidableEq, Repr

/-- V-SMF step 3: filters the QoS flows requested by H-SMF according to roaming agreements
and operator policies; supports full accept, full reject, or partial acceptance. -/
@[req "REQ-23502-4.3.3.3-005" "REQ-23502-4.3.3.3-006"]
def modVsmfFilterFlows (vsmfAllows : ModQosFlowChange → Bool)
    (requested : List ModQosFlowChange) : ModVsmfFilterResult :=
  let acc := requested.filter vsmfAllows
  let rej := (requested.filter (fun c => !vsmfAllows c)).map (·.qfi)
  { accepted := acc, rejectedQfis := rej }

/-- H-SMF step 15: applies the V-SMF response, modifying the PDU Session context with the
changes accepted by both V-SMF and (R)AN. A rejected QFI keeps its previous configuration. -/
@[req "REQ-23502-4.3.3.3-007"]
def modHsmfApplyUpdateResp (ctx : ModSessionContext) (vsmfRes : ModVsmfFilterResult)
    (ranRejectedQfis : List Nat) (ueUnreachable : Bool) : ModSessionContext × Bool :=
  let allRej := vsmfRes.rejectedQfis ++ ranRejectedQfis
  let flows := modApplyFlowChanges ctx.flows
    (vsmfRes.accepted.filter (fun c => !allRej.contains c.qfi))
  let pending := if ueUnreachable then ctx.pendingSyncDeletedQfis ++ allRej
                 else ctx.pendingSyncDeletedQfis
  let updated : ModSessionContext :=
    { ctx with
      flows := flows
      pendingSyncDeletedQfis := pending }
  let needLaterUeUpdate := !allRej.isEmpty
  (updated, needLaterUeUpdate)

/-! ## End-to-end procedure runners -/

/-- Execute one non-roaming / LBO PDU Session Modification pass across SMF, AMF, (R)AN,
UE and UPF. -/
def modRunNonRoaming (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ueRequestedAlwaysOn alwaysOnPolicyOk provideUlProtoDesc : Bool)
    (wholeN2Failed : Bool) (rejectFn : Nat → Option ModQfiRejectReason)
    (dcActive : Bool) (servingCellId psCellId : Nat) :
    ModStep7Result × ModN1SmCommand × ModN2Ack :=
  let n2 := modSmfBuildN2Info ctx.pduSessionId ctx.sessionAmbr flowChanges
    false none (fun _ => none) (fun _ => none)
  let n1 := modSmfBuildN1Command ctx ruleChanges ueRequestedAlwaysOn alwaysOnPolicyOk
    false true provideUlProtoDesc false .none [] none
  let amfMsg : ModAmfToRanMsg := { pduSessionId := ctx.pduSessionId, n2Info := some n2, n1Command := n1 }
  let ack := modRanProcessN2 amfMsg ctx.redundantTxActive wholeN2Failed rejectFn
    dcActive servingCellId psCellId {} false false 0 false false
  let res := modSmfHandleN2Ack ctx ueTriggered flowChanges ruleChanges ack
  (res, n1, ack)

/-! ## Key safety and protocol theorems -/

/-- A modification never changes the PDU session ID (non-roaming / LBO step 7). -/
theorem mod_preserves_session_id (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ack : ModN2Ack) :
    (modSmfHandleN2Ack ctx ueTriggered flowChanges ruleChanges ack).updatedContext.pduSessionId
      = ctx.pduSessionId := by
  unfold modSmfHandleN2Ack
  split <;> rfl

/-- A modification never changes the PDU session type (non-roaming / LBO step 7). -/
theorem mod_preserves_session_type (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ack : ModN2Ack) :
    (modSmfHandleN2Ack ctx ueTriggered flowChanges ruleChanges ack).updatedContext.pduType
      = ctx.pduType := by
  unfold modSmfHandleN2Ack
  split <;> rfl

/-- AMF indication handling never changes the PDU session ID or type. -/
theorem mod_amf_ind_preserves_id_and_type (ctx : ModSessionContext) (ind : ModAmfIndication) :
    (modSmfApplyAmfInd ctx ind).pduSessionId = ctx.pduSessionId ∧
    (modSmfApplyAmfInd ctx ind).pduType = ctx.pduType := by
  exact ⟨rfl, rfl⟩

/-- UE command handling never changes the PDU session ID or type. -/
theorem mod_ue_cmd_preserves_id_and_type (ctx : ModSessionContext) (cmd : ModN1SmCommand) :
    (modUeHandleCommand ctx cmd).1.pduSessionId = ctx.pduSessionId ∧
    (modUeHandleCommand ctx cmd).1.pduType = ctx.pduType := by
  exact ⟨rfl, rfl⟩

/-- Home-routed H-SMF update never changes the PDU session ID or type. -/
theorem mod_hr_preserves_id_and_type (ctx : ModSessionContext) (vsmfRes : ModVsmfFilterResult)
    (ranRej : List Nat) (unreach : Bool) :
    (modHsmfApplyUpdateResp ctx vsmfRes ranRej unreach).1.pduSessionId = ctx.pduSessionId ∧
    (modHsmfApplyUpdateResp ctx vsmfRes ranRej unreach).1.pduType = ctx.pduType := by
  exact ⟨rfl, rfl⟩

/-- End-to-end non-roaming modification preserves both PDU session ID and PDU session type. -/
theorem mod_run_preserves_id_and_type (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ueAo aoOk ulDesc wholeFail : Bool) (rejectFn : Nat → Option ModQfiRejectReason)
    (dc : Bool) (cell psc : Nat) :
    let res := (modRunNonRoaming ctx ueTriggered flowChanges ruleChanges ueAo aoOk ulDesc
      wholeFail rejectFn dc cell psc).1.updatedContext
    res.pduSessionId = ctx.pduSessionId ∧ res.pduType = ctx.pduType := by
  dsimp [modRunNonRoaming]
  exact ⟨mod_preserves_session_id _ _ _ _ _, mod_preserves_session_type _ _ _ _ _⟩

/-- Helper lemma: a change to another QFI leaves the flows of QFI `q` as they were. -/
private theorem filter_modApplyFlowChange (flows : List ModQosFlow) (chg : ModQosFlowChange)
    (q : Nat) (h : chg.qfi ≠ q) :
    (modApplyFlowChange flows chg).filter (·.qfi == q) = flows.filter (·.qfi == q) := by
  have hrm : (modRemoveFlowByQfi flows chg.qfi).filter (·.qfi == q) =
      flows.filter (·.qfi == q) := by
    unfold modRemoveFlowByQfi
    rw [List.filter_filter]
    apply List.filter_congr
    intro f _
    by_cases hf : f.qfi = q
    · simp [hf, Ne.symm h]
    · simp [hf]
  unfold modApplyFlowChange
  split
  · split
    · rw [List.filter_cons_of_neg (by simpa using h)]
      exact hrm
    · rfl
  · induction flows with
    | nil => rfl
    | cons f fs ih =>
      have hfs : (modRemoveFlowByQfi fs chg.qfi).filter (·.qfi == q) =
          fs.filter (·.qfi == q) := by
        unfold modRemoveFlowByQfi
        rw [List.filter_filter]
        apply List.filter_congr
        intro g _
        by_cases hg : g.qfi = q
        · simp [hg, Ne.symm h]
        · simp [hg]
      rw [List.map_cons, List.filter_cons, List.filter_cons, ih hfs]
      by_cases hc : f.qfi = chg.qfi
      · simp [hc, h]
      · simp [hc]
  · exact hrm

/-- Helper lemma: changes to other QFIs leave the flows of QFI `q` as they were. -/
private theorem filter_modApplyFlowChanges (chgs : List ModQosFlowChange)
    (flows : List ModQosFlow) (q : Nat) (h : ∀ c ∈ chgs, c.qfi ≠ q) :
    (modApplyFlowChanges flows chgs).filter (·.qfi == q) = flows.filter (·.qfi == q) := by
  induction chgs generalizing flows with
  | nil => rfl
  | cons c cs ih =>
    have hcs := ih (modApplyFlowChange flows c) (fun x hx => h x (List.mem_cons_of_mem c hx))
    exact hcs.trans (filter_modApplyFlowChange flows c q (h c List.mem_cons_self))

/-- A QoS flow rejected by (R)AN keeps, after step 7, the configuration it had before. -/
theorem mod_rejected_flows_keep_previous (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ack : ModN2Ack) (hNotWhole : ack.wholeN2Failed = false)
    (q : Nat) (hq : q ∈ ack.rejectedQfis.map (·.1)) :
    (modSmfHandleN2Ack ctx ueTriggered flowChanges ruleChanges ack).updatedContext.flows.filter
      (·.qfi == q) = ctx.flows.filter (·.qfi == q) := by
  simp only [modSmfHandleN2Ack, hNotWhole, Bool.false_eq_true, ↓reduceIte]
  apply filter_modApplyFlowChanges
  intro c hc heq
  have := (List.mem_filter.mp hc).2
  rw [heq, List.contains_iff_mem.mpr hq] at this
  simp at this

/-- In home-routed roaming, a QoS flow rejected by either V-SMF or (R)AN keeps the
configuration it had before in the updated H-SMF context. -/
theorem mod_hr_rejected_flows_keep_previous (ctx : ModSessionContext)
    (vsmfRes : ModVsmfFilterResult) (ranRej : List Nat) (unreach : Bool) (q : Nat)
    (hq : q ∈ vsmfRes.rejectedQfis ++ ranRej) :
    (modHsmfApplyUpdateResp ctx vsmfRes ranRej unreach).1.flows.filter (·.qfi == q) =
      ctx.flows.filter (·.qfi == q) := by
  unfold modHsmfApplyUpdateResp
  apply filter_modApplyFlowChanges
  intro c hc heq
  have := (List.mem_filter.mp hc).2
  rw [heq, List.contains_iff_mem.mpr hq] at this
  simp at this

/-- Every QoS rule change passed to `modSmfBuildN1Command` appears in the N1 SM command sent
to the UE (preserving rule identity and operation). -/
theorem mod_ue_informed_of_every_rule_change (ctx : ModSessionContext)
    (ruleChanges : List ModQosRuleChange)
    (ueAo aoOk hr vsmfOk ulDesc ueEdc : Bool) (edcDec : ModEdcDecision)
    (assist : List (Nat × Nat)) (pmi : Option Nat)
    (rc : ModQosRuleChange) (hrc : rc ∈ ruleChanges) :
    ∃ rc' ∈ (modSmfBuildN1Command ctx ruleChanges ueAo aoOk hr vsmfOk ulDesc
      ueEdc edcDec assist pmi).ruleChanges,
      rc'.op = rc.op ∧ rc'.rule = rc.rule := by
  unfold modSmfBuildN1Command
  dsimp only
  by_cases h : ulDesc = true
  · refine ⟨rc, ?_, rfl, rfl⟩
    simp only [h]
    exact List.mem_map.mpr ⟨rc, hrc, by simp [modSmfN1AttachUlProtoDesc]⟩
  · refine ⟨{ rc with ulProtocolDesc := none }, ?_, rfl, rfl⟩
    simp only [h]
    exact List.mem_map.mpr ⟨rc, hrc, by simp [modSmfN1AttachUlProtoDesc]⟩

/-- The N1 command preserves the exact count of QoS rule changes. -/
theorem mod_ue_informed_rule_count (ctx : ModSessionContext)
    (ruleChanges : List ModQosRuleChange)
    (ueAo aoOk hr vsmfOk ulDesc ueEdc : Bool) (edcDec : ModEdcDecision)
    (assist : List (Nat × Nat)) (pmi : Option Nat) :
    (modSmfBuildN1Command ctx ruleChanges ueAo aoOk hr vsmfOk ulDesc
      ueEdc edcDec assist pmi).ruleChanges.length = ruleChanges.length := by
  simp [modSmfBuildN1Command]

/-- Whenever (R)AN rejects one or more QFIs (without whole-N2 failure), the SMF schedules a
follow-up NAS PDU Session Modification to align the UE SM context. -/
@[req "REQ-23502-4.3.3.2-084"]
theorem mod_ran_reject_schedules_ue_sync (ctx : ModSessionContext) (ueTriggered : Bool)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ack : ModN2Ack) (hNotWhole : ack.wholeN2Failed = false)
    (hNonEmpty : ack.rejectedQfis ≠ []) :
    (modSmfHandleN2Ack ctx ueTriggered flowChanges ruleChanges ack).scheduleUeSyncMod = true := by
  simp only [modSmfHandleN2Ack, hNotWhole, Bool.false_eq_true, ↓reduceIte]
  cases hr : ack.rejectedQfis with
  | nil => exact absurd hr hNonEmpty
  | cons x xs => simp

/-- The UE never triggers a PDU Session Modification for a LADN when outside its availability area. -/
@[req "REQ-23502-4.3.3.2-003"]
theorem mod_ladn_outside_blocked (ctx : ModSessionContext) (inp : ModUeTriggerInput)
    (hLadn : ctx.isLadn = true) (hOut : inp.inLadnArea = false) :
    modUeBuildRequest ctx inp = none := by
  simp [modUeBuildRequest, modUeCanTrigger, hLadn, hOut]

/-- When PS Data Off status changes, it is included in PCO in the modification request. -/
@[req "REQ-23502-4.3.3.2-004" "REQ-23502-4.3.3.3-002"]
theorem mod_ps_data_off_in_pco (ctx : ModSessionContext) (inp : ModUeTriggerInput)
    (req : ModUeRequest) (hReq : modUeBuildRequest ctx inp = some req)
    (hChg : inp.psDataOffChanged = true) :
    req.pco.psDataOffStatus = some inp.psDataOffEnabled := by
  unfold modUeBuildRequest at hReq
  split at hReq
  · simp at hReq
  · simp at hReq
    subst hReq
    simp [modUeBuildPco, hChg]

/-- When a UE hosting EDC moves from EPS to 5GS for the first time, it indicates EDC support in PCO. -/
@[req "REQ-23502-4.3.3.2-008"]
theorem mod_edc_cap_on_eps_move (ctx : ModSessionContext) (inp : ModUeTriggerInput)
    (req : ModUeRequest) (hReq : modUeBuildRequest ctx inp = some req)
    (hMove : inp.firstMoveFromEps = true) (hEdc : inp.hostsEdc = true) :
    req.pco.edcCap = true := by
  unfold modUeBuildRequest at hReq
  split at hReq
  · simp at hReq
  · simp at hReq
    subst hReq
    simp [modUeBuildPco, hMove, hEdc]

/-- When PCF is deployed and the PS Data Off trigger is provisioned, a changed PS Data Off status
is reported to the PCF. -/
@[req "REQ-23502-4.3.3.2-006" "REQ-23502-4.3.3.3-003"]
theorem mod_smf_reports_ps_data_off (pduId : Nat) (pco : ModPco) (status ursp : Bool)
    (hSt : pco.psDataOffStatus = some status) :
    ∃ r, modSmfPolicyUpdate true true pduId pco ursp = some r ∧
      r.psDataOffStatus = some status := by
  refine ⟨⟨pduId, some status, ursp, none⟩, ?_, rfl⟩
  simp [modSmfPolicyUpdate, hSt]

/-- For CE mode B restriction changes, the extended NAS-SM timer indication is `true` iff
CE mode B is now unrestricted. -/
theorem mod_amf_ext_nas_sm_iff_unrestricted (pduId : Nat) (ce : ModCeModeBChange)
    (geoCfg : Bool) (geoId : Option Nat) (ind : ModAmfIndication) (ext : Bool)
    (hInd : modAmfCeModeB pduId ce geoCfg geoId = some ind)
    (hExt : ind.extendedNasSmTimer = some ext) :
    ext = !ce.currentRestricted := by
  unfold modAmfCeModeB at hInd
  dsimp only at hInd
  split at hInd
  · simp at hInd; subst hInd; simp at hExt
    rw [hExt]; simp
  · split at hInd
    · simp at hInd; obtain ⟨_, rfl⟩ := hInd; simp at hExt
    · simp at hInd

/-- When SMF receives an extended NAS-SM timer indication, it applies it to the session context. -/
@[req "REQ-23502-4.3.3.2-028"]
theorem mod_smf_uses_ext_nas_sm_timer (ctx : ModSessionContext) (ind : ModAmfIndication)
    (ext : Bool) (h : ind.extendedNasSmTimer = some ext) :
    (modSmfApplyAmfInd ctx ind).extendedNasSmTimer = ext := by
  simp [modSmfApplyAmfInd, h]

/-- Step 2 (PCF update) is skipped when the procedure is triggered by step 1b or 1d. -/
theorem mod_skip_pcf_on_1b_1d (dyn : Bool) (t : ModSmfTrigger) :
    modSmfNeedsPcfUpdate dyn .pcfInitiated = false ∧
    modSmfNeedsPcfUpdate dyn (.smfInitiated t) = false := by
  cases dyn <;> simp [modSmfNeedsPcfUpdate]

/-- When N6 Traffic Parameter measurements are requested and DL Periodicity is present, the N4
rule preserves both the measurement flag and the DL Periodicity. -/
@[req "REQ-23502-4.3.3.2-035"]
theorem mod_n4_n6_meas_includes_dl_periodicity (pcc : ModPccRule) (op : FlowOp)
    (per : Nat) (hMeas : pcc.n6TrafficMeasRequested = true)
    (hPer : pcc.dlPeriodicity = some per)
    (b1 b2 b3 b4 b5 : Bool) (tsn : Option Bool) :
    let rule := modSmfBuildN4Rule pcc op b1 b2 b3 b4 b5 tsn
    rule.n6TrafficMeas = true ∧ rule.dlPeriodicity = some per := by
  simp [modSmfBuildN4Rule, modSmfN4N6Meas, hMeas, hPer]

/-- When the UE requests an always-on PDU session modification, the Command always includes
the Always-on PDU Session Granted indication. -/
@[req "REQ-23502-4.3.3.2-044"]
theorem mod_always_on_ind_included (ctx : ModSessionContext) (ruleChanges : List ModQosRuleChange)
    (aoOk hr vsmfOk ulDesc ueEdc : Bool) (edcDec : ModEdcDecision)
    (assist : List (Nat × Nat)) (pmi : Option Nat) :
    (modSmfBuildN1Command ctx ruleChanges true aoOk hr vsmfOk ulDesc
      ueEdc edcDec assist pmi).alwaysOnGranted.isSome = true := by
  simp [modSmfBuildN1Command, modSmfN1AlwaysOnGranted]

/-- If the UE provided Non-3GPP Device Connection Info and PCF reports it unavailable, the SMF
rejects the request with `non3gppDeviceUnavailable`. -/
@[req "REQ-23502-4.3.3.2-058"]
theorem mod_reject_unavailable_non3gpp_dev (ctx : ModSessionContext) (req : ModUeRequest)
    (pcf : ModPcfDecision) (dev : ModNon3gppDevInfo)
    (flowChgs : List ModQosFlowChange) (ruleChgs : List ModQosRuleChange)
    (aoOk ulDesc : Bool) (edc : ModEdcDecision)
    (hDev : req.non3gppDevConnInfo = some dev) (hUnavail : pcf.non3gppDeviceAvailable = false) :
    modSmfHandleUeRequest ctx req pcf flowChgs ruleChgs aoOk ulDesc edc =
      .reject .non3gppDeviceUnavailable := by
  simp [modSmfHandleUeRequest, hDev, hUnavail]

/-- User Location Information includes the PSCell ID iff Dual Connectivity is active. -/
theorem mod_uli_dc_pscell (cell : Nat) (dc : Bool) (pscell : Nat) :
    (modRanBuildUli cell dc pscell).servingCellId = cell ∧
    (modRanBuildUli cell dc pscell).psCellId.isSome = dc := by
  cases dc <;> simp [modRanBuildUli]

/-- If redundant transmission was not active and any flow requests it, (R)AN allocates an
additional AN tunnel endpoint. -/
@[req "REQ-23502-4.3.3.2-082"]
theorem mod_ran_allocates_redundant_tunnel (msg : ModAmfToRanMsg) (n2 : ModN2SmInfo)
    (hN2 : msg.n2Info = some n2) (hAny : n2.flows.any (·.redundantTx) = true)
    (rejectFn : Nat → Option ModQfiRejectReason) (dc : Bool) (cell psc : Nat)
    (dcChg : ModDcTunnelChange) (qmr secCfg : Bool) (secU : Nat) (psSup tune : Bool) :
    (modRanProcessN2 msg false false rejectFn dc cell psc dcChg qmr secCfg secU psSup tune).additionalAnTunnelInfo.isSome = true := by
  simp [modRanProcessN2, modRanRedundantTunnel, hN2, hAny]

/-- Whole N2 SM failure on a UE-triggered modification rejects the UE and skips step 8. -/
@[req "REQ-23502-4.3.3.2-083"]
theorem mod_whole_n2_fail_rejects_ue (ctx : ModSessionContext)
    (flowChanges : List ModQosFlowChange) (ruleChanges : List ModQosRuleChange)
    (ack : ModN2Ack) (hFail : ack.wholeN2Failed = true) :
    let res := modSmfHandleN2Ack ctx true flowChanges ruleChanges ack
    res.rejectUeWithCause = some .n2SmFailure ∧ res.skipStep8 = true := by
  simp [modSmfHandleN2Ack, hFail]

/-- When ECN marking for L4S at PSA UPF is enabled in step 8, a flow-level indicator rule is
sent over N4. -/
@[req "REQ-23502-4.3.3.2-087"]
theorem mod_n4_ecn_l4s_indicator (pduId : Nat) (updates already : Bool) (rules : List ModN4Rule)
    (l4sQfi : Nat) (ack : ModN2Ack) (pmi : Option Nat) :
    ∃ req, modSmfStep8N4 pduId updates already rules true l4sQfi ack pmi = some req ∧
      ∃ r ∈ req.rules, r.qfi = l4sQfi ∧ r.ecnL4sUpf = true := by
  unfold modSmfStep8N4
  dsimp only
  simp only [↓reduceIte, List.isEmpty_cons, Bool.false_and]
  exact ⟨_, rfl, ⟨l4sQfi, .modify, false, none, false, false, none, none, false, false, false, none, true, false⟩,
    List.mem_cons_self, rfl, rfl⟩

/-- Home-routed: V-SMF forwards the access-type-can-change flag received from AMF. -/
@[req "REQ-23502-4.3.3.3-001"]
theorem mod_hr_vsmf_forwards_access_change (req : ModUeRequest) (canChg : Bool)
    (target : Option AccessType) :
    (modVsmfHandleUeRequest req canChg target).accessTypeCanChange = canChg := rfl

/-- Home-routed: when access type can change, H-SMF sends the target access type to the PCF. -/
@[req "REQ-23502-4.3.3.3-004"]
theorem mod_hr_hsmf_sends_target_access (vreq : ModVsmfToHsmfReq) (acc : AccessType)
    (psProv : Bool) (hCan : vreq.accessTypeCanChange = true)
    (hTgt : vreq.targetAccessType = some acc) :
    ∃ r, modHsmfPolicyUpdate true psProv vreq = some r ∧ r.targetAccessType = some acc := by
  refine ⟨⟨vreq.pduSessionId, if psProv then vreq.pco.psDataOffStatus else none, false, some acc⟩,
    ?_, rfl⟩
  simp [modHsmfPolicyUpdate, hCan, hTgt]

/-- Home-routed: V-SMF can accept a subset of requested QoS flows and reject the rest in the
same response (partitioning all requested flows). -/
theorem mod_hr_vsmf_partial_accept (vsmfAllows : ModQosFlowChange → Bool)
    (requested : List ModQosFlowChange) (c : ModQosFlowChange) (hc : c ∈ requested) :
    c ∈ (modVsmfFilterFlows vsmfAllows requested).accepted ∨
    c.qfi ∈ (modVsmfFilterFlows vsmfAllows requested).rejectedQfis := by
  unfold modVsmfFilterFlows
  dsimp only
  cases h : vsmfAllows c with
  | true =>
    left
    exact List.mem_filter.mpr ⟨hc, h⟩
  | false =>
    right
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [h]⟩, rfl⟩

/-- Rules unrelated to the updated Non-3GPP device ID remain unchanged after
`modUpdateNon3gppRules`. -/
theorem mod_pcf_updates_only_matching_non3gpp_rules (rules : List ModPccRule) (devId : Nat)
    (r : ModPccRule) (hr : r ∈ rules) (hOther : r.non3gppDeviceId ≠ some devId) :
    r ∈ modUpdateNon3gppRules rules devId := by
  unfold modUpdateNon3gppRules
  refine List.mem_map.mpr ⟨r, hr, ?_⟩
  simp [hOther]

/-- Every PCC rule associated with the updated Non-3GPP device ID is marked updated by the PCF. -/
theorem mod_pcf_updates_matching_non3gpp_rules (rules : List ModPccRule) (devId : Nat)
    (r : ModPccRule) (hr : r ∈ rules) (hMatch : r.non3gppDeviceId = some devId) :
    { r with updatedByUdr := true } ∈ modUpdateNon3gppRules rules devId := by
  unfold modUpdateNon3gppRules
  refine List.mem_map.mpr ⟨r, hr, ?_⟩
  simp [hMatch]

/-- Check that a flow's NG-RAN feature request contains at most one of ECN L4S at NG-RAN,
congestion information monitoring, or ECN L4S info for UPF (always true by construction). -/
theorem mod_ran_flow_feature_at_most_one (f : ModN2FlowRequest) :
    let count :=
      (if f.ngRanFeature == some .ecnL4sAtNgRan then 1 else 0) +
      (if f.ngRanFeature == some .congestionInfoMonitoring then 1 else 0) +
      (if f.ngRanFeature == some .ecnL4sAtUpfInfo then 1 else 0)
    count ≤ 1 := by
  cases f.ngRanFeature with
  | none => decide
  | some feat => cases feat <;> decide

/-- (R)AN always notifies the SMF when a QoS flow's AN resources are released, regardless of
whether notification control is configured. -/
theorem mod_ran_reports_release_always (pduSessionId qfi : Nat) (uli : ModUserLocationInfo) :
    (modRanReleaseFlow pduSessionId qfi uli).pduSessionId = pduSessionId ∧
    (modRanReleaseFlow pduSessionId qfi uli).qfi = qfi := ⟨rfl, rfl⟩

/-- Notice: SMF uses `modSmfStep12N4` to update Ethernet packet filter sets only for Ethernet
PDU sessions. -/
theorem mod_step12_ethernet_only (ctx : ModSessionContext) (qfi : Nat)
    (hNonEth : ctx.pduType ≠ .ethernet) :
    modSmfStep12N4 ctx false true qfi = none := by
  cases h : ctx.pduType <;> simp_all [modSmfStep12N4]

/-- Step 3a N2 info omits QoS profiles when deleting a QoS flow (carrying only the QFI). -/
@[req "REQ-23502-4.3.3.2-047"]
theorem mod_n2_delete_omits_profile (pduId ambr : Nat) (qfi : Nat) (p : Option ModQosProfile)
    (rtx : Bool) (dn3 : Option Bool) (dlSet : Bool) (cnT : Option Nat)
    (ngF : Nat → Option ModRanFlowFeature) (n3gF : Nat → Option ModNon3gppRanFeature) :
    ((modSmfBuildN2Info pduId ambr [⟨.delete, qfi, p, rtx, dn3⟩] dlSet cnT ngF n3gF).flows.map
      (fun f => (f.qfi, f.profile))) = [(qfi, none)] := rfl

/-- Distinct N3 tunnel allocation is suppressed unless the PCC rule carries TSC Assistance. -/
theorem mod_smf_n4_distinct_n3_requires_tsc (pcc : ModPccRule) (tsn : Option Bool)
    (hNoTsc : pcc.tscAssistance = false) :
    modSmfN4DistinctN3 pcc tsn = none := by
  simp [modSmfN4DistinctN3, hNoTsc]

/-- SMF skips UL Protocol Description attachment when operator policy disables it. -/
theorem mod_smf_n1_strips_ul_proto_desc (rc : ModQosRuleChange) :
    (modSmfN1AttachUlProtoDesc false rc).ulProtocolDesc = none := rfl

/-- SMF-initiated ECS, DNS, and EAS triggers are classified as UE configuration triggers. -/
theorem mod_smf_ue_config_triggers (ecs dns : Nat) :
    modSmfIsUeConfigTrigger (.ecsAddressUpdate ecs) = true ∧
    modSmfIsUeConfigTrigger (.dnsAddressUpdate dns) = true ∧
    modSmfIsUeConfigTrigger .easRediscoveryInd = true := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS23502
