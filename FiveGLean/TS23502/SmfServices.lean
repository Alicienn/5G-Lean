/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: SMF services (clause 5.2.8)

The information carried by the service operations and the rules those
operations impose, as executable definitions.
-/

namespace FiveGLean.TS23502.SmfServices

open FiveGLean.Spec

/-! ## Uses of Nsmf_PDUSession (5.2.8.2.1) -/

/-- How the UE came to be served by a new AMF. -/
inductive AmfChange where
  | plannedMaintenance | amfFailure | connectedMobility | idleMobility | noChange
  deriving DecidableEq, Repr

/-- The AMF-SMF associations `(PDU Session, SMF)` on which a new AMF can act, with the service
operations it uses: after a change for planned maintenance or AMF failure, and after inter AMF
mobility in CM-CONNECTED or CM-IDLE state. -/
@[req "REQ-23502-5.2.8.2.1-002" "REQ-23502-5.2.8.2.1-003" "REQ-23502-5.2.8.2.1-004"]
def newAmfAssociations (change : AmfChange) (associations : List (Nat × Nat)) :
    List ((Nat × Nat) × List String) :=
  match change with
  | .plannedMaintenance | .amfFailure | .connectedMobility | .idleMobility =>
    associations.map fun association =>
      (association, ["Nsmf_PDUSession_UpdateSMContext", "Nsmf_PDUSession_ReleaseSMContext"])
  | .noChange => []

/-- The roles of the two ends of an SMF service operation. -/
inductive SmfEnd where
  | amf | vSmf | hSmf | iSmf | smf
  deriving DecidableEq, Repr

/-- The AMF passes MO small data to the SMF: (sender, receiver, data). -/
@[req "REQ-23502-5.2.8.2.1-005"]
def passMoSmallDataFromAmf (data : Nat) : SmfEnd × SmfEnd × Nat := (.amf, .smf, data)

/-- Operations on a PDU Session between the V-SMF and the H-SMF. -/
inductive SessionOperation where
  | creation | deletion | modification
  deriving DecidableEq, Repr

/-- The service operation between V-SMF and H-SMF that creates, deletes or modifies a PDU
Session: (consumer, producer, operation). -/
@[req "REQ-23502-5.2.8.2.1-006"]
def vhSmfOperation : SessionOperation → SmfEnd × SmfEnd × String
  | .creation => (.vSmf, .hSmf, "Nsmf_PDUSession_Create")
  | .deletion => (.vSmf, .hSmf, "Nsmf_PDUSession_Release")
  | .modification => (.vSmf, .hSmf, "Nsmf_PDUSession_Update")

/-- MO small data goes from a V-SMF to the H-SMF, or from an I-SMF to the SMF. -/
@[req "REQ-23502-5.2.8.2.1-007"]
def passMoSmallData (sender : SmfEnd) (data : Nat) : Option (SmfEnd × SmfEnd × Nat) :=
  match sender with
  | .vSmf => some (.vSmf, .hSmf, data)
  | .iSmf => some (.iSmf, .smf, data)
  | _ => none

/-- MT small data goes from the H-SMF to a V-SMF, or from the SMF to an I-SMF. -/
@[req "REQ-23502-5.2.8.2.1-008"]
def passMtSmallData (receiver : SmfEnd) (data : Nat) : Option (SmfEnd × SmfEnd × Nat) :=
  match receiver with
  | .vSmf => some (.hSmf, .vSmf, data)
  | .iSmf => some (.smf, .iSmf, data)
  | _ => none

/-! ## Nsmf_PDUSession_Update (5.2.8.2.3) -/

/-- The optional inputs of Nsmf_PDUSession_Update listed in the text. -/
inductive UpdateInput where
  | ueLocation | ueTimeZone | anType | pduSessionRelease | servingNetwork
  | hSmfSmContextId | smfSmContextId | qosRulesAndFlowParameters | epsBearerContextsAndLinkedEbi
  | n9TunnelInfo | informationRequestedByUe | non3gppDeviceConnectionInfo | smCoreNetworkCapability
  | smMessageInformation | triggerPduRelease | startPauseCharging | stopPauseCharging
  | dnRequestContainer | doNotNotifyUe | ebiAllocationParameters | secondaryRatUsageData
  | accessTypeCanChange | extendedNasSmTimer | dnaiListOfIsmf | multiHomingSupport
  | ulclInsertion | ulclRemoval | localPsaIpv6Prefix | localPsaDnais | ulclTunnelInfo
  | n4Information | handoverComplete | relocationCancel
  deriving DecidableEq, Repr

/-- All optional inputs, in the order of the text. -/
def updateInputList : List UpdateInput :=
  [.ueLocation, .ueTimeZone, .anType, .pduSessionRelease, .servingNetwork, .hSmfSmContextId,
    .smfSmContextId, .qosRulesAndFlowParameters, .epsBearerContextsAndLinkedEbi, .n9TunnelInfo,
    .informationRequestedByUe, .non3gppDeviceConnectionInfo, .smCoreNetworkCapability,
    .smMessageInformation, .triggerPduRelease, .startPauseCharging, .stopPauseCharging,
    .dnRequestContainer, .doNotNotifyUe, .ebiAllocationParameters, .secondaryRatUsageData,
    .accessTypeCanChange, .extendedNasSmTimer, .dnaiListOfIsmf, .multiHomingSupport,
    .ulclInsertion, .ulclRemoval, .localPsaIpv6Prefix, .localPsaDnais, .ulclTunnelInfo,
    .n4Information, .handoverComplete, .relocationCancel]

/-- Whether an input may be sent from `sender` to `receiver`: inputs with a direction in the text
are limited to it, the others are not. -/
def updateInputDirection (input : UpdateInput) (sender receiver : SmfEnd) : Bool :=
  let towardsVisited := (sender == .hSmf && receiver == .vSmf)
  let towardsIntermediate := (sender == .smf && receiver == .iSmf)
  let fromVisited := (sender == .vSmf && receiver == .hSmf)
  let fromIntermediate := (sender == .iSmf && receiver == .smf)
  match input with
  | .hSmfSmContextId => towardsVisited
  | .smfSmContextId => towardsIntermediate
  | .qosRulesAndFlowParameters | .epsBearerContextsAndLinkedEbi | .smMessageInformation =>
    towardsVisited || towardsIntermediate
  | .n9TunnelInfo | .informationRequestedByUe | .non3gppDeviceConnectionInfo
  | .triggerPduRelease => fromVisited || fromIntermediate
  | .accessTypeCanChange => fromVisited || fromIntermediate || towardsIntermediate
  | .dnaiListOfIsmf | .ulclInsertion | .ulclRemoval | .localPsaIpv6Prefix | .localPsaDnais
  | .ulclTunnelInfo => fromIntermediate
  | .multiHomingSupport => towardsIntermediate
  | .n4Information => fromIntermediate || towardsIntermediate
  | _ => true

/-- The optional inputs of an Nsmf_PDUSession_Update from `sender` to `receiver`: those the sender
has and that may go in that direction. -/
@[req "REQ-23502-5.2.8.2.3-001"]
def updateInputs (sender receiver : SmfEnd) (has : UpdateInput → Bool) : List UpdateInput :=
  updateInputList.filter fun input => has input && updateInputDirection input sender receiver

/-! ## SM context creation, notification, retrieval and push (5.2.8.2.5 to 5.2.8.2.11) -/

/-- The UE identity of Nsmf_PDUSession_CreateSMContext. -/
structure CreateIdentity where
  supi : Nat
  pei : Nat
  supiNotAuthenticated : Bool
  deriving DecidableEq, Repr

/-- For emergency services of an unauthenticated UE with a USIM, the AMF provides both the SUPI
and the PEI and indicates that the SUPI has not been authenticated. `none`: another case. -/
@[req "REQ-23502-5.2.8.2.5-001"]
def emergencyUsimIdentity (emergency hasUsim authenticated : Bool) (supi pei : Nat) :
    Option CreateIdentity :=
  if emergency && hasUsim && !authenticated then
    some { supi := supi, pei := pei, supiNotAuthenticated := true }
  else none

/-- The SMF may update the SMF derived CN assisted RAN parameters tuning in the AMF. -/
@[req "REQ-23502-5.2.8.2.8-001"]
def smfNotifyRanTuning (tuning : Nat) (notifies : Bool) : Option (String × Nat) :=
  if notifies then some ("Nsmf_PDUSession_SMContextStatusNotify", tuning) else none

/-- The SMF may report a DDN Failure, with the NEF Correlation ID, to the AMF:
(receiver, NEF Correlation ID). -/
@[req "REQ-23502-5.2.8.2.8-002"]
def smfReportDdnFailure (failedCorrelationId : Option Nat) (reports : Bool) :
    Option (SmfEnd × Nat) :=
  if reports then failedCorrelationId.map fun id => (.amf, id) else none

/-- What makes a consumer request an SM context. -/
inductive ContextRequestTrigger where
  | epsInterworking | handover | smContextTransfer | iSmfChange | vSmfChange | oam | otherEvent
  deriving DecidableEq, Repr

/-- The request for an SM context: for EPS interworking, handover, SM Context transfer, a mobility
procedure with I-SMF or V-SMF change, or when triggered by OAM. -/
@[req "REQ-23502-5.2.8.2.10-001"]
def smContextRequest (trigger : ContextRequestTrigger) (smContextId : Nat) :
    Option (String × Nat) :=
  match trigger with
  | .otherEvent => none
  | _ => some ("Nsmf_PDUSession_ContextRequest", smContextId)

/-- A consumer may request the SM context for interworking, handover, context transfer, I-SMF or V-SMF change, or OAM, possibly only part of it. -/
@[req "REQ-23502-5.2.8.2.10-002"]
def requestContext (context : List String) (part : Option String) : List String :=
  match part with
  | some p => context.filter (· == p)
  | none => context

/-- The trace requirements of the SM context, with the identity of the OMC. -/
structure TraceRequirements where
  traceReference : Nat
  omcIdentity : Nat
  deriving DecidableEq, Repr

/-- The trace records of a PDU Session go to the OMC that the OMC identity of its trace
requirements names: (OMC, record). -/
@[req "REQ-23502-5.2.8.2.10-004"]
def traceRecordDestination (requirements : TraceRequirements) (record : Nat) : Nat × Nat :=
  (requirements.omcIdentity, record)

/-- The bit rate of a flow over the averaging window that ends at `now`, from the transfers
`(time, bits)`. -/
def bitRateOverWindow (transfers : List (Nat × Nat)) (now window : Nat) : Nat :=
  ((transfers.filter fun (time, _) => now < time + window && time ≤ now).map (·.2)).sum / window

/-- The guaranteed and the maximum bit rate are calculated over the averaging window: whether the
flow has at least its GFBR and at most its MFBR. -/
@[req "REQ-23502-5.2.8.2.10-005"]
def flowBitRates (gfbr mfbr window now : Nat) (transfers : List (Nat × Nat)) : Bool × Bool :=
  (gfbr ≤ bitRateOverWindow transfers now window,
    bitRateOverWindow transfers now window ≤ mfbr)

/-- A push of an SM context may be triggered by OAM, which names the PDU Session. -/
@[req "REQ-23502-5.2.8.2.11-001"]
def oamContextPush (oamRequest : Option Nat) : Option (String × Nat) :=
  oamRequest.map fun session => ("Nsmf_PDUSession_ContextPush", session)

/-! ## SMF exposure events (5.2.8.3) -/

/-- The UE address information of an allocation or change notification: the new address or prefix,
or which one has been released. -/
@[req "REQ-23502-5.2.8.3.1-001"]
def ueAddressReport (allocated released : Option Nat) : List (String × Nat) :=
  (allocated.map fun a => ("new", a)).toList ++ (released.map fun a => ("released", a)).toList

/-- The information of a PDU Session that an establishment or release notification may carry. -/
structure SessionInformation where
  pduSessionType : Nat
  dnn : String
  ueAddress : Option Nat
  ratType : Nat
  deriving DecidableEq, Repr

/-- The fields of a PDU Session Establishment or Release notification, those the SMF includes. -/
@[req "REQ-23502-5.2.8.3.1-003" "REQ-23502-5.2.8.3.1-004" "REQ-23502-5.2.8.3.1-005"
  "REQ-23502-5.2.8.3.1-006"]
def sessionEventReport (session : SessionInformation) (includes : String → Bool) :
    Option Nat × Option String × Option Nat × Option Nat :=
  (if includes "PDU Session Type" then some session.pduSessionType else none,
    if includes "DNN" then some session.dnn else none,
    if includes "UE IP address/Prefix" then session.ueAddress else none,
    if includes "RAT Type" then some session.ratType else none)

/-- What a user plane path of a PDU Session is made of. -/
structure UpPath where
  ueAddress : Nat
  dnai : Nat
  n6Routing : Nat
  deriving DecidableEq, Repr

/-- The UP path change event is due when the UE address or prefix, the DNAI or the N6 traffic
routing information has changed. -/
@[req "REQ-23502-5.2.8.3.1-007"]
def upPathChangeDue (source target : UpPath) : Bool :=
  source.ueAddress != target.ueAddress || source.dnai != target.dnai ||
    source.n6Routing != target.n6Routing

/-- Types of an SMF event notification. -/
inductive NotificationType where
  | early | late
  deriving DecidableEq, Repr

/-- The content of an UP path change notification: its type and, for the source and the target UP
path, each item that has changed, as (source, target). -/
structure UpPathReport where
  notificationType : NotificationType
  dnai : Option (Nat × Nat)
  ueAddress : Option (Nat × Nat)
  n6Routing : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Builds the UP path change notification. -/
@[req "REQ-23502-5.2.8.3.1-009" "REQ-23502-5.2.8.3.1-010" "REQ-23502-5.2.8.3.1-011"
  "REQ-23502-5.2.8.3.1-012"]
def upPathReport (type : NotificationType) (source target : UpPath) : UpPathReport :=
  let changed (old new : Nat) : Option (Nat × Nat) := if old != new then some (old, new) else none
  { notificationType := type,
    dnai := changed source.dnai target.dnai,
    ueAddress := changed source.ueAddress target.ueAddress,
    n6Routing := changed source.n6Routing target.n6Routing }

/-- The candidate DNAIs of the PDU Session for the source and the target UP path, carried when
they have changed, as (source, target). -/
@[req "REQ-23502-5.2.8.3.1-013"]
def candidateDnaiReport (source target : List Nat) : Option (List Nat × List Nat) :=
  if source != target then some (source, target) else none

/-- A change of common EAS is notified when the common EAS differs from the previous one. -/
@[req "REQ-23502-5.2.8.3.1-014"]
def commonEasChangeReport (previous current : Option Nat) : Option (Option Nat) :=
  if previous != current then some current else none

/-- The Simultaneous Connectivity failure notification: at an edge relocation where simultaneous
connectivity over the source and target PSA is not possible. -/
@[req "REQ-23502-5.2.8.3.1-015"]
def connectivityFailureReport (edgeRelocation simultaneousPossible : Bool) : Option String :=
  if edgeRelocation && !simultaneousPossible then some "Simultaneous Connectivity failure"
  else none

/-- The QoS Monitoring report may carry the results for the QoS parameters to be measured. -/
@[req "REQ-23502-5.2.8.3.1-016"]
def qosMonitoringReport (toMeasure : List Nat) (results : List (Nat × Nat)) (includes : Bool) :
    Option (List (Nat × Nat)) :=
  if includes then some (results.filter fun (parameter, _) => toMeasure.contains parameter)
  else none

/-- Whether the SMF sends the QoS Monitoring notification: for an explicit subscription and, if it
does so, for the implicit subscription the PCF makes on behalf of the NEF or AF by setting PCC
rules. -/
@[req "REQ-23502-5.2.8.3.1-017"]
def qosMonitoringNotified (explicit implicitByPccRule smfSends : Bool) : Bool :=
  explicit || (implicitByPccRule && smfSends)

/-- The Access Types of a Change of Access Type notification: the new one, and for a MA PDU
Session possibly both that the user is currently using, the new one first. -/
@[req "REQ-23502-5.2.8.3.1-018"]
def accessTypeChangeReport (multiAccess : Bool) (new : Nat) (other : Option Nat)
    (includesBoth : Bool) : List Nat :=
  match multiAccess && includesBoth, other with
  | true, some second => [new, second]
  | _, _ => [new]

/-- The content of a PLMN change notification. -/
structure PlmnChangeReport where
  newPlmn : Nat
  localOffloadPossible : Option Bool
  hplmnDnnSnssai : Option (String × Nat)
  deriving DecidableEq, Repr

/-- Builds the PLMN change notification: the new PLMN and, if indicated, whether local offload is
possible (towards the HPLMN, or a VPLMN where HR-SBO is supported and allowed) and the DNN and
S-NSSAI of the HPLMN. -/
@[req "REQ-23502-5.2.8.3.1-019" "REQ-23502-5.2.8.3.1-020" "REQ-23502-5.2.8.3.1-021"]
def plmnChangeReport (newPlmn hplmn : Nat) (hrSboSupportedAndAllowed : Nat → Bool)
    (hplmnDnnSnssai : String × Nat) (indicatesOffload indicatesDnn : Bool) : PlmnChangeReport :=
  { newPlmn := newPlmn,
    localOffloadPossible :=
      if indicatesOffload then some (newPlmn == hplmn || hrSboSupportedAndAllowed newPlmn)
      else none,
    hplmnDnnSnssai := if indicatesDnn then some hplmnDnnSnssai else none }

/-- A change of Satellite backhaul category is notified with the new category. -/
@[req "REQ-23502-5.2.8.3.1-022"]
def satelliteCategoryReport (previous current : Nat) : Option Nat :=
  if previous != current then some current else none

/-- What happened to a downlink packet in the core network. -/
inductive PacketFate where
  | bufferedExtended (estimatedMaximumWait : Nat)
  | discarded
  | transmitted
  deriving DecidableEq, Repr

/-- Sources whose packets have been reported or held: the first buffered and the first discarded
packet of each source have been reported. -/
structure DeliveryHistory where
  buffered : List Nat
  discarded : List Nat
  transmitted : List Nat
  deriving DecidableEq, Repr

/-- The downlink data delivery status to report for a packet of `source`: the first packet of the
source in extended buffering (with the estimated maximum wait time), the first discarded, and the
first transmitted after packets of that source were buffered or discarded. -/
@[req "REQ-23502-5.2.8.3.1-023" "REQ-23502-5.2.8.3.1-024" "REQ-23502-5.2.8.3.1-025"
  "REQ-23502-5.2.8.3.1-026"]
def deliveryStatusReport (history : DeliveryHistory) (source : Nat) (fate : PacketFate) :
    Option (Nat × PacketFate) :=
  match fate with
  | .bufferedExtended _ =>
    if history.buffered.contains source then none else some (source, fate)
  | .discarded => if history.discarded.contains source then none else some (source, fate)
  | .transmitted =>
    if (history.buffered.contains source || history.discarded.contains source) &&
        !history.transmitted.contains source then some (source, fate)
    else none

/-! ### QoS Flow events -/

/-- Targets of the QoS Flow events. -/
inductive QosTarget where
  | pduSession (id : Nat)
  | supi (supi : Nat)
  | internalGroup (id : Nat)
  | anyUe
  deriving DecidableEq, Repr

/-- How the traffic of a QoS Flow is identified. -/
inductive TrafficIdentification where
  | applicationId (id : String)
  | ipPacketFilterSet (filters : List Nat)
  | ethernetPacketFilterSet (filters : List Nat)
  deriving DecidableEq, Repr

/-- A QoS Flow with the data of its PDU Session. `qos` is the 5QI or the QoS Characteristics. -/
structure FlowData where
  qfi : Nat
  traffic : TrafficIdentification
  qos : Nat ⊕ List Nat
  maxPacketLossRate : Option Nat
  gfbr : Option Nat
  mfbr : Option Nat
  dnn : String
  snssai : Nat
  pduSessionId : Nat
  supi : Nat

/-- The content of a QFI allocation notification. -/
structure QfiReport where
  qfi : Nat
  traffic : TrafficIdentification
  qos : Nat ⊕ List Nat
  maxPacketLossRate : Option Nat
  gfbr : Option Nat
  mfbr : Option Nat
  dnn : String
  snssai : Nat
  pduSessionId : Option Nat
  supi : Option Nat

/-- Builds the QFI allocation notification: for a PDU Session or SUPI target the QoS attributes,
rates, DNN and S-NSSAI; for an Internal-Group-Id or any UE also the PDU Session ID and the SUPI.
`includesRates` is the sender's choice to send the optional loss and bit rates. -/
@[req "REQ-23502-5.2.8.3.1-027" "REQ-23502-5.2.8.3.1-028" "REQ-23502-5.2.8.3.1-029"
  "REQ-23502-5.2.8.3.1-030"]
def qfiAllocationReport (target : QosTarget) (flow : FlowData) (includesRates : Bool) :
    QfiReport :=
  let many := match target with
    | .internalGroup _ | .anyUe => true
    | _ => false
  { qfi := flow.qfi, traffic := flow.traffic, qos := flow.qos,
    maxPacketLossRate := if includesRates then flow.maxPacketLossRate else none,
    gfbr := if includesRates then flow.gfbr else none,
    mfbr := if includesRates then flow.mfbr else none,
    dnn := flow.dnn, snssai := flow.snssai,
    pduSessionId := if many then some flow.pduSessionId else none,
    supi := if many then some flow.supi else none }

/-- The QoS Flow change event is due whenever application traffic is bound to an existing QoS
Flow, or the QoS parameters of the flow it is bound to are modified. -/
@[req "REQ-23502-5.2.8.3.1-031"]
def qosFlowChangeDue (boundToExistingFlow boundFlowParametersModified : Bool) : Bool :=
  boundToExistingFlow || boundFlowParametersModified

/-- The targets of the QoS Flow change and deallocation events: a SUPI, an Internal-Group-Id or
any UE. -/
@[req "REQ-23502-5.2.8.3.1-032" "REQ-23502-5.2.8.3.1-035"]
def changeEventTargetAllowed : QosTarget → Bool
  | .supi _ | .internalGroup _ | .anyUe => true
  | .pduSession _ => false

/-- Change and deallocation notifications carry the parameters of the QFI allocation event. -/
@[req "REQ-23502-5.2.8.3.1-033" "REQ-23502-5.2.8.3.1-036"]
def relatedFlowReport (target : QosTarget) (flow : FlowData) (includesRates : Bool) : QfiReport :=
  qfiAllocationReport target flow includesRates

/-- The QFI deallocation notifications: one for each QoS Flow that has been released. -/
@[req "REQ-23502-5.2.8.3.1-034"]
def qfiDeallocations (before after : List Nat) : List Nat :=
  before.filter fun qfi => !after.contains qfi

/-! ### Subscription, targets and acknowledgement -/

/-- UPF exposure events that can be subscribed through the SMF. -/
inductive UpfEvent where
  | qosMonitoring | userDataUsageMeasures | userDataUsageTrends
  deriving DecidableEq, Repr

/-- The indirect subscription to a UPF event through the SMF, by Nsmf_EventExposure: the request
to the SMF carries the subscribed UPF event. -/
@[req "REQ-23502-5.2.8.3.1-037" "REQ-23502-5.2.8.3.1-038"]
def indirectUpfSubscription (event : UpfEvent) (subscribes : Bool) :
    Option (String × SmfEnd × UpfEvent) :=
  if subscribes then some ("Nsmf_EventExposure", .smf, event) else none

/-- The targets of SMF event reporting. -/
inductive SmfTarget where
  | pduSession (id : Nat)
  | ue (supi : Nat)
  | group (internalGroupId : Nat)
  | anyUe (dnn : Option String)
  | anySession
  deriving DecidableEq, Repr

/-- A PDU Session as a reporting target sees it. -/
structure TargetedSession where
  id : Nat
  supi : Nat
  internalGroups : List Nat
  dnn : String

/-- Whether an event on a PDU Session is reported for a target: that PDU Session, that UE, a UE of
that Internal Group, any UE (for instance on a DNN) or any PDU Session. -/
@[req "REQ-23502-5.2.8.3.1-039"]
def targetMatches (target : SmfTarget) (session : TargetedSession) : Bool :=
  match target with
  | .pduSession id => session.id == id
  | .ue supi => session.supi == supi
  | .group id => session.internalGroups.contains id
  | .anyUe dnn =>
    match dnn with
    | some name => session.dnn == name
    | none => true
  | .anySession => true

/-- The events whose notification a consumer NF acknowledges. -/
inductive AcknowledgedEvent where
  | upPathChange | other
  deriving DecidableEq, Repr

/-- The event-specific information of the acknowledgement of an event notification: for a UP path
change event, possibly the N6 traffic routing information related to the target DNAI, as
(DNAI, routing information). -/
@[req "REQ-23502-5.2.8.3.1-040" "REQ-23502-5.2.8.3.1-041"]
def eventAcknowledgement (event : AcknowledgedEvent) (targetDnai : Nat)
    (routing : Nat → Option Nat) (provides : Bool) : Option (Nat × Nat) :=
  if event == .upPathChange && provides then
    (routing targetDnai).map fun information => (targetDnai, information)
  else none

/-- An AMF whose handling of an event notification failed puts the corresponding cause value in
the result indication. -/
@[req "REQ-23502-5.2.8.3.2-001"]
def amfEventResultCause (consumer : SmfEnd) (failureCause : Option Nat) : Option Nat :=
  if consumer == .amf then failureCause else none

/-- The optional inputs of Nsmf_EventExposure_AppRelocationInfo. -/
structure AppRelocationInformation where
  eventParameters : Option Nat
  startUplinkBuffering : Option Bool
  easIpReplacement : Option (Nat × Nat)
  flowDescription : Option (List Nat)
  deriving DecidableEq, Repr

/-- Builds the inputs: the event specific parameters, the indication that buffering of uplink
traffic should start, the EAS IP replacement (old, new) and the flow description, each when the
consumer has it. -/
@[req "REQ-23502-5.2.8.3.2A-001"]
def appRelocationInformation (parameters : Option Nat) (bufferUplink : Bool)
    (oldEas newEas : Option Nat) (flows : List Nat) : AppRelocationInformation :=
  { eventParameters := parameters,
    startUplinkBuffering := if bufferUplink then some true else none,
    easIpReplacement := oldEas.bind fun old => newEas.map fun new => (old, new),
    flowDescription := if flows.isEmpty then none else some flows }

end FiveGLean.TS23502.SmfServices
