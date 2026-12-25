/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.NodeProc

/-!
# TS 23.502: SMF and UPF interactions (clause 4.4)

Executable model of the N4 reporting, association management, PFD management and
pause of charging procedures. The protocol encoding is in TS 29.244
(`FiveGLean/TS29244/`), whose node identifiers and association table helpers are
reused here.
-/

namespace FiveGLean.TS23502.N4

open FiveGLean.Spec
open FiveGLean.TS29244 (NodeId AppId assocLookup assocSet assocErase)

/-- When the UPF supports the event exposure service, the SMF includes the DNN and the S-NSSAI in
the N4 Session Establishment. -/
@[req "REQ-23502-4.4.1.2-001"]
def establishmentSliceInfo (upfSupportsEventExposure : Bool) (dnn : String) (snssai : Nat) :
    Option (String × Nat) :=
  if upfSupportsEventExposure then some (dnn, snssai) else none

/-- Triggers of an N4 session level report. -/
inductive Trigger where
  | measurement
  | startOfTraffic (pdr : Nat)
  | stopOfTraffic (pdr : Nat)
  | firstDownlinkNoTunnel (qfi : Nat) (dscp : Option Nat)
  | inactivity (seconds : Nat)
  | tscManagement
  | discardedDownlink (pdr : Nat)
  | bufferedDownlink (pdr : Nat)
  | n6TrafficParameters (qfi : Nat)
  deriving DecidableEq, Repr

/-- What the SMF asked the UPF to report. -/
structure Subscriptions where
  trafficDetection : Bool
  inactivityTimer : Option Nat
  discardedDetection : Bool
  bufferedDetection : Bool
  n6Parameters : Bool
  upfBuffers : Bool
  deriving DecidableEq, Repr

/-- A first downlink packet without N3/N9 tunnel, buffered by the UPF, is
reported with its QoS Flow, and with its DSCP when the PDU Session type is IP. -/
@[req "REQ-23502-4.4.2.2-004" "REQ-23502-4.4.2.2-005"]
def firstDownlinkReport (s : Subscriptions) (tunnelExists ipType : Bool) (qfi dscp : Nat) :
    Option Trigger :=
  if s.upfBuffers && !tunnelExists then
    some (.firstDownlinkNoTunnel qfi (if ipType then some dscp else none))
  else none

/-- Inactivity is reported after the period given by the SMF's Inactivity Timer. -/
@[req "REQ-23502-4.4.2.2-006"]
def inactivityReport (s : Subscriptions) (idleSeconds : Nat) : Option Trigger :=
  s.inactivityTimer.bind fun t => if t ≤ idleSeconds then some (.inactivity idleSeconds) else none

/-- Discarded and buffered downlink traffic are reported when requested. -/
@[req "REQ-23502-4.4.2.2-008" "REQ-23502-4.4.2.2-009"]
def deliveryStatusReport (s : Subscriptions) (discarded : Bool) (pdr : Nat) : Option Trigger :=
  if discarded then
    if s.discardedDetection then some (.discardedDownlink pdr) else none
  else if s.bufferedDetection then some (.bufferedDownlink pdr) else none

/-- Which node starts an N4 procedure. -/
inductive Side where
  | smf
  | upf
  deriving DecidableEq, Repr

/-- The content of an N4 session level report. -/
structure SessionReport (α : Type) where
  /-- The reporting node. -/
  sender : Side
  /-- The node reported to. -/
  receiver : Side
  /-- What is reported. -/
  content : α
  deriving DecidableEq, Repr

/-- When the SMF requested traffic detection and the UPF detects the start or the stop of traffic
for a PDR, the UPF reports it to the SMF with the PDR rule ID (carried by the trigger). -/
@[req "REQ-23502-4.4.2.2-002" "REQ-23502-4.4.2.2-003"]
def trafficDetectionReport (s : Subscriptions) (detected : Trigger) :
    Option (SessionReport Trigger) :=
  match detected with
  | .startOfTraffic _ | .stopOfTraffic _ =>
    if s.trafficDetection then some ⟨.upf, .smf, detected⟩ else none
  | _ => none

/-- The UPF collects measurement information and reports it to the SMF. -/
@[req "REQ-23502-4.4.2.2-001"]
def measurementReport (collected : List Nat) : Option (SessionReport (List Nat)) :=
  if collected.isEmpty then none else some ⟨.upf, .smf, collected⟩

/-- When TSC management information is available, the UPF provides it to the SMF. -/
@[req "REQ-23502-4.4.2.2-007"]
def tscManagementReport (information : Option (List Nat)) : Option (SessionReport (List Nat)) :=
  information.map fun i => ⟨.upf, .smf, i⟩

/-- The N6 traffic parameters of one QoS Flow. -/
structure N6TrafficParameters where
  /-- The QoS Flow. -/
  qfi : Nat
  /-- N6 jitter range associated with the downlink periodicity. -/
  jitterRange : Nat × Nat
  /-- Downlink periodicity. -/
  dlPeriodicity : Nat
  /-- Uplink or downlink periodicity, when the UPF has it. -/
  periodicity : Option Nat
  deriving DecidableEq, Repr

/-- For a QoS Flow whose N6 traffic parameters the SMF asked for, the UPF reports them. -/
@[req "REQ-23502-4.4.2.2-010"]
def n6TrafficReport (requestedQfis : List Nat) (measured : N6TrafficParameters) :
    Option (SessionReport N6TrafficParameters) :=
  if requestedQfis.contains measured.qfi then some ⟨.upf, .smf, measured⟩ else none

/-- State of one N4 association. -/
structure Association where
  peerFeatures : List Nat
  resources : Nat
  n6DelayAssistance : Bool
  deriving DecidableEq, Repr

/-- The N4 associations of a node, by peer. -/
abbrev Associations := List (NodeId × Association)

/-- The SMF establishes an N4 association only with a UPF that supports F-TEID allocation. -/
@[req "REQ-23502-4.4.3.1-003"]
def associateIfFteid (table : Associations) (upf : NodeId) (features : List Nat)
    (upfSupportsFteid : Bool) : Option Associations :=
  if upfSupportsFteid then some (assocSet table upf ⟨features, 0, false⟩) else none

/-- An N4 Association Setup Response. -/
structure SetupResponse where
  /-- The node that answers. -/
  sender : Side
  /-- Its supported functionalities. -/
  features : List Nat
  deriving DecidableEq, Repr

/-- The node that receives an N4 Association Setup Request records the requester's supported
functionalities and answers with a setup response carrying its own. -/
@[req "REQ-23502-4.4.3.1-001" "REQ-23502-4.4.3.1-004" "REQ-23502-4.4.3.1-008"]
def onSetupRequest (receiver : Side) (table : Associations) (requester : NodeId)
    (requesterFeatures ownFeatures : List Nat) : Associations × SetupResponse :=
  (assocSet table requester ⟨requesterFeatures, 0, false⟩, ⟨receiver, ownFeatures⟩)

/-- An N4 Association Setup Request of the SMF. -/
structure SetupRequest where
  /-- Sender. -/
  sender : Side
  /-- Receiver. -/
  receiver : Side
  /-- Supported functionalities of the sender. -/
  features : List Nat
  /-- DN endpoint towards which the UPF is asked to measure the N6 delay. -/
  n6DelayEndpoint : Option String
  deriving DecidableEq, Repr

/-- The setup request of the SMF may ask the UPF to measure the N6 delay towards an endpoint in
the DN. -/
@[req "REQ-23502-4.4.3.1-006"]
def smfSetupRequest (features : List Nat) (n6Endpoint : Option String) : SetupRequest :=
  ⟨.smf, .upf, features, n6Endpoint⟩

/-- An association setup is answered with a setup response and both sides record the peer's
supported functionalities. The SMF may always start it, the UPF only when the two nodes
additionally support an association initiated by the UPF. -/
@[req "REQ-23502-4.4.3.1-002"]
def setup (upfInitiationSupported : Bool) (table : Associations) (initiator : Side)
    (peer : NodeId) (features : List Nat) : Associations × Bool :=
  if initiator == .smf || upfInitiationSupported then
    (assocSet table peer ⟨features, 0, false⟩, true)
  else (table, false)

/-- Every setup request that the SMF starts is accepted. -/
theorem setup_smf_accepted (u : Bool) (t : Associations) (p : NodeId) (f : List Nat) :
    (setup u t .smf p f).2 = true := rfl

/-- The UPF may set the association up before the first session on it. -/
@[req "REQ-23502-4.4.3.1-007"]
def upfMayInitiateSetup (sessionsOnUpf : Nat) (alreadyAssociated : Bool) : Bool :=
  sessionsOnUpf == 0 && !alreadyAssociated

/-- Time domains for which the UPF reports clock drift: all of them when the SMF
omits the Time domain number. -/
@[req "REQ-23502-4.4.3.1-005"]
def driftDomains (requested : Option Nat) (connected : List Nat) : List Nat :=
  match requested with
  | none => connected
  | some d => connected.filter (· == d)

/-- An update modifies an existing association, may come from either side and may
update supported features, available resources or N6 delay assistance. -/
@[req "REQ-23502-4.4.3.2-001"]
def update (table : Associations) (_initiator : Side) (peer : NodeId)
    (f : Association → Association) : Option Associations :=
  (assocLookup table peer).map fun a => assocSet table peer (f a)

/-- What an N4 Association Update changes in the UP function. -/
inductive UpChange where
  /-- Supported features. -/
  | features (supported : List Nat)
  /-- Available resources. -/
  | resources (available : Nat)
  deriving DecidableEq, Repr

/-- The UPF or the SMF initiates an update of the supported features or of the available
resources of the UP function. -/
@[req "REQ-23502-4.4.3.2-002"]
def updateUpFunction (table : Associations) (initiator : Side) (peer : NodeId)
    (change : UpChange) : Option Associations :=
  update table initiator peer fun a =>
    match change with
    | .features f => { a with peerFeatures := f }
    | .resources r => { a with resources := r }

/-- Measurement assistance information of the N6 delay towards an endpoint in the DN. -/
structure N6Assistance where
  /-- The endpoint. -/
  endpoint : String
  /-- The assistance information. -/
  information : Nat
  deriving DecidableEq, Repr

/-- The SMF provides or updates the N6 delay assistance information that it has provisioned in
the UPF, by an N4 Association Update. -/
@[req "REQ-23502-4.4.3.2-003"]
def provisionN6Assistance (provisioned : List N6Assistance) (new : N6Assistance) :
    Side × List N6Assistance :=
  (.smf, new :: provisioned.filter (·.endpoint != new.endpoint))

/-- Releasing terminates the association, on request of either side. -/
@[req "REQ-23502-4.4.3.3-001" "REQ-23502-4.4.3.3-002"]
def release (table : Associations) (_initiator : Side) (peer : NodeId) : Associations :=
  assocErase table peer

/-- Node level reports, not tied to one N4 session. -/
inductive NodeReport where
  | userPlanePathFailure (gtpuPeer : String)
  | n6Delay (endpoint : String) (microseconds : Nat)
  deriving DecidableEq, Repr

/-- A node level N4 report. -/
structure NodeReportMessage where
  /-- The reporting node. -/
  sender : Side
  /-- The node reported to. -/
  receiver : Side
  /-- What is reported. -/
  report : NodeReport
  /-- The N4 sessions that it affects. -/
  affectedSessions : List Nat
  deriving DecidableEq, Repr

/-- The UPF reports a user plane path failure to the SMF, as one node level report that affects
all the N4 sessions towards the remote GTP-U peer. The sessions are pairs of an identifier and
the remote peer. -/
@[req "REQ-23502-4.4.3.4-001"]
def reportPathFailure (sessions : List (Nat × String)) (peer : String) : NodeReportMessage :=
  ⟨.upf, .smf, .userPlanePathFailure peer, (sessions.filter (·.2 == peer)).map (·.1)⟩

/-- The UPF may report to the SMF the N6 delay measured towards an endpoint in the DN. -/
@[req "REQ-23502-4.4.3.4-002"]
def reportN6Delay (endpoint : String) (microseconds : Nat) : NodeReportMessage :=
  ⟨.upf, .smf, .n6Delay endpoint microseconds, []⟩

/-- Packet Flow Descriptions held by a node, by application identifier. -/
abbrev PfdStore := List (AppId × List String)

/-- When a PCC rule names an application whose PFDs the UPF lacks, the SMF
provides them, first retrieving them from the NEF (PFDF) if not cached. -/
@[req "REQ-23502-4.4.3.5-001"]
def providePfds (upf smfCache nef : PfdStore) (app : AppId) : PfdStore × PfdStore :=
  if (assocLookup upf app).isSome then (upf, smfCache)
  else
    match (assocLookup smfCache app).orElse (fun _ => assocLookup nef app) with
    | some pfds => (assocSet upf app pfds, assocSet smfCache app pfds)
    | none => (upf, smfCache)

/-- Charging state of a PDU Session at the SMF. -/
structure Charging where
  paused : Bool
  usageCollection : Bool
  deriving DecidableEq, Repr

/-- When the operator policy trigger is met the SMF pauses charging and stops the
usage collection for charging in the usage reporting rules. -/
@[req "REQ-23502-4.4.4-001"]
def pause (triggerMet : Bool) (c : Charging) : Charging :=
  if triggerMet then ⟨true, false⟩ else c

/-- A Usage Reporting Rule in a UPF. -/
structure UsageRule where
  /-- The UPF where it is configured. -/
  upf : Nat
  /-- Rule identifier. -/
  id : Nat
  /-- It collects usage for charging. -/
  collectsForCharging : Bool
  deriving DecidableEq, Repr

/-- When the SMF pauses charging, it modifies the Usage Reporting Rules towards every UPF where
they are configured, so that usage collection for charging stops. -/
@[req "REQ-23502-4.4.4-002"]
def rulesModifiedOnPause (configured : List UsageRule) : List UsageRule :=
  (configured.filter (·.collectsForCharging)).map fun r => { r with collectsForCharging := false }

/-- The node towards which a UPF sends downlink traffic. -/
inductive Downstream where
  /-- Another UPF. -/
  | upf (id : Nat)
  /-- The access network. -/
  | accessNetwork (id : Nat)
  deriving DecidableEq, Repr

/-- A request of the SMF to limit the downlink rate. -/
structure RateLimitRequest where
  /-- The UPF that is asked. -/
  upf : Nat
  /-- The downstream UPF or AN. -/
  towards : Downstream
  /-- The limit. -/
  rate : Nat
  deriving DecidableEq, Repr

/-- The SMF may ask the UPF to limit the rate of downlink traffic towards the downstream UPF or
the AN. -/
@[req "REQ-23502-4.4.4-003"]
def requestDownlinkLimit (upf : Nat) (towards : Downstream) (limit : Option Nat) :
    Option RateLimitRequest :=
  limit.map fun r => ⟨upf, towards, r⟩

/-- Indication between V-SMF and H-SMF in home routed roaming. -/
inductive PauseIndication where
  | start
  | stop
  deriving DecidableEq, Repr

/-- The "PDU Session Charging Pause Enabled" indication in the `Nsmf_PDUSession_Create`
Response. -/
structure ChargingPauseEnabled where
  /-- The PDU Session. -/
  session : Nat
  deriving DecidableEq, Repr

/-- In home routed roaming, the H-SMF may indicate to the V-SMF, per PDU Session and by operator
policy, that pause of charging is to be enabled. -/
@[req "REQ-23502-4.4.4-004"]
def hsmfIndicatesPause (homeRouted : Bool) (operatorEnables : Nat → Bool) (session : Nat) :
    Option ChargingPauseEnabled :=
  if homeRouted && operatorEnables session then some ⟨session⟩ else none

/-- The H-SMF stops charging and usage monitoring on "Start Pause of Charging"
and resumes charging on "Stop Pause of Charging". -/
@[req "REQ-23502-4.4.4-005" "REQ-23502-4.4.4-006"]
def onIndication : PauseIndication → Charging
  | .start => ⟨true, false⟩
  | .stop => ⟨false, true⟩

/-- A Data Notification of the (V-)UPF to the SMF. -/
structure DataNotification where
  /-- The UPF. -/
  upf : Nat
  /-- The PDU Session. -/
  session : Nat
  deriving DecidableEq, Repr

/-- A downlink user plane packet at the (V-)UPF triggers a Data Notification, whatever the
charging policy and configuration. -/
@[req "REQ-23502-4.4.4-007"]
def onDownlinkPacket (upf session : Nat) (_charging : Charging) (_operatorPolicy : Bool) :
    DataNotification :=
  ⟨upf, session⟩

/-- A session update or a UE reachability notification unpauses a paused
session. -/
def onUeActivity (c : Charging) : Charging :=
  if c.paused then ⟨false, true⟩ else c

/-- After UE activity a session is never paused. -/
theorem onUeActivity_unpaused (c : Charging) : (onUeActivity c).paused = false := by
  cases h : c.paused <;> simp [onUeActivity, h]

/-- A message that the (V-)SMF receives. -/
inductive SmfMessage where
  /-- `Nsmf_PDUSession_UpdateSMContext` request. -/
  | updateSmContext
  /-- `Namf_EventExposure_Notify` about UE reachability. -/
  | ueReachabilityNotify
  /-- Any other message. -/
  | other
  deriving DecidableEq, Repr

/-- On either of these messages the (V-)SMF considers a paused PDU Session charging
unpaused. -/
@[req "REQ-23502-4.4.4-008"]
def onSmfMessage (c : Charging) : SmfMessage → Charging
  | .updateSmContext | .ueReachabilityNotify => onUeActivity c
  | .other => c

end FiveGLean.TS23502.N4
