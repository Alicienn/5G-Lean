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

/-- The SMF includes DNN and S-NSSAI in the session establishment when the UPF
supports the event exposure service. -/
@[req "REQ-23502-4.4.1.2-001"]
def includeDnnSnssai (upfSupportsEventExposure : Bool) : Bool := upfSupportsEventExposure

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

/-- Measurement information is collected by the UPF and reported to the SMF, and
start and stop of traffic are reported with the PDR rule ID. -/
@[req "REQ-23502-4.4.2.2-001" "REQ-23502-4.4.2.2-002" "REQ-23502-4.4.2.2-003"]
def reportsDetection (s : Subscriptions) : Trigger → Bool
  | .measurement => true
  | .startOfTraffic _ | .stopOfTraffic _ => s.trafficDetection
  | _ => false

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

/-- TSC management information, when available, is provided to the SMF. -/
@[req "REQ-23502-4.4.2.2-007"]
def tscReport (available : Bool) : Option Trigger :=
  if available then some .tscManagement else none

/-- Discarded and buffered downlink traffic are reported when requested. -/
@[req "REQ-23502-4.4.2.2-008" "REQ-23502-4.4.2.2-009"]
def deliveryStatusReport (s : Subscriptions) (discarded : Bool) (pdr : Nat) : Option Trigger :=
  if discarded then
    if s.discardedDetection then some (.discardedDownlink pdr) else none
  else if s.bufferedDetection then some (.bufferedDownlink pdr) else none

/-- N6 traffic parameters are reported for the requested QoS Flow. -/
@[req "REQ-23502-4.4.2.2-010"]
def n6Report (s : Subscriptions) (qfi : Nat) : Option Trigger :=
  if s.n6Parameters then some (.n6TrafficParameters qfi) else none

/-- Which node starts an N4 procedure. -/
inductive Side where
  | smf
  | upf
  deriving DecidableEq, Repr

/-- State of one N4 association. -/
structure Association where
  peerFeatures : List Nat
  resources : Nat
  n6DelayAssistance : Bool
  deriving DecidableEq, Repr

/-- The N4 associations of a node, by peer. -/
abbrev Associations := List (NodeId × Association)

/-- The SMF only associates with a UPF that supports F-TEID allocation. -/
@[req "REQ-23502-4.4.3.1-003"]
def smfMayAssociate (upfSupportsFteid : Bool) : Bool := upfSupportsFteid

/-- An association setup from either side is answered with a setup response and
both sides record the peer's supported functionalities. -/
@[req "REQ-23502-4.4.3.1-001" "REQ-23502-4.4.3.1-002" "REQ-23502-4.4.3.1-004"
  "REQ-23502-4.4.3.1-008"]
def setup (table : Associations) (_initiator : Side) (peer : NodeId) (features : List Nat) :
    Associations × Bool :=
  (assocSet table peer ⟨features, 0, false⟩, true)

/-- Every setup request receives a response. -/
theorem setup_responds (t : Associations) (s : Side) (p : NodeId) (f : List Nat) :
    (setup t s p f).2 = true := rfl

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

/-- The setup procedure may request N6 delay measurement towards a DN endpoint. -/
@[req "REQ-23502-4.4.3.1-006"]
def requestN6Delay (a : Association) (wanted : Bool) : Association :=
  { a with n6DelayAssistance := wanted }

/-- An update modifies an existing association, may come from either side and may
update supported features, available resources or N6 delay assistance. -/
@[req "REQ-23502-4.4.3.2-001" "REQ-23502-4.4.3.2-002" "REQ-23502-4.4.3.2-003"]
def update (table : Associations) (_initiator : Side) (peer : NodeId)
    (f : Association → Association) : Option Associations :=
  (assocLookup table peer).map fun a => assocSet table peer (f a)

/-- Releasing terminates the association, on request of either side. -/
@[req "REQ-23502-4.4.3.3-001" "REQ-23502-4.4.3.3-002"]
def release (table : Associations) (_initiator : Side) (peer : NodeId) : Associations :=
  assocErase table peer

/-- Node level reports, not tied to one N4 session. -/
inductive NodeReport where
  | userPlanePathFailure (gtpuPeer : String)
  | n6Delay (endpoint : String) (microseconds : Nat)
  deriving DecidableEq, Repr

/-- The N4 report procedure carries node level information from UPF to SMF. -/
@[req "REQ-23502-4.4.3.4-001" "REQ-23502-4.4.3.4-002"]
def nodeReportSender : NodeReport → Side × Side
  | _ => (.upf, .smf)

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
@[req "REQ-23502-4.4.4-001" "REQ-23502-4.4.4-002"]
def pause (triggerMet : Bool) (c : Charging) : Charging :=
  if triggerMet then ⟨true, false⟩ else c

/-- The SMF may ask the UPF to limit the downlink rate towards the next node. -/
@[req "REQ-23502-4.4.4-003"]
def downlinkLimit (paused : Bool) (limit : Option Nat) : Option Nat :=
  if paused then limit else none

/-- Indication between V-SMF and H-SMF in home routed roaming. -/
inductive PauseIndication where
  | start
  | stop
  deriving DecidableEq, Repr

/-- The H-SMF may enable the feature per PDU Session. -/
@[req "REQ-23502-4.4.4-004"]
def hsmfEnables (operatorPolicy : Bool) (session : Nat) (allowed : List Nat) : Bool :=
  operatorPolicy && allowed.contains session

/-- The H-SMF stops charging and usage monitoring on "Start Pause of Charging"
and resumes charging on "Stop Pause of Charging". -/
@[req "REQ-23502-4.4.4-005" "REQ-23502-4.4.4-006"]
def onIndication : PauseIndication → Charging
  | .start => ⟨true, false⟩
  | .stop => ⟨false, true⟩

/-- Downlink packets at the (V-)UPF trigger Data Notifications whatever the
charging policy. -/
@[req "REQ-23502-4.4.4-007"]
def dataNotification (_c : Charging) (downlinkPacket : Bool) : Bool := downlinkPacket

/-- A session update or a UE reachability notification unpauses a paused
session. -/
@[req "REQ-23502-4.4.4-008"]
def onUeActivity (c : Charging) : Charging :=
  if c.paused then ⟨false, true⟩ else c

/-- After UE activity a session is never paused. -/
theorem onUeActivity_unpaused (c : Charging) : (onUeActivity c).paused = false := by
  cases h : c.paused <;> simp [onUeActivity, h]

end FiveGLean.TS23502.N4
