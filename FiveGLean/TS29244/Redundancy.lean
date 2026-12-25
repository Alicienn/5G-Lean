/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.AssocMsg
import FiveGLean.TS29244.Forwarding
import FiveGLean.TS29244.Functions
import FiveGLean.TS29244.Ie.Part7
import FiveGLean.TS29244.QosMonitoring

/-!
# TS 29.244 clause 5.24: redundant transmission and QoS monitoring

Redundant transmission on the user plane and on the transport layer, per QoS flow
and per GTP-U path packet delay monitoring.
-/

namespace FiveGLean.TS29244.Redundancy

open AssocMsg (AssocSetupRequest AssocUpdateRequest GtpuPathQosControlInfo NetworkInstance)
open Forwarding (Far ForwardingParams RedundantTxForwardingParams)
open Functions (FteidPool PdrAllocReq cpRequestFteid fteidResponse)

/-! ## Redundant transmission (5.24.2) -/

/-- The request for one Local F-TEID of an uplink PDR, with the Network Instance for it. -/
structure UlTunnelRequest where
  fteid : PdrAllocReq
  networkInstance : Option NetworkInstance
  deriving DecidableEq, Repr

/-- The request for the Local F-TEID, or for the Local F-TEID for redundant transmission. -/
def ulTunnelRequest (pdrId : RuleId) (redundant : Bool) (ni : Option NetworkInstance) :
    UlTunnelRequest :=
  { fteid := cpRequestFteid pdrId redundant, networkInstance := ni }

/-- The requests for the two uplink tunnels, as (Establishment Request, later Modification
Request). The SMF asks for both F-TEIDs when it creates the PDR, or for one then and for the
other, with the same or another Network Instance, when it updates the PDR. -/
@[req "REQ-29244-5.24.2.2-003" "REQ-29244-5.24.2.2-004"]
def redundantUlRequests (atEstablishment : Bool) (pdrId : RuleId)
    (ni redundantNi : Option NetworkInstance) : List UlTunnelRequest × List UlTunnelRequest :=
  if atEstablishment then
    ([ulTunnelRequest pdrId false ni, ulTunnelRequest pdrId true redundantNi], [])
  else ([ulTunnelRequest pdrId false ni], [ulTunnelRequest pdrId true redundantNi])

/-- The response holds an F-TEID for redundant transmission exactly when the request carried the
Redundant Transmission Detection Parameters, next to the other F-TEID when both are asked for
at once. -/
@[req "REQ-29244-5.24.2.2-007"]
theorem redundant_fteid_returned_iff_asked (pool : FteidPool) (seid : Seid) (pdrId : RuleId)
    (asked : Bool) :
    (fteidResponse pool seid [cpRequestFteid pdrId asked]).createdPdrs.map
        (fun a => (a.1, a.2.redundant)) = [(pdrId, asked)] ∧
      (fteidResponse pool seid
          [cpRequestFteid pdrId false, cpRequestFteid pdrId true]).createdPdrs.map
        (fun a => (a.1, a.2.redundant)) = [(pdrId, false), (pdrId, true)] := by
  cases asked <;>
    simp [fteidResponse, Functions.allocateFteidsForRequest,
      Functions.allocateFteidsForRequest.go, Functions.isFteidReqAllowed, cpRequestFteid,
      Functions.allocateFreshFteid]

/-- The SMF sets the DFRT and EDRT flags to 0 and removes the parameters of the redundant
tunnel from the FAR. -/
@[req "REQ-29244-5.24.2.2-011"]
def stopFlags (far : Far) : Far :=
  { far with applyAction := { far.applyAction with dfrt := false, edrt := false }
             redundantTxForwardingParams := none, redundantTxDetectionParams := none }

/-- With these flags the FAR sends no redundant copy and eliminates nothing. -/
theorem stopFlags_stops (far : Far) (seen : List Nat) (pkt : Forwarding.UserPacket) :
    Forwarding.evalRedundantTxBranch (stopFlags far) pkt = [] ∧
      Forwarding.evalRedundantEliminate (stopFlags far) seen pkt = false := by
  simp [stopFlags, Forwarding.evalRedundantTxBranch, Forwarding.evalRedundantEliminate]

/-- On that instruction the PSA UPF removes the local F-TEID for redundant transmission of the
PDR and applies the FAR without its redundant tunnel. -/
@[req "REQ-29244-5.24.2.2-012"]
def stopRedundancy (pool : FteidPool) (seid : Seid) (pdrId : RuleId) (far : Far) :
    FteidPool × Far :=
  ({ pool with bindings := pool.bindings.filter fun b =>
      !(b.seid == seid && b.fteid.redundant && b.pdrIds.contains pdrId) },
    stopFlags far)

/-- A FAR for downlink duplication, with the Network Instance of the redundant tunnel when it
differs from the one of the primary tunnel. -/
structure DuplicationFar where
  far : Far
  redundantNetworkInstance : Option NetworkInstance
  deriving DecidableEq, Repr

/-- The FAR that the SMF provisions for downlink duplication: the two remote endpoints, and the
Apply Action with FORW and DFRT. -/
@[req "REQ-29244-5.24.2.2-005" "REQ-29244-5.24.2.3-002" "REQ-29244-5.24.2.3-003"]
def duplicationFar (farId : RuleId) (primary : ForwardingParams) (primaryTeid : Nat)
    (remote : RedundantTxForwardingParams) (primaryNi redundantNi : NetworkInstance) :
    DuplicationFar :=
  { far := { farId := farId
             applyAction := { forw := true, dfrt := true }
             forwardingParams := some { primary with outerHeaderTeid := some primaryTeid }
             redundantTxForwardingParams := some remote }
    redundantNetworkInstance := if redundantNi = primaryNi then none else some redundantNi }

/-- The downlink packets that a FAR sends, the forwarded one and the redundant copy, with the
sequence number that the UPF puts in their PDU Session Container. -/
@[req "REQ-29244-5.24.2.3-005"]
def downlinkCopies (caps : Forwarding.UpForwardingFeatures) (rat : Forwarding.RatKind)
    (far : Far) (pkt : Forwarding.UserPacket) (sequence : Nat) :
    List (Forwarding.UserPacket × Nat) :=
  let out := Forwarding.applyFarAction caps rat far pkt
  (out.forwarded.map (·.2) ++ out.redundantForwarded.map (·.2)).map (·, sequence)

/-- The UP function flags transport layer redundancy, and the CP function may
select such a UPF. -/
@[req "REQ-29244-5.24.3-002"]
def selectTransportRedundant (needed : Bool) (ups : List (Nat × Bool)) : Option Nat :=
  (ups.find? fun u => !needed || u.2).map (·.1)

/-! ## QoS monitoring per QoS flow (5.24.4) -/

/-- Delays that may be monitored. -/
structure Requested where
  downlink : Bool := false
  uplink : Bool := false
  roundTrip : Bool := false
  gtpuPath : Bool := false
  deriving DecidableEq, Repr

/-- The QoS Monitoring per QoS flow Control Information. -/
structure Control where
  requested : Requested
  eventTriggered : Bool
  periodic : Bool
  thresholds : Option (Nat × Nat × Nat)
  measurementPeriod : Option Nat
  minimumWait : Nat
  deriving DecidableEq, Repr

/-- Per flow monitoring is only asked of a UPF with QFQM. -/
def mayRequest (qfqm : Bool) : Bool := qfqm

/-- A valid control information: a delay is requested, thresholds come with event
triggered reporting and a period with either kind (periodic reports, or failure detection). -/
def Control.valid (c : Control) : Bool :=
  (c.requested.downlink || c.requested.uplink || c.requested.roundTrip) &&
    (!c.eventTriggered || c.thresholds.isSome) && (!(c.periodic || c.eventTriggered) || c.measurementPeriod.isSome)

/-- The value of the Requested QoS Monitoring IE: at least one of the downlink, uplink and
round-trip packet delays, and the GTPUPM flag when the monitoring is based on GTP-U path
monitoring. -/
@[req "REQ-29244-5.24.4.2-002" "REQ-29244-5.24.5.3-002"]
def requestedDelayMonitoring (downlink uplink roundTrip gtpuPathBased : Bool) :
    Option (List UInt8) :=
  if downlink || uplink || roundTrip then
    some [UInt8.ofNat (cond downlink 1 0 + cond uplink 2 0 + cond roundTrip 4 0 +
      cond gtpuPathBased 8 0)]
  else none

theorem requestedDelayMonitoring_flags (d u r g : Bool) (v : List UInt8)
    (h : requestedDelayMonitoring d u r g = some v) :
    Ie.QosMonitoringFlags.dlpd.inBytes v = d ∧ Ie.QosMonitoringFlags.ulpd.inBytes v = u ∧
      Ie.QosMonitoringFlags.rppd.inBytes v = r ∧
        Ie.QosMonitoringFlags.gtpupm.inBytes v = g := by
  unfold requestedDelayMonitoring at h
  split at h
  · cases h
    cases d <;> cases u <;> cases r <;> cases g <;> decide
  · cases h

/-- The control information that the SMF sends for packet delays: Packet Delay Thresholds with
event triggered reporting, and a Measurement Period with periodic reporting and, to detect a
measurement failure, with event triggered reporting. -/
@[req "REQ-29244-5.24.4.2-003" "REQ-29244-5.24.4.2-004"]
def delayControl (qfis : List Nat) (delays : List QosMonitoring.Parameter)
    (threshold : QosMonitoring.Parameter → Nat) (reporting : QosMonitoring.ReportingChoice)
    (urgency : QosMonitoring.Urgency) (failurePeriod : Nat) : QosMonitoring.Control :=
  { QosMonitoring.Control.provision qfis delays threshold reporting urgency with
    period := some (match reporting with
      | .periodic p => p
      | .eventTriggered _ => failurePeriod) }

/-- Packet delays measured. -/
structure Delays where
  downlink : Option Nat
  uplink : Option Nat
  roundTrip : Option Nat
  deriving DecidableEq, Repr

/-- A report: the delays, or a measurement failure. -/
inductive Report where
  | delays (d : Delays)
  | failure
  deriving DecidableEq, Repr

/-- The measurement state of one QoS flow. -/
structure Flow where
  control : Control
  lastReport : Option Nat := none
  deriving DecidableEq, Repr

/-- Where a QoS monitoring report goes. -/
inductive ReportTo where
  | smf
  | localNefOrAf
  deriving DecidableEq, Repr

/-- Reporting each time the measurement period is over, counted from the last report or from the
start of the monitoring: the latest delays with periodic reporting, or a measurement failure when
no result is available; to the SMF, or to the local NEF or AF with direct reporting. -/
@[req "REQ-29244-5.24.4.3-004" "REQ-29244-5.24.4.3-010" "REQ-29244-5.39.2-012"]
def onPeriod (f : Flow) (direct : Bool) (started now : Nat) (latest : Option Delays) :
    Flow × Option (ReportTo × Report) :=
  if (f.control.periodic || f.control.eventTriggered) &&
      f.control.measurementPeriod.any (fun p => decide (f.lastReport.getD started + p ≤ now)) then
    let dest := if direct then ReportTo.localNefOrAf else ReportTo.smf
    match latest with
    | some d =>
      if f.control.periodic then ({ f with lastReport := some now }, some (dest, .delays d))
      else (f, none)
    | none => ({ f with lastReport := some now }, some (dest, .failure))
  else (f, none)

/-- A Session Report Request may carry one report per QoS flow, with the delay
values. -/
def sessionReport (reports : List (Nat × Report)) : List (Nat × Report) := reports

/-- The monitoring continues until new instructions; a new threshold applies to
the ongoing measurement. -/
def reconfigure (f : Flow) (c : Control) : Flow := { f with control := c }

/-- Stopping monitoring produces a final report of the detected delays. -/
def stopReport (latest : Delays) : Report := .delays latest

/-! ## GTP-U path monitoring (5.24.5) -/

/-- What identifies the paths to monitor. -/
inductive Paths where
  | peers (list : List (Nat × Option Nat × List Nat))
  | interfaces (types : List Nat)
  deriving DecidableEq, Repr

/-- The GTP-U Path QoS Control Information. -/
structure PathControl where
  paths : Paths
  dscps : List Nat
  immediate : Bool
  period : Option Nat
  thresholds : Option (Nat × Nat × Nat)
  deriving DecidableEq, Repr

/-- Which reports are asked: immediate, periodic or event triggered. -/
def reportModes (c : PathControl) : Bool × Bool × Bool :=
  (c.immediate, c.period.isSome, c.thresholds.isSome)

/-- A PFCP association setup or update request, in which the SMF provisions the control
information. -/
inductive AssociationRequest where
  | setup (r : AssocSetupRequest)
  | update (r : AssocUpdateRequest)

/-- The SMF may ask (`wanted`) a UPF known to support GPQM for path delay measurements, by
provisioning GTP-U Path QoS Control Information in an association setup or update request. -/
@[req "REQ-29244-5.24.5.2-001"]
def requestPathMonitoring (upSupportsGpqm wanted : Bool) (paths : List GtpuPathQosControlInfo) :
    AssociationRequest → AssociationRequest
  | .setup r => .setup (if upSupportsGpqm && wanted then { r with gtpuPathQos := paths } else r)
  | .update r => .update (if upSupportsGpqm && wanted then
      { r with gtpuPathQosUpdate := some (.replace paths) } else r)

/-- The delay estimate: half the Echo round trip plus the internal processing
time. -/
@[req "REQ-29244-5.24.5.2-009"]
def pathDelay (sent received processing : Nat) : Nat := (received - sent) / 2 + processing

theorem pathDelay_ge_processing (s r p : Nat) : p ≤ pathDelay s r p := Nat.le_add_left _ _

/-- Reports go in Node Report Requests; with interface types, all paths of all
sessions with a FAR of a matching destination interface are monitored. -/
@[req "REQ-29244-5.24.5.2-011"]
def monitoredPeers (c : PathControl) (fars : List (Nat × Nat)) : List Nat :=
  match c.paths with
  | .peers l => l.map (·.1)
  | .interfaces types => ((fars.filter fun f => types.contains f.1).map (·.2)).eraseDups

/-- Event triggered path reports are spaced by the waiting time per measurement
type and peer. -/
def pathReportDue (lastSent : Option Nat) (wait now : Nat) (exceeded : Bool) : Bool :=
  exceeded && lastSent.all fun t => decide (t + wait ≤ now)

/-- Each UPF on the path, when the SMF requested it, adds its delay to the accumulated N3/N9
delay result of uplink packets with RAN delay fields. -/
@[req "REQ-29244-5.24.5.3-005" "REQ-29244-5.24.5.3-008"]
def accumulate (requested ranFields : Bool) (received own : Nat) : Nat :=
  if requested && ranFields then received + own else received

/-- What the PSA puts in the PDU Session Container of a downlink packet of a monitored QoS
flow. -/
structure DlMonitoringFields where
  qmp : Bool
  qfi : Nat
  timeStamp : Option Nat
  deriving DecidableEq, Repr

/-- The UP function inserts no time stamp into downlink packets when the monitoring is based on
GTP-U path monitoring. -/
@[req "REQ-29244-5.24.5.4-002"]
def downlinkFields (gtpuPath : Bool) (qfi now : Nat) : DlMonitoringFields :=
  { qmp := true, qfi := qfi, timeStamp := if gtpuPath then none else some now }

/-- The delay: accumulated transport delay plus the RAN delay. -/
@[req "REQ-29244-5.24.5.4-003"]
def endToEnd (transport : List Nat) (ran : Nat) : Nat := transport.sum + ran

end FiveGLean.TS29244.Redundancy
