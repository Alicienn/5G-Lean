/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.24: redundant transmission and QoS monitoring

Redundant transmission on the user plane and on the transport layer, per QoS flow
and per GTP-U path packet delay monitoring.
-/

namespace FiveGLean.TS29244.Redundancy

/-! ## Redundant transmission (5.24.2) -/

/-- A tunnel endpoint with its network instance. -/
structure FTeid where
  teid : Nat
  address : Nat
  networkInstance : Nat
  deriving DecidableEq, Repr

/-- The uplink PDR: up to two local F-TEIDs. -/
structure UlPdr where
  primary : FTeid
  redundant : Option FTeid := none
  deriving DecidableEq, Repr

/-- The downlink FAR with its duplication flags. -/
structure Far where
  primary : FTeid
  redundant : Option FTeid := none
  forward : Bool := true
  duplicate : Bool := false
  eliminate : Bool := false
  deriving DecidableEq, Repr

/-- Two local F-TEIDs for the PDR, on the same or disjoint paths; a single one may
be assigned first and the second when the PDR is updated. -/
@[req "REQ-29244-5.24.2.2-003" "REQ-29244-5.24.2.2-004"]
def addRedundantUl (p : UlPdr) (teid address : Nat) (ni : Option Nat) : UlPdr :=
  { p with redundant := some ⟨teid, address, ni.getD p.primary.networkInstance⟩ }

/-- Two remote endpoints in the FAR, the second possibly later. -/
def addRedundantDl (f : Far) (t : FTeid) : Far := { f with redundant := some t }

/-- When the request carried the Redundant Transmission Detection Parameters, the UPF assigns
the local F-TEID for redundant transmission, if the PDR has none yet, and returns it. -/
@[req "REQ-29244-5.24.2.2-007"]
def responseFTeid (requested : Bool) (assigned : FTeid) (p : UlPdr) : UlPdr × Option FTeid :=
  if requested then
    ({ p with redundant := some (p.redundant.getD assigned) }, some (p.redundant.getD assigned))
  else (p, none)

/-- Removal of the redundant tunnel: null length parameters and the flags cleared. -/
@[req "REQ-29244-5.24.2.2-011" "REQ-29244-5.24.2.2-012"]
def stop (p : UlPdr) (f : Far) : UlPdr × Far :=
  ({ p with redundant := none }, { f with redundant := none, duplicate := false, eliminate := false })

/-- The UPF then stops duplicating and eliminating. -/
theorem stop_removes (p : UlPdr) (f : Far) :
    (stop p f).1.redundant = none ∧ (stop p f).2.duplicate = false ∧
      (stop p f).2.eliminate = false ∧ (stop p f).2.redundant = none := by simp [stop]

/-- The FAR for downlink duplication: redundant endpoint, FORW and DFRT set. -/
@[req "REQ-29244-5.24.2.3-002" "REQ-29244-5.24.2.3-003" "REQ-29244-5.24.2.2-005"]
def duplicateFar (primary remote : FTeid) : Far :=
  { primary := primary, redundant := some remote, forward := true, duplicate := true }

/-- The downlink packets sent: the original and, when duplicating, a copy on the
redundant tunnel with the same sequence number. -/
@[req "REQ-29244-5.24.2.3-005"]
def replicate (f : Far) (sequence : Nat) : List (FTeid × Nat) :=
  (f.primary, sequence) ::
    (match f.redundant with
     | some r => if f.duplicate then [(r, sequence)] else []
     | none => [])

theorem replicate_same_sequence (f : Far) (n : Nat) : ∀ x ∈ replicate f n, x.2 = n := by
  intro x hx
  unfold replicate at hx
  rcases List.mem_cons.1 hx with rfl | h
  · rfl
  · split at h
    · split at h
      · simp at h; subst h; rfl
      · cases h
    · cases h

/-- When the FAR asks for it with the EDRT flag, duplicate uplink packets are eliminated by
their sequence number: one copy is forwarded. Returns the sequence numbers seen and whether the
packet is forwarded. -/
@[req "REQ-29244-5.24.2.4-002"]
def eliminate (f : Far) (seen : List Nat) (sequence : Nat) : List Nat × Bool :=
  if !f.eliminate then (seen, true)
  else if seen.contains sequence then (seen, false) else (sequence :: seen, true)

theorem eliminate_once (f : Far) (h : f.eliminate = true) (seen : List Nat) (n : Nat) :
    (eliminate f (eliminate f seen n).1 n).2 = false := by
  by_cases hm : n ∈ seen <;> simp [eliminate, h, hm]

/-- Usage reporting for redundant transmission follows the traffic usage rules. -/
def countedOnce (copies : List Nat) : List Nat := copies.eraseDups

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

/-- The QoS Monitoring per QoS flow Control Information that the SMF sends: it asks for at least
one delay, carries the Packet Delay Thresholds with event triggered reporting, and the
Measurement Period with periodic or event triggered reporting. -/
@[req "REQ-29244-5.24.4.2-002" "REQ-29244-5.24.4.2-003" "REQ-29244-5.24.4.2-004"]
def Control.request (requested : Requested) (eventTriggered periodic : Bool)
    (thresholds : Nat × Nat × Nat) (period minimumWait : Nat) : Option Control :=
  if requested.downlink || requested.uplink || requested.roundTrip then
    some { requested := requested, eventTriggered := eventTriggered, periodic := periodic
           thresholds := if eventTriggered then some thresholds else none
           measurementPeriod := if periodic || eventTriggered then some period else none
           minimumWait := minimumWait }
  else none

theorem Control.request_valid (r : Requested) (e p : Bool) (t : Nat × Nat × Nat) (m w : Nat)
    (c : Control) (h : Control.request r e p t m w = some c) : c.valid = true := by
  unfold Control.request at h
  split at h
  · rename_i hr
    cases h
    cases e <;> cases p <;> simp_all [Control.valid]
  · cases h

/-- Packet delays measured. -/
structure Delays where
  downlink : Option Nat
  uplink : Option Nat
  roundTrip : Option Nat
  deriving DecidableEq, Repr

/-- Whether a delay exceeds its threshold. -/
def exceeds (c : Control) (d : Delays) : Bool :=
  match c.thresholds with
  | none => false
  | some (dl, ul, rt) =>
    d.downlink.any (dl < ·) || d.uplink.any (ul < ·) || d.roundTrip.any (rt < ·)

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

/-- Whether the minimum waiting time since the last report has passed. -/
def Flow.waited (f : Flow) (now : Nat) : Bool :=
  f.lastReport.all fun t => decide (t + f.control.minimumWait ≤ now)

/-- A report on an uplink measurement: event triggered when a threshold is
exceeded and the waiting time passed. -/
@[req "REQ-29244-5.24.4.3-003"]
def onMeasurement (f : Flow) (now : Nat) (d : Delays) : Flow × Option Report :=
  if f.control.eventTriggered && exceeds f.control d && f.waited now then
    ({ f with lastReport := some now }, some (.delays d))
  else (f, none)

theorem onMeasurement_waits (f : Flow) (now : Nat) (d : Delays) (h : f.waited now = false) :
    onMeasurement f now d = (f, none) := by simp [onMeasurement, h]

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

/-- PFCP message in which the SMF sends the path control information. -/
inductive PathControlMessage where
  | associationSetup
  | associationUpdate
  | other
  deriving DecidableEq, Repr

/-- The SMF may ask (`asks`) a UPF known to support GPQM for path delay measurements, by
provisioning the control information during a PFCP association setup or update. -/
@[req "REQ-29244-5.24.5.2-001"]
def pathMonitoringRequest (gpqm asks : Bool) (msg : PathControlMessage) (c : PathControl) :
    Option PathControl :=
  if gpqm && asks && msg != .other then some c else none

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

/-- Per QoS flow delay derived from path delays: the GTPUPM flag. -/
@[req "REQ-29244-5.24.5.3-002"]
def transportRequest (c : Control) : Control × Bool :=
  ({ c with requested := { c.requested with gtpuPath := true } }, true)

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
