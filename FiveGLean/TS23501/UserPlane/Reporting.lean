/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.UserPlane.Addressing

/-!
# TS 23.501: usage reporting, QoS monitoring and event exposure (clauses 5.8.2.6,
5.8.2.7, 5.8.2.17 to 5.8.2.19)

Usage Reporting Rules, transport level packet marking, QoS monitoring reports,
UPF event exposure and downlink buffering.
-/

namespace FiveGLean.TS23501.UserPlane

open FiveGLean.Spec

/-! ## Clause 5.8.2.6: usage reporting -/

/-- What a Usage Reporting Rule is created for. -/
inductive ReportingKey where
  | monitoring (key : Nat)
  | charging (key : Nat) (sponsor : Option Nat)
  deriving DecidableEq, Repr

/-- A trigger of a usage report. -/
inductive UsageTrigger where
  | periodic (period : Nat)
  | threshold (volume : Nat)
  | time (duration : Nat)
  | event (kind : Nat)
  | onDemand
  deriving DecidableEq, Repr

/-- A Usage Reporting Rule. -/
structure Urr where
  id : Nat
  key : ReportingKey
  triggers : List UsageTrigger := []
  deriving DecidableEq, Repr

/-- A PCC rule with its monitoring and charging keys. -/
structure PccRule where
  id : Nat
  monitoringKey : Option Nat := none
  chargingKey : Option Nat := none
  sponsor : Option Nat := none
  deriving DecidableEq, Repr

/-- The SMF interfaces with CHF and PCF. -/
@[req "REQ-23501-5.8.2.6.1-001"]
inductive SmfPolicyPeer where
  | chf
  | pcf
  deriving DecidableEq, Repr

/-- One URR per Monitoring key and per Charging key with sponsor identity of the
active rules, preconfigured or from the PCF. -/
@[req "REQ-23501-5.8.2.6.2-001" "REQ-23501-5.8.2.6.2-002" "REQ-23501-5.8.2.6.2-003"
  "REQ-23501-5.8.2.6.2-006"]
def reportingKeys (rules : List PccRule) : List ReportingKey :=
  (rules.filterMap (fun r : PccRule => r.monitoringKey.map ReportingKey.monitoring) ++
    rules.filterMap (fun r : PccRule => r.chargingKey.map (ReportingKey.charging · r.sponsor))).eraseDups

/-- The SMF keeps the mapping between URRs and the rules they report for. -/
def rulesOfKey (rules : List PccRule) (k : ReportingKey) : List Nat :=
  (rules.filter fun r =>
    r.monitoringKey.map ReportingKey.monitoring == some k ||
      r.chargingKey.map (ReportingKey.charging · r.sponsor) == some k).map (·.id)

/-- Offline and online charging reports are requested by Charging key, and
several URRs may be associated with one PDR. -/
@[req "REQ-23501-5.8.2.6.2-004" "REQ-23501-5.8.2.6.2-005" "REQ-23501-5.8.2.6.2-007"]
structure PdrReporting where
  pdr : Nat
  urrs : List Nat
  deriving DecidableEq, Repr

/-- The triggers the SMF gives: for the session or per rule, volume, time or
event based, with thresholds from the PCF or CHF allowance or configuration. -/
@[req "REQ-23501-5.8.2.6.2-008" "REQ-23501-5.8.2.6.2-009" "REQ-23501-5.8.2.6.2-010"
  "REQ-23501-5.8.2.6.2-011"]
def thresholdTrigger (allowance : Option Nat) (configured : Nat) : UsageTrigger :=
  .threshold (allowance.getD configured)

/-- With non-blocking handling while requesting credit, the SMF asks for reports
at once and gives the UPF a default threshold while waiting for quota. -/
@[req "REQ-23501-5.8.2.6.2-012"]
def initialThreshold (nonBlocking : Bool) (quota : Option Nat) (dflt : Nat) : Option Nat :=
  if nonBlocking then some (quota.getD dflt) else quota

/-- The UPF reports usage: periodically, at thresholds, and on demand. -/
@[req "REQ-23501-5.8.2.6.3-001" "REQ-23501-5.8.2.6.3-002" "REQ-23501-5.8.2.6.3-003"
  "REQ-23501-5.8.2.6.3-004"]
def reportDue (u : Urr) (elapsed volume : Nat) (requested : Bool) : Bool :=
  u.triggers.any fun
    | .periodic p => decide (0 < p ∧ p ≤ elapsed)
    | .threshold t => decide (t ≤ volume)
    | .time d => decide (d ≤ elapsed)
    | .event _ => false
    | .onDemand => requested

@[req "REQ-23501-5.8.2.6.3-005"]
theorem reportDue_on_demand (i k v e) : reportDue ⟨i, k, [.onDemand]⟩ e v true = true := rfl

/-- Aggregation levels without the UPF knowing them: PDU session level and
traffic flow level by reporting key. -/
@[req "REQ-23501-5.8.2.6.3-006" "REQ-23501-5.8.2.6.3-007" "REQ-23501-5.8.2.6.3-008"]
def aggregate (samples : List (ReportingKey × Nat)) : Nat × (ReportingKey → Nat) :=
  ((samples.map (·.2)).sum,
    fun k => ((samples.filter (·.1 == k)).map (·.2)).sum)

/-- The SMF combines the reports with session and subscriber information for
usage monitoring over N7 and for charging over the charging interfaces. -/
@[req "REQ-23501-5.8.2.6.3-009" "REQ-23501-5.8.2.6.3-010" "REQ-23501-5.8.2.6.3-011"]
def combinedReport (rules : List PccRule) (supi : Nat) (k : ReportingKey) (volume : Nat) :
    Nat × List Nat × Nat × SmfPolicyPeer :=
  (supi, rulesOfKey rules k, volume,
    match k with
    | .monitoring _ => .pcf
    | .charging .. => .chf)

/-! ## Clause 5.8.2.7: transport level packet marking and limits -/

/-- The DSCP of a QoS Flow, from the 5QI, the Priority Level and optionally the
ARP priority; with PDU Set handling, also the PDU Set Importance. -/
@[req "REQ-23501-5.8.2.7-001" "REQ-23501-5.8.2.7-002" "REQ-23501-5.8.2.7-003"]
def transportMarking (mark : Nat → Option Nat → Option Nat → Option Nat → Nat) (fiveQi : Nat)
    (priority arp importance : Option Nat) (importanceConfigured : Bool) : Nat :=
  mark fiveQi priority arp (if importanceConfigured then importance else none)

/-- An inserted I-SMF may tell the I-UPF to derive the N3 marking from the
incoming N9 marking. -/
@[req "REQ-23501-5.8.2.7-004"]
def iUpfMarking (copyFromN9 : Bool) (n9 configured : Nat) : Nat :=
  if copyFromN9 then n9 else configured

/-- The limits the SMF gives the UPF: Session-AMBR over all Non-GBR flows, GFBR
and MFBR per GBR flow, and the Averaging window when not the configured one. -/
@[req "REQ-23501-5.8.2.7-005" "REQ-23501-5.8.2.7-006" "REQ-23501-5.8.2.7-007"]
structure UpfQosLimits where
  sessionAmbr : Nat
  gbrFlows : List (Nat × Nat × Nat)
  averagingWindow : Option Nat := none
  deriving DecidableEq, Repr

def averagingWindowToSend (configured : Option Nat) (wanted : Nat) : Option Nat :=
  if configured = some wanted then none else some wanted

/-- ECN marking for L4S at the PSA UPF, for 3GPP access. -/
@[req "REQ-23501-5.8.2.7-008" "REQ-23501-5.8.2.7-009"]
def l4sIndicator (threeGpp activate : Bool) : Bool := threeGpp && activate

/-! ## Clause 5.8.2.18: QoS monitoring -/

/-- A QoS monitoring configuration of a flow, from a Session Reporting Rule. -/
structure Monitoring where
  reportingPeriod : Option Nat := none
  threshold : Option Nat := none
  minimumWait : Nat := 0
  /-- Some parameters (congestion, PDV, data rate, available bitrate) have no
  measurement failure report. -/
  failureApplicable : Bool := true
  targetOther : Option Nat := none
  duplicateToSmf : Bool := false
  defaultRuleFlow : Bool := false
  deriving DecidableEq, Repr

/-- What the UPF sends at the end of a reporting period. -/
inductive MonitoringReport where
  | value (v : Nat)
  | failure
  | nothing
  deriving DecidableEq, Repr

/-- Periodic reporting at each period end; a missing result is reported as a
failure where applicable. -/
@[req "REQ-23501-5.8.2.18-001" "REQ-23501-5.8.2.18-002" "REQ-23501-5.8.2.18-003"
  "REQ-23501-5.8.2.18-004"]
def Monitoring.periodEnd (m : Monitoring) (result : Option Nat) : MonitoringReport :=
  match result with
  | some v => .value v
  | none => if m.failureApplicable then .failure else .nothing

/-- Threshold reporting: a result reaching the threshold is reported unless
within the minimum waiting time of the last report. -/
@[req "REQ-23501-5.8.2.18-005" "REQ-23501-5.8.2.18-006" "REQ-23501-5.8.2.18-007"]
def Monitoring.onResult (m : Monitoring) (lastReport : Option Nat) (now v : Nat) : Bool :=
  match m.threshold with
  | some t =>
    decide (t ≤ v) && (lastReport.map fun l => decide (l + m.minimumWait ≤ now)).getD true
  | none => false

theorem no_report_in_waiting (m : Monitoring) (l now v : Nat) (h : now < l + m.minimumWait) :
    m.onResult (some l) now v = false := by
  unfold Monitoring.onResult
  split <;> simp [Nat.not_le.mpr h]

/-- Recipients of a QoS monitoring report. -/
inductive Recipient where
  | smf
  | other (nf : Nat)
  deriving DecidableEq, Repr

/-- Without a target the SMF gets the reports; with a target, the target, and
the SMF too when duplication is asked. -/
@[req "REQ-23501-5.8.2.18-008" "REQ-23501-5.8.2.18-009" "REQ-23501-5.8.2.18-010"
  "REQ-23501-5.8.2.18-011"]
def Monitoring.recipients (m : Monitoring) : List Recipient :=
  match m.targetOther with
  | none => [.smf]
  | some n => if m.duplicateToSmf then [.other n, .smf] else [.other n]

theorem recipients_nonempty (m : Monitoring) : m.recipients ≠ [] := by
  unfold Monitoring.recipients
  split
  · simp
  · split <;> simp

/-- The message used to a recipient: N4 QoS Monitoring Report to the SMF, the
UPF event exposure notification elsewhere, keeping the default rule
indication and sending remaining data when asked. -/
@[req "REQ-23501-5.8.2.18-012" "REQ-23501-5.8.2.18-013" "REQ-23501-5.8.2.18-014"
  "REQ-23501-5.8.2.18-015"]
def reportMessage (m : Monitoring) : Recipient → String × Bool
  | .smf => ("N4 QoS Monitoring Report", m.defaultRuleFlow)
  | .other _ => ("Nupf_EventExposure_Notify", m.defaultRuleFlow)

@[req "REQ-23501-5.8.2.18-016"]
theorem reportMessage_other (m : Monitoring) (n : Nat) :
    (reportMessage m (.other n)).1 = "Nupf_EventExposure_Notify" := rfl

/-! ## Clause 5.8.2.17: UPF event exposure -/

/-- Consumers of UPF event notifications. -/
@[req "REQ-23501-5.8.2.17-001" "REQ-23501-5.8.2.17-002" "REQ-23501-5.8.2.17-003"]
inductive EventConsumer where
  | afNef
  | tsn
  | smf
  | analytics
  deriving DecidableEq, Repr

/-- Whether the consumer subscribes at the UPF directly: for usage data events
with target any UE (or a UE IP address without AoI, BSSID/SSID or DNAI); else
through the SMF. -/
@[req "REQ-23501-5.8.2.17-004" "REQ-23501-5.8.2.17-005"]
def subscribeDirectly (anyUe ueIpOnly hasAreaOrNetworkFilter : Bool) : Bool :=
  anyUe || (ueIpOnly && !hasAreaOrNetworkFilter)

/-- At N4 release the UPF notifies the consumer of the termination and may send
the data not yet sent. -/
@[req "REQ-23501-5.8.2.17-006" "REQ-23501-5.8.2.17-007"]
def onN4Release (terminationIndication remainingData : Bool) (pending : List Nat) :
    Option (List Nat) × Bool :=
  (if remainingData then some pending else none, terminationIndication)

/-- Reporting suggestions reduce load: a delay tolerant report may wait but must
go before the end of its window. -/
@[req "REQ-23501-5.8.2.17-008" "REQ-23501-5.8.2.17-009"]
def mustReportNow (delayTolerant : Bool) (windowEnd now : Nat) : Bool :=
  !delayTolerant || decide (windowEnd ≤ now)

/-- Private IP address and identifiers exposure, and the NAT translations: the
UE address behind a public address and port, or the public one for a private
address. -/
@[req "REQ-23501-5.8.2.17-010" "REQ-23501-5.8.2.17-011" "REQ-23501-5.8.2.17-012"
  "REQ-23501-5.8.2.17-013"]
structure NatEntry where
  privateIp : Nat
  publicIp : Nat
  port : Nat
  session : Nat
  deriving DecidableEq, Repr

def privateFromPublic (t : List NatEntry) (ip port : Nat) : Option Nat :=
  (t.find? fun e => e.publicIp == ip && e.port == port).map (·.privateIp)

def publicFromPrivate (t : List NatEntry) (session ip : Nat) : Option (Nat × Nat) :=
  (t.find? fun e => e.session == session && e.privateIp == ip).map fun e => (e.publicIp, e.port)

/-! ## Clause 5.8.2.19: buffering -/

/-- Buffering of downlink data in the UPF or in the SMF. -/
structure Buffer where
  active : Bool := false
  limit : Nat := 0
  packets : List Nat := []
  discarded : Nat := 0
  firstReported : Bool := false
  deriving DecidableEq, Repr

/-- The SMF starts buffering, limited by an amount of data (or time). -/
@[req "REQ-23501-5.8.2.19.2-001" "REQ-23501-5.8.2.19.2-004"]
def Buffer.start (limit : Nat) : Buffer := { active := true, limit }

/-- A downlink packet: kept within the limit, else discarded; the first arrival
is reported, with its size when the SMF asked. -/
@[req "REQ-23501-5.8.2.19.2-002" "REQ-23501-5.8.2.19.2-003" "REQ-23501-5.8.2.19.2-005"
  "REQ-23501-5.8.2.19.2-008"]
def Buffer.arrive (b : Buffer) (packet : Nat) : Buffer × Bool × Bool :=
  let report := !b.firstReported
  if b.packets.length < b.limit then
    ({ b with packets := b.packets ++ [packet], firstReported := true }, report, false)
  else
    ({ b with discarded := b.discarded + 1, firstReported := true }, report, b.discarded == 0)

theorem arrive_within_limit (b : Buffer) (p : Nat) (h : b.packets.length ≤ b.limit) :
    (b.arrive p).1.packets.length ≤ (b.arrive p).1.limit := by
  unfold Buffer.arrive
  dsimp only
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · exact h

/-- On a Downlink Data Report the SMF checks whether it is the first for the QoS
Flow and then proceeds with paging. -/
@[req "REQ-23501-5.8.2.19.2-006" "REQ-23501-5.8.2.19.2-007"]
def firstForFlow (reportedFlows : List Nat) (qfi : Nat) : Bool := !reportedFlows.contains qfi

/-- After a long deactivation the SMF may stop buffering; uplink buffering of an
application may be started and stopped, the buffered packets going first. -/
@[req "REQ-23501-5.8.2.19.2-009" "REQ-23501-5.8.2.19.2-010" "REQ-23501-5.8.2.19.2-011"]
def Buffer.stop (b : Buffer) (newPackets : List Nat) : Buffer × List Nat :=
  ({ b with active := false, packets := [] }, b.packets ++ newPackets)

theorem stop_order (b : Buffer) (n : List Nat) : (b.stop n).2.take b.packets.length = b.packets := by
  simp [Buffer.stop]

/-- With buffering in the SMF the UPF forwards downlink packets to it, and on
activation the SMF returns those not expired. -/
@[req "REQ-23501-5.8.2.19.3-001" "REQ-23501-5.8.2.19.3-002"]
def smfFlush (buffered : List (Nat × Nat)) (now : Nat) : List Nat :=
  (buffered.filter fun p => decide (now < p.2)).map (·.1)

end FiveGLean.TS23501.UserPlane
