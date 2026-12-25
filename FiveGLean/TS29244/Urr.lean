/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.SessionProc

/-!
# TS 29.244 clause 5.2.2: Usage Reporting Rule (URR) Handling

Computable model of PFCP Usage Reporting Rule provisioning, usage measurement
(volume, duration/time, and event methods), reporting triggers, thresholds and
quotas, monitoring time, credit pooling, redundant transmission accounting,
linked usage reports, End Marker reception reporting, and session deletion
usage reporting.

Reuses `RuleId`, `Seid`, `PfcpSessCause`, `Pdi`, and `UsageReport` from
`FiveGLean.TS29244.SessionProc`. All declarations live in the sub-namespace
`FiveGLean.TS29244.Urr`.
-/

namespace FiveGLean.TS29244.Urr

open FiveGLean.Spec FiveGLean.TS29244

/-! ## 1. Measurement method, flags, triggers, and basic identifiers -/

/-- Measurement Method IE flags (volume, duration/time, event). -/
structure MeasurementMethod where
  /-- Measure traffic data volume (octets and optionally packets). -/
  volum : Bool := false
  /-- Measure traffic duration (time). -/
  durat : Bool := false
  /-- Measure discrete events. -/
  event : Bool := false
  deriving DecidableEq, Repr

/-- Valid combinations of measurement methods for EPC envelope reporting. -/
def MeasurementMethod.isValidEnvelopeCombo (m : MeasurementMethod) : Bool :=
  m.durat

/-- Measurement Information IE flags controlling how measurements are taken. -/
structure MeasurementInfo where
  /-- Measurement Before QoS Enforcement (`MBQE`). -/
  beforeQosEnforcement : Bool := false
  /-- Inactive Measurement (`INAM`). -/
  inactiveMeasurement : Bool := false
  /-- Reduced Application Detection Information (`RADI`) for EPC envelope reporting. -/
  reducedAppDetection : Bool := false
  /-- Immediate Start Time Metering (`ISTM`). -/
  immediateStartTimeMetering : Bool := false
  /-- Measurement of Number of Packets (`MNOP`). -/
  measureNumberOfPackets : Bool := false
  /-- Applicable for Start of Pause of Charging (`ASPOC`). -/
  aspoc : Bool := false
  /-- Send Start Pause of Charging (`SSPOC`). -/
  sspoc : Bool := false
  /-- Check/Change Inactive Measurement (`CIAM`) for ASPOC-enabled URRs. -/
  ciam : Bool := false
  deriving DecidableEq, Repr

/-- Reporting Triggers IE flags configured on a URR. -/
structure ReportingTriggers where
  /-- Periodic reporting (`PERIO`). -/
  perio : Bool := false
  /-- Volume threshold reached (`VOLTH`). -/
  volth : Bool := false
  /-- Time threshold reached (`TIMTH`). -/
  timth : Bool := false
  /-- Quota holding time expired (`QUHTI`). -/
  quhti : Bool := false
  /-- Start of traffic detected (`START`). -/
  start : Bool := false
  /-- Stop of traffic detected (`STOPT`). -/
  stopt : Bool := false
  /-- Dropped DL traffic threshold reached (`DROTH`). -/
  droth : Bool := false
  /-- Linked usage reporting (`LIUSA`). -/
  liusa : Bool := false
  /-- Volume quota exhausted (`VOLQU`). -/
  volqu : Bool := false
  /-- Time quota exhausted (`TIMQU`). -/
  timqu : Bool := false
  /-- Envelope closure (`ENVCL`). -/
  envcl : Bool := false
  /-- MAC address reporting (`MACAR`). -/
  macar : Bool := false
  /-- Event threshold reached (`EVETH`). -/
  eveth : Bool := false
  /-- Event quota exhausted (`EVEQU`). -/
  evequ : Bool := false
  /-- IP multicast join/leave (`IPMJL`). -/
  ipmjl : Bool := false
  /-- Quota validity time expired (`QUVTI`). -/
  quvti : Bool := false
  /-- Report end marker reception (`REEMR`). -/
  reemr : Bool := false
  /-- User plane inactivity timer expired (`UPINT`). -/
  upint : Bool := false
  deriving DecidableEq, Repr

/-- Usage Report Trigger IE flags reported by the UP function. -/
structure UsageReportTrigger where
  /-- Periodic reporting (`PERIO`). -/
  perio : Bool := false
  /-- Volume threshold reached (`VOLTH`). -/
  volth : Bool := false
  /-- Time threshold reached (`TIMTH`). -/
  timth : Bool := false
  /-- Quota holding time expired (`QUHTI`). -/
  quhti : Bool := false
  /-- Start of traffic (`START`). -/
  start : Bool := false
  /-- Stop of traffic (`STOPT`). -/
  stopt : Bool := false
  /-- Dropped DL traffic threshold (`DROTH`). -/
  droth : Bool := false
  /-- Linked usage reporting (`LIUSA`). -/
  liusa : Bool := false
  /-- Volume quota exhausted (`VOLQU`). -/
  volqu : Bool := false
  /-- Time quota exhausted (`TIMQU`). -/
  timqu : Bool := false
  /-- Envelope closure (`ENVCL`). -/
  envcl : Bool := false
  /-- Monitoring time reached (`MONIT`). -/
  monit : Bool := false
  /-- Immediate report (`IMMER`). -/
  immer : Bool := false
  /-- Termination report (`TERMR`). -/
  termr : Bool := false
  /-- MAC address reporting (`MACAR`). -/
  macar : Bool := false
  /-- Event threshold reached (`EVETH`). -/
  eveth : Bool := false
  /-- Event quota exhausted (`EVEQU`). -/
  evequ : Bool := false
  /-- IP multicast join/leave (`IPMJL`). -/
  ipmjl : Bool := false
  /-- Quota validity time expired (`QUVTI`). -/
  quvti : Bool := false
  /-- End marker reception report (`EMRRE`). -/
  emrre : Bool := false
  /-- User plane inactivity timer expired (`UPINT`). -/
  upint : Bool := false
  deriving DecidableEq, Repr

/-- Check whether any threshold trigger (`VOLTH`/`TIMTH`/`EVETH`) is set. -/
def UsageReportTrigger.isThresholdTrigger (t : UsageReportTrigger) : Bool :=
  t.volth || t.timth || t.eveth

/-- Check whether a trigger carries only non-measurement reporting flags
(`DROTH`, `START`, `MACAR`, or `IPMJL`). -/
def UsageReportTrigger.isMeasurementSuppressed (t : UsageReportTrigger) : Bool :=
  let hasSuppressed := t.droth || t.start || t.macar || t.ipmjl
  let hasOther :=
    t.perio || t.volth || t.timth || t.quhti || t.stopt || t.liusa ||
    t.volqu || t.timqu || t.envcl || t.monit || t.immer || t.termr ||
    t.eveth || t.evequ || t.quvti || t.emrre || t.upint
  hasSuppressed && !hasOther

/-- Usage Information IE indicating before/after Monitoring Time or QoS enforcement. -/
inductive UsageInformation where
  /-- Usage consumed before Monitoring Time (`BEF`). -/
  | beforeMonitoringTime
  /-- Usage consumed after Monitoring Time (`AFT`). -/
  | afterMonitoringTime
  /-- Traffic usage measured before QoS enforcement. -/
  | beforeQos
  /-- Traffic usage measured after QoS enforcement. -/
  | afterQos
  deriving DecidableEq, Repr

/-- Base Time Interval type for EPC Time Quota Mechanism. -/
inductive BaseTimeIntervalType where
  /-- Continuous Time Period (`CTP`). -/
  | ctp
  /-- Discrete Time Period (`DTP`). -/
  | dtp
  deriving DecidableEq, Repr

/-- Time Quota Mechanism IE (EPC). -/
structure TimeQuotaMechanism where
  /-- Base Time Interval type (`CTP` or `DTP`). -/
  intervalType : BaseTimeIntervalType
  /-- Base Time Interval duration. -/
  baseTimeInterval : Nat
  deriving DecidableEq, Repr

/-- Substitute FAR action applied when a quota is exhausted. -/
inductive QuotaFarAction where
  /-- Drop matching packets. -/
  | drop
  /-- Buffer matching packets. -/
  | buffer
  /-- Redirect matching packets toward a destination identifier. -/
  | redirect (destination : String)
  deriving DecidableEq, Repr

/-- Apply Action for a FAR (used in End Marker reception reporting). -/
inductive FarApplyAction where
  /-- Forward packets (`FORW`). -/
  | forw
  /-- Buffer packets (`BUFF`). -/
  | buff
  /-- Drop packets (`DROP`). -/
  | drop
  deriving DecidableEq, Repr

/-- Aggregated URR entry inside a Credit Pool URR. -/
structure AggregatedUrrEntry where
  /-- Identifier of the member URR sharing the credit pool. -/
  urrId : RuleId
  /-- Weight multiplier for abstract service units. -/
  multiplier : Nat
  /-- Granted quota for this rating group (used for RFC 4006 pool calculation). -/
  quota : Nat := 0
  deriving DecidableEq, Repr

/-- Volume-based measurement configuration fields. -/
structure VolumeConfig where
  /-- Volume Threshold IE. -/
  threshold : Option Nat := none
  /-- Volume Quota IE. -/
  quota : Option Nat := none
  /-- Dropped DL Traffic Threshold IE. -/
  droppedDlThreshold : Option Nat := none
  /-- Subsequent Volume Threshold IE (used at Monitoring Time). -/
  subsequentThreshold : Option Nat := none
  /-- Subsequent Volume Quota IE (used at Monitoring Time). -/
  subsequentQuota : Option Nat := none
  deriving DecidableEq, Repr

/-- Time-based measurement configuration fields. -/
structure TimeConfig where
  /-- Time Threshold IE. -/
  threshold : Option Nat := none
  /-- Time Quota IE. -/
  quota : Option Nat := none
  /-- Inactivity Detection Time (`0` or `none` means continuous metering). -/
  inactivityDetectionTime : Option Nat := none
  /-- Optional Time Quota Mechanism (EPC CTP/DTP). -/
  quotaMechanism : Option TimeQuotaMechanism := none
  /-- Subsequent Time Threshold IE (used at Monitoring Time). -/
  subsequentThreshold : Option Nat := none
  /-- Subsequent Time Quota IE (used at Monitoring Time). -/
  subsequentQuota : Option Nat := none
  deriving DecidableEq, Repr

/-- Event-based measurement configuration fields. -/
structure EventConfig where
  /-- Event Threshold IE. -/
  threshold : Option Nat := none
  /-- Event Quota IE. -/
  quota : Option Nat := none
  /-- Subsequent Event Threshold IE (used at Monitoring Time). -/
  subsequentThreshold : Option Nat := none
  /-- Subsequent Event Quota IE (used at Monitoring Time). -/
  subsequentQuota : Option Nat := none
  deriving DecidableEq, Repr

/-- Subsequent threshold/quota configuration applied at Monitoring Time. -/
structure SubsequentConfig where
  /-- Subsequent Volume Threshold IE. -/
  volumeThreshold : Option Nat := none
  /-- Subsequent Volume Quota IE. -/
  volumeQuota : Option Nat := none
  /-- Subsequent Time Threshold IE. -/
  timeThreshold : Option Nat := none
  /-- Subsequent Time Quota IE. -/
  timeQuota : Option Nat := none
  /-- Subsequent Event Threshold IE. -/
  eventThreshold : Option Nat := none
  /-- Subsequent Event Quota IE. -/
  eventQuota : Option Nat := none
  deriving DecidableEq, Repr

/-- Common optional parameters applicable to all measurement methods. -/
structure CommonUrrConfig where
  /-- Quota Holding Time (idle duration before report and quota stop). -/
  quotaHoldingTime : Option Nat := none
  /-- Quota Validity Time (valid duration before report and quota expiry). -/
  quotaValidityTime : Option Nat := none
  /-- Measurement Period for periodic usage reports. -/
  measurementPeriod : Option Nat := none
  /-- User Plane Inactivity Timer across associated PDRs. -/
  userPlaneInactivityTimer : Option Nat := none
  /-- Primary Monitoring Time timestamp. -/
  monitoringTime : Option Nat := none
  /-- Additional Monitoring Time timestamps. -/
  additionalMonitoringTimes : List Nat := []
  deriving DecidableEq, Repr

/-- Exemptions from quota exhaustion action (`QUASF` feature). -/
structure QuotaExemptions where
  /-- Application IDs exempted from quota action. -/
  appIds : List String := []
  /-- SDF Filter IDs exempted from quota action. -/
  sdfFilters : List String := []
  deriving DecidableEq, Repr

/-- UP/CP feature support flags relevant to URR handling. -/
structure UrrFeatures where
  /-- Measurement of Number of Packets (`MNOP`). -/
  mnop : Bool := false
  /-- Quota Validity Time (`VTIME`). -/
  vtime : Bool := false
  /-- Quota Action (`FAR ID for Quota Action`). -/
  quotaAction : Bool := false
  /-- Quota Action Exemption (`QUASF`). -/
  quasf : Bool := false
  /-- Pause of Charging (`NSPOC`). -/
  nspoc : Bool := false
  /-- Number of Reports (`NORP`). -/
  norp : Bool := false
  /-- Credit Pool (EPC). -/
  creditPool : Bool := false
  deriving DecidableEq, Repr

/-- Complete PFCP Usage Reporting Rule configuration. -/
structure UrrRule where
  /-- Unique URR identifier within the PFCP session. -/
  urrId : RuleId
  /-- Measurement Method IE. -/
  method : MeasurementMethod
  /-- Measurement Information IE. -/
  info : MeasurementInfo := {}
  /-- Reporting Triggers IE. -/
  triggers : ReportingTriggers := {}
  /-- Volume-based measurement parameters. -/
  volume : VolumeConfig := {}
  /-- Time-based measurement parameters. -/
  time : TimeConfig := {}
  /-- Event-based measurement parameters. -/
  event : EventConfig := {}
  /-- Common optional parameters across measurement methods. -/
  common : CommonUrrConfig := {}
  /-- Optional substitute FAR ID for Quota Action. -/
  farIdForQuotaAction : Option RuleId := none
  /-- Optional substitute FAR action semantics. -/
  quotaFarAction : Option QuotaFarAction := none
  /-- Optional exemptions from quota action (`QUASF`). -/
  quotaExemptions : QuotaExemptions := {}
  /-- Optional Number of Reports limit (`NORP`). -/
  numberOfReports : Option Nat := none
  /-- Linked URR IDs referencing parent URRs (for `LIUSA`). -/
  linkedUrrIds : List RuleId := []
  /-- Aggregated URRs if this URR represents an EPC Credit Pool. -/
  aggregatedUrrs : List AggregatedUrrEntry := []
  deriving DecidableEq, Repr

/-! ## 2. Measurement counters, reports, and runtime state -/

/-- Directional volume and packet counters. -/
structure VolumeCounter where
  /-- Total volume in octets. -/
  total : Nat := 0
  /-- Uplink volume in octets. -/
  uplink : Nat := 0
  /-- Downlink volume in octets. -/
  downlink : Nat := 0
  /-- Total packet count (for `MNOP`). -/
  totalPackets : Nat := 0
  /-- Uplink packet count (for `MNOP`). -/
  uplinkPackets : Nat := 0
  /-- Downlink packet count (for `MNOP`). -/
  downlinkPackets : Nat := 0
  deriving DecidableEq, Repr

/-- Check whether all octet and packet counters are zero. -/
def VolumeCounter.isZero (v : VolumeCounter) : Bool :=
  v.total == 0 && v.uplink == 0 && v.downlink == 0 &&
  v.totalPackets == 0 && v.uplinkPackets == 0 && v.downlinkPackets == 0

/-- Traffic direction for packet observation. -/
inductive TrafficDir where
  | uplink
  | downlink
  deriving DecidableEq, Repr

/-- Add one packet's octet volume and count to a `VolumeCounter`. -/
def VolumeCounter.addPacket (v : VolumeCounter) (dir : TrafficDir) (octets : Nat) :
    VolumeCounter :=
  match dir with
  | .uplink =>
    { v with
      total := v.total + octets
      uplink := v.uplink + octets
      totalPackets := v.totalPackets + 1
      uplinkPackets := v.uplinkPackets + 1 }
  | .downlink =>
    { v with
      total := v.total + octets
      downlink := v.downlink + octets
      totalPackets := v.totalPackets + 1
      downlinkPackets := v.downlinkPackets + 1 }

/-- Ongoing usage measurement counters stored in the UP function for one URR. -/
structure UrrCounters where
  /-- Volume measured after QoS enforcement. -/
  volumeAfterQos : VolumeCounter := {}
  /-- Volume measured before QoS enforcement (for `MBQE`). -/
  volumeBeforeQos : VolumeCounter := {}
  /-- Dropped downlink traffic volume (for `DROTH`). -/
  droppedDl : Nat := 0
  /-- Measured traffic duration (time units). -/
  duration : Nat := 0
  /-- Measured discrete event count. -/
  events : Nat := 0
  deriving DecidableEq, Repr

/-- Check whether there are no non-null measurements in any counter. -/
def UrrCounters.isZero (c : UrrCounters) : Bool :=
  c.volumeAfterQos.isZero && c.volumeBeforeQos.isZero &&
  c.droppedDl == 0 && c.duration == 0 && c.events == 0

/-- Volume Measurement IE included in a Usage Report. -/
structure VolumeMeasurement where
  /-- Total volume in octets. -/
  total : Nat
  /-- Uplink volume in octets. -/
  uplink : Nat
  /-- Downlink volume in octets. -/
  downlink : Nat
  /-- Optional total packet count (when `MNOP` active). -/
  totalPackets : Option Nat := none
  /-- Optional uplink packet count (when `MNOP` active). -/
  uplinkPackets : Option Nat := none
  /-- Optional downlink packet count (when `MNOP` active). -/
  downlinkPackets : Option Nat := none
  deriving DecidableEq, Repr

/-- A single PFCP Usage Report generated by the UP function for a URR. -/
structure UrrUsageReport where
  /-- URR identifier. -/
  urrId : RuleId
  /-- Usage Report Sequence Number (`UR-SEQN`), starting at 0 per URR. -/
  urSeqn : Nat
  /-- Trigger(s) that caused this report to be generated. -/
  triggers : UsageReportTrigger
  /-- Volume measurement IE, omitted when suppressed or not requested. -/
  volumeMeasurement : Option VolumeMeasurement := none
  /-- Duration measurement IE, omitted when suppressed or not requested. -/
  durationMeasurement : Option Nat := none
  /-- Event count measurement IE, omitted when not requested or suppressed. -/
  eventMeasurement : Option Nat := none
  /-- Optional Usage Information IE (`BEF`/`AFT` monitoring time or QoS). -/
  usageInfo : Option UsageInformation := none
  /-- Optional Query URR Reference echoed from the modification request. -/
  queryUrrRef : Option Nat := none
  deriving DecidableEq, Repr

/-- Convert a detailed `UrrUsageReport` to the compact `UsageReport` from `SessionProc.lean`. -/
def UrrUsageReport.toSessionUsageReport (r : UrrUsageReport) : UsageReport :=
  { urrId := r.urrId
    volume := (r.volumeMeasurement.map (·.total)).getD 0 }

/-- Reason a URR became inactive. -/
inductive InactiveReason where
  /-- Deactivated by CP setting `INAM = 1`. -/
  | inamFlag
  /-- Deactivated after reaching `Number of Reports` limit. -/
  | norpExhausted
  /-- Stopped by `SUMPC` pause-of-charging flag for an `ASPOC` URR. -/
  | sumpcPaused
  /-- Last associated PDR was removed. -/
  | lastPdrRemoved
  deriving DecidableEq, Repr

/-- Runtime state tracked by the UP function for a single URR. -/
structure UrrState where
  /-- Provisioned URR rule. -/
  rule : UrrRule
  /-- Associated PDR identifiers. -/
  associatedPdrs : List RuleId := []
  /-- Ongoing usage counters accumulated since the last usage report. -/
  counts : UrrCounters := {}
  /-- Counters accumulated before Monitoring Time (if split pending). -/
  preMonitoringCounts : Option UrrCounters := none
  /-- Next `UR-SEQN` value to assign (starts at 0). -/
  nextSeqn : Nat := 0
  /-- Active remaining volume threshold (may be adjusted on non-threshold reports). -/
  activeVolumeThreshold : Option Nat := none
  /-- Active remaining volume quota. -/
  activeVolumeQuota : Option Nat := none
  /-- Active remaining time threshold. -/
  activeTimeThreshold : Option Nat := none
  /-- Active remaining time quota. -/
  activeTimeQuota : Option Nat := none
  /-- Active remaining event threshold. -/
  activeEventThreshold : Option Nat := none
  /-- Active remaining event quota. -/
  activeEventQuota : Option Nat := none
  /-- Whether forwarding is currently stopped/substituted due to quota exhaustion. -/
  quotaExhausted : Bool := false
  /-- Whether the quota validity timer has expired. -/
  quotaValidityExpired : Bool := false
  /-- Whether the volume/time/event threshold was already reported in the current grant. -/
  thresholdReported : Bool := false
  /-- Whether time metering has started. -/
  timeMeteringStarted : Bool := false
  /-- Whether time measurement is currently suspended by IDT or CTP. -/
  timeSuspended : Bool := false
  /-- Idle time accumulated since the last packet. -/
  idleTime : Nat := 0
  /-- Elapsed time since the last periodic report. -/
  elapsedPeriod : Nat := 0
  /-- Elapsed time since the quota validity timer started. -/
  validityElapsed : Nat := 0
  /-- Whether the URR is currently inactive. -/
  inactive : Bool := false
  /-- Reason the URR became inactive, if any. -/
  inactiveReason : Option InactiveReason := none
  /-- Number of trigger-based reports already generated under the current NORP limit. -/
  reportsSent : Nat := 0
  /-- Current active `Number of Reports` limit (independent from rule if updated). -/
  activeNumberOfReports : Option Nat := none
  /-- Current forwarding action override (e.g. from zero quota or buffer-on-exhaust). -/
  bufferingTraffic : Bool := false
  deriving DecidableEq, Repr

/-- Initialize runtime state from a newly provisioned `UrrRule`. -/
@[req "REQ-29244-7.5.2.4-045"]
def initUrrState (rule : UrrRule) (pdrs : List RuleId := []) : UrrState :=
  { rule := rule
    associatedPdrs := pdrs
    nextSeqn := 0
    activeVolumeThreshold := rule.volume.threshold
    activeVolumeQuota := rule.volume.quota
    activeTimeThreshold := rule.time.threshold
    activeTimeQuota := rule.time.quota
    activeEventThreshold := rule.event.threshold
    activeEventQuota := rule.event.quota
    timeMeteringStarted := rule.info.immediateStartTimeMetering
    inactive := rule.info.inactiveMeasurement
    inactiveReason := if rule.info.inactiveMeasurement then some .inamFlag else none
    activeNumberOfReports := rule.numberOfReports }

/-- PFCP message carrying a URR provisioning operation. -/
inductive ProvisionMessage where
  /-- PFCP Session Establishment Request. -/
  | sessionEstablishment
  /-- PFCP Session Modification Request. -/
  | sessionModification
  deriving DecidableEq, Repr

/-- Result of provisioning a URR in a session. -/
structure ProvisionResult where
  /-- Provisioned URR state. -/
  state : UrrState
  /-- Provisioning message type used. -/
  message : ProvisionMessage
  deriving DecidableEq, Repr

/-- Provision a URR in a PFCP session via Session Establishment or Modification Request. -/
def provisionUrr (msg : ProvisionMessage) (rule : UrrRule) (pdrs : List RuleId := []) :
    ProvisionResult :=
  { state := initUrrState rule pdrs, message := msg }

/-- Update the Reporting Triggers IE on an existing URR by replacing the complete list. -/
def updateReportingTriggers (st : UrrState) (newTriggers : ReportingTriggers) : UrrState :=
  { st with rule := { st.rule with triggers := newTriggers } }

/-- Check that a URR configured for EPC Envelope Reporting includes `ENVCL` alongside
at least one other reporting trigger. -/
def hasEnvelopeReportingTriggers (r : UrrRule) : Bool :=
  if r.method.durat && r.triggers.envcl then
    let other :=
      r.triggers.perio || r.triggers.volth || r.triggers.timth || r.triggers.quhti ||
      r.triggers.start || r.triggers.stopt || r.triggers.droth || r.triggers.liusa ||
      r.triggers.volqu || r.triggers.timqu || r.triggers.macar || r.triggers.eveth ||
      r.triggers.evequ || r.triggers.ipmjl || r.triggers.quvti || r.triggers.reemr ||
      r.triggers.upint
    other
  else
    !r.info.reducedAppDetection

/-! ## 3. Threshold, quota, and packet observation evaluation -/

/-- Outcome of evaluating a single threshold/quota pair. -/
structure PairEvalResult where
  /-- Whether a usage report should be generated now. -/
  sendReport : Bool
  /-- Whether packet forwarding should be stopped/limited due to quota exhaustion. -/
  stopForwarding : Bool
  /-- Report trigger flags that fired. -/
  thresholdFired : Bool
  quotaFired : Bool
  deriving DecidableEq, Repr

/-- Configuration pair of optional threshold and quota with their triggers. -/
structure ThresholdQuotaPair where
  threshold : Option Nat := none
  quota : Option Nat := none
  thresholdTrigger : Bool := false
  quotaTrigger : Bool := false
  deriving DecidableEq, Repr

/-- The CP function provisions, for each measurement method, a threshold, a quota, both or
neither. -/
@[req "REQ-29244-5.2.2.2.1-019"]
def cpProvisionLimits (rule : UrrRule)
    (volumeThreshold volumeQuota timeThreshold timeQuota eventThreshold eventQuota : Option Nat) :
    UrrRule :=
  { rule with
    volume := { rule.volume with threshold := volumeThreshold, quota := volumeQuota }
    time := { rule.time with threshold := timeThreshold, quota := timeQuota }
    event := { rule.event with threshold := eventThreshold, quota := eventQuota } }

/-- Evaluate a threshold/quota pair against a measurement value and whether
the threshold was already reported. Encodes all combinations:
* threshold only;
* quota only (reports if no threshold is provisioned);
* both provisioned, only threshold trigger set (report only at threshold, stop silently at quota);
* both provisioned, both triggers set (report at threshold and again at quota). -/
def evalPairThresholdQuota (p : ThresholdQuotaPair) (measured : Nat)
    (thresholdAlreadyReported : Bool) : PairEvalResult :=
  let thHit := match p.threshold with
    | some th => !thresholdAlreadyReported && measured >= th
    | none => false
  let quHit := match p.quota with
    | some qu => measured >= qu
    | none => false
  match p.threshold, p.quota with
  | some _, some _ =>
    if p.thresholdTrigger && !p.quotaTrigger then
      -- Only threshold trigger set: report on threshold, stop silently on quota
      { sendReport := thHit
        stopForwarding := quHit
        thresholdFired := thHit
        quotaFired := false }
    else if p.thresholdTrigger && p.quotaTrigger then
      -- Both triggers set: report on threshold and later on quota
      { sendReport := thHit || quHit
        stopForwarding := quHit
        thresholdFired := thHit
        quotaFired := quHit }
    else
      -- Only quota trigger (or neither)
      { sendReport := p.quotaTrigger && quHit
        stopForwarding := quHit
        thresholdFired := false
        quotaFired := p.quotaTrigger && quHit }
  | some _, none =>
    { sendReport := p.thresholdTrigger && thHit
      stopForwarding := false
      thresholdFired := p.thresholdTrigger && thHit
      quotaFired := false }
  | none, some _ =>
    -- No threshold provisioned: generate report when quota reached
    { sendReport := quHit
      stopForwarding := quHit
      thresholdFired := false
      quotaFired := quHit }
  | none, none =>
    { sendReport := false
      stopForwarding := false
      thresholdFired := false
      quotaFired := false }

/-- Check whether the dropped DL traffic threshold has been reached. -/
@[req "REQ-29244-7.5.2.4-022" "REQ-29244-7.5.4.4-024"]
def droppedDlThresholdReached (st : UrrState) : Bool :=
  match st.rule.volume.droppedDlThreshold with
  | some th => st.rule.triggers.droth && st.counts.droppedDl >= th
  | none => false

/-- Evaluate the volume quota action when volume reaches the provisioned quota. -/
@[req "REQ-29244-7.5.2.4-010" "REQ-29244-7.5.4.4-012" "REQ-29244-5.2.2.3.1-024"]
def volumeQuotaAction (st : UrrState) : PairEvalResult :=
  evalPairThresholdQuota
    { threshold := st.activeVolumeThreshold
      quota := st.activeVolumeQuota
      thresholdTrigger := st.rule.triggers.volth
      quotaTrigger := st.rule.triggers.volqu }
    st.counts.volumeAfterQos.total
    st.thresholdReported

/-- Evaluate the time quota action when duration reaches the provisioned quota. -/
@[req "REQ-29244-7.5.2.4-018" "REQ-29244-7.5.4.4-016"]
def timeQuotaAction (st : UrrState) : PairEvalResult :=
  evalPairThresholdQuota
    { threshold := st.activeTimeThreshold
      quota := st.activeTimeQuota
      thresholdTrigger := st.rule.triggers.timth
      quotaTrigger := st.rule.triggers.timqu }
    st.counts.duration
    st.thresholdReported

/-- Evaluate the event quota action when event count reaches the provisioned quota. -/
@[req "REQ-29244-7.5.2.4-014" "REQ-29244-7.5.4.4-020"]
def eventQuotaAction (st : UrrState) : PairEvalResult :=
  evalPairThresholdQuota
    { threshold := st.activeEventThreshold
      quota := st.activeEventQuota
      thresholdTrigger := st.rule.triggers.eveth
      quotaTrigger := st.rule.triggers.evequ }
    st.counts.events
    st.thresholdReported

/-- Determine whether a packet is exempted from quota exhaustion action (`QUASF`). -/
@[req "REQ-29244-7.5.2.4-064" "REQ-29244-7.5.2.4-067" "REQ-29244-7.5.4.4-073"]
def isExemptedFromQuotaAction (features : UrrFeatures) (rule : UrrRule)
    (appId : Option String) (sdfFilter : Option String) : Bool :=
  if !features.quasf then false
  else
    let appExempt := match appId with
      | some a => rule.quotaExemptions.appIds.contains a
      | none => false
    let sdfExempt := match sdfFilter with
      | some f => rule.quotaExemptions.sdfFilters.contains f
      | none => false
    appExempt || sdfExempt

/-- Action to take on a packet arriving at a URR. -/
inductive PacketDecision where
  /-- Apply the normal FAR associated with the PDR. -/
  | normalFar
  /-- Apply the substitute FAR identified by `FAR ID for Quota Action`. -/
  | quotaActionFar (farId : RuleId) (action : Option QuotaFarAction)
  /-- Stop forwarding packets (operator policy limit). -/
  | stopForwarding
  deriving DecidableEq, Repr

/-- Select the forwarding decision when quota is exhausted or zero. -/
def packetActionAtZeroQuota (features : UrrFeatures) (rule : UrrRule)
    (appId : Option String) (sdfFilter : Option String) : PacketDecision :=
  if isExemptedFromQuotaAction features rule appId sdfFilter then
    .normalFar
  else if features.quotaAction then
    match rule.farIdForQuotaAction with
    | some fid => .quotaActionFar fid rule.quotaFarAction
    | none => .stopForwarding
  else
    .stopForwarding

/-- The operator policy of the UP function on limited traffic: whether a packet, identified by
its Application ID and SDF filter, is still forwarded where forwarding would otherwise stop. -/
abbrev LimitedTrafficPolicy := Option String → Option String → Bool

/-- What happens to a packet of a URR once the operator policy is applied. -/
inductive QuotaHandling where
  /-- The decision of the URR. -/
  | urrDecision (decision : PacketDecision)
  /-- Forwarded as limited user plane traffic allowed by the operator policy. -/
  | limitedForwarding
  deriving DecidableEq, Repr

/-- Where the URR stops forwarding, the operator policy may still let limited traffic through. -/
def applyLimitedTrafficPolicy (policy : LimitedTrafficPolicy) (appId sdfFilter : Option String)
    (decision : PacketDecision) : QuotaHandling :=
  if decision == .stopForwarding && policy appId sdfFilter then .limitedForwarding
  else .urrDecision decision

/-- Whether the measurements have reached one of the remaining quotas of the URR. -/
def quotaReached (st : UrrState) : Bool :=
  (volumeQuotaAction st).stopForwarding || (timeQuotaAction st).stopForwarding ||
    (eventQuotaAction st).stopForwarding

/-- The action on a packet arriving at a URR: once a quota is exhausted, by consumption or by
expiry of the Quota Validity Time, forwarding stops unless an exemption applies; the substitute
FAR of the FAR ID for Quota Action is applied when the CP function provisioned it and the UP
function supports the Quota Action feature. -/
@[req "REQ-29244-5.2.2.2.1-036" "REQ-29244-7.5.2.4-056" "REQ-29244-7.5.4.4-059"]
def userPlaneAction (features : UrrFeatures) (st : UrrState)
    (appId sdfFilter : Option String) : PacketDecision :=
  if st.quotaExhausted || quotaReached st then
    packetActionAtZeroQuota features st.rule appId sdfFilter
  else .normalFar

/-- What the UP function does with a packet of a URR under its operator policy. -/
def userPlaneHandling (policy : LimitedTrafficPolicy) (features : UrrFeatures) (st : UrrState)
    (appId sdfFilter : Option String) : QuotaHandling :=
  applyLimitedTrafficPolicy policy appId sdfFilter (userPlaneAction features st appId sdfFilter)

/-- With the `QUASF` feature, traffic that matches an exempted Application ID or SDF Filter
follows the FAR of the PDR, even once the quota is exhausted. -/
@[req "REQ-29244-5.2.2.2.1-038"]
theorem exempted_traffic_keeps_far (features : UrrFeatures) (st : UrrState)
    (appId sdfFilter : Option String) (hq : features.quasf = true)
    (hex : (∃ a, appId = some a ∧ a ∈ st.rule.quotaExemptions.appIds) ∨
      (∃ f, sdfFilter = some f ∧ f ∈ st.rule.quotaExemptions.sdfFilters)) :
    userPlaneAction features st appId sdfFilter = .normalFar := by
  have h : isExemptedFromQuotaAction features st.rule appId sdfFilter = true := by
    rcases hex with ⟨a, ha, hm⟩ | ⟨f, hf, hm⟩
    · simp [isExemptedFromQuotaAction, hq, ha, hm]
    · simp [isExemptedFromQuotaAction, hq, hf, hm]
  simp [userPlaneAction, packetActionAtZeroQuota, h]

/-- An observed packet event for usage measurement. -/
structure PacketObservation where
  /-- Traffic direction. -/
  dir : TrafficDir
  /-- Packet size in octets before QoS enforcement. -/
  octetsBeforeQos : Nat
  /-- Packet size in octets after QoS enforcement (0 if dropped by QoS). -/
  octetsAfterQos : Nat
  /-- Dropped downlink octets (for `DROTH`). -/
  droppedDlOctets : Nat := 0
  /-- Number of discrete events matched by this packet. -/
  eventCount : Nat := 0
  /-- Whether this packet is a redundant transmission copy (N3/N9 or transport layer). -/
  isRedundant : Bool := false
  /-- Whether this packet is a GTP-U End Marker packet. -/
  isEndMarker : Bool := false
  /-- Application ID, if detected. -/
  appId : Option String := none
  /-- SDF filter ID, if matched. -/
  sdfFilter : Option String := none
  deriving DecidableEq, Repr

/-- Record packet volume, duration, and event usage according to `MeasurementMethod`,
never counting redundant transmission copies twice. -/
@[req "REQ-29244-5.2.2.3.3-002" "REQ-29244-5.2.2.2.1-053" "REQ-29244-7.5.2.4-003"
  "REQ-29244-7.5.4.4-004"]
def measureUsage (st : UrrState) (obs : PacketObservation) : UrrState :=
  if st.inactive || obs.isRedundant then st
  else
    let c0 := st.counts
    let c1 :=
      if st.rule.method.volum then
        let vAfter :=
          if obs.octetsAfterQos > 0 then c0.volumeAfterQos.addPacket obs.dir obs.octetsAfterQos
          else c0.volumeAfterQos
        let vBefore :=
          if st.rule.info.beforeQosEnforcement && obs.octetsBeforeQos > 0 then
            c0.volumeBeforeQos.addPacket obs.dir obs.octetsBeforeQos
          else c0.volumeBeforeQos
        { c0 with
          volumeAfterQos := vAfter
          volumeBeforeQos := vBefore
          droppedDl := c0.droppedDl + obs.droppedDlOctets }
      else
        { c0 with droppedDl := c0.droppedDl + obs.droppedDlOctets }
    let c2 :=
      if st.rule.method.event then { c1 with events := c1.events + obs.eventCount } else c1
    let started := st.timeMeteringStarted || st.rule.method.durat
    { st with
      counts := c2
      timeMeteringStarted := started
      timeSuspended := false
      idleTime := 0 }

/-- Check that SMF quota provisioning accounts only for non-redundant traffic. -/
def nonRedundantQuotaOk (nonRedundantExpected grantedQuota : Nat) : Bool :=
  grantedQuota >= nonRedundantExpected

/-! ## 4. Time measurement: IDT, CTP, DTP, Envelope Closure, timers -/

/-- Check whether time measurement is continuous (IDT is `none` or `0`). -/
def isContinuousTimeMeasurement (t : TimeConfig) : Bool :=
  match t.inactivityDetectionTime with
  | none => true
  | some 0 => true
  | some _ => false

/-- Advance time measurement across a tick with or without traffic under IDT. The idle time
grows for every measurement method. A non-zero IDT suspends time metering once reached, traffic
resumes it, and without one the time is measured continuously. -/
@[req "REQ-29244-5.2.2.2.1-011" "REQ-29244-5.2.2.2.1-012" "REQ-29244-7.5.2.4-038"
  "REQ-29244-7.5.4.4-041"]
def updateTimeActivity (st : UrrState) (elapsed : Nat) (trafficSeen : Bool) : UrrState :=
  if st.inactive then st
  else if !st.rule.method.durat then
    { st with idleTime := if trafficSeen then 0 else st.idleTime + elapsed }
  else if trafficSeen then
    { st with
      timeMeteringStarted := true
      timeSuspended := false
      idleTime := 0
      counts := { st.counts with duration := st.counts.duration + elapsed } }
  else if !st.timeMeteringStarted then
    { st with idleTime := st.idleTime + elapsed }
  else
    let newIdle := st.idleTime + elapsed
    let continuous : UrrState :=
      { st with
        idleTime := newIdle
        timeSuspended := false
        counts := { st.counts with duration := st.counts.duration + elapsed } }
    match st.rule.time.inactivityDetectionTime with
    | some idt =>
      if idt > 0 then
        if st.timeSuspended || newIdle >= idt then
          { st with idleTime := newIdle, timeSuspended := true }
        else continuous
      else continuous
    | none => continuous

/-- With an Inactivity Detection Time of zero or without one, the time measurement is
continuous: a tick without traffic is measured, even after an earlier suspension, until a
non-zero value is received or the measurement stops. -/
@[req "REQ-29244-5.2.2.2.1-013"]
theorem time_continuous_without_idt (st : UrrState) (elapsed : Nat)
    (ha : st.inactive = false) (hd : st.rule.method.durat = true)
    (hs : st.timeMeteringStarted = true)
    (hidt : st.rule.time.inactivityDetectionTime = none ∨
      st.rule.time.inactivityDetectionTime = some 0) :
    (updateTimeActivity st elapsed false).counts.duration = st.counts.duration + elapsed ∧
      (updateTimeActivity st elapsed false).timeSuspended = false := by
  rcases hidt with h | h <;> simp [updateTimeActivity, ha, hd, hs, h]

/-- Advance one Base Time Interval (BTI) for EPC CTP (Continuous Time Period).
Includes the last empty BTI when suspending, and resumes on subsequent traffic. -/
@[req "REQ-29244-5.2.2.2.1-014"]
def stepCtpInterval (st : UrrState) (bti : Nat) (trafficInInterval : Bool) :
    UrrState × Bool :=
  if st.inactive || !st.rule.method.durat ||
      !st.rule.time.quotaMechanism.any (·.intervalType == .ctp) then (st, false)
  else if trafficInInterval then
    ({ st with
        timeMeteringStarted := true
        timeSuspended := false
        idleTime := 0
        counts := { st.counts with duration := st.counts.duration + bti } }, false)
  else if st.timeMeteringStarted && !st.timeSuspended then
    -- Include the last empty BTI and suspend; envelope closure triggers if armed.
    ({ st with
        timeSuspended := true
        idleTime := st.idleTime + bti
        counts := { st.counts with duration := st.counts.duration + bti } },
      st.rule.triggers.envcl)
  else
    ({ st with idleTime := st.idleTime + bti }, false)

/-- Advance one Base Time Interval (BTI) of a Time Quota Mechanism of type DTP
(Discrete Time Period). Triggers an Envelope Closure report at the end of each BTI when
`ENVCL` is set. -/
@[req "REQ-29244-5.2.2.3.1-044" "REQ-29244-5.2.2.2.1-015"]
def stepDtpInterval (st : UrrState) (bti : Nat) (trafficInInterval : Bool) :
    UrrState × Bool :=
  if st.inactive || !st.rule.method.durat ||
      !st.rule.time.quotaMechanism.any (·.intervalType == .dtp) then (st, false)
  else if trafficInInterval then
    ({ st with
        timeMeteringStarted := true
        timeSuspended := false
        counts := { st.counts with duration := st.counts.duration + bti } },
      st.rule.triggers.envcl)
  else
    (st, st.rule.triggers.envcl)

/-- Check whether Envelope Closure should fire on IDT expiry, CTP empty BTI, or DTP end. -/
def checkEnvelopeClosure (st : UrrState) (idtExpired : Bool) (ctpEmptyBti : Bool)
    (dtpBtiEnd : Bool) : Bool :=
  st.rule.triggers.envcl && (idtExpired || ctpEmptyBti || dtpBtiEnd)

/-- Check Quota Holding Time expiry (idle duration reached). -/
@[req "REQ-29244-7.5.2.4-020" "REQ-29244-7.5.4.4-022"]
def checkQuotaHoldingTime (st : UrrState) : Bool :=
  match st.rule.common.quotaHoldingTime with
  | some qht => st.idleTime >= qht
  | none => false

/-- Check Quota Validity Time expiry; once expired, stops forwarding on incoming packets. -/
def checkQuotaValidityExpiry (features : UrrFeatures) (st : UrrState) (elapsed : Nat) :
    UrrState × Bool :=
  if !features.vtime then (st, false)
  else
    let totalElapsed := st.validityElapsed + elapsed
    match st.rule.common.quotaValidityTime with
    | some qvt =>
      if totalElapsed >= qvt then
        ({ st with
            validityElapsed := totalElapsed
            quotaValidityExpired := true
            quotaExhausted := true },
          st.rule.triggers.quvti && !st.quotaValidityExpired)
      else
        ({ st with validityElapsed := totalElapsed }, false)
    | none =>
      ({ st with validityElapsed := totalElapsed }, false)

/-- The handling of a packet arriving `elapsed` time units later: once the Quota validity timer
has expired, forwarding stops, or only limited traffic is forwarded as the operator policy of
the UP function allows (exempted traffic and quota action apply first). -/
@[req "REQ-29244-5.2.2.2.1-029"]
def validityExpiredHandling (policy : LimitedTrafficPolicy) (features : UrrFeatures)
    (st : UrrState) (elapsed : Nat) (appId sdfFilter : Option String) : QuotaHandling :=
  userPlaneHandling policy features (checkQuotaValidityExpiry features st elapsed).1
    appId sdfFilter

/-- Check Measurement Period expiry for periodic usage reports. -/
@[req "REQ-29244-7.5.2.4-006" "REQ-29244-7.5.4.4-008"]
def checkMeasurementPeriod (st : UrrState) (elapsed : Nat) : UrrState × Bool :=
  let newElapsed := st.elapsedPeriod + elapsed
  match st.rule.common.measurementPeriod with
  | some period =>
    if st.rule.triggers.perio && period > 0 && newElapsed >= period then
      ({ st with elapsedPeriod := 0 }, true)
    else
      ({ st with elapsedPeriod := newElapsed }, false)
  | none =>
    ({ st with elapsedPeriod := newElapsed }, false)

/-- Check User Plane Inactivity Timer expiry across all associated PDRs. -/
@[req "REQ-29244-7.5.2.4-070" "REQ-29244-7.5.4.4-077"]
def checkUpInactivityTimer (st : UrrState) : Bool :=
  match st.rule.common.userPlaneInactivityTimer with
  | some upit => st.rule.triggers.upint && st.idleTime >= upit
  | none => false

/-! ## 5. Usage report construction and post-report state updates -/

/-- Build the `VolumeMeasurement` IE including Total/UL/DL counters, and packet
counts when `MNOP` is both supported and requested. -/
@[req "REQ-29244-5.2.2.3.1-025" "REQ-29244-5.2.2.2.1-054"]
def buildVolumeMeasurement (features : UrrFeatures) (rule : UrrRule) (vc : VolumeCounter) :
    VolumeMeasurement :=
  let includePkts := features.mnop && rule.info.measureNumberOfPackets
  { total := vc.total
    uplink := vc.uplink
    downlink := vc.downlink
    totalPackets := if includePkts then some vc.totalPackets else none
    uplinkPackets := if includePkts then some vc.uplinkPackets else none
    downlinkPackets := if includePkts then some vc.downlinkPackets else none }

/-- Reset ongoing measurement counts after generating a usage report. -/
def resetCounts (st : UrrState) : UrrState :=
  { st with counts := {} }

/-- Adjust a single threshold after generating a report: re-apply the provisioned
threshold if the report was triggered by a threshold trigger; otherwise subtract
the reported usage. -/
def adjustThresholdAfterReport (isThresholdTrigger : Bool)
    (provisioned active : Option Nat) (reported : Nat) : Option Nat :=
  if isThresholdTrigger then
    provisioned
  else
    active.map (fun t => t - reported)

/-- Adjust a single quota after generating a report by subtracting the reported usage. -/
def adjustQuotaAfterReport (active : Option Nat) (reported : Nat) : Option Nat :=
  active.map (fun q => q - reported)

/-- Consider no quota remaining when a report is triggered by `QUHTI` or `QUVTI`. -/
@[req "REQ-29244-5.2.2.3.1-009"]
def clearQuotaOnTimerTrigger (st : UrrState) (trig : UsageReportTrigger) : UrrState :=
  if trig.quhti || trig.quvti then
    { st with
      activeVolumeQuota := st.activeVolumeQuota.map (fun _ => 0)
      activeTimeQuota := st.activeTimeQuota.map (fun _ => 0)
      activeEventQuota := st.activeEventQuota.map (fun _ => 0)
      quotaExhausted := true }
  else
    st

/-- Check whether `NORP` allows generating another trigger-based usage report. -/
@[req "REQ-29244-7.5.2.4-062" "REQ-29244-7.5.4.4-067"]
def canGenerateTriggeredReport (features : UrrFeatures) (st : UrrState) : Bool :=
  if !features.norp then true
  else
    match st.activeNumberOfReports with
    | some limit => st.reportsSent < limit
    | none => true

/-- Check whether Monitoring Time or `MBQE` can cause more reports than `NORP`. -/
def mayExceedNorp (rule : UrrRule) : Bool :=
  rule.numberOfReports.isSome &&
  (rule.common.monitoringTime.isSome || rule.info.beforeQosEnforcement)

/-- Deactivate a URR once its requested `Number of Reports` have been sent. -/
@[req "REQ-29244-5.2.2.2.1-046"]
def applyNorpAfterReport (features : UrrFeatures) (st : UrrState) (isSplitExtra : Bool) :
    UrrState :=
  if !features.norp || isSplitExtra then st
  else
    let sent := st.reportsSent + 1
    match st.activeNumberOfReports with
    | some limit =>
      if sent >= limit then
        { st with reportsSent := sent, inactive := true, inactiveReason := some .norpExhausted }
      else
        { st with reportsSent := sent }
    | none =>
      { st with reportsSent := sent }

/-- Apply all post-report state transitions: reset counts, update thresholds/quotas,
clear quota on `QUHTI`/`QUVTI`, increment `UR-SEQN`, and apply `NORP` accounting. -/
def applyPostReportUpdate (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (reported : UrrCounters) (isSplitExtra : Bool := false) :
    UrrState :=
  let isTh := trig.isThresholdTrigger
  let st1 := resetCounts st
  let st2 :=
    { st1 with
      nextSeqn := st.nextSeqn + 1
      activeVolumeThreshold :=
        adjustThresholdAfterReport isTh st.rule.volume.threshold st.activeVolumeThreshold
          reported.volumeAfterQos.total
      activeTimeThreshold :=
        adjustThresholdAfterReport isTh st.rule.time.threshold st.activeTimeThreshold
          reported.duration
      activeEventThreshold :=
        adjustThresholdAfterReport isTh st.rule.event.threshold st.activeEventThreshold
          reported.events
      activeVolumeQuota := adjustQuotaAfterReport st.activeVolumeQuota reported.volumeAfterQos.total
      activeTimeQuota := adjustQuotaAfterReport st.activeTimeQuota reported.duration
      activeEventQuota := adjustQuotaAfterReport st.activeEventQuota reported.events
      thresholdReported := if isTh then false else st.thresholdReported }
  let st3 := clearQuotaOnTimerTrigger st2 trig
  let qExhausted :=
    st3.quotaExhausted ||
    (st3.activeVolumeQuota == some 0) ||
    (st3.activeTimeQuota == some 0) ||
    (st3.activeEventQuota == some 0)
  let st4 := { st3 with quotaExhausted := qExhausted }
  applyNorpAfterReport features st4 isSplitExtra

/-- Generate a single Usage Report from the current ongoing counters, suppressing
measurement IEs for triggers that forbid them (`DROTH`, `START`, `MACAR`, `IPMJL`). -/
@[req "REQ-29244-5.2.2.3.1-026" "REQ-29244-7.5.5.2-002" "REQ-29244-7.5.7.2-002"
  "REQ-29244-7.5.8.3-002"]
def generateReport (features : UrrFeatures) (st : UrrState) (trig : UsageReportTrigger)
    (usageInfo : Option UsageInformation := none) (queryUrrRef : Option Nat := none)
    (isSplitExtra : Bool := false) : UrrUsageReport × UrrState :=
  let suppress := trig.isMeasurementSuppressed
  let volMeas :=
    if !suppress && st.rule.method.volum then
      let vc :=
        match usageInfo with
        | some .beforeQos => st.counts.volumeBeforeQos
        | _ => st.counts.volumeAfterQos
      some (buildVolumeMeasurement features st.rule vc)
    else
      none
  let durMeas := if !suppress && st.rule.method.durat then some st.counts.duration else none
  let evtMeas := if !suppress && st.rule.method.event then some st.counts.events else none
  let rep : UrrUsageReport :=
    { urrId := st.rule.urrId
      urSeqn := st.nextSeqn
      triggers := trig
      volumeMeasurement := volMeas
      durationMeasurement := durMeas
      eventMeasurement := evtMeas
      usageInfo := usageInfo
      queryUrrRef := queryUrrRef }
  let st' := applyPostReportUpdate features st trig st.counts isSplitExtra
  (rep, st')

/-- Build before/after QoS enforcement usage reports for the same URR ID when `MBQE`
is enabled; otherwise emit a single post-QoS report. -/
@[req "REQ-29244-5.2.2.3.1-022" "REQ-29244-5.2.2.3.1-023"]
def buildQosEnforcementReports (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (queryUrrRef : Option Nat := none) :
    List UrrUsageReport × UrrState :=
  if st.rule.info.beforeQosEnforcement && st.rule.method.volum && !trig.isMeasurementSuppressed then
    let afterRep : UrrUsageReport :=
      { urrId := st.rule.urrId
        urSeqn := st.nextSeqn
        triggers := trig
        volumeMeasurement := some (buildVolumeMeasurement features st.rule st.counts.volumeAfterQos)
        durationMeasurement := if st.rule.method.durat then some st.counts.duration else none
        eventMeasurement := if st.rule.method.event then some st.counts.events else none
        usageInfo := some .afterQos
        queryUrrRef := queryUrrRef }
    let beforeRep : UrrUsageReport :=
      { urrId := st.rule.urrId
        urSeqn := st.nextSeqn + 1
        triggers := trig
        volumeMeasurement := some (buildVolumeMeasurement features st.rule st.counts.volumeBeforeQos)
        durationMeasurement := none
        eventMeasurement := none
        usageInfo := some .beforeQos
        queryUrrRef := queryUrrRef }
    let st1 := applyPostReportUpdate features st trig st.counts false
    let st2 := { st1 with nextSeqn := st.nextSeqn + 2 }
    ([afterRep, beforeRep], st2)
  else
    let (rep, st') := generateReport features st trig none queryUrrRef false
    ([rep], st')

/-- Compute the reporting trigger flags currently fired by ongoing counters and timers. -/
def detectReportingTriggers (st : UrrState) (periodicDue : Bool := false)
    (immediateReq : Bool := false) : UsageReportTrigger :=
  let vq := volumeQuotaAction st
  let tq := timeQuotaAction st
  let eq := eventQuotaAction st
  { perio := periodicDue && st.rule.triggers.perio
    volth := vq.thresholdFired
    timth := tq.thresholdFired
    eveth := eq.thresholdFired
    volqu := vq.quotaFired
    timqu := tq.quotaFired
    evequ := eq.quotaFired
    droth := droppedDlThresholdReached st
    quhti := st.rule.triggers.quhti && checkQuotaHoldingTime st
    upint := checkUpInactivityTimer st
    immer := immediateReq }

/-- Check whether any flag in a `UsageReportTrigger` is set. -/
def UsageReportTrigger.anySet (t : UsageReportTrigger) : Bool :=
  t.perio || t.volth || t.timth || t.quhti || t.start || t.stopt || t.droth ||
  t.liusa || t.volqu || t.timqu || t.envcl || t.monit || t.immer || t.termr ||
  t.macar || t.eveth || t.evequ || t.ipmjl || t.quvti || t.emrre || t.upint

/-! ## 6. Quota updates, zero quota, and Monitoring Time -/

/-- Apply newly provisioned threshold and/or quota against ongoing measurements,
discarding any previous remaining quota. -/
@[req "REQ-29244-5.2.2.3.1-011"]
def applyNewThresholdQuota (st : UrrState) (newVolTh newVolQu : Option Nat)
    (newTimeTh newTimeQu : Option Nat) (newEvtTh newEvtQu : Option Nat) : UrrState :=
  { st with
    activeVolumeThreshold := newVolTh.orElse (fun _ => st.activeVolumeThreshold)
    activeVolumeQuota := newVolQu.orElse (fun _ => st.activeVolumeQuota)
    activeTimeThreshold := newTimeTh.orElse (fun _ => st.activeTimeThreshold)
    activeTimeQuota := newTimeQu.orElse (fun _ => st.activeTimeQuota)
    activeEventThreshold := newEvtTh.orElse (fun _ => st.activeEventThreshold)
    activeEventQuota := newEvtQu.orElse (fun _ => st.activeEventQuota)
    thresholdReported := false
    quotaExhausted :=
      if newVolQu.isNone && newTimeQu.isNone && newEvtQu.isNone then st.quotaExhausted
      else (newVolQu == some 0) || (newTimeQu == some 0) || (newEvtQu == some 0) }

/-- Handle receiving a zero quota value: mark quota exhausted, determine packet
action (respecting exemptions and `FAR ID for Quota Action`), and report ongoing
usage since the last report if non-zero. -/
def handleZeroQuota (features : UrrFeatures) (st : UrrState)
    (appId : Option String := none) (sdfFilter : Option String := none) :
    PacketDecision × Option UrrUsageReport × UrrState :=
  let decision := packetActionAtZeroQuota features st.rule appId sdfFilter
  let buffering :=
    match decision with
    | .quotaActionFar _ (some .buffer) => true
    | _ => st.bufferingTraffic
  let st0 := { st with quotaExhausted := true, bufferingTraffic := buffering }
  if !st0.counts.isZero && canGenerateTriggeredReport features st0 then
    let trig : UsageReportTrigger := { volqu := st0.rule.method.volum
                                       timqu := st0.rule.method.durat
                                       evequ := st0.rule.method.event }
    let (rep, st1) := generateReport features st0 trig
    (decision, some rep, { st1 with quotaExhausted := true, bufferingTraffic := buffering })
  else
    (decision, none, st0)

/-- A zero quota applies the FAR of the FAR ID for Quota Action when the CP function has
provisioned it, and otherwise stops forwarding, or lets only limited traffic through as the
operator policy of the UP function allows. -/
@[req "REQ-29244-5.2.2.3.1-014"]
def zeroQuotaHandling (policy : LimitedTrafficPolicy) (features : UrrFeatures) (st : UrrState)
    (appId sdfFilter : Option String) : QuotaHandling :=
  applyLimitedTrafficPolicy policy appId sdfFilter
    (handleZeroQuota features st appId sdfFilter).1

/-- Handle receiving a subsequent non-zero quota: the FAR associated with the PDR applies
again. The second component says that traffic buffered by the FAR ID for Quota Action, at a
quota of zero or once exhausted, is to be handled by that FAR. -/
@[req "REQ-29244-5.2.2.3.1-016"]
def handleNonZeroQuotaResume (st : UrrState) (newQuota : Nat) :
    PacketDecision × Bool × UrrState :=
  if newQuota > 0 then
    (.normalFar,
      st.bufferingTraffic ||
        ((st.quotaExhausted || quotaReached st) &&
          st.rule.farIdForQuotaAction.isSome && st.rule.quotaFarAction == some .buffer),
      { st with
        activeVolumeQuota := if st.rule.method.volum then some newQuota else st.activeVolumeQuota
        activeTimeQuota := if st.rule.method.durat then some newQuota else st.activeTimeQuota
        activeEventQuota := if st.rule.method.event then some newQuota else st.activeEventQuota
        quotaExhausted := false
        quotaValidityExpired := false
        bufferingTraffic := false })
  else
    (.stopForwarding, false, { st with quotaExhausted := true })

/-- Reset usage thresholds at Monitoring Time to the Subsequent Threshold IE if
provisioned, or otherwise to the remaining threshold after subtracting accumulated usage. -/
@[req "REQ-29244-5.2.2.2.1-032"]
def resetThresholdsAtMonitoringTime (st : UrrState) : UrrState :=
  let volTh :=
    match st.rule.volume.subsequentThreshold with
    | some s => some s
    | none => st.activeVolumeThreshold.map (fun t => t - st.counts.volumeAfterQos.total)
  let timeTh :=
    match st.rule.time.subsequentThreshold with
    | some s => some s
    | none => st.activeTimeThreshold.map (fun t => t - st.counts.duration)
  let evtTh :=
    match st.rule.event.subsequentThreshold with
    | some s => some s
    | none => st.activeEventThreshold.map (fun t => t - st.counts.events)
  { st with
    activeVolumeThreshold := volTh
    activeTimeThreshold := timeTh
    activeEventThreshold := evtTh
    activeVolumeQuota := st.rule.volume.subsequentQuota.orElse (fun _ => st.activeVolumeQuota)
    activeTimeQuota := st.rule.time.subsequentQuota.orElse (fun _ => st.activeTimeQuota)
    activeEventQuota := st.rule.event.subsequentQuota.orElse (fun _ => st.activeEventQuota) }

/-- With a Monitoring Time and zero or more additional ones, the usage up to each of them is
kept in a separate count and the thresholds are applied again at each. `traffic` gives each
packet with its time, `monitoringTime :: additional` the times in order. The result is the
counts before the monitoring times and the URR that measures after the last one. -/
@[req "REQ-29244-5.2.2.2.1-056"]
def measureAcrossMonitoringTimes (st : UrrState) (monitoringTime : Nat) (additional : List Nat)
    (traffic : List (Nat × PacketObservation)) : List UrrCounters × UrrState :=
  let measure := fun (s : UrrState) (packets : List (Nat × PacketObservation)) =>
    packets.foldl (fun s p => measureUsage s p.2) s
  let r := (monitoringTime :: additional).foldl
    (fun (acc : List UrrCounters × UrrState × List (Nat × PacketObservation)) t =>
      let s := measure acc.2.1 (acc.2.2.filter (·.1 < t))
      (acc.1 ++ [s.counts], { resetThresholdsAtMonitoringTime s with counts := {} },
        acc.2.2.filter (fun p => t ≤ p.1)))
    ([], st, traffic)
  (r.1, measure r.2.1 r.2.2)

/-- Build separate usage reports for usage before and after a Monitoring Time for
the same URR ID. -/
@[req "REQ-29244-5.2.2.2.1-033" "REQ-29244-5.2.2.3.1-017"]
def buildMonitoringTimeReports (features : UrrFeatures) (st : UrrState)
    (beforeCounts afterCounts : UrrCounters) : List UrrUsageReport × UrrState :=
  let trig : UsageReportTrigger := { monit := true }
  let (befRep, st1) :=
    generateReport features { st with counts := beforeCounts } trig (some .beforeMonitoringTime) none true
  let st2 := resetThresholdsAtMonitoringTime st1
  let (aftRep, st3) :=
    generateReport features { st2 with counts := afterCounts } trig (some .afterMonitoringTime) none true
  ([befRep, aftRep], st3)

/-- Build reports when multiple Monitoring Times occurred without an armed trigger:
several `BEF` reports followed by one `AFT` report. -/
@[req "REQ-29244-5.2.2.3.1-020" "REQ-29244-5.2.2.3.1-018"]
def buildMultiMonitoringTimeReports (features : UrrFeatures) (st : UrrState)
    (beforeSnapshots : List UrrCounters) (afterCounts : UrrCounters) :
    List UrrUsageReport × UrrState :=
  let trig : UsageReportTrigger := { monit := true }
  let (befReps, stAfterBef) :=
    beforeSnapshots.foldl
      (fun (acc, cur) snap =>
        let (r, next) :=
          generateReport features { cur with counts := snap } trig (some .beforeMonitoringTime) none true
        (acc ++ [r], next))
      ([], st)
  let stReset := resetThresholdsAtMonitoringTime stAfterBef
  let (aftRep, stFinal) :=
    generateReport features { stReset with counts := afterCounts } trig (some .afterMonitoringTime) none true
  (befReps ++ [aftRep], stFinal)

/-! ## 7. Deactivation, pause of charging (`NSPOC`), resume, and removal -/

/-- Check whether a trigger is still allowed to produce a usage report while the URR
is inactive (deactivated via `INAM`). -/
def allowedWhileInactive (trig : UsageReportTrigger) (isQueryOrRemoval : Bool) : Bool :=
  trig.quhti || trig.quvti || trig.perio || trig.liusa || trig.upint || isQueryOrRemoval

/-- Activate or deactivate a URR via the `Inactive Measurement` (`INAM`) flag.
Deactivation preserves ongoing measurement counts and generates no report. -/
@[req "REQ-29244-5.2.2.2.1-039"]
def setInactiveMeasurement (st : UrrState) (inactive : Bool) :
    Option UrrUsageReport × UrrState :=
  if inactive then
    (none,
      { st with
        inactive := true
        inactiveReason := some .inamFlag
        rule := { st.rule with info := { st.rule.info with inactiveMeasurement := true } } })
  else
    (none,
      { st with
        inactive := false
        inactiveReason := none
        rule := { st.rule with info := { st.rule.info with inactiveMeasurement := false } } })

/-- NSPOC pause-of-charging flags container. -/
structure NspocFlags where
  /-- Stop Usage Measurement for Pause of Charging (`SUMPC`). -/
  sumpc : Bool := false
  /-- Resume Usage Measurement for Pause of Charging (`RUMUC`). -/
  rumuc : Bool := false
  deriving DecidableEq, Repr

/-- A Start Pause of Charging indication sent to an upstream GTP-U entity. -/
structure StartPauseOfCharging where
  upstreamPeer : Nat
  deriving DecidableEq, Repr

/-- The UP function of a URR with the Send Start Pause of Charging flag sends the indication
to its upstream GTP-U entities once the Dropped DL Traffic Threshold is reached. -/
@[req "REQ-29244-5.2.2.2.1-041"]
def startPauseOfCharging (features : UrrFeatures) (st : UrrState) (upstreamPeers : List Nat) :
    List StartPauseOfCharging :=
  match st.rule.volume.droppedDlThreshold with
  | some th =>
    if features.nspoc && st.rule.info.sspoc && st.counts.droppedDl >= th then
      upstreamPeers.map StartPauseOfCharging.mk
    else []
  | none => []

/-- Stop usage measurement for a URR with `ASPOC = 1` upon receiving Start Pause
of Charging indication from a peer downstream GTP-U entity. -/
@[req "REQ-29244-5.2.2.2.1-042" "REQ-29244-7.5.2.4-050" "REQ-29244-7.5.4.4-051"]
def handleStartPauseChargingIndication (features : UrrFeatures) (st : UrrState) : UrrState :=
  if features.nspoc && st.rule.info.aspoc then
    { st with inactive := true, inactiveReason := some .sumpcPaused }
  else
    st

/-- Apply session-level `SUMPC`/`RUMUC` flags to all URRs with `ASPOC = 1`. -/
def applySessionPauseFlags (features : UrrFeatures) (flags : NspocFlags)
    (urrs : List UrrState) : List UrrState :=
  if !features.nspoc then urrs
  else
    urrs.map fun st =>
      if !st.rule.info.aspoc then st
      else if flags.sumpc then
        { st with inactive := true, inactiveReason := some .sumpcPaused }
      else if flags.rumuc && st.inactiveReason == some .sumpcPaused then
        { st with inactive := false, inactiveReason := none, reportsSent := 0 }
      else
        st

/-- Apply the `CIAM` flag in Create/Update URR to stop or resume a specific `ASPOC`
URR according to its `INAM` flag. -/
def applyCiamFlag (features : UrrFeatures) (st : UrrState) (ciam inam : Bool) : UrrState :=
  if features.nspoc && st.rule.info.aspoc && ciam then
    if inam then
      { st with
        inactive := true
        inactiveReason := some .inamFlag
        rule := { st.rule with info := { st.rule.info with inactiveMeasurement := true } } }
    else
      { st with
        inactive := false
        inactiveReason := none
        reportsSent := if st.inactive then 0 else st.reportsSent
        rule := { st.rule with info := { st.rule.info with inactiveMeasurement := false } } }
  else
    st

/-- Update specification for the `Number of Reports` (`NORP`) IE in Update URR. -/
inductive NumberOfReportsUpdate where
  /-- IE omitted (keep previous limit if any). -/
  | unchanged
  /-- IE present with null length (delete limit, continuous measurement). -/
  | nullLength
  /-- IE present with a new limit value. -/
  | setLimit (n : Nat)
  deriving DecidableEq, Repr

/-- Update the `Number of Reports` limit on a URR; null length clears the limit for
continuous measurement. -/
def updateNumberOfReports (st : UrrState) (upd : NumberOfReportsUpdate) : UrrState :=
  match upd with
  | .unchanged => st
  | .nullLength =>
    { st with
      activeNumberOfReports := none
      rule := { st.rule with numberOfReports := none } }
  | .setLimit n =>
    { st with
      activeNumberOfReports := some n
      rule := { st.rule with numberOfReports := some n } }

/-- Compute the effective maximum number of reports when resuming an inactive URR. -/
def resolveResumedReportLimit (previous : Option Nat) (upd : NumberOfReportsUpdate) :
    Option Nat :=
  match upd with
  | .setLimit n => some n
  | .nullLength => none
  | .unchanged => previous

/-- Resume a URR deactivated by setting `INAM` from `0` to `1`. -/
def resumeFromInam (st : UrrState) (norpUpd : NumberOfReportsUpdate := .unchanged) : UrrState :=
  if st.inactiveReason == some .inamFlag then
    let st1 := updateNumberOfReports st norpUpd
    { st1 with
      inactive := false
      inactiveReason := none
      reportsSent := 0
      rule := { st1.rule with info := { st1.rule.info with inactiveMeasurement := false } } }
  else
    st

/-- Resume a URR made inactive by `NORP` exhaustion using a new non-zero limit or
null length for continuous measurement. -/
@[req "REQ-29244-5.2.2.2.1-049"]
def resumeAfterNorp (st : UrrState) (norpUpd : NumberOfReportsUpdate) : UrrState :=
  if st.inactiveReason == some .norpExhausted then
    match norpUpd with
    | .setLimit n =>
      if n > 0 then
        { st with
          inactive := false
          inactiveReason := none
          reportsSent := 0
          activeNumberOfReports := some n
          rule := { st.rule with numberOfReports := some n } }
      else st
    | .nullLength =>
      { st with
        inactive := false
        inactiveReason := none
        reportsSent := 0
        activeNumberOfReports := none
        rule := { st.rule with numberOfReports := none } }
    | .unchanged => st
  else
    st

/-- Associate a new PDR with a URR, resuming it if it was inactive due to removal
of its last PDR. -/
@[req "REQ-29244-5.2.2.2.1-051"]
def associatePdr (st : UrrState) (pdrId : RuleId) : UrrState :=
  let pdrs := if st.associatedPdrs.contains pdrId then st.associatedPdrs else pdrId :: st.associatedPdrs
  if st.inactiveReason == some .lastPdrRemoved then
    { st with associatedPdrs := pdrs, inactive := false, inactiveReason := none, reportsSent := 0 }
  else
    { st with associatedPdrs := pdrs }

/-- A measurement resumed for an inactive URR (by `INAM`, a new PDR, `CIAM` or `RUMUC`) counts
its reports from zero, up to the Number of Reports of the Update URR if it has one, else the one
provisioned before; without either there is no limit. -/
@[req "REQ-29244-5.2.2.3.1-046"]
theorem resumed_report_limit (features : UrrFeatures) (st : UrrState)
    (upd : NumberOfReportsUpdate) (pdr : RuleId) (flags : NspocFlags) :
    (st.inactiveReason = some .inamFlag →
      (resumeFromInam st upd).reportsSent = 0 ∧
      (resumeFromInam st upd).activeNumberOfReports =
        resolveResumedReportLimit st.activeNumberOfReports upd) ∧
    (st.inactiveReason = some .lastPdrRemoved →
      (associatePdr st pdr).reportsSent = 0 ∧
      (associatePdr st pdr).activeNumberOfReports = st.activeNumberOfReports) ∧
    (features.nspoc = true → st.rule.info.aspoc = true → st.inactive = true →
      (applyCiamFlag features st true false).reportsSent = 0 ∧
      (applyCiamFlag features st true false).activeNumberOfReports = st.activeNumberOfReports) ∧
    (features.nspoc = true → st.rule.info.aspoc = true → flags.sumpc = false →
      flags.rumuc = true → st.inactiveReason = some .sumpcPaused →
      (applySessionPauseFlags features flags [st]).map (fun x =>
        (x.reportsSent, x.activeNumberOfReports)) = [(0, st.activeNumberOfReports)]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun hf ha hi => ?_, fun hf ha hs hr h => ?_⟩
  · cases upd <;> simp [resumeFromInam, h, updateNumberOfReports, resolveResumedReportLimit]
  · simp [associatePdr, h]
  · simp [applyCiamFlag, hf, ha, hi]
  · simp [applySessionPauseFlags, hf, ha, hs, hr, h]

/-- Remove a URR from the session: stop ongoing measurements and return a final
usage report if there are non-null measurements. -/
def removeUrr (features : UrrFeatures) (st : UrrState) :
    Option UrrUsageReport × UrrState :=
  if !st.counts.isZero then
    let (rep, st') := generateReport features st { termr := true }
    (some rep, { st' with inactive := true, inactiveReason := some .lastPdrRemoved })
  else
    (none, { st with inactive := true, inactiveReason := some .lastPdrRemoved })

/-- Remove a PDR association from a URR. If it was the last associated PDR, keep
the URR, emit a final report if non-null, and reset all measurements. -/
@[req "REQ-29244-5.2.2.3.1-028"]
def removePdr (features : UrrFeatures) (st : UrrState) (pdrId : RuleId) :
    Option UrrUsageReport × UrrState :=
  let remaining := st.associatedPdrs.filter (· != pdrId)
  if remaining.isEmpty then
    if !st.counts.isZero then
      let (rep, st') := generateReport features st { termr := true }
      (some rep,
        { st' with
          associatedPdrs := []
          counts := {}
          inactive := true
          inactiveReason := some .lastPdrRemoved })
    else
      (none,
        { st with
          associatedPdrs := []
          counts := {}
          inactive := true
          inactiveReason := some .lastPdrRemoved })
  else
    (none, { st with associatedPdrs := remaining })

/-! ## 8. Query URR, additional usage reports, and session deletion -/

/-- Adjust threshold/quota after a URR query: re-apply the updated threshold if
included in the Update URR IE; otherwise subtract the reported usage. -/
@[req "REQ-29244-5.2.2.3.1-036"]
def postQueryThresholdUpdate (st : UrrState) (reported : UrrCounters)
    (updateVolTh updateTimeTh : Option Nat) : UrrState :=
  let volTh :=
    match updateVolTh with
    | some v => some v
    | none => st.activeVolumeThreshold.map (fun t => t - reported.volumeAfterQos.total)
  let timeTh :=
    match updateTimeTh with
    | some t => some t
    | none => st.activeTimeThreshold.map (fun x => x - reported.duration)
  { st with
    activeVolumeThreshold := volTh
    activeTimeThreshold := timeTh
    activeVolumeQuota := adjustQuotaAfterReport st.activeVolumeQuota reported.volumeAfterQos.total
    activeTimeQuota := adjustQuotaAfterReport st.activeTimeQuota reported.duration
    activeEventQuota := adjustQuotaAfterReport st.activeEventQuota reported.events }

/-- Query a single URR (using its definition prior to any update) and emit a usage
report if there are non-null measurements. -/
@[req "REQ-29244-5.2.2.3.1-042"]
def querySingleUrr (features : UrrFeatures) (st : UrrState)
    (queryUrrRef : Option Nat := none) (updateVolTh updateTimeTh : Option Nat := none) :
    Option UrrUsageReport × UrrState :=
  if !st.counts.isZero then
    let reported := st.counts
    let (rep, st1) := generateReport features st { immer := true } none queryUrrRef
    -- `generateReport` already adjusted volume and time: adjust them once, from before
    let st2 := postQueryThresholdUpdate
      { st1 with
        activeVolumeThreshold := st.activeVolumeThreshold
        activeTimeThreshold := st.activeTimeThreshold
        activeVolumeQuota := st.activeVolumeQuota
        activeTimeQuota := st.activeTimeQuota
        activeEventQuota := st.activeEventQuota } reported updateVolTh updateTimeTh
    (some rep, st2)
  else
    (none, st)

/-- Additional Usage Reports Information IE (`AURI` flag or total count). -/
structure AdditionalUsageReportsInfo where
  /-- `AURI` flag indicating more usage reports follow. -/
  auri : Bool := false
  /-- Optional total number of additional usage reports sent after the response. -/
  totalAdditionalReports : Option Nat := none
  deriving DecidableEq, Repr

/-- One additional PFCP Session Report Request batch carrying overflow reports. -/
structure AdditionalReportMsg where
  /-- Usage reports carried in this message. -/
  reports : List UrrUsageReport
  /-- Additional Usage Reports Information IE. -/
  additionalInfo : AdditionalUsageReportsInfo
  /-- `PSDBU` flag (set to `true` on the final report request of session deletion). -/
  psdbu : Bool := false
  deriving DecidableEq, Repr

/-- Split a list of usage reports into those fitting in the response and additional
PFCP Session Report Request messages, attaching `AURI` / total count and `PSDBU`. -/
@[req "REQ-29244-5.2.2.3.1-034" "REQ-29244-5.2.2.3.1-040" "REQ-29244-5.2.2.3.1-041"]
def splitReportsForResponse (reports : List UrrUsageReport) (responseCapacity : Nat)
    (useAuriInResponse : Bool) (isDeletion : Bool := false) (auriInExtras : Bool := true) :
    List UrrUsageReport × Option AdditionalUsageReportsInfo × List AdditionalReportMsg :=
  let inResp := reports.take responseCapacity
  let overflow := reports.drop responseCapacity
  if overflow.isEmpty then
    (inResp, none, [])
  else
    let total := overflow.length
    let respInfo : AdditionalUsageReportsInfo :=
      if useAuriInResponse then
        { auri := true, totalAdditionalReports := none }
      else
        { auri := false, totalAdditionalReports := some total }
    let extras :=
      overflow.zipIdx.map fun (r, idx) =>
        let isLast := idx + 1 == total
        let msgInfo : AdditionalUsageReportsInfo :=
          if useAuriInResponse && idx == 0 then
            { auri := auriInExtras && !isLast, totalAdditionalReports := some total }
          else
            { auri := auriInExtras && !isLast, totalAdditionalReports := none }
        { reports := [r]
          additionalInfo := msgInfo
          psdbu := isDeletion && isLast }
    (inResp, some respInfo, extras)

/-- Extended response cause for PFCP Session Deletion Response. -/
inductive SessionDelCause where
  /-- Standard acceptance (reusing `PfcpSessCause.requestAccepted`). -/
  | accepted (cause : PfcpSessCause)
  /-- More Usage Report to send (used with additional deletion report messages). -/
  | moreUsageReportToSend
  deriving DecidableEq, Repr

/-- Session Deletion Response payload covering URR reporting flags. -/
structure SessionDelReportResponse where
  /-- Response cause. -/
  cause : SessionDelCause
  /-- Reports embedded in the Session Deletion Response. -/
  inlineReports : List UrrUsageReport
  /-- Additional Usage Reports Information IE, if overflow reports exist. -/
  additionalInfo : Option AdditionalUsageReportsInfo := none
  /-- `PURU` flag (pending unacknowledged Session Report Requests). -/
  puru : Bool := false
  /-- Whether the CP function advertised `ARDR` in Session Deletion Request. -/
  cpSupportsArdr : Bool := false
  deriving DecidableEq, Repr

/-- Build the Session Deletion Response and any additional Session Report Request
messages reporting resources consumed since the last report for each URR. -/
@[req "REQ-29244-5.2.2.3.1-048" "REQ-29244-5.2.2.3.1-051" "REQ-29244-5.2.2.3.1-054"
  "REQ-29244-5.2.2.3.1-056"]
def terminateSessionReports (features : UrrFeatures) (urrs : List UrrState)
    (responseCapacity : Nat) (cpSupportsArdr useAuriInResponse hasPendingUnacked : Bool) :
    SessionDelReportResponse × List AdditionalReportMsg × List UrrState :=
  let (allReps, newStates) :=
    urrs.foldl
      (fun (reps, sts) st =>
        let (r, st') := generateReport features st { termr := true }
        (reps ++ [r], sts ++ [st']))
      ([], [])
  let (inline, addInfo, extras) :=
    if cpSupportsArdr then
      splitReportsForResponse allReps responseCapacity useAuriInResponse true
    else
      (allReps, none, [])
  let cause :=
    if extras.isEmpty then SessionDelCause.accepted .requestAccepted
    else SessionDelCause.moreUsageReportToSend
  let resp : SessionDelReportResponse :=
    { cause := cause
      inlineReports := inline
      additionalInfo := addInfo
      puru := hasPendingUnacked
      cpSupportsArdr := cpSupportsArdr }
  (resp, extras, newStates)

/-- Check the CP deletion hold rule. With `More Usage Report to send`, the CP keeps the session
until `PSDBU = 1` is received, the declared total count of additional reports has arrived, or an
implementation timer expires. A response with `PURU = 1` is also held until the timer
expires. -/
@[req "REQ-29244-5.2.2.3.1-057"]
def cpCanFinalizeSessionDeletion (resp : SessionDelReportResponse)
    (receivedPsdbu : Bool) (receivedAdditionalCount : Nat) (timerExpired : Bool) : Bool :=
  match resp.cause with
  | .accepted _ => !resp.puru || timerExpired
  | .moreUsageReportToSend =>
    let countSatisfied :=
      match resp.additionalInfo.bind (·.totalAdditionalReports) with
      | some total => receivedAdditionalCount >= total
      | none => false
    (receivedPsdbu || countSatisfied || timerExpired) && (!resp.puru || timerExpired)

/-- What the CP function keeps of a PFCP session once it has the Session Deletion Response and
what followed it: nothing when it can delete the session. -/
def cpSessionAfterDeletionResponse {α : Type} (session : α) (resp : SessionDelReportResponse)
    (receivedPsdbu : Bool) (receivedAdditionalCount : Nat) (timerExpired : Bool) : Option α :=
  if cpCanFinalizeSessionDeletion resp receivedPsdbu receivedAdditionalCount timerExpired then
    none
  else some session

/-- With "More Usage Report to send", the CP function keeps the session while it has neither the
PSDBU flag, nor the announced number of reports, nor the expiry of its timer. -/
@[req "REQ-29244-5.2.2.3.1-055"]
theorem cp_keeps_session_for_more_reports {α : Type} (session : α)
    (resp : SessionDelReportResponse) (received : Nat)
    (cause : resp.cause = .moreUsageReportToSend)
    (awaited : ∀ total, resp.additionalInfo.bind (·.totalAdditionalReports) = some total →
      received < total) :
    cpSessionAfterDeletionResponse session resp false received false = some session := by
  have notYet : cpCanFinalizeSessionDeletion resp false received false = false := by
    unfold cpCanFinalizeSessionDeletion
    rw [cause]
    cases h : resp.additionalInfo.bind (·.totalAdditionalReports) with
    | none => simp
    | some total =>
      have := awaited total h
      simp [Nat.not_le.2 this]
  simp [cpSessionAfterDeletionResponse, notYet]

/-- Indicate whether the CP should wait before deleting the session due to `PURU = 1`. -/
def cpShouldWaitBeforeDelete (resp : SessionDelReportResponse) : Bool :=
  resp.puru

/-! ## 9. Linked usage reporting (clause 5.2.2.4) -/

/-- Find all URR IDs that link to a given target URR ID via `LIUSA` and `linkedUrrIds`. -/
@[req "REQ-29244-5.2.2.4-002" "REQ-29244-5.2.2.4-003" "REQ-29244-5.2.2.4-005" "REQ-29244-5.2.2.4-007"]
def findLinkedDependents (urrs : List UrrState) (targetUrrId : RuleId) : List RuleId :=
  (urrs.filter fun st =>
    st.rule.triggers.liusa && st.rule.linkedUrrIds.contains targetUrrId).map (·.rule.urrId)

/-- Generate a usage report for a target URR Y and also generate linked usage reports
(`LIUSA` trigger) for every URR X referencing Y. -/
@[req "REQ-29244-7.5.2.4-040"]
def generateReportsWithLinks (features : UrrFeatures) (urrs : List UrrState)
    (targetUrrId : RuleId) (trig : UsageReportTrigger) (queryUrrRef : Option Nat := none) :
    List UrrUsageReport × List UrrState :=
  let linkedIds := findLinkedDependents urrs targetUrrId
  urrs.foldl
    (fun (reps, sts) st =>
      if st.rule.urrId == targetUrrId then
        let (r, st') := generateReport features st trig none queryUrrRef
        (reps ++ [r], sts ++ [st'])
      else if linkedIds.contains st.rule.urrId then
        let (r, st') := generateReport features st { liusa := true } none queryUrrRef
        (reps ++ [r], sts ++ [st'])
      else
        (reps, sts ++ [st]))
    ([], [])

/-- Query one or more URRs and collect their non-null reports plus any linked reports. -/
def queryUrrs (features : UrrFeatures) (urrs : List UrrState) (targetIds : List RuleId)
    (queryUrrRef : Option Nat := none) : List UrrUsageReport × List UrrState :=
  let linkedIds :=
    urrs.filter (fun st =>
      st.rule.triggers.liusa && st.rule.linkedUrrIds.any (fun lid => targetIds.contains lid))
    |>.map (·.rule.urrId)
  urrs.foldl
    (fun (reps, sts) st =>
      if targetIds.contains st.rule.urrId then
        let (optR, st') := querySingleUrr features st queryUrrRef
        match optR with
        | some r => (reps ++ [r], sts ++ [st'])
        | none => (reps, sts ++ [st'])
      else if linkedIds.contains st.rule.urrId && !st.counts.isZero then
        let (r, st') := generateReport features st { liusa := true } none queryUrrRef
        (reps ++ [r], sts ++ [st'])
      else
        (reps, sts ++ [st]))
    ([], [])

/-! ## 10. Credit pooling (EPC, clauses 5.2.2.2.2 and 5.2.2.3.2) -/

/-- Check whether a Credit Pool URR uses valid measurement method flags
(volume, duration, or combined volume/duration). -/
def validCreditPoolMethod (m : MeasurementMethod) : Bool :=
  (m.volum || m.durat) && !m.event

/-- Calculate the Credit Pool threshold or quota using the RFC 4006 weighted sum
`S = sum (Q_i * M_i)`. -/
def calcPoolLimit (entries : List AggregatedUrrEntry) : Nat :=
  entries.foldl (fun acc e => acc + e.quota * e.multiplier) 0

/-- Create an EPC Credit Pool URR and link each member URR to it via `linkedUrrIds`. -/
def createCreditPoolUrr (poolUrrId : RuleId) (method : MeasurementMethod)
    (triggers : ReportingTriggers) (entries : List AggregatedUrrEntry)
    (members : List UrrRule) : UrrRule × List UrrRule :=
  let totalLimit := calcPoolLimit entries
  let poolRule : UrrRule :=
    { urrId := poolUrrId
      method := method
      triggers := triggers
      volume :=
        if method.volum then
          { threshold := if triggers.volth then some totalLimit else none
            quota := if triggers.volqu || !triggers.volth then some totalLimit else none }
        else {}
      time :=
        if method.durat then
          { threshold := if triggers.timth then some totalLimit else none
            quota := if triggers.timqu || !triggers.timth then some totalLimit else none }
        else {}
      aggregatedUrrs := entries }
  let memberIds := entries.map (·.urrId)
  let updatedMembers :=
    members.map fun m =>
      if memberIds.contains m.urrId then
        let links :=
          if m.linkedUrrIds.contains poolUrrId then m.linkedUrrIds else poolUrrId :: m.linkedUrrIds
        { m with
          triggers := { m.triggers with liusa := true }
          linkedUrrIds := links }
      else
        m
  (poolRule, updatedMembers)

/-- Calculate aggregate Credit Pool usage `U = sum (C_i * M_i)` from member URR states. -/
def calcCreditPoolUsage (entries : List AggregatedUrrEntry) (members : List UrrState)
    (useDuration : Bool := false) : Nat :=
  entries.foldl
    (fun acc e =>
      let c :=
        match members.find? (fun st => st.rule.urrId == e.urrId) with
        | some st => if useDuration then st.counts.duration else st.counts.volumeAfterQos.total
        | none => 0
      acc + c * e.multiplier)
    0

/-- Outcome of evaluating a Credit Pool URR against its aggregated usage. -/
structure CreditPoolEval where
  /-- Aggregated usage across member URRs. -/
  aggregatedUsage : Nat
  /-- Whether a usage report should be generated for the Credit Pool URR. -/
  generateReport : Bool
  /-- Member URR IDs whose forwarding must be stopped (quota exceeded without threshold). -/
  stopForwardingUrrs : List RuleId
  deriving DecidableEq, Repr

/-- Evaluate a Credit Pool URR: a report is due when the counted usage exceeds the threshold,
or, without a threshold, the quota; usage over the quota stops all Aggregated URRs. -/
def evalCreditPool (poolRule : UrrRule) (members : List UrrState)
    (useDuration : Bool := false) : CreditPoolEval :=
  let usage := calcCreditPoolUsage poolRule.aggregatedUrrs members useDuration
  let th := if useDuration then poolRule.time.threshold else poolRule.volume.threshold
  let qu := if useDuration then poolRule.time.quota else poolRule.volume.quota
  let over := qu.any (usage > ·)
  { aggregatedUsage := usage
    generateReport :=
      match th with
      | some t => usage > t
      | none => over
    stopForwardingUrrs := if over then poolRule.aggregatedUrrs.map (·.urrId) else [] }

/-! ## 11. End Marker reception reporting (clause 5.2.2.5) -/

/-- Minimal FAR entry used for End Marker buffering/forwarding setup. -/
structure SimpleFar where
  farId : RuleId
  applyAction : FarApplyAction
  deriving DecidableEq, Repr

/-- Setup describing the pair of PDRs/FARs and the `REEMR` URR for End Marker reporting. -/
structure EndMarkerSetup where
  /-- Provisioning message carrying the `Create URR` IE. -/
  message : ProvisionMessage
  /-- PDR ID for buffered incoming DL data (`BUFF`). -/
  bufferedPdrId : RuleId
  /-- FAR for buffered incoming DL data (`BUFF`). -/
  bufferedFar : SimpleFar
  /-- PDR ID for forwarding buffered DL data from old I-UPF (`FORW`). -/
  forwardedPdrId : RuleId
  /-- FAR for forwarding buffered DL data from old I-UPF (`FORW`). -/
  forwardedFar : SimpleFar
  /-- URR with `REEMR = 1`. -/
  urr : UrrRule
  /-- URRs associated with the forwarding PDR. -/
  forwardedPdrUrrIds : List RuleId
  deriving DecidableEq, Repr

/-- Build the new I-UPF End Marker reporting setup (PDR-1/FAR-1=BUFF, PDR-2/FAR-2=FORW,
and URR with `REEMR = 1` in Session Establishment Request). -/
def setupEndMarkerIUpf (pdr1 far1 pdr2 far2 urrId : RuleId)
    (method : MeasurementMethod := { volum := true }) : EndMarkerSetup :=
  { message := .sessionEstablishment
    bufferedPdrId := pdr1
    bufferedFar := { farId := far1, applyAction := .buff }
    forwardedPdrId := pdr2
    forwardedFar := { farId := far2, applyAction := .forw }
    urr := { urrId := urrId, method := method, triggers := { reemr := true } }
    forwardedPdrUrrIds := [urrId] }

/-- Build the PSA UPF End Marker reporting setup when removing the old I-UPF without
replacing it (PDR-3/FAR-3=BUFF, PDR-4/FAR-4=FORW, `REEMR = 1` in Session Modification Request). -/
def setupEndMarkerPsaUpf (pdr3 far3 pdr4 far4 urrId : RuleId)
    (method : MeasurementMethod := { volum := true }) : EndMarkerSetup :=
  { message := .sessionModification
    bufferedPdrId := pdr3
    bufferedFar := { farId := far3, applyAction := .buff }
    forwardedPdrId := pdr4
    forwardedFar := { farId := far4, applyAction := .forw }
    urr := { urrId := urrId, method := method, triggers := { reemr := true } }
    forwardedPdrUrrIds := [urrId] }

/-- The rules the SMF provides to have the End Marker reported: in the new I-UPF when it
selects one to replace the old I-UPF, else in the PSA UPF. -/
@[req "REQ-29244-5.2.2.5-002" "REQ-29244-5.2.2.5-003" "REQ-29244-5.2.2.5-004"
  "REQ-29244-5.2.2.5-005"]
def setupEndMarker (newIUpf : Bool) (bufPdr bufFar fwdPdr fwdFar urrId : RuleId)
    (method : MeasurementMethod := { volum := true }) : EndMarkerSetup :=
  if newIUpf then setupEndMarkerIUpf bufPdr bufFar fwdPdr fwdFar urrId method
  else setupEndMarkerPsaUpf bufPdr bufFar fwdPdr fwdFar urrId method

/-- With or without a new I-UPF, the request asks for the End Marker reception report on the
PDR that receives the buffered data from the old I-UPF. -/
@[req "REQ-29244-5.2.2.5-001"]
theorem end_marker_report_requested (newIUpf : Bool) (bufPdr bufFar fwdPdr fwdFar urrId : RuleId)
    (method : MeasurementMethod) :
    let s := setupEndMarker newIUpf bufPdr bufFar fwdPdr fwdFar urrId method
    s.urr.triggers.reemr = true ∧ s.urr.urrId ∈ s.forwardedPdrUrrIds := by
  cases newIUpf <;> simp [setupEndMarker, setupEndMarkerIUpf, setupEndMarkerPsaUpf]

/-- Result of processing an incoming packet for End Marker reception reporting. -/
structure EndMarkerResult where
  /-- Whether the packet was discarded (true for End Marker packets). -/
  packetDiscarded : Bool
  /-- Generated Usage Report with `EMRRE = 1` when an End Marker arrived. -/
  report : Option UrrUsageReport
  /-- Updated URR state. -/
  state : UrrState
  deriving DecidableEq, Repr

/-- Process a received End Marker packet: send a usage report with `EMRRE = 1`
containing the configured measurements and discard the End Marker packet. -/
def handleEndMarkerReception (features : UrrFeatures) (st : UrrState)
    (obs : PacketObservation) : EndMarkerResult :=
  if obs.isEndMarker && st.rule.triggers.reemr then
    let (rep, st') := generateReport features st { emrre := true }
    { packetDiscarded := true, report := some rep, state := st' }
  else
    { packetDiscarded := false, report := none, state := measureUsage st obs }

/-- Transition the buffered DL FAR from `BUFF` to `FORW` after End Marker reporting. -/
def releaseBufferedDlFar (far : SimpleFar) : SimpleFar :=
  if far.applyAction == .buff then { far with applyAction := .forw } else far

/-! ## 12. Formal properties and theorems -/

/-- When both volume threshold and quota are provisioned with only `VOLTH` set,
reaching the threshold emits a report without stopping forwarding (before quota). -/
theorem evalPair_threshold_only_trigger_reports_at_threshold (th qu m : Nat)
    (hHit : m ≥ th) (hBelow : m < qu) :
    let r := evalPairThresholdQuota
      { threshold := some th, quota := some qu, thresholdTrigger := true, quotaTrigger := false }
      m false
    r.sendReport = true ∧ r.stopForwarding = false ∧ r.thresholdFired = true ∧ r.quotaFired = false := by
  simp [evalPairThresholdQuota, hHit, show ¬ (m ≥ qu) by omega]

/-- When both threshold and quota are provisioned with only threshold trigger set,
subsequently reaching quota stops forwarding without emitting a new usage report. -/
theorem evalPair_threshold_only_trigger_stops_silently_at_quota (th qu m : Nat)
    (hQu : m ≥ qu) :
    let r := evalPairThresholdQuota
      { threshold := some th, quota := some qu, thresholdTrigger := true, quotaTrigger := false }
      m true
    r.sendReport = false ∧ r.stopForwarding = true := by
  simp [evalPairThresholdQuota, hQu]

/-- When both threshold and quota are provisioned with both triggers set, reaching the
threshold emits a report, and later reaching the quota emits another report and stops. -/
theorem evalPair_both_triggers_reports_both (th qu m1 m2 : Nat)
    (h1 : m1 ≥ th) (h2 : m2 ≥ qu) :
    (evalPairThresholdQuota
      { threshold := some th, quota := some qu, thresholdTrigger := true, quotaTrigger := true }
      m1 false).sendReport = true ∧
    (evalPairThresholdQuota
      { threshold := some th, quota := some qu, thresholdTrigger := true, quotaTrigger := true }
      m2 true).sendReport = true ∧
    (evalPairThresholdQuota
      { threshold := some th, quota := some qu, thresholdTrigger := true, quotaTrigger := true }
      m2 true).stopForwarding = true := by
  simp [evalPairThresholdQuota, h1, h2]

/-- Helper: `applyNorpAfterReport` does not modify `counts`. -/
private theorem applyNorpAfterReport_counts (features : UrrFeatures) (st : UrrState)
    (isSplitExtra : Bool) :
    (applyNorpAfterReport features st isSplitExtra).counts = st.counts := by
  unfold applyNorpAfterReport
  split
  · rfl
  · cases st.activeNumberOfReports with
    | none => rfl
    | some limit =>
      dsimp only
      split <;> rfl

/-- Helper: `applyNorpAfterReport` does not modify `nextSeqn`. -/
private theorem applyNorpAfterReport_nextSeqn (features : UrrFeatures) (st : UrrState)
    (isSplitExtra : Bool) :
    (applyNorpAfterReport features st isSplitExtra).nextSeqn = st.nextSeqn := by
  unfold applyNorpAfterReport
  split
  · rfl
  · cases st.activeNumberOfReports with
    | none => rfl
    | some limit =>
      dsimp only
      split <;> rfl

/-- Helper: `clearQuotaOnTimerTrigger` does not modify `counts`. -/
private theorem clearQuotaOnTimerTrigger_counts (st : UrrState) (trig : UsageReportTrigger) :
    (clearQuotaOnTimerTrigger st trig).counts = st.counts := by
  unfold clearQuotaOnTimerTrigger
  split <;> rfl

/-- Helper: `clearQuotaOnTimerTrigger` does not modify `nextSeqn`. -/
private theorem clearQuotaOnTimerTrigger_nextSeqn (st : UrrState) (trig : UsageReportTrigger) :
    (clearQuotaOnTimerTrigger st trig).nextSeqn = st.nextSeqn := by
  unfold clearQuotaOnTimerTrigger
  split <;> rfl

/-- Helper: `applyPostReportUpdate` always resets `counts` to zero. -/
private theorem applyPostReportUpdate_counts (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (reported : UrrCounters) (isSplitExtra : Bool) :
    (applyPostReportUpdate features st trig reported isSplitExtra).counts = {} := by
  unfold applyPostReportUpdate
  rw [applyNorpAfterReport_counts]
  simp [clearQuotaOnTimerTrigger_counts, resetCounts]

/-- Helper: `applyPostReportUpdate` always increments `nextSeqn` by 1. -/
private theorem applyPostReportUpdate_nextSeqn (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (reported : UrrCounters) (isSplitExtra : Bool) :
    (applyPostReportUpdate features st trig reported isSplitExtra).nextSeqn = st.nextSeqn + 1 := by
  unfold applyPostReportUpdate
  rw [applyNorpAfterReport_nextSeqn]
  simp [clearQuotaOnTimerTrigger_nextSeqn]

/-- Reaching a provisioned volume threshold with `VOLTH` enabled and unreported triggers `VOLTH`. -/
theorem volumeThreshold_fires_when_unreported (st : UrrState) (th : Nat)
    (hTh : st.activeVolumeThreshold = some th)
    (hTrig : st.rule.triggers.volth = true)
    (hNotRep : st.thresholdReported = false)
    (hReach : st.counts.volumeAfterQos.total ≥ th) :
    (detectReportingTriggers st).volth = true := by
  simp [detectReportingTriggers, volumeQuotaAction, evalPairThresholdQuota, hTh, hTrig, hNotRep, hReach]
  cases st.activeVolumeQuota <;> cases st.rule.triggers.volqu <;> simp_all

/-- Reaching a provisioned volume quota with no threshold always generates a report
and requests stopping forwarding. -/
theorem volumeQuota_without_threshold_reports_and_stops (st : UrrState) (qu : Nat)
    (hNoTh : st.activeVolumeThreshold = none)
    (hQu : st.activeVolumeQuota = some qu)
    (hReach : st.counts.volumeAfterQos.total ≥ qu) :
    (volumeQuotaAction st).sendReport = true ∧
    (volumeQuotaAction st).stopForwarding = true := by
  simp [volumeQuotaAction, evalPairThresholdQuota, hNoTh, hQu, hReach]

/-- Reaching a provisioned time threshold with `TIMTH` enabled and unreported triggers `TIMTH`. -/
theorem timeThreshold_fires_when_unreported (st : UrrState) (th : Nat)
    (hTh : st.activeTimeThreshold = some th)
    (hTrig : st.rule.triggers.timth = true)
    (hNotRep : st.thresholdReported = false)
    (hReach : st.counts.duration ≥ th) :
    (detectReportingTriggers st).timth = true := by
  simp [detectReportingTriggers, timeQuotaAction, evalPairThresholdQuota, hTh, hTrig, hNotRep, hReach]
  cases st.activeTimeQuota <;> cases st.rule.triggers.timqu <;> simp_all

/-- Reaching a provisioned event threshold with `EVETH` enabled and unreported triggers `EVETH`. -/
theorem eventThreshold_fires_when_unreported (st : UrrState) (th : Nat)
    (hTh : st.activeEventThreshold = some th)
    (hTrig : st.rule.triggers.eveth = true)
    (hNotRep : st.thresholdReported = false)
    (hReach : st.counts.events ≥ th) :
    (detectReportingTriggers st).eveth = true := by
  simp [detectReportingTriggers, eventQuotaAction, evalPairThresholdQuota, hTh, hTrig, hNotRep, hReach]
  cases st.activeEventQuota <;> cases st.rule.triggers.evequ <;> simp_all

/-- The usage reported by `generateReport` equals the usage accumulated since the last
report, and the ongoing counters are reset to zero afterwards. -/
theorem report_usage_eq_measured_since_last (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger)
    (hVol : st.rule.method.volum = true)
    (hDur : st.rule.method.durat = true)
    (hEvt : st.rule.method.event = true)
    (hNoSupp : trig.isMeasurementSuppressed = false) :
    let (rep, st') := generateReport features st trig
    rep.volumeMeasurement = some (buildVolumeMeasurement features st.rule st.counts.volumeAfterQos) ∧
    rep.durationMeasurement = some st.counts.duration ∧
    rep.eventMeasurement = some st.counts.events ∧
    st'.counts = {} := by
  simp [generateReport, hVol, hDur, hEvt, hNoSupp, applyPostReportUpdate_counts]

/-- Generating a report resets the counts of the URR; unless its trigger forbids
measurements, the report carries the usage counted since the previous one. -/
@[req "REQ-29244-5.2.2.3.1-006"]
theorem report_counts_since_last (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) :
    (generateReport features st trig).2.counts = {} ∧
      (trig.isMeasurementSuppressed = false →
        (generateReport features st trig).1.volumeMeasurement =
          (if st.rule.method.volum then
            some (buildVolumeMeasurement features st.rule st.counts.volumeAfterQos)
          else none) ∧
        (generateReport features st trig).1.durationMeasurement =
          (if st.rule.method.durat then some st.counts.duration else none) ∧
        (generateReport features st trig).1.eventMeasurement =
          (if st.rule.method.event then some st.counts.events else none)) := by
  refine ⟨?_, fun h => ?_⟩
  · simp [generateReport, applyPostReportUpdate_counts]
  · simp [generateReport, h]

/-- Upon a report, the thresholds are applied again in full when it was triggered by `VOLTH`,
`TIMTH` or `EVETH`; otherwise the reported usage is subtracted from them. -/
@[req "REQ-29244-5.2.2.3.1-007"]
theorem report_readjusts_thresholds (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) :
    (generateReport features st trig).2.activeVolumeThreshold =
        (if trig.isThresholdTrigger then st.rule.volume.threshold
        else st.activeVolumeThreshold.map (fun t => t - st.counts.volumeAfterQos.total)) ∧
      (generateReport features st trig).2.activeTimeThreshold =
        (if trig.isThresholdTrigger then st.rule.time.threshold
        else st.activeTimeThreshold.map (fun t => t - st.counts.duration)) ∧
      (generateReport features st trig).2.activeEventThreshold =
        (if trig.isThresholdTrigger then st.rule.event.threshold
        else st.activeEventThreshold.map (fun t => t - st.counts.events)) := by
  simp only [generateReport, applyPostReportUpdate, applyNorpAfterReport,
    clearQuotaOnTimerTrigger, resetCounts, adjustThresholdAfterReport]
  repeat' split
  all_goals simp_all

/-- Upon a report not caused by `QUHTI` or `QUVTI`, the reported usage is subtracted from the
quotas. A quota that becomes zero makes the quota handling apply to the next packets, and is
reported when its reporting trigger is set. -/
@[req "REQ-29244-5.2.2.3.1-008"]
theorem report_adjusts_quotas (features : UrrFeatures) (st st' : UrrState)
    (trig : UsageReportTrigger) (hh : trig.quhti = false) (hv : trig.quvti = false)
    (hst : st' = (generateReport features st trig).2) :
    st'.activeVolumeQuota =
        st.activeVolumeQuota.map (fun q => q - st.counts.volumeAfterQos.total) ∧
      st'.activeTimeQuota = st.activeTimeQuota.map (fun q => q - st.counts.duration) ∧
      st'.activeEventQuota = st.activeEventQuota.map (fun q => q - st.counts.events) ∧
      ((st'.activeVolumeQuota = some 0 ∨ st'.activeTimeQuota = some 0 ∨
          st'.activeEventQuota = some 0) → ∀ appId sdfFilter,
        userPlaneAction features st' appId sdfFilter =
          packetActionAtZeroQuota features st'.rule appId sdfFilter) ∧
      (st'.rule.triggers.volqu = true → st'.activeVolumeQuota = some 0 →
        (detectReportingTriggers st').volqu = true) ∧
      (st'.rule.triggers.timqu = true → st'.activeTimeQuota = some 0 →
        (detectReportingTriggers st').timqu = true) ∧
      (st'.rule.triggers.evequ = true → st'.activeEventQuota = some 0 →
        (detectReportingTriggers st').evequ = true) := by
  have hv' : st'.activeVolumeQuota =
      st.activeVolumeQuota.map (fun q => q - st.counts.volumeAfterQos.total) := by
    subst hst
    simp only [generateReport, applyPostReportUpdate, applyNorpAfterReport,
      clearQuotaOnTimerTrigger, resetCounts, adjustQuotaAfterReport, hh, hv]
    repeat' split
    all_goals simp_all
  have ht' : st'.activeTimeQuota =
      st.activeTimeQuota.map (fun q => q - st.counts.duration) := by
    subst hst
    simp only [generateReport, applyPostReportUpdate, applyNorpAfterReport,
      clearQuotaOnTimerTrigger, resetCounts, adjustQuotaAfterReport, hh, hv]
    repeat' split
    all_goals simp_all
  have he' : st'.activeEventQuota =
      st.activeEventQuota.map (fun q => q - st.counts.events) := by
    subst hst
    simp only [generateReport, applyPostReportUpdate, applyNorpAfterReport,
      clearQuotaOnTimerTrigger, resetCounts, adjustQuotaAfterReport, hh, hv]
    repeat' split
    all_goals simp_all
  have hex : (st'.activeVolumeQuota = some 0 ∨ st'.activeTimeQuota = some 0 ∨
      st'.activeEventQuota = some 0) → st'.quotaExhausted = true := by
    subst hst
    simp only [generateReport, applyPostReportUpdate, applyNorpAfterReport,
      clearQuotaOnTimerTrigger, resetCounts, hh, hv]
    repeat' split
    all_goals simp_all
    all_goals intro h; rcases h with h | h | h <;> simp [h]
  have hc : st'.counts = {} := by
    subst hst
    simp [generateReport, applyPostReportUpdate_counts]
  have fires : ∀ (th : Option Nat) (tt : Bool) (b : Bool),
      (evalPairThresholdQuota ⟨th, some 0, tt, true⟩ 0 b).quotaFired = true := by
    intro th tt b
    cases th <;> cases tt <;> simp [evalPairThresholdQuota]
  refine ⟨hv', ht', he', fun h appId sdfFilter => ?_, fun htr hz => ?_, fun htr hz => ?_,
    fun htr hz => ?_⟩
  · simp [userPlaneAction, hex h]
  · have h0 : st'.counts.volumeAfterQos.total = 0 := by rw [hc]
    simp only [detectReportingTriggers, volumeQuotaAction, htr, hz, h0]
    exact fires _ _ _
  · have h0 : st'.counts.duration = 0 := by rw [hc]
    simp only [detectReportingTriggers, timeQuotaAction, htr, hz, h0]
    exact fires _ _ _
  · have h0 : st'.counts.events = 0 := by rw [hc]
    simp only [detectReportingTriggers, eventQuotaAction, htr, hz, h0]
    exact fires _ _ _

/-- While a URR is deactivated by the Inactive Measurement flag, packets and time change none of
its measurements; the counts are kept and measurement resumes from them on reactivation. -/
@[req "REQ-29244-5.2.2.3.1-029"]
theorem deactivation_keeps_counts (st off : UrrState) (obs : PacketObservation)
    (elapsed : Nat) (trafficSeen : Bool) (h : off = (setInactiveMeasurement st true).2) :
    measureUsage off obs = off ∧ updateTimeActivity off elapsed trafficSeen = off ∧
      off.counts = st.counts ∧ (setInactiveMeasurement off false).2.counts = st.counts ∧
      (setInactiveMeasurement off false).2.inactive = false := by
  subst h
  simp [setInactiveMeasurement, measureUsage, updateTimeActivity]

/-- `UR-SEQN` is 0 for a newly initialized URR, and every report carries the current
value and increments it. -/
@[req "REQ-29244-5.2.2.3.1-002" "REQ-29244-5.2.2.3.1-003"]
theorem urSeqn_starts_zero_and_increments (features : UrrFeatures) (rule : UrrRule)
    (st : UrrState) (trig : UsageReportTrigger) :
    (initUrrState rule).nextSeqn = 0 ∧
    (generateReport features st trig).1.urSeqn = st.nextSeqn ∧
    (generateReport features st trig).2.nextSeqn = st.nextSeqn + 1 := by
  simp [initUrrState, generateReport, applyPostReportUpdate_nextSeqn]

/-- Volume based measurement reports the volume counted after QoS enforcement. -/
@[req "REQ-29244-5.2.2.3.1-021"]
theorem report_volume_after_qos (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (hVol : st.rule.method.volum = true)
    (hNoSupp : trig.isMeasurementSuppressed = false) :
    (generateReport features st trig).1.volumeMeasurement =
      some (buildVolumeMeasurement features st.rule st.counts.volumeAfterQos) := by
  simp [generateReport, hVol, hNoSupp]

/-- Threshold-triggered reports re-apply the provisioned threshold; other triggers
subtract the reported usage from the active threshold. -/
theorem adjustThreshold_reapply_vs_subtract (prov act rep : Nat) :
    adjustThresholdAfterReport true (some prov) (some act) rep = some prov ∧
    adjustThresholdAfterReport false (some prov) (some act) rep = some (act - rep) := by
  simp [adjustThresholdAfterReport]

/-- Quota-exhaustion timers (`QUHTI` / `QUVTI`) clear all remaining quota to zero. -/
theorem clearQuota_on_quhti (st : UrrState) (qv qt qe : Nat)
    (hV : st.activeVolumeQuota = some qv)
    (hT : st.activeTimeQuota = some qt)
    (hE : st.activeEventQuota = some qe) :
    let st' := clearQuotaOnTimerTrigger st { quhti := true }
    st'.activeVolumeQuota = some 0 ∧
    st'.activeTimeQuota = some 0 ∧
    st'.activeEventQuota = some 0 ∧
    st'.quotaExhausted = true := by
  simp [clearQuotaOnTimerTrigger, hV, hT, hE]

/-- Exempted application/SDF traffic continues using the normal FAR at zero quota. -/
theorem zeroQuota_exempted_forwards_normal (features : UrrFeatures) (rule : UrrRule)
    (appId : String)
    (hQuasf : features.quasf = true)
    (hMem : rule.quotaExemptions.appIds.contains appId = true) :
    packetActionAtZeroQuota features rule (some appId) none = .normalFar := by
  have hEx : isExemptedFromQuotaAction features rule (some appId) none = true := by
    simp [isExemptedFromQuotaAction, hQuasf]
    exact List.contains_iff_mem.mp hMem
  simp [packetActionAtZeroQuota, hEx]

/-- Removing a URR with non-null measurements yields a final termination usage report
containing those exact measurements and resets the counters. -/
theorem removeUrr_yields_final_report (features : UrrFeatures) (st : UrrState)
    (hNonZero : st.counts.isZero = false) :
    ∃ rep st',
      removeUrr features st = (some rep, st') ∧
      rep.triggers = { termr := true } ∧
      rep.urrId = st.rule.urrId ∧
      st'.counts = {} ∧
      st'.inactive = true := by
  refine ⟨(generateReport features st { termr := true }).1,
    { (generateReport features st { termr := true }).2 with
      inactive := true, inactiveReason := some .lastPdrRemoved }, ?_, ?_, ?_, ?_, rfl⟩
  · simp [removeUrr, hNonZero]
  · simp [generateReport]
  · simp [generateReport]
  · simp [generateReport, applyPostReportUpdate_counts]

/-- Removing the last PDR associated with a URR with non-null measurements yields a
final report, empties associated PDRs, resets counts, and keeps the URR inactive. -/
theorem removeLastPdr_yields_final_report (features : UrrFeatures) (st : UrrState)
    (pdrId : RuleId)
    (hLast : st.associatedPdrs = [pdrId])
    (hNonZero : st.counts.isZero = false) :
    ∃ rep st',
      removePdr features st pdrId = (some rep, st') ∧
      rep.triggers = { termr := true } ∧
      st'.associatedPdrs = [] ∧
      st'.counts = {} ∧
      st'.inactive = true := by
  refine ⟨(generateReport features st { termr := true }).1,
    { (generateReport features st { termr := true }).2 with
      associatedPdrs := [], counts := {}, inactive := true, inactiveReason := some .lastPdrRemoved },
    ?_, ?_, rfl, rfl, rfl⟩
  · simp [removePdr, hLast, hNonZero]
  · simp [generateReport]

/-- Deactivating a URR via `INAM = 1` emits no usage report and preserves ongoing counts. -/
theorem deactivate_no_report_preserves_counts (st : UrrState) :
    let (rep, st') := setInactiveMeasurement st true
    rep = none ∧ st'.counts = st.counts ∧ st'.inactive = true := by
  simp [setInactiveMeasurement]

/-- A report triggered solely by `DROTH`, `START`, `MACAR`, or `IPMJL` carries no
measurement information. -/
theorem suppressed_trigger_omits_measurements (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (hSupp : trig.isMeasurementSuppressed = true) :
    let (rep, _) := generateReport features st trig
    rep.volumeMeasurement = none ∧
    rep.durationMeasurement = none ∧
    rep.eventMeasurement = none := by
  simp [generateReport, hSupp]

/-- Redundant transmission packets are never counted in usage measurements. -/
theorem redundantPacket_not_counted (st : UrrState) (obs : PacketObservation)
    (hRed : obs.isRedundant = true) :
    measureUsage st obs = st := by
  simp [measureUsage, hRed]

/-- Receiving an End Marker packet on a `REEMR`-armed URR discards the packet and emits
a usage report with `EMRRE = 1`. -/
theorem endMarker_emits_emrre_and_discards (features : UrrFeatures) (st : UrrState)
    (obs : PacketObservation)
    (hEm : obs.isEndMarker = true)
    (hReemr : st.rule.triggers.reemr = true) :
    let res := handleEndMarkerReception features st obs
    res.packetDiscarded = true ∧
    ∃ rep, res.report = some rep ∧ rep.triggers.emrre = true := by
  simp [handleEndMarkerReception, hEm, hReemr, generateReport]

/-- CTP time measurement includes the first empty Base Time Interval when suspending. -/
theorem ctp_includes_last_empty_bti (st : UrrState) (bti : Nat)
    (hMech : st.rule.time.quotaMechanism.any (·.intervalType == .ctp) = true)
    (hAct : st.inactive = false)
    (hDur : st.rule.method.durat = true)
    (hStart : st.timeMeteringStarted = true)
    (hNotSusp : st.timeSuspended = false) :
    let (st', envcl) := stepCtpInterval st bti false
    st'.counts.duration = st.counts.duration + bti ∧
    st'.timeSuspended = true ∧
    envcl = st.rule.triggers.envcl := by
  simp [stepCtpInterval, hMech, hAct, hDur, hStart, hNotSusp]

/-- Credit pool evaluation with no threshold stops forwarding for all aggregated URRs
when the weighted aggregate usage exceeds the quota. -/
theorem creditPool_quota_stops_all (poolRule : UrrRule) (members : List UrrState) (q : Nat)
    (hNoTh : poolRule.volume.threshold = none)
    (hQu : poolRule.volume.quota = some q)
    (hExceed : calcCreditPoolUsage poolRule.aggregatedUrrs members false > q) :
    let ev := evalCreditPool poolRule members false
    ev.generateReport = true ∧
    ev.stopForwardingUrrs = poolRule.aggregatedUrrs.map (·.urrId) := by
  simp [evalCreditPool, hNoTh, hQu, hExceed]

/-- `NORP` blocks further triggered reports once `reportsSent` reaches the limit. -/
theorem norp_blocks_when_limit_reached (features : UrrFeatures) (st : UrrState) (limit : Nat)
    (hNorp : features.norp = true)
    (hLim : st.activeNumberOfReports = some limit)
    (hDone : st.reportsSent ≥ limit) :
    canGenerateTriggeredReport features st = false := by
  simp [canGenerateTriggeredReport, hNorp, hLim, show ¬ (st.reportsSent < limit) by omega]

/-- A null-length `Number of Reports` update removes the limit for continuous measurement. -/
theorem norp_null_removes_limit (st : UrrState) :
    (updateNumberOfReports st .nullLength).activeNumberOfReports = none ∧
    (updateNumberOfReports st .nullLength).rule.numberOfReports = none := by
  simp [updateNumberOfReports]

/-- Monitoring Time split always produces two reports for the same URR ID tagged
`beforeMonitoringTime` and `afterMonitoringTime`. -/
theorem monitoringTime_emits_before_and_after (features : UrrFeatures) (st : UrrState)
    (bef aft : UrrCounters) :
    let (reps, _) := buildMonitoringTimeReports features st bef aft
    reps.length = 2 ∧
    reps.map (·.urrId) = [st.rule.urrId, st.rule.urrId] ∧
    reps.map (·.usageInfo) = [some .beforeMonitoringTime, some .afterMonitoringTime] := by
  simp [buildMonitoringTimeReports, generateReport, resetThresholdsAtMonitoringTime,
    applyPostReportUpdate, resetCounts, clearQuotaOnTimerTrigger, applyNorpAfterReport]

/-- Measurement Before QoS Enforcement produces two reports for the same URR ID tagged
`afterQos` and `beforeQos`. -/
theorem qosSplit_emits_after_and_before (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger)
    (hMbqe : st.rule.info.beforeQosEnforcement = true)
    (hVol : st.rule.method.volum = true)
    (hNoSupp : trig.isMeasurementSuppressed = false) :
    let (reps, _) := buildQosEnforcementReports features st trig
    reps.length = 2 ∧
    reps.map (·.urrId) = [st.rule.urrId, st.rule.urrId] ∧
    reps.map (·.usageInfo) = [some .afterQos, some .beforeQos] := by
  simp [buildQosEnforcementReports, hMbqe, hVol, hNoSupp]

/-- Helper: `splitReportsForResponse` preserves the total number of usage reports. -/
private theorem splitReportsForResponse_total (reps : List UrrUsageReport) (c : Nat) (u d : Bool) :
    (splitReportsForResponse reps c u d).1.length +
    ((splitReportsForResponse reps c u d).2.2.foldl (fun n m => n + m.reports.length) 0) =
    reps.length := by
  unfold splitReportsForResponse
  dsimp only
  by_cases hEmpty : (reps.drop c).isEmpty = true
  · have hNil : reps.drop c = [] := List.isEmpty_iff.mp hEmpty
    have hDrop : reps.length - c = 0 := by
      have := congrArg List.length hNil
      simpa using this
    simp only [hEmpty, ↓reduceIte, List.length_take, List.foldl_nil, Nat.add_zero]
    omega
  · have hFoldExtras : ∀ (k : Nat) (ys : List (UrrUsageReport × Nat))
        (f : UrrUsageReport × Nat → AdditionalReportMsg),
        (ys.map f).foldl (fun n m => n + m.reports.length) k =
        ys.foldl (fun n p => n + (f p).reports.length) k := by
      intro k ys f
      induction ys generalizing k with
      | nil => simp
      | cons y ys' ihy => simp [List.foldl_cons, ihy]
    have hSumOnes : ∀ (k : Nat) (l : List (UrrUsageReport × Nat)),
        l.foldl (fun n (_ : UrrUsageReport × Nat) => n + 1) k = k + l.length := by
      intro k l
      induction l generalizing k with
      | nil => simp
      | cons _ xs ih => simp [List.foldl_cons, ih]; omega
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte, List.length_take, hFoldExtras,
      List.length_singleton, hSumOnes, List.length_zipIdx, List.length_drop]
    omega

/-- Session deletion emits one final report per provisioned URR. -/
theorem sessionDeletion_reports_count (features : UrrFeatures) (urrs : List UrrState)
    (cap : Nat) (ardr useAuri puru : Bool) :
    let (resp, extras, _) := terminateSessionReports features urrs cap ardr useAuri puru
    resp.inlineReports.length + (extras.foldl (fun n m => n + m.reports.length) 0) = urrs.length := by
  have hFold : ∀ (l : List UrrState) (accR : List UrrUsageReport) (accS : List UrrState),
      (l.foldl (fun (reps, sts) st =>
        let (r, st') := generateReport features st { termr := true }
        (reps ++ [r], sts ++ [st'])) (accR, accS)).1.length = accR.length + l.length := by
    intro l
    induction l with
    | nil => intro accR accS; simp
    | cons h t ih =>
      intro accR accS
      simp [List.foldl_cons, ih]
      omega
  have hLen := hFold urrs [] []
  simp at hLen
  unfold terminateSessionReports
  dsimp only
  cases ardr
  · simp [hLen]
  · simp [splitReportsForResponse_total, hLen]

/-- Bridge theorem: converting a `UrrUsageReport` preserves `urrId` and total volume. -/
theorem toSessionUsageReport_preserves_id_and_volume (r : UrrUsageReport) :
    r.toSessionUsageReport.urrId = r.urrId ∧
    r.toSessionUsageReport.volume = (r.volumeMeasurement.map (·.total)).getD 0 := by
  simp [UrrUsageReport.toSessionUsageReport]

/-! ## 13. Reporting triggers: when each flag of a report is set -/

private theorem evalPair_thresholdFired (p : ThresholdQuotaPair) (m : Nat) (b : Bool) :
    (evalPairThresholdQuota p m b).thresholdFired = true ↔
      p.thresholdTrigger = true ∧ b = false ∧ ∃ th, p.threshold = some th ∧ th ≤ m := by
  obtain ⟨th, qu, t, q⟩ := p
  cases th <;> cases qu <;> cases t <;> cases q <;> cases b <;> simp [evalPairThresholdQuota]

private theorem evalPair_quotaFired (p : ThresholdQuotaPair) (m : Nat) (b : Bool) :
    ((evalPairThresholdQuota p m b).quotaFired = true → ∃ qu, p.quota = some qu ∧ qu ≤ m) ∧
      (p.quotaTrigger = true → (∃ qu, p.quota = some qu ∧ qu ≤ m) →
        (evalPairThresholdQuota p m b).quotaFired = true) := by
  obtain ⟨th, qu, t, q⟩ := p
  cases th <;> cases qu <;> cases t <;> cases q <;> cases b <;>
    simp_all [evalPairThresholdQuota]

/-- A report carries `VOLTH` exactly when volume threshold reporting was requested and the volume
has reached a threshold not yet reported. -/
@[req "REQ-29244-8.2.19-004" "REQ-29244-8.2.41-004"]
theorem detect_volth (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).volth = true ↔
      st.rule.triggers.volth = true ∧ st.thresholdReported = false ∧
        ∃ th, st.activeVolumeThreshold = some th ∧ th ≤ st.counts.volumeAfterQos.total :=
  evalPair_thresholdFired _ _ _

/-- A report carries `TIMTH` exactly when time threshold reporting was requested and the time
usage has reached a threshold not yet reported. -/
@[req "REQ-29244-8.2.19-005" "REQ-29244-8.2.41-005"]
theorem detect_timth (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).timth = true ↔
      st.rule.triggers.timth = true ∧ st.thresholdReported = false ∧
        ∃ th, st.activeTimeThreshold = some th ∧ th ≤ st.counts.duration :=
  evalPair_thresholdFired _ _ _

/-- A report carries `EVETH` exactly when event threshold reporting was requested and the number
of events has reached a threshold not yet reported. -/
@[req "REQ-29244-8.2.19-016" "REQ-29244-8.2.41-019"]
theorem detect_eveth (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).eveth = true ↔
      st.rule.triggers.eveth = true ∧ st.thresholdReported = false ∧
        ∃ th, st.activeEventThreshold = some th ∧ th ≤ st.counts.events :=
  evalPair_thresholdFired _ _ _

/-- `VOLQU` reports an exhausted Volume Quota, and is set when such a report was requested. -/
@[req "REQ-29244-8.2.19-012" "REQ-29244-8.2.41-012"]
theorem detect_volqu (st : UrrState) (p i : Bool) :
    ((detectReportingTriggers st p i).volqu = true →
        ∃ qu, st.activeVolumeQuota = some qu ∧ qu ≤ st.counts.volumeAfterQos.total) ∧
      (st.rule.triggers.volqu = true →
        (∃ qu, st.activeVolumeQuota = some qu ∧ qu ≤ st.counts.volumeAfterQos.total) →
        (detectReportingTriggers st p i).volqu = true) :=
  evalPair_quotaFired _ _ _

/-- `TIMQU` reports an exhausted Time Quota, and is set when such a report was requested. -/
@[req "REQ-29244-8.2.19-013" "REQ-29244-8.2.41-013"]
theorem detect_timqu (st : UrrState) (p i : Bool) :
    ((detectReportingTriggers st p i).timqu = true →
        ∃ qu, st.activeTimeQuota = some qu ∧ qu ≤ st.counts.duration) ∧
      (st.rule.triggers.timqu = true →
        (∃ qu, st.activeTimeQuota = some qu ∧ qu ≤ st.counts.duration) →
        (detectReportingTriggers st p i).timqu = true) :=
  evalPair_quotaFired _ _ _

/-- `EVEQU` reports an exhausted Event Quota, and is set when such a report was requested. -/
@[req "REQ-29244-8.2.19-017" "REQ-29244-8.2.41-021"]
theorem detect_evequ (st : UrrState) (p i : Bool) :
    ((detectReportingTriggers st p i).evequ = true →
        ∃ qu, st.activeEventQuota = some qu ∧ qu ≤ st.counts.events) ∧
      (st.rule.triggers.evequ = true →
        (∃ qu, st.activeEventQuota = some qu ∧ qu ≤ st.counts.events) →
        (detectReportingTriggers st p i).evequ = true) :=
  evalPair_quotaFired _ _ _

/-- A report carries `PERIO` exactly when periodic reporting was requested and a period ends. -/
@[req "REQ-29244-8.2.41-003"]
theorem detect_perio (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).perio = true ↔ p = true ∧ st.rule.triggers.perio = true := by
  simp [detectReportingTriggers]

/-- A report carries `DROTH` exactly when it was requested and the dropped downlink traffic has
reached the threshold. -/
@[req "REQ-29244-8.2.41-009"]
theorem detect_droth (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).droth = true ↔
      st.rule.triggers.droth = true ∧
        ∃ th, st.rule.volume.droppedDlThreshold = some th ∧ th ≤ st.counts.droppedDl := by
  simp only [detectReportingTriggers, droppedDlThresholdReached]
  cases st.rule.volume.droppedDlThreshold <;> simp

/-- A report carries `QUHTI` exactly when it was requested and no packet has been received for
the Quota Holding Time. -/
@[req "REQ-29244-8.2.19-006" "REQ-29244-8.2.41-006"]
theorem detect_quhti (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).quhti = true ↔
      st.rule.triggers.quhti = true ∧
        ∃ qht, st.rule.common.quotaHoldingTime = some qht ∧ qht ≤ st.idleTime := by
  simp only [detectReportingTriggers, checkQuotaHoldingTime]
  cases st.rule.common.quotaHoldingTime <;> simp

/-- A report carries `UPINT` exactly when it was requested and no packet has been received for
the User Plane Inactivity Timer. -/
@[req "REQ-29244-8.2.19-023" "REQ-29244-8.2.41-027"]
theorem detect_upint (st : UrrState) (p i : Bool) :
    (detectReportingTriggers st p i).upint = true ↔
      st.rule.triggers.upint = true ∧
        ∃ t, st.rule.common.userPlaneInactivityTimer = some t ∧ t ≤ st.idleTime := by
  simp only [detectReportingTriggers, checkUpInactivityTimer]
  cases st.rule.common.userPlaneInactivityTimer <;> simp

/-- The reports built at a Monitoring Time carry `MONIT`. -/
@[req "REQ-29244-8.2.41-016"]
theorem monitoringTimeReports_monit (features : UrrFeatures) (st : UrrState)
    (before after : UrrCounters) :
    ∀ r ∈ (buildMonitoringTimeReports features st before after).1, r.triggers.monit = true := by
  intro r hr
  simp only [buildMonitoringTimeReports, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

/-- When usage reports remain to be sent after the response, the Session Deletion Response says
so. -/
@[req "REQ-29244-8.2.1-003"]
theorem terminateSessionReports_more (features : UrrFeatures) (urrs : List UrrState) (n : Nat)
    (a b c : Bool) (h : (terminateSessionReports features urrs n a b c).2.1 ≠ []) :
    (terminateSessionReports features urrs n a b c).1.cause = .moreUsageReportToSend := by
  unfold terminateSessionReports at h ⊢
  dsimp only at h ⊢
  rw [ite_eq_right_of_eq_false]
  simpa using h

/-! ## 14. Meaning of measurement and usage report flags -/

/-- With `MBQE` on a volume URR, one report carries the usage after QoS enforcement and another
the usage before it, each marked as such. -/
@[req "REQ-29244-8.2.59-005" "REQ-29244-8.2.59-006"]
theorem qosEnforcementReports_usageInfo (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (hm : st.rule.info.beforeQosEnforcement = true)
    (hv : st.rule.method.volum = true) (hs : trig.isMeasurementSuppressed = false) :
    (buildQosEnforcementReports features st trig).1.map
        (fun r => (r.usageInfo, r.volumeMeasurement)) =
      [(some .afterQos,
          some (buildVolumeMeasurement features st.rule st.counts.volumeAfterQos)),
        (some .beforeQos,
          some (buildVolumeMeasurement features st.rule st.counts.volumeBeforeQos))] := by
  simp [buildQosEnforcementReports, hm, hv, hs]

/-- At a Monitoring Time the report of the usage before it and the report of the usage after it
are marked "before" and "after". -/
@[req "REQ-29244-8.2.59-003" "REQ-29244-8.2.59-004"]
theorem monitoringTimeReports_usageInfo (features : UrrFeatures) (st : UrrState)
    (before after : UrrCounters) :
    (buildMonitoringTimeReports features st before after).1.map (fun r => r.usageInfo) =
      [some .beforeMonitoringTime, some .afterMonitoringTime] := rfl

/-- A URR provisioned with Inactive Measurement, or set to it by an update, does not measure
traffic. -/
@[req "REQ-29244-8.2.68-004"]
theorem inactive_measurement_pauses (rule : UrrRule) (st : UrrState) (obs : PacketObservation)
    (h : rule.info.inactiveMeasurement = true) :
    measureUsage (initUrrState rule) obs = initUrrState rule ∧
      measureUsage (setInactiveMeasurement st true).2 obs =
        (setInactiveMeasurement st true).2 :=
  ⟨by simp [measureUsage, initUrrState, h], by simp [measureUsage, setInactiveMeasurement]⟩

/-- A report carries a duration, a volume or an event measurement exactly when the URR asks
for that kind of measurement. -/
@[req "REQ-29244-8.2.40-003" "REQ-29244-8.2.40-004" "REQ-29244-8.2.40-005"]
theorem report_follows_measurement_method (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (h : trig.isMeasurementSuppressed = false) :
    (generateReport features st trig).1.durationMeasurement.isSome = st.rule.method.durat ∧
      (generateReport features st trig).1.volumeMeasurement.isSome = st.rule.method.volum ∧
      (generateReport features st trig).1.eventMeasurement.isSome = st.rule.method.event := by
  cases hd : st.rule.method.durat <;> cases hv : st.rule.method.volum <;>
    cases he : st.rule.method.event <;> simp [generateReport, h, hd, hv, he]

/-- `PURU` in the Session Deletion Response says that report requests are still
unacknowledged. -/
@[req "REQ-29244-8.2.215-002"]
theorem terminateSessionReports_puru (features : UrrFeatures) (urrs : List UrrState) (n : Nat)
    (a b c : Bool) : (terminateSessionReports features urrs n a b c).1.puru = c := rfl

/-- A usage report carries a volume measurement exactly when the URR measures volume and the
trigger does not suppress measurements. -/
@[req "REQ-29244-7.5.5.2-009" "REQ-29244-7.5.7.2-009" "REQ-29244-7.5.8.3-009"]
theorem report_volume_presence (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (h : trig.isMeasurementSuppressed = false) :
    (generateReport features st trig).1.volumeMeasurement.isSome = st.rule.method.volum :=
  (report_follows_measurement_method features st trig h).2.1

/-- A usage report carries a duration measurement exactly when the URR measures duration and
the trigger does not suppress measurements. -/
@[req "REQ-29244-7.5.5.2-010" "REQ-29244-7.5.7.2-010" "REQ-29244-7.5.8.3-010"]
theorem report_duration_presence (features : UrrFeatures) (st : UrrState)
    (trig : UsageReportTrigger) (h : trig.isMeasurementSuppressed = false) :
    (generateReport features st trig).1.durationMeasurement.isSome = st.rule.method.durat :=
  (report_follows_measurement_method features st trig h).1

/-- The reports before and after a Monitoring Time, or before and after QoS enforcement, all
carry Usage Information. -/
@[req "REQ-29244-7.5.5.2-013" "REQ-29244-7.5.7.2-013" "REQ-29244-7.5.8.3-016"]
theorem split_reports_have_usageInfo (features : UrrFeatures) (st : UrrState)
    (before after : UrrCounters) (trig : UsageReportTrigger) :
    (∀ r ∈ (buildMonitoringTimeReports features st before after).1,
        r.usageInfo.isSome = true) ∧
      (st.rule.info.beforeQosEnforcement = true → st.rule.method.volum = true →
        trig.isMeasurementSuppressed = false →
        ∀ r ∈ (buildQosEnforcementReports features st trig).1, r.usageInfo.isSome = true) := by
  refine ⟨fun r hr => ?_, fun hm hv hs r hr => ?_⟩
  · have h := List.mem_map_of_mem (f := fun x => x.usageInfo) hr
    rw [monitoringTimeReports_usageInfo] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> simp [h]
  · have h := List.mem_map_of_mem (f := fun x => (x.usageInfo, x.volumeMeasurement)) hr
    rw [qosEnforcementReports_usageInfo features st trig hm hv hs] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h <;> simp [h.1]

/-- The report answering a query carries the Query URR Reference exactly when the request had
one, with the same value. -/
@[req "REQ-29244-7.5.5.2-015" "REQ-29244-7.5.5.2-016" "REQ-29244-7.5.8.3-018"
  "REQ-29244-7.5.8.3-019"]
theorem querySingleUrr_reference (features : UrrFeatures) (st : UrrState) (q a b : Option Nat)
    (r : UrrUsageReport) (h : (querySingleUrr features st q a b).1 = some r) :
    r.queryUrrRef = q := by
  unfold querySingleUrr at h
  split at h
  · injection h with h
    subst h
    rfl
  · contradiction

/-- Every usage report names the trigger that caused it. -/
theorem report_has_trigger (features : UrrFeatures) (st : UrrState) (trig : UsageReportTrigger) :
    (generateReport features st trig).1.triggers = trig := rfl

/-- At a Monitoring Time the Subsequent Volume Threshold and Quota replace the current ones. -/
@[req "REQ-29244-7.5.2.4-026" "REQ-29244-7.5.2.4-030" "REQ-29244-7.5.4.4-029"
  "REQ-29244-7.5.4.4-033"]
theorem monitoringTime_volume (st : UrrState) (v : Nat) :
    (st.rule.volume.subsequentThreshold = some v →
        (resetThresholdsAtMonitoringTime st).activeVolumeThreshold = some v) ∧
      (st.rule.volume.subsequentQuota = some v →
        (resetThresholdsAtMonitoringTime st).activeVolumeQuota = some v) := by
  constructor <;> intro h <;> simp [resetThresholdsAtMonitoringTime, h]

/-- At a Monitoring Time the Subsequent Time Threshold and Quota replace the current ones. -/
@[req "REQ-29244-7.5.2.4-028" "REQ-29244-7.5.2.4-032" "REQ-29244-7.5.4.4-031"
  "REQ-29244-7.5.4.4-035"]
theorem monitoringTime_time (st : UrrState) (v : Nat) :
    (st.rule.time.subsequentThreshold = some v →
        (resetThresholdsAtMonitoringTime st).activeTimeThreshold = some v) ∧
      (st.rule.time.subsequentQuota = some v →
        (resetThresholdsAtMonitoringTime st).activeTimeQuota = some v) := by
  constructor <;> intro h <;> simp [resetThresholdsAtMonitoringTime, h]

/-- At a Monitoring Time the Subsequent Event Threshold and Quota replace the current ones. -/
@[req "REQ-29244-7.5.2.4-034" "REQ-29244-7.5.2.4-036" "REQ-29244-7.5.4.4-037"
  "REQ-29244-7.5.4.4-039"]
theorem monitoringTime_event (st : UrrState) (v : Nat) :
    (st.rule.event.subsequentThreshold = some v →
        (resetThresholdsAtMonitoringTime st).activeEventThreshold = some v) ∧
      (st.rule.event.subsequentQuota = some v →
        (resetThresholdsAtMonitoringTime st).activeEventQuota = some v) := by
  constructor <;> intro h <;> simp [resetThresholdsAtMonitoringTime, h]

/-- When more reports remain than fit, the response says so: either that more follow (`AURI`)
or how many follow. -/
@[req "REQ-29244-5.2.2.3.1-037" "REQ-29244-5.2.2.3.1-038" "REQ-29244-5.2.2.3.1-039"
  "REQ-29244-7.5.5.1-014"]
theorem splitReports_announces (reports : List UrrUsageReport) (cap : Nat) (useAuri del : Bool)
    (h : cap < reports.length) :
    (splitReportsForResponse reports cap useAuri del).2.1 =
      some (if useAuri then { auri := true }
        else { totalAdditionalReports := some (reports.length - cap) }) := by
  have hne : (reports.drop cap).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
    omega
  cases useAuri <;> simp [splitReportsForResponse, hne]

/-- The response carries the Additional Usage Reports Information exactly when reports remain
for later messages. -/
@[req "REQ-29244-7.5.5.1-013" "REQ-29244-7.5.7.1-008"]
theorem splitReports_info_iff (reports : List UrrUsageReport) (cap : Nat) (useAuri del : Bool) :
    (splitReportsForResponse reports cap useAuri del).2.1.isSome =
      decide (cap < reports.length) := by
  by_cases h : cap < reports.length
  · simp [splitReports_announces reports cap useAuri del h, h]
  · have he : (reports.drop cap).isEmpty = true := by
      rw [List.isEmpty_iff, List.drop_eq_nil_iff]
      omega
    simp [splitReportsForResponse, he, h]

/-- The Additional Usage Reports Information of the response either says that more reports
follow (`AURI`) or gives the total number of reports sent in Session Report Requests. -/
@[req "REQ-29244-7.5.7.1-009"]
theorem splitReports_info_content (reports : List UrrUsageReport) (cap : Nat)
    (useAuri del : Bool) (h : cap < reports.length) (info : AdditionalUsageReportsInfo)
    (hi : (splitReportsForResponse reports cap useAuri del).2.1 = some info) :
    (info.auri = true ∧ info.totalAdditionalReports = none) ∨
      (info.auri = false ∧ info.totalAdditionalReports = some (reports.length - cap)) := by
  rw [splitReports_announces reports cap useAuri del h] at hi
  cases useAuri <;> simp at hi <;> subst hi <;> simp

/-- In the additional messages every one but the last may say that more follow
(`auriInExtras`), and with `AURI` in the response one of them, the first, gives their total
number. -/
@[req "REQ-29244-7.5.8.1-009" "REQ-29244-7.5.8.1-011" "REQ-29244-5.2.2.3.1-052"
  "REQ-29244-5.2.2.3.1-053"]
theorem splitReports_messages (reports : List UrrUsageReport) (cap : Nat)
    (useAuri del auriInExtras : Bool) (h : cap < reports.length) :
    (splitReportsForResponse reports cap useAuri del auriInExtras).2.2.map
        (·.additionalInfo.auri) =
        (List.range (reports.length - cap)).map
          (fun i => auriInExtras && !(i + 1 == reports.length - cap)) ∧
      (useAuri = true →
        (splitReportsForResponse reports cap useAuri del auriInExtras).2.2.head?.bind
            (·.additionalInfo.totalAdditionalReports) = some (reports.length - cap) ∧
        ∀ m ∈ (splitReportsForResponse reports cap useAuri del auriInExtras).2.2.tail,
          m.additionalInfo.totalAdditionalReports = none) := by
  have hne : (reports.drop cap).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]
    omega
  constructor
  · simp only [splitReportsForResponse, hne, Bool.false_eq_true, ↓reduceIte, List.map_map,
      List.length_drop]
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    simp [apply_ite]
  · intro hu
    cases hd : reports.drop cap with
    | nil => simp [hd] at hne
    | cons x xs =>
      have hl := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hl
      refine ⟨by simp [splitReportsForResponse, hd, hu, List.zipIdx_cons, hl], fun m hm => ?_⟩
      simp only [splitReportsForResponse, hd, hu, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.zipIdx_cons, List.map_cons, List.tail_cons, List.mem_map] at hm
      obtain ⟨⟨r, i⟩, hri, rfl⟩ := hm
      have : 1 ≤ i := by
        have := List.le_snd_of_mem_zipIdx hri
        omega
      have h0 : (i == 0) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp [h0]

/-- A Credit Pool URR names the URRs it aggregates. -/
@[req "REQ-29244-7.5.2.4-053"]
theorem creditPool_has_aggregated (pool : RuleId) (method : MeasurementMethod)
    (triggers : ReportingTriggers) (entries : List AggregatedUrrEntry) (members : List UrrRule) :
    (createCreditPoolUrr pool method triggers entries members).1.aggregatedUrrs = entries := rfl

/-- Traffic is measured in volume, events and duration, as the Measurement Method says. -/
@[req "REQ-29244-5.2.2.1-002"]
theorem usage_follows_method (st : UrrState) (obs : PacketObservation) (elapsed : Nat)
    (ha : st.inactive = false) (hr : obs.isRedundant = false) :
    (st.rule.method.volum = true → 0 < obs.octetsAfterQos →
        (measureUsage st obs).counts.volumeAfterQos =
          st.counts.volumeAfterQos.addPacket obs.dir obs.octetsAfterQos) ∧
      (st.rule.method.event = true →
        (measureUsage st obs).counts.events = st.counts.events + obs.eventCount) ∧
      (st.rule.method.durat = true →
        (updateTimeActivity st elapsed true).counts.duration = st.counts.duration + elapsed) := by
  refine ⟨fun hv hp => ?_, fun he => ?_, fun hd => ?_⟩
  · simp only [measureUsage, ha, hr, hv, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hp]
    (repeat' split) <;> rfl
  · simp only [measureUsage, ha, hr, he, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    (repeat' split) <;> rfl
  · simp [updateTimeActivity, ha, hd]

private theorem termination_fold (features : UrrFeatures) (urrs : List UrrState)
    (reps : List UrrUsageReport) (sts : List UrrState)
    (h : ∀ r ∈ reps, r.triggers.termr = true) :
    let out := urrs.foldl
      (fun (reps, sts) st =>
        let (r, st') := generateReport features st { termr := true }
        (reps ++ [r], sts ++ [st']))
      (reps, sts)
    (∀ r ∈ out.1, r.triggers.termr = true) ∧ out.1.length = reps.length + urrs.length := by
  induction urrs generalizing reps sts with
  | nil => exact ⟨h, rfl⟩
  | cons u us ih =>
    have h' : ∀ r ∈ reps ++ [(generateReport features u { termr := true }).1],
        r.triggers.termr = true := by
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact h r hr
      · rw [List.mem_singleton.1 hr]
        rfl
    refine ⟨(ih _ _ h').1, (ih _ _ h').2.trans ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- The reports in the Session Deletion Response carry `TERMR`, and when they are not split
there is one for each URR of the session. -/
@[req "REQ-29244-7.5.7.1-006"]
theorem termination_reports (features : UrrFeatures) (urrs : List UrrState) (cap : Nat)
    (ardr useAuri puru : Bool) :
    (∀ r ∈ (terminateSessionReports features urrs cap ardr useAuri puru).1.inlineReports,
        r.triggers.termr = true) ∧
      (ardr = false →
        (terminateSessionReports features urrs cap ardr useAuri puru).1.inlineReports.length =
          urrs.length) := by
  have h := termination_fold features urrs [] [] (by simp)
  simp only [List.length_nil, Nat.zero_add] at h
  cases ardr
  · exact ⟨h.1, fun _ => h.2⟩
  · refine ⟨fun r hr => h.1 r ?_, fun hf => by cases hf⟩
    simp only [terminateSessionReports, splitReportsForResponse, ↓reduceIte] at hr
    split at hr
    · exact List.mem_of_mem_take hr
    · exact List.mem_of_mem_take hr

/-- `TERMR` marks the usage reports made because the session terminates (in the Session
Deletion Response or Session Report Requests), or because the URR is removed or dissociated from
its last PDR (in the Session Modification Response or a Session Report Request). -/
@[req "REQ-29244-8.2.41-015"]
theorem termr_reports (features : UrrFeatures) (urrs : List UrrState) (cap : Nat)
    (ardr useAuri puru : Bool) (st st' : UrrState) (pdrId : RuleId) (rep : UrrUsageReport) :
    (∀ r ∈ (terminateSessionReports features urrs cap ardr useAuri puru).1.inlineReports,
        r.triggers.termr = true) ∧
      (∀ m ∈ (terminateSessionReports features urrs cap ardr useAuri puru).2.1,
        ∀ r ∈ m.reports, r.triggers.termr = true) ∧
      (removeUrr features st = (some rep, st') → rep.triggers.termr = true) ∧
      (removePdr features st pdrId = (some rep, st') → rep.triggers.termr = true) := by
  refine ⟨(termination_reports features urrs cap ardr useAuri puru).1, ?_, ?_, ?_⟩
  · have h := (termination_fold features urrs [] [] (by simp)).1
    intro m hm r hr
    cases ardr
    · simp [terminateSessionReports] at hm
    · simp only [terminateSessionReports, splitReportsForResponse, ↓reduceIte] at hm
      split at hm
      · simp at hm
      · simp only [List.mem_map] at hm
        obtain ⟨⟨x, i⟩, hx, rfl⟩ := hm
        simp only [List.mem_singleton] at hr
        subst hr
        exact h _ (List.mem_of_mem_drop (List.fst_mem_of_mem_zipIdx hx))
  · intro hr
    have hg : (generateReport features st { termr := true }).1.triggers.termr = true := by
      simp [generateReport]
    unfold removeUrr at hr
    generalize generateReport features st { termr := true } = g at hr hg
    obtain ⟨a, b⟩ := g
    dsimp only at hr hg
    repeat' split at hr
    all_goals simp_all
  · intro hr
    have hg : (generateReport features st { termr := true }).1.triggers.termr = true := by
      simp [generateReport]
    unfold removePdr at hr
    generalize generateReport features st { termr := true } = g at hr hg
    obtain ⟨a, b⟩ := g
    dsimp only at hr hg
    repeat' split at hr
    all_goals simp_all

end FiveGLean.TS29244.Urr
