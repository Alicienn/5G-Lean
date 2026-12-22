/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.SdSession
import FiveGLean.TS29212.Usage

/-!
# TS 29.212 clause 4b.5.6 and 4b.5.7: usage monitoring by the TDF

The TDF measures usage per monitoring key as the PCEF does (clause 4.5.16 and 4.5.17); this file
states the TDF requirements on the shared model.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The level of a TDF monitoring instance: the TDF session or ADC rules. -/
@[req "REQ-29212-4.6-418" "REQ-29212-4.6-436" "REQ-29212-4.6-437" "REQ-29212-4.6-438"]
def adcLevel : Level → String
  | .session => "SESSION_LEVEL"
  | .rule => "ADC_RULE_LEVEL"

/-- A monitoring key covers one application, several, or all traffic of the session. -/
@[req "REQ-29212-4.6-419"]
def adcCovers (level : Level) (ruleKey : Option String) (excluded : Bool) (key : String) : Bool :=
  covers level ruleKey excluded key

/-- One or several applications may be left out of the session level. -/
@[req "REQ-29212-4.6-420" "REQ-29212-4.6-439" "REQ-29212-4.6-440" "REQ-29212-4.6-457"]
def adcExcluded (monitoringFlags : Nat) : Bool := excludedFromSession monitoringFlags

theorem adcExcluded_set : adcExcluded 1 = true := rfl
theorem adcExcluded_clear : adcExcluded 0 = false := rfl

/-- The `USAGE_REPORT` event trigger is provisioned with usage monitoring. -/
@[req "REQ-29212-4.6-421"]
def adcUsageTrigger (armed : Bool) (active : List MonitoringInfo) (remove : Bool) : Bool :=
  usageTrigger armed active remove

/-- Thresholds are given at establishment or modification, in TSR, RAR or CCA, with their keys,
and may derive from a total allowance read from the subscription repository. -/
@[req "REQ-29212-4.6-422" "REQ-29212-4.6-423" "REQ-29212-4.6-424" "REQ-29212-4.6-425"]
def adcGrant (allowance used quantum : Nat) : Nat := grant allowance used quantum

/-- One `Usage-Monitoring-Information` per key, with its thresholds in the
`Granted-Service-Unit`. -/
@[req "REQ-29212-4.6-426" "REQ-29212-4.6-433" "REQ-29212-4.6-434" "REQ-29212-4.6-435"]
def adcMonitoringAvps (i : MonitoringInfo) : List String := monitoringAvps i

/-- Thresholds are total only, uplink only, downlink only, uplink and downlink, or time. -/
@[req "REQ-29212-4.6-427" "REQ-29212-4.6-428" "REQ-29212-4.6-429" "REQ-29212-4.6-430"]
def adcThresholdValid (t : Threshold) : Bool := t.valid

@[req "REQ-29212-4.6-431" "REQ-29212-4.6-432"]
theorem adcThreshold_uplinkDownlink (u d : Nat) :
    adcThresholdValid { input := some u, output := some d } = true := rfl

/-- A monitoring time may come with a second granted unit. -/
@[req "REQ-29212-4.6-441" "REQ-29212-4.6-442"]
def adcWithMonitoringTime (i : MonitoringInfo) (t : Nat) (after : Threshold) : MonitoringInfo :=
  withMonitoringTime i t after

/-- Modifying a threshold gives all levels of the key; a changed session-level key disables the
old instance and enables the new one, possibly in one command. -/
@[req "REQ-29212-4.6-443" "REQ-29212-4.6-444" "REQ-29212-4.6-445"]
def adcReplaceSessionKey (l : List MonitoringInfo) (new : MonitoringInfo) : List MonitoringInfo :=
  replaceSessionKey l new

/-- After a report, monitoring goes on for a key only with a new threshold in the answer. -/
@[req "REQ-29212-4.6-446" "REQ-29212-4.6-447" "REQ-29212-4.6-448" "REQ-29212-4.6-471"]
def adcAfterReport (answer : List (String × Threshold)) (key : String) : Option Threshold :=
  afterReport answer key

@[req "REQ-29212-4.6-472" "REQ-29212-4.6-488"]
theorem adcAfterReport_stops (k : String) : adcAfterReport [] k = none := rfl

/-- When one threshold is reached, both measurements are reported. -/
@[req "REQ-29212-4.6-449" "REQ-29212-4.6-469" "REQ-29212-4.6-474"]
def adcReportOnThreshold (t : Threshold) (u : Usage) : Option Usage := reportOnThreshold t u

/-- A report may be asked for one key or, without key, all enabled ones, and only for keys not
reported by the request itself. -/
@[req "REQ-29212-4.6-450" "REQ-29212-4.6-451" "REQ-29212-4.6-452" "REQ-29212-4.6-453"]
def adcRequestedKeys (enabled reported : List String) (key : Option String) : List String :=
  requestedKeys enabled reported key

/-- The PCRF deducts reports from the allowance, and may derive new rules from what remains. -/
@[req "REQ-29212-4.6-454" "REQ-29212-4.6-473"]
def adcDeduct (allowances : List (String × Nat)) (key : String) (used : Nat) :
    List (String × Nat) := deduct allowances key used

/-- The TDF measures volume and time of the session or of applications, together, with the
inactivity detection time of `Quota-Consumption-Time`. -/
@[req "REQ-29212-4.6-455" "REQ-29212-4.6-456" "REQ-29212-4.6-458" "REQ-29212-4.6-459"]
def adcMeter (idt : Option Nat) (now size : Nat) (d : Dir) (m : Meter) : Meter :=
  m.packet idt now size d

/-- Time resumes on the next packet and stops when monitoring is disabled; without or with a zero
inactivity time it is continuous. -/
@[req "REQ-29212-4.6-460" "REQ-29212-4.6-461" "REQ-29212-4.6-462"]
def adcDisable (idt : Option Nat) (now : Nat) (m : Meter) : Meter := m.disable idt now

/-- A report holds the key and the total, uplink, downlink volume and the time since the last
report, and measurement goes on. -/
@[req "REQ-29212-4.6-463" "REQ-29212-4.6-464" "REQ-29212-4.6-465" "REQ-29212-4.6-466"]
def adcUsageReport (key : String) (m : Meter) : UsageReport × Meter := m.report key

@[req "REQ-29212-4.6-467" "REQ-29212-4.6-468"]
theorem adcUsageReport_keeps_measuring (k : String) (m : Meter) :
    (adcUsageReport k m).2.enabled = m.enabled ∧ (adcUsageReport k m).2.usage = {} :=
  report_keeps_measuring k m

/-- With a monitoring time the TDF reports usage before and after it. -/
@[req "REQ-29212-4.6-470" "REQ-29212-4.6-484" "REQ-29212-4.6-485" "REQ-29212-4.6-486"]
def adcReachMonitoringTime (now : Nat) (s : TimedMeter) : TimedMeter := s.reach now

@[req "REQ-29212-4.6-487" "REQ-29212-4.6-489"]
def adcTimedReport (key : String) (s : TimedMeter) : UsageReport := s.report key

/-- Why the TDF sends a new report: a lost last rule, disabled monitoring, a report request or
the end of the session. -/
@[req "REQ-29212-4.6-475" "REQ-29212-4.6-476"]
def adcLastRuleReport (lastRuleGone answersUsageReport inCcr : Bool) : Option Bool :=
  lastRuleReport lastRuleGone answersUsageReport inCcr

/-- Disabling monitoring makes the TDF report what was measured while it was enabled. -/
@[req "REQ-29212-4.6-477" "REQ-29212-4.6-478" "REQ-29212-4.6-479" "REQ-29212-4.6-480"]
def adcDisableReport (key : String) (m : Meter) (idt : Option Nat) (now : Nat) :
    UsageReport × Meter := disableMonitoring key m idt now

@[req "REQ-29212-4.6-481" "REQ-29212-4.6-482"]
def adcReportRequest (cause : ReportCause) : CcRequestType × Bool := reportRequest cause

theorem adcReportRequest_termination : adcReportRequest .termination = (.termination, false) := rfl

@[req "REQ-29212-4.6-483"]
def adcKeysToReport (enabled : List String) (key : Option String) : List String :=
  keysToReport enabled key

end FiveGLean.TS29212
