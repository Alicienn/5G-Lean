/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Session

/-!
# TS 29.212 clauses 4.5.15 to 4.5.17: emergency sessions and usage monitoring
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-! ## IMS emergency sessions (clause 4.5.15) -/

/-- A request for PCC rules concerning an emergency APN. -/
structure EmergencyRequest where
  apn : String
  requestType : CcRequestType
  imsi : Option String := none
  msisdn : Option String := none
  imeisv : Option String := none
  ueiExt : Bool := false
  ipCan : IpCan
  /-- `RESOURCE_MODIFICATION_REQUEST` event trigger. -/
  ueResourceModification : Bool := false
  deriving DecidableEq, Repr

/-- The configurable list of emergency APNs; a session is restricted to emergency services when
the initial request names one of them. -/
@[req "REQ-29212-4.5.15.1-001" "REQ-29212-4.5.15.2.2.1-001" "REQ-29212-4.5.15.2.1-001"]
def isEmergencySession (apns : List String) (r : EmergencyRequest) : Bool :=
  r.requestType == .initial && apns.contains r.apn

/-- The IMSI may be absent; then the IMEI(SV) identifies the device, in the extension AVP when
that feature is supported. PCEF, BBERF and PCRF all accept requests without IMSI. -/
@[req "REQ-29212-4.5.15.1-002" "REQ-29212-4.5.15.1-003" "REQ-29212-4.5.15.2.1-002" "REQ-29212-4.5.15.2.1-004"]
def emergencyIdentityAvps (r : EmergencyRequest) : List String :=
  incl r.imsi "Subscription-Id" ++
  (if r.imsi.isNone then
    incl r.imeisv (if r.ueiExt then "User-Equipment-Info-Extension" else "User-Equipment-Info")
   else []) ++
  incl r.msisdn "Subscription-Id"

/-- The other attributes of clause 4.5.1 may be included. -/
@[req "REQ-29212-4.5.15.2.1-003"]
def emergencyRequestAvps (r : EmergencyRequest) (others : SessionInfo) : List String :=
  "Called-Station-Id" :: emergencyIdentityAvps r ++ initialAvps others

/-- A UE initiated resource request is rejected for an emergency session with
`DIAMETER_ERROR_TRAFFIC_MAPPING_INFO_REJECTED`; other rejections follow clause 4.5.1. -/
@[req "REQ-29212-4.5.15.2.1-005" "REQ-29212-4.5.15.2.2.2-005" "REQ-29212-4.5.15.2.1-006"]
def emergencyRejection (r : EmergencyRequest) (incomplete covered : Bool) : Option Rejection :=
  if r.ueResourceModification then some .trafficMappingRejected
  else rejectionFor incomplete covered false

theorem emergencyRejection_ue (r : EmergencyRequest) (i c : Bool)
    (h : r.ueResourceModification = true) :
    emergencyRejection r i c = some .trafficMappingRejected := by
  simp [emergencyRejection, h]

/-- Rules and QoS of an emergency session are fixed by local operator policy. -/
structure EmergencyPolicy where
  allowedAddresses : List Nat
  defaultQos : Option DefaultQos
  apnAmbr : Option Ambr
  priorityLevel : Nat
  preemptionCapability : Bool
  preemptionVulnerability : Bool

/-- Rules restricting access to the emergency addresses (P-CSCF, DHCP, DNS, SUPL), sent in the
CC-Answer, one per address. -/
@[req "REQ-29212-4.5.15.2.2.1-002" "REQ-29212-4.5.15.2.2.1-003" "REQ-29212-4.5.15.2.2.1-006"]
def emergencyRules (p : EmergencyPolicy) : List RuleOp × Option DefaultQos × Option Ambr :=
  (p.allowedAddresses.map (fun a =>
      .define { name := s!"emergency-{a}", filters := some [{ remoteAddr := some a }],
                flowStatus := some .enabled } false),
   p.defaultQos, p.apnAmbr)

/-- The ARP of the initial emergency rules: the priority level of the operator policy and, for
3GPP-EPS and 3GPP-GPRS, the pre-emption values of the policy. -/
@[req "REQ-29212-4.5.15.2.2.1-004" "REQ-29212-4.5.15.2.2.1-005"]
def emergencyArp (p : EmergencyPolicy) (ipCan : IpCan) : Nat × Option (Bool × Bool) :=
  (p.priorityLevel,
   if ipCan = .threeGppEps ∨ ipCan = .threeGppGprs
   then some (p.preemptionCapability, p.preemptionVulnerability) else none)

/-- Rules derived from AF service information get the policy priority level; the pre-emption
values are assigned for 3GPP accesses when the initial request reported them in the default
bearer ARP. -/
@[req "REQ-29212-4.5.15.2.2.2-001" "REQ-29212-4.5.15.2.2.2-002"]
def emergencyAfArp (p : EmergencyPolicy) (ipCan : IpCan) (preemptionReported : Bool) :
    Nat × Option (Bool × Bool) :=
  (p.priorityLevel, if preemptionReported then (emergencyArp p ipCan).2 else none)

/-- The PCRF always assigns network mode to the rules of an emergency session. -/
@[req "REQ-29212-4.5.15.2.2.1-007"]
def emergencyRuleModes (rules : List String) : List (String × Bool) := rules.map (·, true)

theorem emergencyRuleModes_network (rules : List String) :
    ∀ m ∈ emergencyRuleModes rules, m.2 = true := by
  intro m hm
  simp [emergencyRuleModes] at hm
  obtain ⟨a, _, rfl⟩ := hm
  rfl

/-- On service information from the AF the PCRF pushes the rules and their QoS immediately; with
`UE_ONLY` control a request associated with the emergency service is served the same way. -/
@[req "REQ-29212-4.5.15.2.2.2-003" "REQ-29212-4.5.15.2.2.2-006" "REQ-29212-4.5.15.2.2.2-007"]
def emergencyDelivery (fromAf : Bool) (bcm : Bcm) (ueRequest : Bool) : Option Delivery :=
  if fromAf then some .raRequest
  else if bcm = .ueOnly && ueRequest then some .ccAnswer else none

/-- Provisioning failures follow the error handling of clauses 4.5.2 and 4.5.12. -/
@[req "REQ-29212-4.5.15.2.2.1-008" "REQ-29212-4.5.15.2.2.2-008"]
def emergencyFailure (versioning : Bool) (names : List String) (version : Option Nat) : RuleReport :=
  failureReport versioning names .resourceAllocationFailure version

/-- The state of the inactivity timer at the PCEF. -/
structure Inactivity where
  running : Bool := false
  deriving DecidableEq, Repr

/-- Events around the inactivity timer of an emergency session. -/
inductive InactivityEvent where
  /-- A RAR removed rules; `onlyDefaultLeft` when every rule left has the default bearer QCI or
  the IMS signalling QCI. -/
  | removal (onlyDefaultLeft : Bool)
  | dedicatedBearerProvisioned
  | expiry

/-- The timer starts when only default or signalling rules remain, is cancelled by a
provisioning that needs a dedicated bearer, and on expiry the session is terminated. -/
@[req "REQ-29212-4.5.15.2.2.2-004" "REQ-29212-4.5.15.2.3-001" "REQ-29212-4.5.15.2.3-002" "REQ-29212-4.5.15.2.3-003"]
def inactivityStep (s : Inactivity) : InactivityEvent → Inactivity × Option CcRequestType
  | .removal only => (if only then { running := true } else s, none)
  | .dedicatedBearerProvisioned => ({ running := false }, none)
  | .expiry => if s.running then ({ running := false }, some .termination) else (s, none)

theorem inactivity_expiry_after_cancel (s : Inactivity) :
    (inactivityStep (inactivityStep s .dedicatedBearerProvisioned).1 .expiry).2 = none := by
  simp [inactivityStep]

/-- A request to terminate the emergency session also terminates its Gx session. -/
@[req "REQ-29212-4.5.15.2.4-001"]
def emergencyTermination : Option CcRequestType := terminationRequest false

/-! ## Usage monitoring control (clause 4.5.16) -/

/-- The volume and time of a monitoring instance. -/
structure Usage where
  total : Nat := 0
  uplink : Nat := 0
  downlink : Nat := 0
  time : Nat := 0
  deriving DecidableEq, Repr

/-- The thresholds of a `Granted-Service-Unit`: any of total, uplink and downlink volume and
time. -/
@[req "REQ-29212-4.5.16-011" "REQ-29212-4.5.16-012" "REQ-29212-4.5.16-013" "REQ-29212-4.5.16-016"]
structure Threshold where
  total : Option Nat := none
  input : Option Nat := none
  output : Option Nat := none
  time : Option Nat := none
  deriving DecidableEq, Repr

/-- The valid combinations: total only, uplink only, downlink only, uplink and downlink, or
time (possibly with a volume). -/
@[req "REQ-29212-4.5.16-014" "REQ-29212-4.5.16-015" "REQ-29212-4.5.16-017"]
def Threshold.valid (t : Threshold) : Bool :=
  !(t.total.isSome && (t.input.isSome || t.output.isSome)) &&
  (t.total.isSome || t.input.isSome || t.output.isSome || t.time.isSome)

/-- The level of an instance. -/
inductive Level where
  | session | rule
  deriving DecidableEq, Repr

/-- A `Usage-Monitoring-Information` content. -/
structure MonitoringInfo where
  key : String
  level : Level
  threshold : Threshold
  /-- Second `Granted-Service-Unit`, valid from the monitoring time. -/
  after : Option (Nat × Threshold) := none
  deriving DecidableEq, Repr

/-- The PCRF may apply usage monitoring to the session, one instance per monitoring key, each
with its threshold and level. -/
@[req "REQ-29212-4.5.16-001" "REQ-29212-4.5.16-009" "REQ-29212-4.5.16-010" "REQ-29212-4.5.16-018"]
def monitoringAvps (i : MonitoringInfo) : List String :=
  ["Usage-Monitoring-Information", "Monitoring-Key", "Usage-Monitoring-Level", "Granted-Service-Unit"] ++
  (if i.after.isSome then ["Granted-Service-Unit", "Monitoring-Time"] else [])

/-- Instances have distinct keys, at most one of them at session level. -/
@[req "REQ-29212-4.5.16-019" "REQ-29212-4.5.16-020" "REQ-29212-4.5.16-021" "REQ-29212-4.5.16-022"]
def instancesValid (l : List MonitoringInfo) : Bool :=
  decide (l.map (·.key)).Nodup && decide ((l.filter (·.level == .session)).length ≤ 1)

/-- A monitoring key covers one flow, a set of flows or all the session traffic. -/
@[req "REQ-29212-4.5.16-002"]
def covers (level : Level) (ruleKey : Option String) (excluded : Bool) (key : String) : Bool :=
  match level with
  | .session => !excluded
  | .rule => ruleKey == some key

/-- A flow excluded with bit 0 of `Monitoring-Flags` is not counted at session level; the
exclusion can be disabled by clearing the bit. -/
@[req "REQ-29212-4.5.16-003" "REQ-29212-4.5.16-023" "REQ-29212-4.5.16-024" "REQ-29212-4.5.17.0-003"]
def excludedFromSession (monitoringFlags : Nat) : Bool := monitoringFlags % 2 == 1

/-- The `USAGE_REPORT` trigger is provisioned when usage monitoring is requested and it is not
armed yet, and stays armed while monitoring is active. -/
@[req "REQ-29212-4.5.16-004" "REQ-29212-4.5.16-005"]
def usageTrigger (armed : Bool) (active : List MonitoringInfo) (remove : Bool) : Bool :=
  if !active.isEmpty then true else armed && !remove

theorem usageTrigger_kept (a r : Bool) (i : MonitoringInfo) (l : List MonitoringInfo) :
    usageTrigger a (i :: l) r = true := rfl

/-- Thresholds come at establishment or modification, in an RAR or a CC-Answer; the initial
allowance per PDN, UE and key may come from the SPR. -/
@[req "REQ-29212-4.5.16-006" "REQ-29212-4.5.16-007" "REQ-29212-4.5.16-008"]
def grant (allowance used : Nat) (quantum : Nat) : Nat := min quantum (allowance - used)

theorem grant_le_remaining (a u q : Nat) : grant a u q ≤ a - u := Nat.min_le_right _ _

/-- Monitoring time: a second `Granted-Service-Unit` may give the thresholds after it. -/
@[req "REQ-29212-4.5.16-025" "REQ-29212-4.5.16-026"]
def withMonitoringTime (i : MonitoringInfo) (t : Nat) (after : Threshold) : MonitoringInfo :=
  { i with after := some (t, after) }

/-- Modifying a threshold replaces all the levels of the key; changing the session level key
disables the old instance and enables a new one, possibly in the same command. -/
@[req "REQ-29212-4.5.16-027" "REQ-29212-4.5.16-028" "REQ-29212-4.5.16-029"]
def replaceSessionKey (l : List MonitoringInfo) (new : MonitoringInfo) : List MonitoringInfo :=
  new :: l.filter (fun i => i.level != .session && i.key != new.key)

theorem replaceSessionKey_unique (l : List MonitoringInfo) (n : MonitoringInfo)
    (h : n.level = .session) :
    (replaceSessionKey l n).filter (·.level == .session) = [n] := by
  unfold replaceSessionKey
  rw [List.filter_cons, ite_eq_left (by simp [h]), List.filter_filter]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro a _
  cases a.level <;> simp

/-- The answer to a report: monitoring goes on for a key only with a new threshold. -/
@[req "REQ-29212-4.5.16-030" "REQ-29212-4.5.16-031" "REQ-29212-4.5.16-032" "REQ-29212-4.5.17.0-018"]
def afterReport (answer : List (String × Threshold)) (key : String) : Option Threshold :=
  (answer.find? (·.1 == key)).map (·.2)

theorem afterReport_stops (k : String) : afterReport [] k = none := rfl

/-- A threshold of the measurement is reached. -/
def Threshold.reached (t : Threshold) (u : Usage) : Bool :=
  t.total.any (· ≤ u.total) || t.input.any (· ≤ u.uplink) || t.output.any (· ≤ u.downlink) ||
  t.time.any (· ≤ u.time)

/-- When a volume or a time threshold is reached, the usage since the last report is reported
for both measurements. -/
@[req "REQ-29212-4.5.16-033" "REQ-29212-4.5.17.0-015" "REQ-29212-4.5.17.5-002"]
def reportOnThreshold (t : Threshold) (u : Usage) : Option Usage :=
  if t.reached u then some u else none

theorem report_carries_both (t : Threshold) (u v : Usage) (h : reportOnThreshold t u = some v) :
    v.total = u.total ∧ v.time = u.time := by
  unfold reportOnThreshold at h
  split at h <;> simp at h
  subst h
  exact ⟨rfl, rfl⟩

/-- The PCRF asks for a report (`USAGE_MONITORING_REPORT_REQUIRED`) for one key or, without
`Monitoring-Key`, for all enabled keys; in a CC-Answer only for keys not already reported by
the request. -/
@[req "REQ-29212-4.5.16-034" "REQ-29212-4.5.16-035" "REQ-29212-4.5.16-036" "REQ-29212-4.5.16-037"]
def requestedKeys (enabled reported : List String) (key : Option String) : List String :=
  (match key with | some k => enabled.filter (· == k) | none => enabled).filter
    (fun k => !reported.contains k)

/-- The PCRF processes the reports: the remaining allowance of each reported key shrinks. -/
@[req "REQ-29212-4.5.16-038" "REQ-29212-4.5.17.0-019"]
def deduct (allowances : List (String × Nat)) (key : String) (used : Nat) : List (String × Nat) :=
  allowances.map (fun a => if a.1 == key then (a.1, a.2 - used) else a)

/-! ## Usage measurement and reporting (clause 4.5.17) -/

/-- The counters of the PCEF for one monitoring key. -/
structure Meter where
  usage : Usage := {}
  /-- Time of the last packet, for the inactivity detection. -/
  last : Option Nat := none
  enabled : Bool := true
  deriving DecidableEq, Repr

/-- Account a packet at `now`. With a non zero Inactivity Detection Time
(`Quota-Consumption-Time`), time is counted only up to that long after the previous packet;
zero or absent counts continuously from the first packet. Volume and time are measured
together. -/
@[req "REQ-29212-4.5.17.0-001" "REQ-29212-4.5.17.0-002" "REQ-29212-4.5.17.0-004" "REQ-29212-4.5.17.0-005"]
def Meter.packet (idt : Option Nat) (now size : Nat) (d : Dir) (m : Meter) : Meter :=
  if !m.enabled then m
  else
    let gap := match m.last with
      | none => 0
      | some t => match idt with
        | some (n + 1) => min (now - t) (n + 1)
        | _ => now - t
    let u := m.usage
    { m with
      last := some now
      usage := { total := u.total + size
                 uplink := u.uplink + (if d = .ul then size else 0)
                 downlink := u.downlink + (if d = .dl then size else 0)
                 time := u.time + gap } }

/-- Time measurement resumes on the next packet and stops when monitoring is disabled; with no
inactivity time it runs from the first packet until disabled. -/
@[req "REQ-29212-4.5.17.0-006" "REQ-29212-4.5.17.0-007" "REQ-29212-4.5.17.0-008"]
def Meter.disable (idt : Option Nat) (now : Nat) (m : Meter) : Meter :=
  let extra := match m.last with
    | none => 0
    | some t => match idt with
      | some (n + 1) => min (now - t) (n + 1)
      | _ => now - t
  { m with enabled := false, usage := { m.usage with time := m.usage.time + extra } }

theorem Meter.disabled_ignores (idt : Option Nat) (now size : Nat) (d : Dir) (m : Meter)
    (h : m.enabled = false) : m.packet idt now size d = m := by
  simp [Meter.packet, h]

/-- The volume is at most the inactivity time away from real activity. -/
theorem Meter.time_le_idt (n now size t : Nat) (d : Dir) (m : Meter) (h : m.last = some t)
    (he : m.enabled = true) :
    (m.packet (some (n + 1)) now size d).usage.time ≤ m.usage.time + (n + 1) := by
  simp [Meter.packet, h, he]
  omega

/-- A report after which the PCEF keeps measuring until told to stop. -/
structure UsageReport where
  key : String
  used : Usage
  before : Option Usage := none
  requestType : CcRequestType := .update
  eventTrigger : Bool := true
  deriving DecidableEq, Repr

/-- Report a monitoring key: a CC-Request with `Usage-Monitoring-Information` holding the key
and, in `Used-Service-Unit`, the total, uplink and downlink octets and the time since the last
report; the counters restart. -/
@[req "REQ-29212-4.5.17.0-010" "REQ-29212-4.5.17.0-011" "REQ-29212-4.5.17.0-012" "REQ-29212-4.5.17.0-013"]
def Meter.report (key : String) (m : Meter) : UsageReport × Meter :=
  ({ key, used := m.usage }, { m with usage := {} })

/-- After a report measurement goes on, and the conditions for reporting are listed by the
following clauses. -/
@[req "REQ-29212-4.5.17.0-014" "REQ-29212-4.5.17.0-009" "REQ-29212-4.5.17.0-017"]
theorem report_keeps_measuring (k : String) (m : Meter) :
    (m.report k).2.enabled = m.enabled ∧ (m.report k).2.usage = {} := ⟨rfl, rfl⟩

/-- Why a report is sent. -/
inductive ReportCause where
  | threshold | ruleDeactivation | disabled | termination | requested
  deriving DecidableEq, Repr

/-- The request type of a report: `TERMINATION_REQUEST` at session termination, otherwise
`UPDATE_REQUEST`, with the `USAGE_REPORT` event trigger. -/
@[req "REQ-29212-4.5.17.1-001" "REQ-29212-4.5.17.3-004" "REQ-29212-4.5.17.4-001" "REQ-29212-4.5.17.5-001"]
def reportRequest : ReportCause → CcRequestType × Bool
  | .termination => (.termination, false)
  | _ => (.update, true)

/-- Removing or deactivating the last rule of a key in a command not answering a report of that
key forces a new report; a PCEF reporting the last rule inactive puts the usage in the same
CC-Request, and in a new one if the report went in an RAA. -/
@[req "REQ-29212-4.5.17.2-001" "REQ-29212-4.5.17.2-002"]
def lastRuleReport (lastRuleGone answersUsageReport inCcr : Bool) : Option Bool :=
  if lastRuleGone && !answersUsageReport then some inCcr else none

/-- The PCRF may disable monitoring after an unrelated request, an external or internal
trigger, by sending only the key with `USAGE_MONITORING_DISABLED`; the PCEF then reports the
usage accumulated while it was enabled. -/
@[req "REQ-29212-4.5.17.3-001" "REQ-29212-4.5.17.3-002" "REQ-29212-4.5.17.3-003"]
def disableMonitoring (key : String) (m : Meter) (idt : Option Nat) (now : Nat) :
    UsageReport × Meter :=
  (m.disable idt now).report key

/-- When all sessions of a user to an APN end, the remaining allowance may be stored in the
SPR. -/
@[req "REQ-29212-4.5.17.4-002"]
def storeRemaining (remainingSessions : Nat) (allowance : Nat) : Option Nat :=
  if remainingSessions = 0 then some allowance else none

/-- A report request without `Monitoring-Key` covers all keys enabled when it was received. -/
@[req "REQ-29212-4.5.17.5-003"]
def keysToReport (enabled : List String) (key : Option String) : List String :=
  match key with | some k => [k] | none => enabled

/-! ## Monitoring time (clause 4.5.17.6) -/

/-- The counters around a monitoring time. -/
structure TimedMeter where
  meter : Meter
  threshold : Threshold
  time : Option Nat
  after : Option Threshold
  before : Option Usage := none

/-- Remaining threshold after the usage `u`. -/
def Threshold.remaining (t : Threshold) (u : Usage) : Threshold :=
  { total := t.total.map (· - u.total), input := t.input.map (· - u.uplink),
    output := t.output.map (· - u.downlink), time := t.time.map (· - u.time) }

/-- A report before the monitoring time forgets the monitoring time. At the monitoring time the
usage so far is kept apart, and the threshold is reset to the second granted value, or to what
is left of the first. -/
@[req "REQ-29212-4.5.17.6-001" "REQ-29212-4.5.17.6-002" "REQ-29212-4.5.17.6-003" "REQ-29212-4.5.17.0-016"]
def TimedMeter.reach (now : Nat) (s : TimedMeter) : TimedMeter :=
  match s.time with
  | some t =>
    if t ≤ now then
      { meter := { s.meter with usage := {} }, time := none, after := none
        before := some s.meter.usage
        threshold := s.after.getD (s.threshold.remaining s.meter.usage) }
    else s
  | none => s

/-- The report carries the usage before the monitoring time and, with `Monitoring-Time`, the
usage after it. -/
@[req "REQ-29212-4.5.17.6-004"]
def TimedMeter.report (key : String) (s : TimedMeter) : UsageReport :=
  { key, used := s.meter.usage, before := s.before }

/-- The PCRF then says whether to go on, and may give a new monitoring time. -/
@[req "REQ-29212-4.5.17.6-005" "REQ-29212-4.5.17.6-006"]
def TimedMeter.renew (s : TimedMeter) (next : Option (Nat × Threshold)) : TimedMeter :=
  { s with time := next.map (·.1), after := next.map (·.2) }

end FiveGLean.TS29212
