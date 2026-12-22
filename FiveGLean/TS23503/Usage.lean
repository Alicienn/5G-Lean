/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503: usage monitoring control

Clauses 4.3.4, 6.2.1.7, 6.2.1.8, 6.2.2.3 and the usage monitoring attributes of clause 6.4.
The SMF side is a small state machine over volume and time counters. The main property is
that no usage is lost or counted twice: what was consumed equals what was reported plus what
is still pending.
-/

namespace FiveGLean.TS23503.Usage

open FiveGLean.Spec

/-- An amount of usage: traffic volume in bytes and resource time in seconds. -/
structure Amount where
  volume : Nat := 0
  time : Nat := 0
  deriving DecidableEq, Repr

instance : Add Amount := ⟨fun a b => ⟨a.volume + b.volume, a.time + b.time⟩⟩
instance : Zero Amount := ⟨⟨0, 0⟩⟩

theorem Amount.add_def (a b : Amount) : a + b = ⟨a.volume + b.volume, a.time + b.time⟩ := rfl

theorem Amount.zero_def : (0 : Amount) = ⟨0, 0⟩ := rfl

/-- Thresholds set by the PCF: a volume threshold, a time threshold, or both. -/
@[req "REQ-23503-4.3.4-003" "REQ-23503-4.3.4-004"]
structure Thresholds where
  volume : Option Nat := none
  time : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether any threshold is provided. -/
def Thresholds.any (t : Thresholds) : Bool := t.volume.isSome || t.time.isSome

/-- Whether an accumulated amount reaches one of the thresholds: either one suffices. -/
@[req "REQ-23503-4.3.4-006"]
def Thresholds.reached (t : Thresholds) (a : Amount) : Bool :=
  t.volume.any (· ≤ a.volume) || t.time.any (· ≤ a.time)

theorem reached_either {v tm : Nat} {a : Amount} (h : v ≤ a.volume ∨ tm ≤ a.time) :
    ({ volume := some v, time := some tm } : Thresholds).reached a = true := by
  simpa [Thresholds.reached] using h

/-- What a usage report carries: the accumulated usage of the types for which a threshold was
provided. With both thresholds, both amounts are reported together. -/
@[req "REQ-23503-6.2.2.3-015" "REQ-23503-6.2.2.3-019" "REQ-23503-6.1.3.5-015"]
def reportOf (t : Thresholds) (a : Amount) : Amount :=
  ⟨if t.volume.isSome then a.volume else 0, if t.time.isSome then a.time else 0⟩

theorem reportOf_both (v tm : Nat) (a : Amount) :
    reportOf { volume := some v, time := some tm } a = a := by
  simp [reportOf]

/-- The settings of a Monitoring time: after it, the subsequent thresholds apply. -/
@[req "REQ-23503-6.4-008" "REQ-23503-6.4-009"]
structure Subsequent where
  volume : Option Nat := none
  time : Option Nat := none
  deriving DecidableEq, Repr

/-- The state of a monitoring instance in the SMF. -/
structure Monitor where
  active : Bool := false
  thresholds : Thresholds := {}
  /-- Usage accumulated since the last report, after the Monitoring time if it passed. -/
  used : Amount := 0
  /-- Usage accumulated before the Monitoring time, not yet reported. -/
  before : Option Amount := none
  monitoringTime : Option Nat := none
  subsequent : Subsequent := {}
  deriving DecidableEq, Repr

/-- The information of a PCF instruction about one monitoring key. -/
structure Instruction where
  thresholds : Thresholds
  monitoringTime : Option Nat := none
  subsequent : Subsequent := {}
  deriving DecidableEq, Repr

/-- A usage report towards the PCF: the usage up to the Monitoring time, if it passed, and the
usage after it. -/
@[req "REQ-23503-6.2.2.3-024"]
structure Report where
  beforeTime : Option Amount
  usage : Amount
  deriving DecidableEq, Repr

/-- The total usage a report carries. -/
def Report.total (r : Report) : Amount := r.beforeTime.getD 0 + r.usage

/-- Consumption of resources: the counters grow while the instance is active. -/
@[req "REQ-23503-6.2.2.3-013" "REQ-23503-6.2.2.3-017"]
def consume (m : Monitor) (a : Amount) : Monitor :=
  if m.active then { m with used := m.used + a } else m

/-- Whether the usage threshold reached trigger is met. -/
@[req "REQ-23503-6.1.3.5-014" "REQ-23503-6.4-026" "REQ-23503-6.4-027"]
def thresholdMet (m : Monitor) : Bool :=
  m.active && m.thresholds.reached m.used

/-- Crossing the Monitoring time: the accumulated usage is recorded, and the threshold becomes
the subsequent value when given, else what remains of the previous one. -/
@[req "REQ-23503-6.2.2.3-021" "REQ-23503-6.2.2.3-022" "REQ-23503-6.2.2.3-023" "REQ-23503-6.4-029"]
def atMonitoringTime (m : Monitor) : Monitor :=
  { m with
    before := some (m.before.getD 0 + m.used)
    used := 0
    monitoringTime := none
    thresholds :=
      { volume := m.subsequent.volume.or (m.thresholds.volume.map (· - m.used.volume))
        time := m.subsequent.time.or (m.thresholds.time.map (· - m.used.time)) } }

/-- The clock reaches `now`: the Monitoring time is applied once, when it is reached. -/
@[req "REQ-23503-6.4-007" "REQ-23503-6.4-028"]
def tick (m : Monitor) (now : Nat) : Monitor :=
  match m.monitoringTime with
  | some t => if t ≤ now then atMonitoringTime m else m
  | none => m

/-- The report of the usage consumed and not yet reported; the counters restart. -/
@[req "REQ-23503-6.2.2.3-012"]
def report (m : Monitor) : Report × Monitor :=
  (⟨m.before, m.used⟩, { m with used := 0, before := none })

/-- The PCF instruction in the answer to a report, or an unsolicited one. New thresholds
override the previous ones. With no threshold the SMF stops monitoring the key. -/
@[req "REQ-23503-6.2.1.7-012" "REQ-23503-6.2.1.7-013" "REQ-23503-6.2.2.3-020"]
def instruct (m : Monitor) (i : Instruction) : Monitor :=
  if i.thresholds.any then
    { active := true, thresholds := i.thresholds,
      used := m.used, before := m.before, monitoringTime := i.monitoringTime,
      subsequent := i.subsequent }
  else { m with active := false, thresholds := {}, monitoringTime := none }

/-- A new threshold of only one type keeps the measurement of that type only; the
accumulated usage of the other one is discarded. -/
@[req "REQ-23503-6.2.2.3-018"]
def keepProvided (m : Monitor) : Monitor :=
  { m with used := reportOf m.thresholds m.used }

theorem instruct_active_iff (m : Monitor) (i : Instruction) :
    (instruct m i).active = i.thresholds.any := by
  unfold instruct
  split <;> simp_all

theorem instruct_overrides {m : Monitor} {i : Instruction} (h : i.thresholds.any = true) :
    (instruct m i).thresholds = i.thresholds := by
  simp [instruct, h]

theorem keepProvided_only_volume (m : Monitor) (v : Nat) (h : m.thresholds = ⟨some v, none⟩) :
    (keepProvided m).used.time = 0 := by
  simp [keepProvided, reportOf, h]

/-- What has been consumed and not yet reported. -/
def Monitor.pending (m : Monitor) : Amount := m.before.getD 0 + m.used

theorem Amount.add_zero' (a : Amount) : a + 0 = a := by
  cases a; simp [Amount.add_def, Amount.zero_def]

theorem Amount.zero_add' (a : Amount) : 0 + a = a := by
  cases a; simp [Amount.add_def, Amount.zero_def]

theorem Amount.add_assoc' (a b c : Amount) : a + b + c = a + (b + c) := by
  simp [Amount.add_def, Nat.add_assoc]

/-- A report carries exactly the pending usage and leaves nothing pending. -/
theorem report_conserves (m : Monitor) :
    (report m).1.total = m.pending ∧ (report m).2.pending = 0 :=
  ⟨rfl, rfl⟩

/-- Crossing the Monitoring time loses nothing. -/
theorem atMonitoringTime_pending (m : Monitor) : (atMonitoringTime m).pending = m.pending := by
  simp [atMonitoringTime, Monitor.pending, Amount.add_zero']

theorem tick_pending (m : Monitor) (now : Nat) : (tick m now).pending = m.pending := by
  unfold tick
  split
  · split
    · exact atMonitoringTime_pending m
    · rfl
  · rfl

/-- Consumption by an active instance adds exactly the consumed amount. -/
theorem consume_pending {m : Monitor} (h : m.active = true) (a : Amount) :
    (consume m a).pending = m.pending + a := by
  simp [consume, h, Monitor.pending, Amount.add_assoc']

/-- The events of the SMF for one monitoring key. -/
inductive Event where
  | consume (a : Amount)
  | time (now : Nat)
  | report
  deriving Repr

/-- One step: the new state and the usage that was sent to the PCF. -/
def step (m : Monitor) : Event → Monitor × Amount
  | .consume a => (Usage.consume m a, 0)
  | .time now => (tick m now, 0)
  | .report => ((Usage.report m).2, (Usage.report m).1.total)

/-- Run a sequence of events, collecting the total reported usage. -/
def run (m : Monitor) : List Event → Monitor × Amount
  | [] => (m, 0)
  | e :: es =>
    let (m', r) := step m e
    let (m'', rs) := run m' es
    (m'', r + rs)

/-- The total amount consumed by a sequence of events. -/
def consumed : List Event → Amount
  | [] => 0
  | .consume a :: es => a + consumed es
  | _ :: es => consumed es

theorem step_active (m : Monitor) (e : Event) : (step m e).1.active = m.active := by
  cases e with
  | consume a => simp only [step, Usage.consume]; split <;> rfl
  | time n =>
    simp only [step, tick]
    split
    · split <;> simp [atMonitoringTime]
    · rfl
  | report => rfl

/-- While an instance stays active, everything consumed is either reported or still pending:
nothing is lost and nothing is reported twice. -/
theorem run_conserves (es : List Event) (m : Monitor) (h : m.active = true) :
    (run m es).2 + (run m es).1.pending = m.pending + consumed es := by
  induction es generalizing m with
  | nil => simp [run, consumed, Amount.zero_add', Amount.add_zero']
  | cons e es ih =>
    have ha : (step m e).1.active = true := by rw [step_active]; exact h
    have key := ih (step m e).1 ha
    have hr : (run m (e :: es)).1 = (run (step m e).1 es).1 := rfl
    have hr2 : (run m (e :: es)).2 = (step m e).2 + (run (step m e).1 es).2 := rfl
    rw [hr, hr2, Amount.add_assoc', key]
    cases e with
    | consume a =>
      simp only [step, consumed, consume_pending h, Amount.zero_add', Amount.add_assoc']
    | time n =>
      simp only [step, consumed, tick_pending, Amount.zero_add']
    | report =>
      have h1 := (report_conserves m).1
      have h2 := (report_conserves m).2
      simp only [step, consumed, h1, h2, Amount.zero_add']

/-! ## Time measurement with inactivity detection (clause 6.2.2.3) -/

/-- The measured time of the packet arrivals `ts` (in order), from the first one to `stop`:
a silence longer than the Inactivity Detection Time counts only for that time, and the
measurement resumes with the next packet. A zero or absent value measures continuously. -/
@[req "REQ-23503-6.2.2.3-025" "REQ-23503-6.2.2.3-026" "REQ-23503-6.2.2.3-027"]
def measuredTime (idt : Option Nat) (stop : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts =>
    let next := ts.headD stop
    let gap := next - t
    (match idt with
      | some (d + 1) => min gap (d + 1)
      | _ => gap) + measuredTime idt stop ts

/-- A zero Inactivity Detection Time, or none, measures from the start of the measurement to
its end. -/
@[req "REQ-23503-6.2.2.3-029" "REQ-23503-6.4-010" "REQ-23503-6.4-031"]
theorem measuredTime_zero (stop : Nat) (ts : List Nat) :
    measuredTime (some 0) stop ts = measuredTime none stop ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [measuredTime, ih]

/-- With inactivity detection the measured time never exceeds the continuous one. -/
theorem measuredTime_le (idt : Option Nat) (stop : Nat) (ts : List Nat) :
    measuredTime idt stop ts ≤ measuredTime none stop ts := by
  induction ts with
  | nil => simp [measuredTime]
  | cons t ts ih =>
    simp only [measuredTime]
    refine Nat.add_le_add ?_ ih
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

/-- Disabling time based monitoring stops the measurement at that moment, even before the
Inactivity Detection Time has elapsed. -/
@[req "REQ-23503-6.2.2.3-028"]
def disabledAt (idt : Option Nat) (disable : Nat) (ts : List Nat) : Nat :=
  measuredTime idt disable (ts.filter (· < disable))

#guard measuredTime (some 10) 100 [0, 5, 50] = 5 + 10 + 10
#guard measuredTime none 100 [0, 5, 50] = 100
#guard disabledAt (some 10) 52 [0, 5, 50, 70] = 5 + 10 + 2

/-! ## Levels of monitoring and exclusion -/

/-- One service data flow of the session with what it consumed. -/
structure FlowUsage where
  amount : Amount
  key : Option Nat := none
  /-- "Indication of exclusion from session level monitoring". -/
  excludedFromSession : Bool := false
  deriving DecidableEq, Repr

/-- The total of a list of amounts. -/
def total (l : List Amount) : Amount := l.foldr (· + ·) 0

/-- Usage of the PDU session level: all flows but the excluded ones. -/
@[req "REQ-23503-4.3.4-008" "REQ-23503-4.3.4-010" "REQ-23503-6.2.2.3-011"]
def sessionLevel (flows : List FlowUsage) : Amount :=
  total ((flows.filter (!·.excludedFromSession)).map (·.amount))

/-- Usage of one monitoring key: the individual or group of flows that share it, whether or
not they are excluded at session level. -/
@[req "REQ-23503-4.3.4-007" "REQ-23503-6.2.2.3-009" "REQ-23503-6.2.2.3-010" "REQ-23503-6.4-023"]
def keyLevel (flows : List FlowUsage) (k : Nat) : Amount :=
  total ((flows.filter (·.key == some k)).map (·.amount))

/-- Excluding a flow from the session level does not change the usage of its key. -/
theorem keyLevel_independent_of_exclusion (flows : List FlowUsage) (k : Nat) :
    keyLevel (flows.map fun f => { f with excludedFromSession := !f.excludedFromSession }) k =
      keyLevel flows k := by
  simp [keyLevel, List.filter_map, Function.comp_def]

/-- Volume and time of an instance are measured together: each counts independently. -/
@[req "REQ-23503-6.2.2.3-006" "REQ-23503-6.2.2.3-008"]
theorem volume_time_independent (a b : Amount) :
    (a + b).volume = a.volume + b.volume ∧ (a + b).time = a.time + b.time :=
  ⟨rfl, rfl⟩

/-- The measurement types the UPF supports at the request of the SMF. -/
@[req "REQ-23503-6.2.2.3-001"]
inductive Measure where
  | dataVolume | duration | volumeAndDuration | event
  deriving DecidableEq, Repr

/-- Traffic discarded because of policy control is not measured. -/
@[req "REQ-23503-6.2.2.3-002"]
def measuredTraffic (packets : List (Nat × Bool)) : Nat :=
  (packets.filter (·.2)).foldr (fun p s => p.1 + s) 0

/-- A charging measurement is kept per QoS flow and charging key, and per service identifier
when the rule asks for service identifier level reporting. -/
@[req "REQ-23503-6.2.2.3-003" "REQ-23503-6.2.2.3-004"]
def chargingBucket (qosFlow key : Nat) (serviceId : Option Nat) (serviceLevel : Bool) :
    Nat × Nat × Option Nat :=
  (qosFlow, key, if serviceLevel then serviceId else none)

/-- The measurements the SMF makes the UPF support for usage monitoring: per PDU session and
per monitoring key when the PCF asked and provided thresholds. -/
@[req "REQ-23503-6.2.2.3-005" "REQ-23503-6.2.2.3-007"]
def instancesFor (sessionThresholds : Thresholds) (keys : List (Nat × Thresholds)) :
    List (Option Nat) :=
  (if sessionThresholds.any then [none] else []) ++
    (keys.filter (·.2.any)).map (fun k => some k.1)

/-- A monitoring key can denote the PDU session level, or for a MA PDU session the level of
one access or of both. -/
@[req "REQ-23503-6.4-025"]
inductive MonitoringScope where
  | pduSession | access3gpp | accessNon3gpp | flows (key : Nat)
  deriving DecidableEq, Repr

/-- Monitoring may differ with the access carrying a service data flow: the key for non-3GPP
access is used there when present. -/
@[req "REQ-23503-4.3.4-011"]
def keyOnAccess (key : Option Nat) (non3gppKey : Option Nat) (non3gpp : Bool) : Option Nat :=
  if non3gpp then non3gppKey.or key else key

/-- Usage monitoring applies both to predefined and dynamic PCC rules, including those with
deferred activation or deactivation while they are active. -/
@[req "REQ-23503-4.3.4-009"]
def monitoredNow (predefined : Bool) (activeNow : Bool) (key : Option Nat) : Option Nat :=
  match predefined, activeNow with
  | _, true => key
  | _, false => none

theorem monitoredNow_predefined_dynamic (a : Bool) (k : Option Nat) :
    monitoredNow true a k = monitoredNow false a k := by cases a <;> rfl

/-- Usage is monitored for accumulated resource usage per session and per user. -/
@[req "REQ-23503-4.3.4-001"]
structure UsageScope where
  ue : Nat
  session : Option Nat
  deriving DecidableEq, Repr

/-! ## Conditions under which the SMF reports -/

/-- Why the SMF reports the consumed resources. -/
inductive ReportCause where
  | thresholdReached | sessionTermination | monitoringEnded | pcfRequest
  deriving DecidableEq, Repr

/-- The SMF reports the usage since the last report, including what was used before and after
the Monitoring time, at termination, when monitoring ends and on request. -/
@[req "REQ-23503-6.2.2.3-014"]
def reportsFor (c : ReportCause) (m : Monitor) : Option Report :=
  match c with
  | .thresholdReached => if thresholdMet m then some (report m).1 else none
  | _ => some (report m).1

/-- The PCF sets and sends the thresholds, and the SMF reports the accumulated usage since the
last report when one is reached. -/
@[req "REQ-23503-4.3.4-002" "REQ-23503-4.3.4-005"]
theorem report_when_reached {m : Monitor} (h : thresholdMet m = true) :
    reportsFor .thresholdReached m = some ⟨m.before, m.used⟩ := by
  simp [reportsFor, h, report]

/-- The usage report requested by the PCF at any time is possible, whatever the state. -/
@[req "REQ-23503-6.2.1.7-007"]
theorem report_on_request (m : Monitor) : (reportsFor .pcfRequest m).isSome = true := rfl

/-! ## The PCF side (clause 6.2.1.7) -/

/-- The remaining allowed usage of a user for a DNN and S-NSSAI, total and per monitoring
key, with the values of the subscription and its end date. -/
@[req "REQ-23503-6.2.1.7-001" "REQ-23503-6.2.1.7-002"]
structure Allowance where
  total : Amount
  perKey : List (Nat × Amount)
  subscribedTotal : Amount
  endDate : Option Nat := none
  deriving DecidableEq, Repr

/-- Subtract a reported amount from a remaining one, stopping at zero. -/
def deduct (a r : Amount) : Amount := ⟨a.volume - r.volume, a.time - r.time⟩

/-- The PCF deducts a usage report from the remaining allowance of the session. -/
@[req "REQ-23503-6.2.1.7-008"]
def deductSession (a : Allowance) (r : Report) : Allowance :=
  { a with total := deduct a.total r.total }

/-- The PCF deducts a report of one monitoring key from the allowance of that key. -/
@[req "REQ-23503-6.2.1.7-009"]
def deductKey (a : Allowance) (k : Nat) (r : Report) : Allowance :=
  { a with perKey := a.perKey.map fun p => if p.1 == k then (p.1, deduct p.2 r.total) else p }

theorem deductSession_le (a : Allowance) (r : Report) :
    (deductSession a r).total.volume ≤ a.total.volume ∧
      (deductSession a r).total.time ≤ a.total.time := by
  simp [deductSession, deduct]

/-- When nothing remains, the PCF may apply other policy decisions. -/
@[req "REQ-23503-6.2.1.7-010"]
def exhausted (a : Allowance) : Bool := a.total.volume == 0 && a.total.time == 0

/-- The answer of the PCF to a report for a key: new thresholds when monitoring goes on,
none when it ends. -/
@[req "REQ-23503-6.2.1.7-011"]
def answerReport (continues : Bool) (next : Thresholds) : Instruction :=
  { thresholds := if continues then next else {} }

/-- A terminated answer stops the monitoring of the key in the SMF. -/
theorem answerReport_ends (m : Monitor) (n : Thresholds) :
    (instruct m (answerReport false n)).active = false := by
  simp [instruct_active_iff, answerReport, Thresholds.any]

/-- The PCF requests the usage report trigger together with the thresholds, and decides when
to start. -/
@[req "REQ-23503-6.2.1.7-003" "REQ-23503-6.2.1.7-004"]
def activate (decide : Bool) (t : Thresholds) : Option (List String × Instruction) :=
  if decide && t.any then some (["US_RE"], { thresholds := t }) else none

theorem activate_requests_trigger {d t x} (h : activate d t = some x) : "US_RE" ∈ x.1 := by
  unfold activate at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp
  · cases h

/-- The PCF may give a Monitoring time with a subsequent threshold, in an instruction or in
the answer to a report. -/
@[req "REQ-23503-6.2.1.7-005" "REQ-23503-6.2.1.7-006"]
def withMonitoringTime (i : Instruction) (t : Nat) (next : Subsequent) : Instruction :=
  { i with monitoringTime := some t, subsequent := next }

/-- At the end of the last PDU session of the user for the DNN and S-NSSAI the remaining
allowance is stored in the UDR. -/
@[req "REQ-23503-6.2.1.7-014"]
def onSessionEnd (udr : Option Allowance) (a : Allowance) (lastSession : Bool) :
    Option Allowance :=
  if lastSession then some a else udr

/-- At the end date the allowance is reset to the subscribed values, and the restrictions
applied because it was used up are undone. -/
@[req "REQ-23503-6.2.1.7-015"]
def atEndDate (a : Allowance) (restricted : Bool) (now : Nat) : Allowance × Bool :=
  match a.endDate with
  | some d =>
    if d ≤ now then ({ a with total := a.subscribedTotal }, false) else (a, restricted)
  | none => (a, restricted)

theorem atEndDate_resets {a : Allowance} {r d now} (h : a.endDate = some d) (hd : d ≤ now) :
    (atEndDate a r now).1.total = a.subscribedTotal ∧ (atEndDate a r now).2 = false := by
  simp [atEndDate, h, hd]

/-! ## Sponsored data connectivity (clause 6.2.1.8) -/

/-- What the AF asks to be sponsored. -/
structure SponsorRequest where
  sponsorId : String
  aspId : String
  usageThreshold : Option Amount := none
  notifyAf : Bool := false
  deriving DecidableEq, Repr

/-- The PCF authorizes a service provider's request according to the sponsored data
connectivity profile of the UDR. -/
@[req "REQ-23503-6.2.1.8-001"]
def authorizedBySponsorProfile (profiles : List String) (r : SponsorRequest) : Bool :=
  profiles.contains r.aspId

/-- A usage threshold of the AF makes the PCF build a monitoring key from the sponsor identity
and ask the SMF to monitor. -/
@[req "REQ-23503-6.2.1.8-002" "REQ-23503-6.2.1.8-003"]
def sponsorMonitoring (r : SponsorRequest) : Option (String × Thresholds) :=
  r.usageThreshold.map fun a =>
    ("sponsor:" ++ r.sponsorId,
      { volume := if a.volume = 0 then none else some a.volume,
        time := if a.time = 0 then none else some a.time })

theorem sponsorMonitoring_key {r k t} (h : sponsorMonitoring r = some (k, t)) :
    k = "sponsor:" ++ r.sponsorId := by
  cases hu : r.usageThreshold with
  | none => simp [sponsorMonitoring, hu] at h
  | some a =>
    simp only [sponsorMonitoring, hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

/-- The AF is told that its threshold was reached only if it asked to be. -/
@[req "REQ-23503-6.2.1.8-004"]
def notifyThresholdReached (r : SponsorRequest) (reached : Bool) : Bool := r.notifyAf && reached

/-- The reactions of an AF to a reached threshold. -/
inductive AfReaction where
  | terminate
  | newThreshold (a : Amount)
  | continueWithoutThreshold
  deriving DecidableEq, Repr

/-- What the PCF then does with the sponsored monitoring. Monitoring goes on for a key only
if another reason requires it. -/
@[req "REQ-23503-6.2.1.8-005" "REQ-23503-6.2.1.8-006" "REQ-23503-6.2.1.8-007"]
def afterReaction (otherReason : Bool) : AfReaction → Bool × Option Amount
  | .terminate => (false, none)
  | .newThreshold a => (true, some a)
  | .continueWithoutThreshold => (otherReason, none)

theorem continue_without_threshold_discontinues :
    afterReaction false .continueWithoutThreshold = (false, none) := rfl

/-- How the H-PCF answers a sponsored request of a home routed roaming UE. -/
@[req "REQ-23503-6.2.1.8-008"]
inductive SponsorRoamingChoice where
  | allow | reject | initiateTermination
  deriving DecidableEq, Repr

/-- When the AF revokes the service after a usage threshold, or the PDU session ends, the
usage since the last report is given to the AF. -/
@[req "REQ-23503-6.2.1.8-009" "REQ-23503-6.2.1.8-010"]
def finalSponsorReport (r : SponsorRequest) (m : Monitor) : Option Report :=
  if r.usageThreshold.isSome then some (report m).1 else none

theorem finalSponsorReport_pending {r m x} (h : finalSponsorReport r m = some x) :
    x.total = m.pending := by
  unfold finalSponsorReport at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h

end FiveGLean.TS23503.Usage
