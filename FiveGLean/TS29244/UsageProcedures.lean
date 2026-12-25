/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Forwarding
import FiveGLean.TS29244.Urr

/-!
# TS 29.244 clause 5.2: usage reporting and downlink data notification

What the UP function puts in a PFCP Session Report Request or Session Modification
Response, and what the CP function puts in a Session Modification Request, on top of
the measurement model of `Urr` and the packet model of `Forwarding`.
-/

namespace FiveGLean.TS29244.UsageProc

open FiveGLean.Spec FiveGLean.TS29244 FiveGLean.TS29244.Urr

/-- The content of a PFCP Session Report Request sent by the UP function. -/
structure UpReport where
  /-- Usage Report IEs. -/
  usageReports : List UrrUsageReport := []
  /-- PDRs identified by the Downlink Data Report IE. -/
  downlinkDataPdrs : List RuleId := []
  deriving DecidableEq, Repr

/-! ## Usage reports started by the UP function (5.2.2.3.1, 5.2.2.5) -/

/-- A reporting trigger that occurs makes the UP function generate a Usage Report for the
URR and send it in a PFCP Session Report Request, with the second report of the usage before
QoS enforcement when that was requested. A URR that has sent its Number of Reports sends
no more. -/
@[req "REQ-29244-5.2.2.3.1-001" "REQ-29244-5.2.2.3.1-004"]
def reportOnTrigger (features : UrrFeatures) (st : UrrState) (periodicDue : Bool := false) :
    Option UpReport × UrrState :=
  if !canGenerateTriggeredReport features st then (none, st)
  else if detectReportingTriggers st periodicDue = {} then (none, st)
  else
    let r := buildQosEnforcementReports features st (detectReportingTriggers st periodicDue)
    (some { usageReports := r.1 }, r.2)

/-- A Usage Report carries the UR-SEQN that orders it: the URR moves to a larger number. -/
theorem reportOnTrigger_orders (features : UrrFeatures) (st st' : UrrState) (due : Bool)
    (m : UpReport) (h : reportOnTrigger features st due = (some m, st')) :
    (∀ r ∈ m.usageReports, st.nextSeqn ≤ r.urSeqn) ∧
      (buildQosEnforcementReports features st (detectReportingTriggers st due)).2 = st' := by
  unfold reportOnTrigger at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun r hr => ?_, rfl⟩
      unfold buildQosEnforcementReports at hr
      split at hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        simp [generateReport]

/-- The UP function sends a Session Report Request whose Usage Reports all have a trigger
that satisfies `flag`. -/
def SendsReport (features : UrrFeatures) (st : UrrState) (periodicDue : Bool)
    (flag : UsageReportTrigger → Bool) : Prop :=
  ∃ m st', reportOnTrigger features st periodicDue = (some m, st') ∧ m.usageReports ≠ [] ∧
    ∀ r ∈ m.usageReports, flag r.triggers = true

/-- A detected trigger, of a URR that may still report, is sent. -/
theorem sendsReport_of_detected (features : UrrFeatures) (st : UrrState) (due : Bool)
    (flag : UsageReportTrigger → Bool)
    (hn : canGenerateTriggeredReport features st = true) (h0 : flag {} = false)
    (h : flag (detectReportingTriggers st due) = true) : SendsReport features st due flag := by
  have hne : detectReportingTriggers st due ≠ {} := by
    intro e
    rw [e, h0] at h
    exact Bool.noConfusion h
  have hrep : reportOnTrigger features st due =
      (some { usageReports :=
          (buildQosEnforcementReports features st (detectReportingTriggers st due)).1 },
        (buildQosEnforcementReports features st (detectReportingTriggers st due)).2) := by
    simp [reportOnTrigger, hn, hne]
  refine ⟨_, _, hrep, ?_, ?_⟩
  · simp only [buildQosEnforcementReports]
    split <;> simp
  · intro r hr
    simp only [buildQosEnforcementReports] at hr
    split at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact h

/-! ## Thresholds and quotas (5.2.2.2.1) -/

/-- The three measurements that have a threshold and a quota. -/
inductive Measure where
  | volume | time | event
  deriving DecidableEq, Repr

/-- The remaining threshold and quota of a measurement, with their reporting triggers. -/
def Measure.pair (st : UrrState) : Measure → ThresholdQuotaPair
  | .volume => ⟨st.activeVolumeThreshold, st.activeVolumeQuota,
      st.rule.triggers.volth, st.rule.triggers.volqu⟩
  | .time => ⟨st.activeTimeThreshold, st.activeTimeQuota,
      st.rule.triggers.timth, st.rule.triggers.timqu⟩
  | .event => ⟨st.activeEventThreshold, st.activeEventQuota,
      st.rule.triggers.eveth, st.rule.triggers.evequ⟩

/-- What has been measured since the last report. -/
def Measure.used (st : UrrState) : Measure → Nat
  | .volume => st.counts.volumeAfterQos.total
  | .time => st.counts.duration
  | .event => st.counts.events

/-- The threshold trigger of a measurement (`VOLTH`, `TIMTH`, `EVETH`). -/
def Measure.thresholdFlag : Measure → UsageReportTrigger → Bool
  | .volume => (·.volth)
  | .time => (·.timth)
  | .event => (·.eveth)

/-- The quota trigger of a measurement (`VOLQU`, `TIMQU`, `EVEQU`). -/
def Measure.quotaFlag : Measure → UsageReportTrigger → Bool
  | .volume => (·.volqu)
  | .time => (·.timqu)
  | .event => (·.evequ)

theorem thresholdFlag_detect (m : Measure) (st : UrrState) (due : Bool) :
    m.thresholdFlag (detectReportingTriggers st due) =
      (evalPairThresholdQuota (m.pair st) (m.used st) st.thresholdReported).thresholdFired := by
  cases m <;> rfl

theorem quotaFlag_detect (m : Measure) (st : UrrState) (due : Bool) :
    m.quotaFlag (detectReportingTriggers st due) =
      (evalPairThresholdQuota (m.pair st) (m.used st) st.thresholdReported).quotaFired := by
  cases m <;> rfl

theorem thresholdFlag_none (m : Measure) : m.thresholdFlag {} = false := by cases m <;> rfl

theorem quotaFlag_none (m : Measure) : m.quotaFlag {} = false := by cases m <;> rfl

/-- A reached quota stops the normal forwarding of packets. -/
theorem userPlaneAction_of_quota (features : UrrFeatures) (st : UrrState) (m : Measure)
    (qu : Nat) (appId sdfFilter : Option String) (hq : (m.pair st).quota = some qu)
    (hr : qu ≤ m.used st) :
    userPlaneAction features st appId sdfFilter =
      packetActionAtZeroQuota features st.rule appId sdfFilter := by
  have stops : ∀ (p : ThresholdQuotaPair) (x : Nat) (b : Bool), p.quota = some qu → qu ≤ x →
      (evalPairThresholdQuota p x b).stopForwarding = true := by
    intro p x b hp hx
    rcases p with ⟨th, q, tt, qt⟩
    subst hp
    cases th <;> cases tt <;> cases qt <;> simp [evalPairThresholdQuota, hx]
  have h : quotaReached st = true := by
    cases m
    · simp only [quotaReached, volumeQuotaAction, Bool.or_eq_true]
      exact Or.inl (Or.inl (stops _ _ _ hq hr))
    · simp only [quotaReached, timeQuotaAction, Bool.or_eq_true]
      exact Or.inl (Or.inr (stops _ _ _ hq hr))
    · simp only [quotaReached, eventQuotaAction, Bool.or_eq_true]
      exact Or.inr (stops _ _ _ hq hr)
  simp [userPlaneAction, h]

/-- A Volume, Time or Event Threshold whose reporting trigger is set makes the UP function
report when the measured usage reaches it. -/
@[req "REQ-29244-5.2.2.2.1-004" "REQ-29244-5.2.2.2.1-008" "REQ-29244-5.2.2.2.1-025"]
theorem threshold_reached_reports (features : UrrFeatures) (st : UrrState) (m : Measure)
    (th : Nat) (hn : canGenerateTriggeredReport features st = true)
    (ht : (m.pair st).threshold = some th) (htr : (m.pair st).thresholdTrigger = true)
    (hnew : st.thresholdReported = false) (hr : th ≤ m.used st) :
    SendsReport features st false m.thresholdFlag := by
  refine sendsReport_of_detected features st false _ hn (thresholdFlag_none m) ?_
  rw [thresholdFlag_detect]
  rcases hp : m.pair st with ⟨t, q, tt, qt⟩
  rw [hp] at ht htr
  simp only at ht htr
  subst ht htr
  cases q <;> cases qt <;> simp [evalPairThresholdQuota, hnew, hr]

/-- A Volume, Time or Event Quota, when reached, stops forwarding, or lets only limited traffic
through as the operator policy of the UP function allows (exempted traffic and quota action
apply first); without a threshold the usage is also reported. -/
@[req "REQ-29244-5.2.2.2.1-005" "REQ-29244-5.2.2.2.1-009" "REQ-29244-5.2.2.2.1-026"]
theorem quota_reached_stops_or_limits (policy : LimitedTrafficPolicy) (features : UrrFeatures)
    (st : UrrState) (m : Measure) (qu : Nat) (appId sdfFilter : Option String)
    (hn : canGenerateTriggeredReport features st = true)
    (hq : (m.pair st).quota = some qu) (hr : qu ≤ m.used st) :
    userPlaneHandling policy features st appId sdfFilter =
        applyLimitedTrafficPolicy policy appId sdfFilter
          (packetActionAtZeroQuota features st.rule appId sdfFilter) ∧
      ((m.pair st).threshold = none → SendsReport features st false m.quotaFlag) := by
  refine ⟨by rw [userPlaneHandling,
    userPlaneAction_of_quota features st m qu appId sdfFilter hq hr], fun hno => ?_⟩
  refine sendsReport_of_detected features st false _ hn (quotaFlag_none m) ?_
  rw [quotaFlag_detect]
  rcases hp : m.pair st with ⟨t, q, tt, qt⟩
  rw [hp] at hq hno
  simp only at hq hno
  subst hq hno
  simp [evalPairThresholdQuota, hr]

/-- The Volume and Time Thresholds give the usage after which the UP function reports the
network resources usage of the URR to the CP function. -/
@[req "REQ-29244-7.5.2.4-008" "REQ-29244-7.5.4.4-010" "REQ-29244-7.5.2.4-016"
  "REQ-29244-7.5.4.4-014"]
theorem volume_time_threshold_reports (features : UrrFeatures) (st : UrrState)
    (hn : canGenerateTriggeredReport features st = true) (hnew : st.thresholdReported = false) :
    (∀ v, st.activeVolumeThreshold = some v → st.rule.triggers.volth = true →
      v ≤ st.counts.volumeAfterQos.total → SendsReport features st false (·.volth)) ∧
    (∀ t, st.activeTimeThreshold = some t → st.rule.triggers.timth = true →
      t ≤ st.counts.duration → SendsReport features st false (·.timth)) :=
  ⟨fun v hv htr hr => threshold_reached_reports features st .volume v hn hv htr hnew hr,
   fun t ht htr hr => threshold_reached_reports features st .time t hn ht htr hnew hr⟩

/-- The Event Threshold gives the number of events after which the UP function reports to the
CP function for the URR. -/
@[req "REQ-29244-7.5.2.4-012" "REQ-29244-7.5.4.4-018"]
theorem event_threshold_reports (features : UrrFeatures) (st : UrrState) (n : Nat)
    (hn : canGenerateTriggeredReport features st = true) (hnew : st.thresholdReported = false)
    (hv : st.activeEventThreshold = some n) (htr : st.rule.triggers.eveth = true)
    (hr : n ≤ st.counts.events) : SendsReport features st false (·.eveth) :=
  threshold_reached_reports features st .event n hn hv htr hnew hr

/-- With a threshold and a quota and only the threshold trigger set, the quota never causes a
report: a report is sent only when the threshold is reached. -/
@[req "REQ-29244-5.2.2.2.1-021"]
theorem threshold_trigger_only_reports_at_threshold (features : UrrFeatures) (st : UrrState)
    (m : Measure) (th qu : Nat) (due : Bool)
    (hn : canGenerateTriggeredReport features st = true)
    (hp : m.pair st = ⟨some th, some qu, true, false⟩) :
    m.quotaFlag (detectReportingTriggers st due) = false ∧
      (m.thresholdFlag (detectReportingTriggers st due) = true ↔
        st.thresholdReported = false ∧ th ≤ m.used st) ∧
      (st.thresholdReported = false → th ≤ m.used st →
        SendsReport features st due m.thresholdFlag) := by
  have hq : m.quotaFlag (detectReportingTriggers st due) = false := by
    simp [quotaFlag_detect, hp, evalPairThresholdQuota]
  have ht : m.thresholdFlag (detectReportingTriggers st due) = true ↔
      st.thresholdReported = false ∧ th ≤ m.used st := by
    simp [thresholdFlag_detect, hp, evalPairThresholdQuota]
  exact ⟨hq, ht, fun h1 h2 =>
    sendsReport_of_detected features st due _ hn (thresholdFlag_none m) (ht.2 ⟨h1, h2⟩)⟩

/-- When the quota is then reached, forwarding stops, or only limited traffic is forwarded as
the operator policy allows, without a new report of that measurement (the threshold, applied
again, not being reached). -/
@[req "REQ-29244-5.2.2.2.1-022"]
theorem quota_after_threshold_silent (policy : LimitedTrafficPolicy) (features : UrrFeatures)
    (st : UrrState) (m : Measure) (th qu : Nat) (due : Bool) (appId sdfFilter : Option String)
    (hp : m.pair st = ⟨some th, some qu, true, false⟩)
    (hr : qu ≤ m.used st) (hth : m.used st < th) :
    userPlaneHandling policy features st appId sdfFilter =
        applyLimitedTrafficPolicy policy appId sdfFilter
          (packetActionAtZeroQuota features st.rule appId sdfFilter) ∧
      m.thresholdFlag (detectReportingTriggers st due) = false ∧
      m.quotaFlag (detectReportingTriggers st due) = false := by
  refine ⟨by rw [userPlaneHandling,
    userPlaneAction_of_quota features st m qu appId sdfFilter (by rw [hp]) hr], ?_, ?_⟩
  · have : ¬ th ≤ m.used st := by omega
    simp [thresholdFlag_detect, hp, evalPairThresholdQuota, this]
  · simp [quotaFlag_detect, hp, evalPairThresholdQuota]

/-- With both triggers set, a report is sent at the threshold and another one at the quota. -/
@[req "REQ-29244-5.2.2.2.1-023"]
theorem both_triggers_report_twice (features : UrrFeatures) (st : UrrState) (m : Measure)
    (th qu : Nat) (hn : canGenerateTriggeredReport features st = true)
    (hp : m.pair st = ⟨some th, some qu, true, true⟩) :
    (st.thresholdReported = false → th ≤ m.used st →
        SendsReport features st false m.thresholdFlag) ∧
      (qu ≤ m.used st → SendsReport features st false m.quotaFlag) := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_⟩
  · refine sendsReport_of_detected features st false _ hn (thresholdFlag_none m) ?_
    simp [thresholdFlag_detect, hp, evalPairThresholdQuota, h1, h2]
  · refine sendsReport_of_detected features st false _ hn (quotaFlag_none m) ?_
    simp [quotaFlag_detect, hp, evalPairThresholdQuota, h]

/-- The Dropped DL Traffic Threshold makes the UP function report when the dropped downlink
traffic reaches it. -/
@[req "REQ-29244-5.2.2.2.1-006"]
theorem dropped_threshold_reports (features : UrrFeatures) (st : UrrState) (th : Nat)
    (hn : canGenerateTriggeredReport features st = true)
    (ht : st.rule.volume.droppedDlThreshold = some th) (htr : st.rule.triggers.droth = true)
    (hr : th ≤ st.counts.droppedDl) :
    SendsReport features st false (·.droth) := by
  refine sendsReport_of_detected features st false _ hn rfl ?_
  simp [detectReportingTriggers, droppedDlThresholdReached, ht, htr, hr]

/-! ## Periodic, inactivity and limited reporting (5.2.2.2.1) -/

/-- When the Measurement Period is over, a periodic report is sent and the next period
starts. -/
@[req "REQ-29244-5.2.2.2.1-034"]
theorem measurement_period_reports (features : UrrFeatures) (st : UrrState)
    (elapsed period : Nat) (hn : canGenerateTriggeredReport features st = true)
    (hp : st.rule.common.measurementPeriod = some period) (hpos : 0 < period)
    (ht : st.rule.triggers.perio = true) (hdue : period ≤ st.elapsedPeriod + elapsed) :
    (checkMeasurementPeriod st elapsed).2 = true ∧
      (checkMeasurementPeriod st elapsed).1.elapsedPeriod = 0 ∧
      SendsReport features (checkMeasurementPeriod st elapsed).1
        (checkMeasurementPeriod st elapsed).2 (·.perio) := by
  have e : checkMeasurementPeriod st elapsed = ({ st with elapsedPeriod := 0 }, true) := by
    simp [checkMeasurementPeriod, hp, ht, hpos, hdue]
  rw [e]
  refine ⟨rfl, rfl, sendsReport_of_detected features _ true _ hn rfl ?_⟩
  simp [detectReportingTriggers, ht]

/-- When no packet has been received for the User Plane Inactivity Timer, a report is sent. -/
@[req "REQ-29244-5.2.2.2.1-035"]
theorem inactivity_timer_reports (features : UrrFeatures) (st : UrrState)
    (elapsed timer : Nat) (hn : canGenerateTriggeredReport features st = true)
    (ha : st.inactive = false) (hp : st.rule.common.userPlaneInactivityTimer = some timer)
    (ht : st.rule.triggers.upint = true) (hidle : timer ≤ st.idleTime + elapsed) :
    SendsReport features (updateTimeActivity st elapsed false) false (·.upint) := by
  have keep : (updateTimeActivity st elapsed false).idleTime = st.idleTime + elapsed ∧
      (updateTimeActivity st elapsed false).rule = st.rule ∧
      (updateTimeActivity st elapsed false).reportsSent = st.reportsSent ∧
      (updateTimeActivity st elapsed false).activeNumberOfReports =
        st.activeNumberOfReports := by
    simp only [updateTimeActivity, ha]
    repeat' split
    all_goals simp_all
  obtain ⟨hi, hrule, hsent, hlim⟩ := keep
  refine sendsReport_of_detected features _ false _ ?_ rfl ?_
  · simpa only [canGenerateTriggeredReport, hsent, hlim] using hn
  · simp [detectReportingTriggers, checkUpInactivityTimer, hi, hrule, hp, ht, hidle]

/-- With the `VTIME` feature, a report is sent once the Quota Validity Time is over. -/
@[req "REQ-29244-5.2.2.2.1-055"]
def reportOnQuotaValidity (features : UrrFeatures) (st : UrrState) (elapsed : Nat) :
    Option UpReport × UrrState :=
  let c := checkQuotaValidityExpiry features st elapsed
  if c.2 && canGenerateTriggeredReport features st then
    let r := generateReport features c.1 { quvti := true }
    (some { usageReports := [r.1] }, r.2)
  else (none, c.1)

/-! ## Credit pooling (5.2.2.2.2) -/

/-- For EPC, with the Credit Pool feature and a credit pool instructed for the Gy session
(`G-S-U-Pool-Reference`), the CP function creates the URR of the pool, whose threshold or
quota is the weighted sum of RFC 4006, and links the sharing URRs to it. It may set the
reporting triggers for the thresholds and quotas. -/
@[req "REQ-29244-5.2.2.2.2-001" "REQ-29244-5.2.2.2.2-003" "REQ-29244-5.2.2.2.2-004"
  "REQ-29244-5.2.2.2.2-006"]
def cpHandleCreditPool (rat : Forwarding.RatKind) (features : UrrFeatures) (gyPoolReference : Option Nat)
    (poolUrrId : RuleId) (method : MeasurementMethod)
    (entries : List AggregatedUrrEntry) (members : List UrrRule)
    (volumeThresholdTrigger timeThresholdTrigger volumeQuotaTrigger timeQuotaTrigger : Bool :=
      false) : Option (UrrRule × List UrrRule) :=
  if rat == .epc && features.creditPool && gyPoolReference.isSome then
    some (createCreditPoolUrr poolUrrId method
      { volth := volumeThresholdTrigger, timth := timeThresholdTrigger,
        volqu := volumeQuotaTrigger, timqu := timeQuotaTrigger } entries members)
  else none

/-- The UP function counts the usage of the Aggregated URRs for a credit pool: it reports the
pool when the usage exceeds its threshold, or without threshold its quota, and stops all the
Aggregated URRs when the usage exceeds the quota. -/
def applyCreditPool (features : UrrFeatures) (pool : UrrState) (members : List UrrState)
    (useDuration : Bool := false) : Option UpReport × UrrState × List UrrState :=
  let ev := evalCreditPool pool.rule members useDuration
  let stopped := members.map fun m =>
    if ev.stopForwardingUrrs.contains m.rule.urrId then { m with quotaExhausted := true } else m
  if ev.generateReport && canGenerateTriggeredReport features pool then
    let th := if useDuration then pool.rule.time.threshold else pool.rule.volume.threshold
    let trig : UsageReportTrigger :=
      { volth := th.isSome && !useDuration, timth := th.isSome && useDuration,
        volqu := th.isNone && !useDuration, timqu := th.isNone && useDuration }
    let counts :=
      if useDuration then { pool.counts with duration := ev.aggregatedUsage }
      else { pool.counts with
              volumeAfterQos := { pool.counts.volumeAfterQos with total := ev.aggregatedUsage } }
    let r := generateReport features { pool with counts := counts } trig
    (some { usageReports := [r.1] }, r.2, stopped)
  else (none, pool, stopped)

/-- A credit pool reports when the counted usage exceeds the threshold, or without threshold
the quota, and above the quota the packets of every Aggregated URR are handled as for an
exhausted quota. -/
@[req "REQ-29244-5.2.2.3.2-002"]
theorem credit_pool_reports_and_stops (features : UrrFeatures) (pool : UrrState)
    (members : List UrrState) (hn : canGenerateTriggeredReport features pool = true) :
    let used := calcCreditPoolUsage pool.rule.aggregatedUrrs members false
    (∀ t, pool.rule.volume.threshold = some t → used > t →
      (applyCreditPool features pool members).1.isSome = true) ∧
    (∀ q, pool.rule.volume.quota = some q → used > q →
      (pool.rule.volume.threshold = none →
        (applyCreditPool features pool members).1.isSome = true) ∧
      ∀ m ∈ (applyCreditPool features pool members).2.2,
        m.rule.urrId ∈ pool.rule.aggregatedUrrs.map (·.urrId) →
        ∀ appId sdf, userPlaneAction features m appId sdf =
          packetActionAtZeroQuota features m.rule appId sdf) := by
  intro used
  refine ⟨fun t ht hu => ?_, fun q hq hu => ⟨fun ht => ?_, fun m hm hid appId sdf => ?_⟩⟩
  · have : (evalCreditPool pool.rule members false).generateReport = true := by
      simp [evalCreditPool, ht]; exact hu
    simp [applyCreditPool, this, hn]
  · have : (evalCreditPool pool.rule members false).generateReport = true := by
      simp [evalCreditPool, ht, hq]; exact hu
    simp [applyCreditPool, this, hn]
  · have hs : (evalCreditPool pool.rule members false).stopForwardingUrrs =
        pool.rule.aggregatedUrrs.map (·.urrId) := by
      have : (q < calcCreditPoolUsage pool.rule.aggregatedUrrs members false) := hu
      simp [evalCreditPool, hq, this]
    have hm' : m ∈ members.map (fun m =>
        if (evalCreditPool pool.rule members false).stopForwardingUrrs.contains m.rule.urrId
        then { m with quotaExhausted := true } else m) := by
      unfold applyCreditPool at hm
      simp only at hm
      split at hm <;> exact hm
    rw [hs] at hm'
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hm'
    by_cases h : (pool.rule.aggregatedUrrs.map (·.urrId)).contains m0.rule.urrId = true
    · rw [ite_eq_left h]; simp [userPlaneAction]
    · rw [ite_eq_right h] at hid
      exact absurd (List.contains_iff_mem.mpr hid) h

/-- Above the quota of a credit pool, the packets of every Aggregated URR stop being forwarded,
or only limited traffic is forwarded as the operator policy allows; without threshold the usage
is also reported. -/
@[req "REQ-29244-5.2.2.3.2-003"]
theorem credit_pool_quota_stops_or_limits (policy : LimitedTrafficPolicy)
    (features : UrrFeatures) (pool : UrrState) (members : List UrrState) (q : Nat)
    (hn : canGenerateTriggeredReport features pool = true)
    (hq : pool.rule.volume.quota = some q)
    (hu : q < calcCreditPoolUsage pool.rule.aggregatedUrrs members false) :
    (pool.rule.volume.threshold = none →
      (applyCreditPool features pool members).1.isSome = true) ∧
    ∀ m ∈ (applyCreditPool features pool members).2.2,
      m.rule.urrId ∈ pool.rule.aggregatedUrrs.map (·.urrId) →
      ∀ appId sdf, userPlaneHandling policy features m appId sdf =
        applyLimitedTrafficPolicy policy appId sdf
          (packetActionAtZeroQuota features m.rule appId sdf) := by
  obtain ⟨hrep, hstop⟩ := (credit_pool_reports_and_stops features pool members hn).2 q hq hu
  exact ⟨hrep, fun m hm hid appId sdf => by rw [userPlaneHandling, hstop m hm hid appId sdf]⟩

/-! ## Quotas received from the CP function (5.2.2.3.1) -/

/-- The UP function takes new quotas of a URR. When one is zero, it handles packets as for an
exhausted quota (exempted traffic keeps the FAR of the PDR, otherwise the FAR ID for Quota
Action applies or forwarding stops) and reports the usage since the last report, if any. -/
@[req "REQ-29244-5.2.2.3.1-013" "REQ-29244-5.2.2.3.1-015"]
def receiveQuota (features : UrrFeatures) (st : UrrState)
    (volumeQuota timeQuota eventQuota : Option Nat)
    (appId sdfFilter : Option String) :
    PacketDecision × Option UrrUsageReport × UrrState :=
  let st' := applyNewThresholdQuota st none volumeQuota none timeQuota none eventQuota
  if volumeQuota == some 0 || timeQuota == some 0 || eventQuota == some 0 then
    handleZeroQuota features st' appId sdfFilter
  else (userPlaneAction features st' appId sdfFilter, none, st')

/-- With the Envelope Closure trigger set, the UP function reports the time and volume of the
Measurement Method when the Inactivity Detection Time expires, when the first Base Time
Interval of CTP sees no usage, or at the end of each Base Time Interval of DTP. -/
@[req "REQ-29244-5.2.2.3.1-043"]
def reportOnEnvelopeClosure (features : UrrFeatures) (st : UrrState)
    (idtExpired ctpEmptyBti dtpBtiEnd : Bool) : Option UpReport × UrrState :=
  if checkEnvelopeClosure st idtExpired ctpEmptyBti dtpBtiEnd &&
      canGenerateTriggeredReport features st then
    let r := generateReport features st { envcl := true }
    (some { usageReports := [r.1] }, r.2)
  else (none, st)

/-- An End Marker from the old I-UPF is discarded, and the SMF is told by a Session Report
Request whose Usage Report has the EMRRE trigger. The first component says that the packet
was discarded. -/
@[req "REQ-29244-5.2.2.5-006"]
def reportEndMarker (features : UrrFeatures) (st : UrrState) (obs : PacketObservation) :
    Bool × Option UpReport × UrrState :=
  let r := handleEndMarkerReception features st obs
  if canGenerateTriggeredReport features st then
    (r.packetDiscarded, r.report.map fun rep => { usageReports := [rep] }, r.state)
  else (r.packetDiscarded, none, if r.packetDiscarded then st else r.state)

/-- With the `NORP` feature, a URR provisioned with a Number of Reports generates no report
for its Reporting Triggers (thresholds and periods, Envelope Closure, Quota Validity Time, End
Marker reception) once that many have been sent. -/
@[req "REQ-29244-5.2.2.2.1-045" "REQ-29244-5.2.2.3.1-045"]
theorem number_of_reports_limits (features : UrrFeatures) (st : UrrState) (due : Bool)
    (idt ctp dtp : Bool) (elapsed : Nat) (obs : PacketObservation)
    (n : Nat) (hf : features.norp = true) (hl : st.activeNumberOfReports = some n)
    (h : n ≤ st.reportsSent) :
    (reportOnTrigger features st due).1 = none ∧
    (reportOnEnvelopeClosure features st idt ctp dtp).1 = none ∧
    (reportOnQuotaValidity features st elapsed).1 = none ∧
    (reportEndMarker features st obs).2.1 = none := by
  have : canGenerateTriggeredReport features st = false := by
    simp [canGenerateTriggeredReport, hf, hl, show ¬ st.reportsSent < n by omega]
  simp [reportOnTrigger, reportOnEnvelopeClosure, reportOnQuotaValidity, reportEndMarker, this]

/-! ## Linked usage reporting (5.2.2.4) -/

/-- The URRs of the list and, step by step, those that link to one already in it. -/
def linkedClosure (urrs : List UrrState) : Nat → List RuleId → List RuleId
  | 0, ids => ids
  | n + 1, ids =>
    linkedClosure urrs n
      (ids ++ (ids.flatMap (findLinkedDependents urrs)).filter (fun i => !ids.contains i))

theorem mem_linkedClosure (urrs : List UrrState) (i : RuleId) :
    ∀ (n : Nat) (ids : List RuleId), i ∈ ids → i ∈ linkedClosure urrs n ids
  | 0, _, h => h
  | n + 1, _, h => mem_linkedClosure urrs i n _ (List.mem_append_left _ h)

/-- The UP function reports the URR `target` for whatever condition `report` stands for and,
when that gives a Usage Report, adds one with the trigger Linked Usage Reporting for each URR
linked to it, directly or through another linked URR. -/
def reportWithLinked (features : UrrFeatures) (urrs : List UrrState) (target : RuleId)
    (report : UrrState → Option UpReport × UrrState) : Option UpReport × List UrrState :=
  match urrs.find? (·.rule.urrId == target) with
  | none => (none, urrs)
  | some st =>
    match report st with
    | (none, st') => (none, urrs.map fun x => if x.rule.urrId == target then st' else x)
    | (some m, st') =>
      let linked := linkedClosure urrs urrs.length [target]
      let rs := urrs.map fun x =>
        if x.rule.urrId == target then ([], st')
        else if linked.contains x.rule.urrId && canGenerateTriggeredReport features x then
          let r := generateReport features x { liusa := true }
          ([r.1], r.2)
        else ([], x)
      (some { m with usageReports := m.usageReports ++ rs.flatMap (·.1) }, rs.map (·.2))

/-- A URR X provisioned with the trigger `LIUSA` and the Linked URR ID of a URR Y gets a Usage
Report with its accumulated usage and that trigger whenever a report is generated for Y,
whatever condition triggered it. -/
@[req "REQ-29244-5.2.2.4-001" "REQ-29244-5.2.2.4-004"]
theorem linked_report_follows (features : UrrFeatures) (urrs : List UrrState) (target : RuleId)
    (report : UrrState → Option UpReport × UrrState) (st st' x : UrrState) (m : UpReport)
    (hf : urrs.find? (·.rule.urrId == target) = some st) (hr : report st = (some m, st'))
    (hx : x ∈ urrs) (hne : x.rule.urrId ≠ target) (hl : x.rule.triggers.liusa = true)
    (ht : target ∈ x.rule.linkedUrrIds) (hn : canGenerateTriggeredReport features x = true) :
    ∃ m', (reportWithLinked features urrs target report).1 = some m' ∧
      (generateReport features x { liusa := true }).1 ∈ m'.usageReports := by
  have hdep : x.rule.urrId ∈ findLinkedDependents urrs target := by
    simp only [findLinkedDependents, List.mem_map, List.mem_filter]
    exact ⟨x, ⟨hx, by simp [hl, ht]⟩, rfl⟩
  have hlinked : x.rule.urrId ∈ linkedClosure urrs urrs.length [target] := by
    cases hu : urrs with
    | nil => simp [hu] at hx
    | cons y ys =>
      rw [← hu]
      have hlen : urrs.length = ys.length + 1 := by simp [hu]
      rw [hlen, linkedClosure]
      refine mem_linkedClosure urrs _ _ _ (List.mem_append_right _ ?_)
      simp [hdep, hne]
  simp only [reportWithLinked, hf, hr]
  refine ⟨_, rfl, ?_⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ?_)
  refine ⟨_, List.mem_map_of_mem hx, ?_⟩
  simp [hne, hlinked, hn]

/-- When the packet just handled is the first one notified for its FAR (EPC) or for its QoS
flow and FAR (5GC), the Session Report Request carries a Downlink Data Report naming the PDR. -/
def downlinkDataReport (result : Forwarding.PacketHandlingResult) : Option UpReport :=
  match result.farOutput with
  | some out =>
    if out.notifications.contains .firstDlBuffered then
      some { downlinkDataPdrs := result.matchedPdr.toList }
    else none
  | none => none

/-- A UP function instructed to buffer and notify handles a downlink packet and, when it is
the first one notified for its FAR (EPC) or QoS flow and FAR (5GC), sends the Session Report
Request with the Downlink Data Report naming the PDR. -/
@[req "REQ-29244-5.2.3.1-020"]
def notifyDownlinkData (caps : Forwarding.UpForwardingFeatures)
    (s : Forwarding.ForwardingSession) (pkt : Forwarding.UserPacket) : Option UpReport :=
  downlinkDataReport (Forwarding.handlePacketInSession caps s pkt)

/-! ## Session Modification (5.2.2.2.1, 5.2.2.3.1) -/

/-- The parts of an Update URR IE modelled here. -/
structure UrrUpdate where
  urrId : RuleId
  /-- Reporting Triggers IE: the complete new list. -/
  reportingTriggers : Option ReportingTriggers := none
  volumeThreshold : Option Nat := none
  timeThreshold : Option Nat := none
  /-- `CIAM` flag of the Measurement Information IE. -/
  ciam : Bool := false
  /-- `INAM` flag of the Measurement Information IE. -/
  inactiveMeasurement : Option Bool := none
  numberOfReports : NumberOfReportsUpdate := .unchanged
  deriving DecidableEq, Repr

/-- The usage related content of a PFCP Session Modification Request. -/
structure UsageModification where
  updates : List UrrUpdate := []
  removeUrrs : List RuleId := []
  removePdrs : List RuleId := []
  /-- Query URR IEs. -/
  queried : List RuleId := []
  /-- Query URR Reference IE. -/
  queryRef : Option Nat := none
  deriving DecidableEq, Repr

/-- The UP function applies one Update URR IE. -/
def applyUrrUpdate (features : UrrFeatures) (st : UrrState) (u : UrrUpdate) : UrrState :=
  let st1 := match u.reportingTriggers with
    | some t => updateReportingTriggers st t
    | none => st
  let st2 := match u.inactiveMeasurement with
    | some inam =>
      if features.nspoc && st1.rule.info.aspoc then applyCiamFlag features st1 u.ciam inam
      else if inam then (setInactiveMeasurement st1 true).2
      else resumeFromInam st1 u.numberOfReports
    | none => st1
  let st3 := updateNumberOfReports (resumeAfterNorp st2 u.numberOfReports) u.numberOfReports
  { st3 with
    rule := { st3.rule with
      volume := { st3.rule.volume with
        threshold := u.volumeThreshold.or st3.rule.volume.threshold }
      time := { st3.rule.time with
        threshold := u.timeThreshold.or st3.rule.time.threshold } }
    activeVolumeThreshold := u.volumeThreshold.or st3.activeVolumeThreshold
    activeTimeThreshold := u.timeThreshold.or st3.activeTimeThreshold }

/-- The URRs after the removal of one PDR, with the reports of the URRs for which it was the
last PDR. -/
def removePdrFromAll (features : UrrFeatures) (urrs : List UrrState) (pdr : RuleId) :
    List UrrUsageReport × List UrrState :=
  let rs := urrs.map fun st =>
    if st.associatedPdrs.contains pdr then removePdr features st pdr else (none, st)
  (rs.filterMap (·.1), rs.map (·.2))

/-- The UP function handles the usage part of a Session Modification Request. Queried URRs
are reported first, with their definition before any update. A removed URR, or one that loses
its last PDR, stops measuring and its non-null measurements are reported in the response.
The updates are applied last, so a threshold received in the request replaces the one adjusted
by the query. -/
@[req "REQ-29244-5.2.2.3.1-027" "REQ-29244-5.2.2.3.1-031" "REQ-29244-5.2.2.3.1-033"
  "REQ-29244-5.2.2.3.1-035"]
def handleUsageModification (features : UrrFeatures) (urrs : List UrrState)
    (m : UsageModification) : List UrrUsageReport × List UrrState :=
  let q := queryUrrs features urrs m.queried m.queryRef
  let removed := q.2.filter fun st => m.removeUrrs.contains st.rule.urrId
  let kept := q.2.filter fun st => !m.removeUrrs.contains st.rule.urrId
  let p := m.removePdrs.foldl
    (fun acc pdr =>
      let r := removePdrFromAll features acc.2 pdr
      (acc.1 ++ r.1, r.2))
    (([] : List UrrUsageReport), kept)
  let updated := p.2.map fun st =>
    (m.updates.filter (·.urrId == st.rule.urrId)).foldl (applyUrrUpdate features) st
  (q.1 ++ removed.filterMap (fun st => (removeUrr features st).1) ++ p.1, updated)

/-! ## What the CP function sends (5.2.2.2.1, 5.2.2.5) -/

/-- To add or remove reporting triggers, the CP function provides the new complete list in the
Reporting Triggers IE of a Session Modification Request. -/
@[req "REQ-29244-5.2.2.2.1-002"]
def cpChangeTriggers (urrId : RuleId) (provisioned : ReportingTriggers)
    (change : ReportingTriggers → ReportingTriggers) : UsageModification :=
  { updates := [{ urrId := urrId, reportingTriggers := some (change provisioned) }] }

/-- To lift the limit on the number of reports of a URR, the CP function sends the Number of
Reports IE with a null length in an Update URR. -/
@[req "REQ-29244-5.2.2.2.1-052"]
def cpUnlimitReports (urrId : RuleId) : UsageModification :=
  { updates := [{ urrId := urrId, numberOfReports := .nullLength }] }

/-- For a URR with `ASPOC`, an Update URR with `CIAM` stops or resumes the measurement as
`INAM` says. -/
@[req "REQ-29244-8.2.68-010"]
theorem update_ciam_follows_inam (features : UrrFeatures) (st : UrrState) (u : UrrUpdate)
    (inam : Bool) (hf : features.nspoc = true) (ha : st.rule.info.aspoc = true)
    (hc : u.ciam = true) (hi : u.inactiveMeasurement = some inam) :
    (applyUrrUpdate features st u).inactive = inam := by
  cases ht : u.reportingTriggers <;> cases inam <;> cases hn : u.numberOfReports <;>
    simp [applyUrrUpdate, applyCiamFlag, updateReportingTriggers, resumeAfterNorp,
      updateNumberOfReports, ht, hi, hc, ha, hf, hn]

/-- For a URR with `ASPOC`, the `INAM` flag of an Update URR without `CIAM` is ignored. -/
@[req "REQ-29244-8.2.68-011"]
theorem update_without_ciam_ignores_inam (features : UrrFeatures) (st : UrrState)
    (u : UrrUpdate) (hf : features.nspoc = true) (ha : st.rule.info.aspoc = true)
    (hc : u.ciam = false) :
    applyUrrUpdate features st u =
      applyUrrUpdate features st { u with inactiveMeasurement := none } := by
  cases ht : u.reportingTriggers <;> cases hi : u.inactiveMeasurement <;>
    simp [applyUrrUpdate, applyCiamFlag, updateReportingTriggers, ht, hi, hc, ha, hf]

/-- The `CIAM` flag changes nothing for a URR without `ASPOC`. -/
@[req "REQ-29244-8.2.68-012"]
theorem update_ciam_ignored_without_aspoc (features : UrrFeatures) (st : UrrState)
    (u : UrrUpdate) (ciam : Bool) (ha : st.rule.info.aspoc = false) :
    applyUrrUpdate features st { u with ciam := ciam } = applyUrrUpdate features st u := by
  cases ht : u.reportingTriggers <;> cases hi : u.inactiveMeasurement <;>
    simp [applyUrrUpdate, updateReportingTriggers, ht, hi, ha]

/-- The CP function may resume a URR that was deactivated with `INAM` set to 1
(`deactivatedByInam`) by setting `INAM` to 0 in an Update URR, with or without the Number of
Reports IE. -/
@[req "REQ-29244-5.2.2.2.1-047"]
def cpResumeInactiveUrr (urrId : RuleId) (deactivatedByInam : Bool)
    (numberOfReports : NumberOfReportsUpdate := .unchanged) : Option UsageModification :=
  if deactivatedByInam then
    some { updates := [{ urrId := urrId, inactiveMeasurement := some false,
                         numberOfReports := numberOfReports }] }
  else none

/-- A URR with `ASPOC` stopped by the `SUMPC` flag is resumed by `CIAM` set to 1 and `INAM`
set to 0 in an Update URR. -/
@[req "REQ-29244-5.2.2.2.1-050"]
def cpResumeAfterPause (urrId : RuleId) (aspoc stoppedBySumpc : Bool) :
    Option UsageModification :=
  if aspoc && stoppedBySumpc then
    some { updates := [{ urrId := urrId, ciam := true, inactiveMeasurement := some false }] }
  else none

/-- The FARs updated by a Session Modification Request. -/
structure ForwardModification where
  updateFars : List SimpleFar
  deriving DecidableEq, Repr

/-- The SMF starts the delivery of the buffered downlink data identified by the given FARs by
sending a Session Modification Request that changes their Apply Action from `BUFF` to `FORW`. -/
@[req "REQ-29244-5.2.2.5-007"]
def cpForwardBuffered (fars : List SimpleFar) (bufferedFarIds : List RuleId) :
    ForwardModification :=
  ⟨(fars.filter fun f => bufferedFarIds.contains f.farId && f.applyAction == .buff).map
    fun f => { f with applyAction := .forw }⟩

end FiveGLean.TS29244.UsageProc
