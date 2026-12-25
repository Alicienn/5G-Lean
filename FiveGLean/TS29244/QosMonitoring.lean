/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 clause 5.39: per QoS flow QoS monitoring

The generic SRR based procedure, the measured parameters and result reporting.
-/

namespace FiveGLean.TS29244.QosMonitoring

/-- Monitored parameters. -/
inductive Parameter where
  | delayUl
  | delayDl
  | delayRt
  | congestionUl
  | congestionDl
  | dataRateUl
  | dataRateDl
  | bitrateUl
  | bitrateDl
  deriving DecidableEq, Repr

/-- Parameters measured by the UPF. -/
def isDelay : Parameter → Bool
  | .delayUl | .delayDl | .delayRt => true
  | _ => false

/-- Reporting frequency. -/
inductive Frequency where
  | eventTriggered
  | periodic
  deriving DecidableEq, Repr

/-- The Direct Reporting Information. -/
structure Direct where
  uri : String
  correlationId : Option Nat
  duplicate : Bool
  deriving DecidableEq, Repr

/-- The QoS Monitoring per QoS flow Control Information. -/
structure Control where
  qfis : List Nat
  requested : List Parameter
  frequency : Frequency
  thresholds : List (Parameter × Nat)
  minimumWait : Option Nat
  period : Option Nat
  remainingData : Bool := false
  /-- Reporting Suggestion Info: whether the report may be delayed, and until when. -/
  delayTolerant : Bool := false
  reportingTime : Option Nat := none
  deriving DecidableEq, Repr

/-- A delay tolerant report has a last valid reporting time. -/
def Control.suggestionValid (c : Control) : Bool :=
  !c.delayTolerant || c.reportingTime.isSome

/-- Event triggered needs a waiting time and a threshold per parameter, except for the
available bitrate whose thresholds are given to the NG-RAN only; periodic needs a period. -/
def Control.valid (c : Control) : Bool :=
  !c.qfis.isEmpty && !c.requested.isEmpty && c.suggestionValid &&
    match c.frequency with
    | .eventTriggered => c.minimumWait.isSome &&
        c.requested.all fun p =>
          p == .bitrateUl || p == .bitrateDl || c.thresholds.any (·.1 == p)
    | .periodic => c.period.isSome

/-- The reporting frequency, with what each one needs. -/
inductive ReportingChoice where
  | eventTriggered (minimumWait : Nat)
  | periodic (period : Nat)
  deriving DecidableEq, Repr

/-- The Report urgency: a delay tolerant report has a last valid reporting time. -/
inductive Urgency where
  | immediate
  | delayTolerant (lastTime : Nat)
  deriving DecidableEq, Repr

/-- The control information that the SMF provisions. With event triggered reporting it has a
threshold for each parameter (the available bitrate excepted) and a Minimum Wait Time, with
periodic reporting a Measurement Period, and with a delay tolerant urgency the reporting time. -/
@[req "REQ-29244-5.39.2-007" "REQ-29244-5.39.2-023" "REQ-29244-5.39.2-024" "REQ-29244-5.39.2-013"]
def Control.provision (qfis : List Nat) (requested : List Parameter) (threshold : Parameter → Nat)
    (reporting : ReportingChoice) (urgency : Urgency) : Control :=
  { qfis := qfis
    requested := requested
    frequency := match reporting with
      | .eventTriggered _ => .eventTriggered
      | .periodic _ => .periodic
    thresholds := match reporting with
      | .eventTriggered _ =>
        (requested.filter fun p => p != .bitrateUl && p != .bitrateDl).map fun p => (p, threshold p)
      | .periodic _ => []
    minimumWait := match reporting with
      | .eventTriggered w => some w
      | .periodic _ => none
    period := match reporting with
      | .periodic p => some p
      | .eventTriggered _ => none
    delayTolerant := match urgency with
      | .delayTolerant _ => true
      | .immediate => false
    reportingTime := match urgency with
      | .delayTolerant t => some t
      | .immediate => none }

/-- A Session Reporting Rule. -/
structure Srr where
  id : Nat
  controls : List Control
  direct : Option Direct
  requester : Nat
  deriving Repr

/-- Requests of different consumers go into separate SRRs. -/
def srrsSeparate (l : List Srr) : Bool := decide (l.map (·.requester)).Nodup

/-- Reports go to the consumer and, with DUPL or without direct information, to
the SMF. -/
@[req "REQ-29244-5.39.2-017" "REQ-29244-5.33.5-001"]
def destinations : Option Direct → Bool × Bool
  | none => (false, true)
  | some d => (true, d.duplicate)

theorem destinations_some_target (d : Option Direct) : (destinations d).1 || (destinations d).2 := by
  cases d <;> simp [destinations]

/-- Where the events go: to the SMF without Direct Reporting Information, else to the
notification URI that it gives, and with DUPL to the SMF too. -/
@[req "REQ-29244-5.39.4-006"]
def eventTargets : Option Direct → Option String × Bool
  | none => (none, true)
  | some d => (some d.uri, d.duplicate)

/-- What the UPF still sends, when the session is released, of the data not yet reported. -/
def Control.onRelease (c : Control) (unreported : Option Nat) : Option Nat :=
  if c.remainingData then unreported else none

/-- Held back during the Minimum Wait Time: the most recent result is sent when
it ends. -/
structure Wait where
  until_ : Nat := 0
  pending : Option Nat := none
  deriving DecidableEq, Repr

/-- Report a result that reaches the threshold, unless within the wait. -/
@[req "REQ-29244-5.39.2-008" "REQ-29244-5.39.2-009" "REQ-29244-5.39.2-011" "REQ-29244-5.39.3.3-008"]
def onResult (now wait threshold : Nat) (w : Wait) (v : Nat) : Wait × Option Nat :=
  if v < threshold then (w, none)
  else if w.until_ ≤ now then (⟨now + wait, none⟩, some v)
  else ({ w with pending := some v }, none)

/-- At the end of the wait the latest result is sent. -/
@[req "REQ-29244-5.39.2-010"]
def onWaitEnd (now wait : Nat) (w : Wait) : Wait × Option Nat :=
  match w.pending with
  | some v => if w.until_ ≤ now then (⟨now + wait, none⟩, some v) else (w, none)
  | none => (w, none)

theorem onResult_waits (now wt th v : Nat) (w : Wait) (h : now < w.until_) :
    (onResult now wt th w v).2 = none := by
  unfold onResult
  split
  · rfl
  · simp [Nat.not_le.2 h]

/-- After a report, the next one is not sent before the Minimum Wait Time that the SMF
indicated is over. -/
@[req "REQ-29244-5.24.4.3-003"]
theorem onResult_next_after_wait (now later wait threshold v v' : Nat) (w : Wait)
    (sent : (onResult now wait threshold w v).2 = some v) (early : later < now + wait) :
    (onResult later wait threshold (onResult now wait threshold w v).1 v').2 = none := by
  have hw : (onResult now wait threshold w v).1.until_ = now + wait := by
    by_cases low : v < threshold
    · simp [onResult, low] at sent
    · by_cases over : w.until_ ≤ now
      · simp [onResult, low, over]
      · simp [onResult, low, over] at sent
  exact onResult_waits _ _ _ _ _ (hw ▸ early)

/-- Several reports of one session may be concatenated in one message. -/
@[req "REQ-29244-5.39.4-003"]
def concatenate (reports : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  if reports.isEmpty then [] else [reports]

/-- The SRRs of the UPF by id. -/
abbrev Srrs := List Srr

/-- Update replaces an SRR's controls; removal or an update without the former
control stops the monitoring. -/
@[req "REQ-29244-5.39.2-021" "REQ-29244-5.39.2-022"]
def update (s : Srrs) (id : Nat) : Option (List Control) → Srrs
  | none => s.filter (·.id != id)
  | some cs => s.map fun r => if r.id == id then { r with controls := cs } else r

/-- The UPF keeps applying the SRRs until instructed otherwise. -/
def monitored (s : Srrs) : List Nat := s.flatMap fun r => r.controls.flatMap (·.qfis)

theorem remove_stops (s : Srrs) (i : Nat) : ∀ r ∈ update s i none, r.id ≠ i := by
  intro r hr
  simp [update] at hr
  exact hr.2

/-- The complete list that the SMF sends: every control of the earlier list, those of the QoS
flow with the parameters now asked for. -/
def completeList (current : List Control) (qfi : Nat) (requested : List Parameter) :
    List Control :=
  current.map fun c => if c.qfis.contains qfi then { c with requested := requested } else c

/-- Changing the parameters of an on-going monitoring: the SMF sends the complete list in an
Update SRR and the UPF replaces the earlier list by it. -/
@[req "REQ-29244-5.39.2-019"]
def modifyMonitoring (s : Srrs) (id qfi : Nat) (requested : List Parameter) : Srrs :=
  match s.find? (·.id == id) with
  | some r => update s id (some (completeList r.controls qfi requested))
  | none => s

/-- What the UPF measures on a QoS flow: the parameters of the instructions that it holds. -/
@[req "REQ-29244-5.39.2-020"]
def measuredParameters (s : Srrs) (qfi : Nat) : List Parameter :=
  s.flatMap fun r => (r.controls.filter (·.qfis.contains qfi)).flatMap (·.requested)

/-- When the N4 session is released, the UPF reports the results not yet reported of the controls
whose Remaining Data Reporting Indication asks for it, or all of them by local configuration. -/
@[req "REQ-29244-5.39.4-008"]
def releaseSession (monitored : List (Control × List Nat)) (localConfiguration : Bool) :
    List (Control × List Nat) × List Nat :=
  ([], (monitored.filter fun m => m.1.remainingData || localConfiguration).flatMap (·.2))

/-- Direct event reporting uses the UPF Event Exposure service. -/
def directUri (d : Option Direct) : Option String := d.map (·.uri)

/-! ## Delay, congestion, data rate and available bitrate (5.39.3) -/

/-- UPF features. -/
structure Features where
  qfqm : Bool := false
  qmcon : Bool := false
  qmdrm : Bool := false
  qmabr : Bool := false
  drqos : Bool := false
  deriving DecidableEq, Repr

/-- Delay monitoring needs QFQM. -/
def mayMonitorDelay (f : Features) : Bool := f.qfqm

/-- Congestion monitoring: QMCON, event triggered, no measurement period. -/
@[req "REQ-29244-5.39.3.3-004" "REQ-29244-5.39.3.3-005" "REQ-29244-5.39.3.3-006"]
def congestionControl (f : Features) (qfis : List Nat) (threshold wait : Nat) : Option Control :=
  if f.qmcon then
    some ⟨qfis, [.congestionUl, .congestionDl], .eventTriggered,
      [(.congestionUl, threshold), (.congestionDl, threshold)], some wait, none, false, false, none⟩
  else none

theorem congestionControl_valid (f : Features) (q : List Nat) (t w : Nat) (c : Control)
    (hq : q ≠ []) (h : congestionControl f q t w = some c) : c.valid = true := by
  unfold congestionControl at h
  split at h
  · cases h
    simp [Control.valid, Control.suggestionValid, hq]
  · cases h

/-- The congestion control has no period and is event triggered. -/
theorem congestionControl_shape (f : Features) (q : List Nat) (t w : Nat) (c : Control)
    (h : congestionControl f q t w = some c) :
    c.frequency = .eventTriggered ∧ c.period = none := by
  unfold congestionControl at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- With QMCON the SMF may request congestion information monitoring. -/
@[req "REQ-29244-5.39.3.3-002"]
def requestCongestion (f : Features) (wanted : Bool) (qfis : List Nat) (threshold wait : Nat) :
    Option Control :=
  if wanted then congestionControl f qfis threshold wait else none

/-- A congestion report: to the SMF, or directly to the target NF, which takes DRQOS. -/
@[req "REQ-29244-5.39.3.3-007"]
def congestionReport (f : Features) (direct : Option Direct) (level : Nat) :
    Option ((Bool × Bool) × Nat) :=
  if f.qmcon && (direct.isNone || f.drqos) then some (destinations direct, level) else none

/-- A data rate report: to the SMF, or directly to the target NF, which takes DRQOS. -/
@[req "REQ-29244-5.39.3.4-006"]
def dataRateReport (f : Features) (direct : Option Direct) (uplink downlink : Nat) :
    Option ((Bool × Bool) × Nat × Nat) :=
  if f.qmdrm && (direct.isNone || f.drqos) then
    some (destinations direct, uplink, downlink)
  else none

/-- Data rate monitoring: QMDRM, either frequency, averaged over the monitoring
window. -/
def mayMonitorRate (f : Features) : Bool := f.qmdrm

/-- Both frequencies are allowed for data rate. -/
def rateFrequencies : List Frequency := [.eventTriggered, .periodic]

/-- The window: the flow's GBR window, the session AMBR window for non GBR, else
the default configured at the UPF, which is 2000 ms unless configured otherwise. -/
@[req "REQ-29244-5.39.3.4-009" "REQ-29244-5.39.3.4-010" "REQ-29244-5.39.3.4-011"]
def averagingWindow (gbrFlow : Bool) (qerWindow sessionWindow : Option Nat) (gbrDefault : Nat)
    (nonGbrDefault : Option Nat) : Nat :=
  if gbrFlow then qerWindow.getD gbrDefault
  else sessionWindow.getD (nonGbrDefault.getD 2000)

/-- Average throughput over the last window of the period. -/
def throughput (bytesInWindow windowMs : Nat) : Nat := bytesInWindow * 8 * 1000 / windowMs

/-- Available bitrate: QMABR implies DRQOS, direct information, no threshold, no
period. -/
def featuresValid (f : Features) : Bool := !f.qmabr || f.drqos

/-- The features that a UPF advertises: with QMABR it also advertises DRQOS. -/
@[req "REQ-29244-5.39.3.5-002"]
def advertisedFeatures (f : Features) : Features := { f with drqos := f.drqos || f.qmabr }

theorem advertisedFeatures_valid (f : Features) : featuresValid (advertisedFeatures f) = true := by
  cases h : f.qmabr <;> simp [featuresValid, advertisedFeatures, h]

/-- The available bitrate control. -/
@[req "REQ-29244-5.39.3.5-006" "REQ-29244-5.39.3.5-007" "REQ-29244-5.39.3.5-008"]
def bitrateControl (qfis : List Nat) (minimumWait : Nat) (target : Direct) : Control × Direct :=
  (⟨qfis, [.bitrateUl, .bitrateDl], .eventTriggered, [], some minimumWait, none, false, false,
    none⟩, target)

/-- No measurement period, and reports on every value from the RAN. -/
@[req "REQ-29244-5.39.3.5-009"]
theorem bitrateControl_no_period (q : List Nat) (w : Nat) (t : Direct) :
    (bitrateControl q w t).1.period = none ∧ (bitrateControl q w t).1.thresholds = [] :=
  ⟨rfl, rfl⟩

/-- The available bitrate control is accepted although it has no threshold and no period. -/
theorem bitrateControl_valid (q : List Nat) (w : Nat) (t : Direct) (h : q ≠ []) :
    (bitrateControl q w t).1.valid = true := by
  cases q with
  | nil => exact absurd rfl h
  | cons a rest => rfl

/-- The SRR for available bitrate monitoring includes the Direct Reporting Information of the
target NF. -/
@[req "REQ-29244-5.39.3.5-005"]
def bitrateSrr (id : Nat) (qfis : List Nat) (minimumWait : Nat) (target : Direct)
    (requester : Nat) : Srr :=
  { id := id, controls := [(bitrateControl qfis minimumWait target).1], direct := some target
    requester := requester }

end FiveGLean.TS29244.QosMonitoring
