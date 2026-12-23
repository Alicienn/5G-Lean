/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Reporting

/-!
# TS 26.512 clause 13: the Media Player API

The Media Player state machine of clause 13.2.2 with the methods of clause 13.2.3, the metrics
configuration object of clause 13.2.4 including threshold crossing with hysteresis, and the
status information of clause 13.2.6.

Clause 13.2.3.6 says that `pause()` is used to play back media, and clause 13.2.3.7 that `seek()`
is used to initiate playback (AMB-2651203). The transitions follow the actions of each method.
-/

namespace FiveGLean.TS26512

/-! ## States and methods (clauses 13.2.2 and 13.2.3) -/

/-- The states of table 13.2.2-1. -/
inductive PlayerState where
  | idle | initialized | ready | preloaded | playing | downloading | paused
  deriving DecidableEq, Repr

/-- The methods of clause 13.2.3. -/
inductive PlayerCall where
  | initialize | attach | preload | play | pause | seek | downloadAndStore | reset | destroy
  deriving DecidableEq, Repr

/-- The pre-conditions of each method. -/
def permitted : PlayerCall → PlayerState → Bool
  | .initialize, s => s == .idle
  | .attach, s => s == .initialized
  | .preload, s => s == .initialized || s == .ready
  | .play, s => s == .initialized || s == .ready || s == .preloaded || s == .paused
  | .pause, s => s == .playing
  | .seek, s => s == .initialized || s == .ready || s == .preloaded || s == .paused
  | .downloadAndStore, s => s == .initialized || s == .ready
  | .reset, _ => true
  | .destroy, _ => true

/-- The state after a permitted method; a refused one leaves the state unchanged. `seek` pauses
and then invokes `play`. -/
def playerStep (s : PlayerState) (c : PlayerCall) : PlayerState :=
  if !permitted c s then s else
    match c with
    | .initialize => .initialized
    | .attach => .ready
    | .preload => .preloaded
    | .play | .seek => .playing
    | .pause => .paused
    | .downloadAndStore => .downloading
    | .reset => .initialized
    | .destroy => .idle

/-- State changes come from calls of the application, and from information in the MPD. -/
@[req "REQ-26512-13.2.2-001" "REQ-26512-13.2.2-002" "REQ-26512-13.2.2-003"]
inductive StateChangeCause where
  | applicationCall (c : PlayerCall)
  | mpdInformation (event : String)

/-- Loading an MPD makes the player ready. -/
@[req "REQ-26512-13.2.3.3-008" "REQ-26512-13.2.3.3-009"]
theorem attach_ready : playerStep .initialized .attach = .ready := rfl

/-- `preload` from the initialized or ready state buffers the media to start at once. -/
@[req "REQ-26512-13.2.3.4-002" "REQ-26512-13.2.3.7A-005"]
theorem preload_from (s : PlayerState) (h : s = .initialized ∨ s = .ready) :
    playerStep s .preload = .preloaded := by
  rcases h with rfl | rfl <;> rfl

/-- `play` initiates playback from every state that permits it. -/
@[req "REQ-26512-13.2.3.5-002" "REQ-26512-13.2.3.7-002"]
theorem play_from (s : PlayerState) (h : permitted .play s = true) :
    playerStep s .play = .playing ∧ playerStep s .seek = .playing := by
  have h2 : permitted .seek s = true := h
  simp [playerStep, h, h2]

/-- `pause` stops playback of a playing player. -/
@[req "REQ-26512-13.2.3.6-001"]
theorem pause_from_playing : playerStep .playing .pause = .paused ∧
    playerStep .paused .play = .playing := ⟨rfl, rfl⟩

/-- `reset` terminates playback from any state. -/
@[req "REQ-26512-13.2.3.8-001" "REQ-26512-13.2.3.8-002"]
theorem reset_any (s : PlayerState) : playerStep s .reset = .initialized := by
  simp [playerStep, permitted]

/-- `destroy` is allowed in any state and ends the instance. -/
@[req "REQ-26512-13.2.3.9-001" "REQ-26512-13.2.3.9-002"]
theorem destroy_any (s : PlayerState) : playerStep s .destroy = .idle := by
  simp [playerStep, permitted]

/-- A method called in the wrong state changes nothing. -/
theorem refused_unchanged (s : PlayerState) (c : PlayerCall) (h : permitted c s = false) :
    playerStep s c = s := by
  simp [playerStep, h]

/-- After `destroy` only `initialize` changes the state. -/
theorem after_destroy (s : PlayerState) (c : PlayerCall) (hc : c ≠ .initialize)
    (hr : c ≠ .reset) : playerStep (playerStep s .destroy) c = .idle := by
  rw [destroy_any]
  cases c <;> simp_all [playerStep, permitted]

/-- Implementations may support further methods: the table only fixes the ones above. -/
@[req "REQ-26512-13.2.3.1-001"]
def supportsMethods (standard extra : List String) : List String := standard ++ extra

/-! ## Session identifiers (clause 13.2.3.2) -/

/-- The media delivery session identifier of a new player instance. -/
structure PlayerInstance where
  sessionId : String
  deriving Repr

/-- `initialize`: the identifier given by the Media Session Handler at M6d, else the one it assigns
at M11d as a side effect. -/
@[req "REQ-26512-13.2.3.2-001" "REQ-26512-13.2.3.2-004"]
def initializePlayer (provided : Option String) (assigned : String) : PlayerInstance :=
  ⟨provided.getD assigned⟩

/-- A provided identifier is used in every notification and status item. -/
@[req "REQ-26512-13.2.3.2-003" "REQ-26512-13.2.3.2-005"]
theorem provided_identifier_used (sid assigned : String) :
    (initializePlayer (some sid) assigned).sessionId = sid ∧
      (initializePlayer none assigned).sessionId = assigned := ⟨rfl, rfl⟩

/-- Invocation at M6d by the Media Session Handler carries the identifier; by the application at
M7d it does not. -/
@[req "REQ-26512-13.2.3.2-002"]
def validInitialize (fromHandler : Bool) (sid : Option String) : Bool := fromHandler == sid.isSome

theorem application_omits_sid : validInitialize false none = true ∧
    validInitialize false (some "s") = false := ⟨rfl, rfl⟩

/-! ## Attaching a presentation (clause 13.2.3.3 and the URL rules of 13.2.3) -/

/-- A URL with an optional MPD anchor (ISO/IEC 23009-1 clause C.4). -/
@[req "REQ-26512-13.2.3.3-001" "REQ-26512-13.2.3.4-001" "REQ-26512-13.2.3.5-001"
  "REQ-26512-13.2.3.7-001"]
def anchoredUrl (url : String) (anchor : Option String) : String :=
  match anchor with
  | some a => url ++ "#" ++ a
  | none => url

/-- The functions that may be established by the MPD information or the M7d configuration. -/
@[req "REQ-26512-13.2.3.3-004" "REQ-26512-13.2.3.3-005" "REQ-26512-13.2.3.3-006"
  "REQ-26512-13.2.3.3-007"]
inductive PlayerFunction where
  | metricsLogging | eventProcessing | clientMetadata
  deriving DecidableEq, Repr

/-- The application picks a Service Description and Adaptation Sets among those of the MPD, and
may add further parameters. -/
@[req "REQ-26512-13.2.3.3-002" "REQ-26512-13.2.3.3-003"]
def selectDescription (offered : List String) (choice : String) (extra : List (String × String)) :
    Option (String × List (String × String)) :=
  if offered.contains choice then some (choice, extra) else none

/-! ## Download and store (clause 13.2.3.7A) -/

/-- The arguments of `downloadAndStore()`. -/
structure DownloadRequest where
  url : String
  background : Bool := false
  deadline : Option Nat := none
  expiry : Option Nat := none
  deriving Repr

/-- The expiry is after the deadline when both are given. -/
@[req "REQ-26512-13.2.3.7A-002"]
def validDownload (r : DownloadRequest) : Bool :=
  match r.deadline, r.expiry with
  | some d, some e => d < e
  | _, _ => true

/-- A Media Entry Point, remote or in local storage, may be an MPD; offline copies may rewrite the
base URLs. -/
@[req "REQ-26512-13.2.3.7A-001" "REQ-26512-13.2.3.7A-003" "REQ-26512-13.2.3.7A-004"]
def localEntry (rewrite : String → String) (r : DownloadRequest) (isManifest : Bool) : String :=
  if isManifest then rewrite r.url else r.url

/-! ## Configuration and settings (clause 13.2.4) -/

/-- The metrics configuration object. -/
structure MetricsSettings where
  reportingStartOffset : Option Int := none
  reportingDuration : Option Int := none
  reportingInterval : Option Int := none
  /-- Tenths of a percent. -/
  samplePercentage : Option Nat := none
  urlFilters : Option (List String) := none
  samplingPeriod : Option Int := none
  locations : Option (List String) := none
  metrics : Option (List String) := none
  deriving Repr

/-- The value constraints. -/
@[req "REQ-26512-13.2.4-006" "REQ-26512-13.2.4-007" "REQ-26512-13.2.4-009"
  "REQ-26512-13.2.4-016"]
def MetricsSettings.valid (c : MetricsSettings) : Bool :=
  c.reportingStartOffset.all (0 ≤ ·) && c.reportingDuration.all (0 ≤ ·) &&
    c.reportingInterval.all (0 < ·) && c.samplingPeriod.all (0 < ·)

theorem negative_offset_invalid (c : MetricsSettings) (h : c.reportingStartOffset = some (-1)) :
    c.valid = false := by
  simp [MetricsSettings.valid, h]

/-- The share of sessions that report, in tenths of a percent; all of them by default. -/
@[req "REQ-26512-13.2.4-011" "REQ-26512-13.2.4-012"]
def sessionSampled (c : MetricsSettings) (draw : Nat) : Bool :=
  match c.samplePercentage with
  | none => true
  | some p => draw < p

theorem default_samples_all (c : MetricsSettings) (h : c.samplePercentage = none) (d : Nat) :
    sessionSampled c d = true := by
  simp [sessionSampled, h]

/-- QoE metrics are reported for the sessions whose entry URL matches a filter; by default all. -/
@[req "REQ-26512-13.2.4-013" "REQ-26512-13.2.4-014"]
def urlSelected (m : String → String → Bool) (c : MetricsSettings) (url : String) : Bool :=
  match c.urlFilters with
  | none => true
  | some fs => fs.any (fun f => m f url)

/-- The times of reporting: a zero duration means one report at the start offset, no interval one
final report after the session; otherwise periodic reports until the duration or the end. -/
@[req "REQ-26512-13.2.4-008" "REQ-26512-13.2.4-010" "REQ-26512-13.2.4-015"]
def reportTimes (c : MetricsSettings) (sessionEnd : Nat) : List Nat :=
  let start := (c.reportingStartOffset.getD 0).toNat
  if c.reportingDuration = some 0 then [start]
  else match c.reportingInterval with
    | none => [sessionEnd]
    | some i =>
      let stop := match c.reportingDuration with
        | some d => min sessionEnd (start + d.toNat)
        | none => sessionEnd
      if i.toNat = 0 ∨ stop < start then []
      else (List.range ((stop - start) / i.toNat + 1)).map (fun k => start + k * i.toNat)

theorem zero_duration_single (c : MetricsSettings) (h : c.reportingDuration = some 0) (e : Nat) :
    reportTimes c e = [(c.reportingStartOffset.getD 0).toNat] := by
  simp [reportTimes, h]

theorem no_interval_final (c : MetricsSettings) (hd : c.reportingDuration ≠ some 0)
    (hi : c.reportingInterval = none) (e : Nat) : reportTimes c e = [e] := by
  simp [reportTimes, hd, hi]

/-- Metrics are only collected in the listed locations; omitting them leaves the complete or
default set. -/
@[req "REQ-26512-13.2.4-023" "REQ-26512-13.2.4-024"]
def collectedMetrics (c : MetricsSettings) (location : String) (schemeDefault : List String) :
    List String :=
  if c.locations.any (fun l => !l.contains location) then []
  else c.metrics.getD schemeDefault

/-! ## Threshold reporting (clause 13.2.4) -/

/-- A threshold in an array for a metric: armed when a crossing may be reported. -/
structure Threshold where
  value : Int
  armed : Bool := true
  deriving Repr

/-- One sample against a positive crossing threshold: report once when the value exceeds it, and
re-arm when the value falls below it. -/
def positiveStep (t : Threshold) (v : Int) : Threshold × Bool :=
  if t.armed && t.value < v then ({ t with armed := false }, true)
  else if v < t.value then ({ t with armed := true }, false)
  else (t, false)

/-- The reports over a sequence of samples. -/
def positiveRun (t : Threshold) : List Int → List Bool
  | [] => []
  | v :: vs => (positiveStep t v).2 :: positiveRun (positiveStep t v).1 vs

@[req "REQ-26512-13.2.4-019"]
theorem no_report_until_below (t : Threshold) (h : t.armed = false) (vs : List Int)
    (hv : ∀ v ∈ vs, t.value ≤ v) : ∀ b ∈ positiveRun t vs, b = false := by
  induction vs with
  | nil => simp [positiveRun]
  | cons v vs ih =>
    have h1 : positiveStep t v = (t, false) := by
      have : ¬v < t.value := Int.not_lt.2 (hv v List.mem_cons_self)
      simp [positiveStep, h, this]
    intro b hb
    simp only [positiveRun, h1, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rfl
    · exact ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) b hb

/-- After a report the threshold is disarmed. -/
theorem report_disarms (t : Threshold) (v : Int) (h : (positiveStep t v).2 = true) :
    (positiveStep t v).1.armed = false := by
  by_cases hc : (t.armed && decide (t.value < v)) = true
  · simp [positiveStep, hc]
  · by_cases hv : v < t.value <;> simp [positiveStep, hc, hv] at h

#guard positiveRun ⟨10, true⟩ [5, 11, 12, 9, 11] == [false, true, false, false, true]

/-- A negative crossing threshold is the positive one on the negated values. -/
@[req "REQ-26512-13.2.4-022"]
def negativeRun (t : Threshold) (vs : List Int) : List Bool :=
  positiveRun { t with value := -t.value } (vs.map (fun v => -v))

#guard negativeRun ⟨10, true⟩ [15, 9, 8, 11, 9] == [false, true, false, false, true]

/-- The maps of crossing thresholds: metric term identifiers to arrays of thresholds. -/
@[req "REQ-26512-13.2.4-017" "REQ-26512-13.2.4-018" "REQ-26512-13.2.4-020"
  "REQ-26512-13.2.4-021"]
def validThresholds (termKnown : String → Bool) (m : List (String × List Int)) : Bool :=
  m.all (fun p => termKnown p.1 && !p.2.isEmpty)

/-- The parameters may be set by the application (M7d) or the Media Session Handler (M11d) and
observed; they take precedence over the Media Entry Point. -/
@[req "REQ-26512-13.2.4-001" "REQ-26512-13.2.4-002" "REQ-26512-13.2.4-003"]
def effectiveSettings {α : Type} (configured fromEntry : Option α) : Option α :=
  configured.or fromEntry

theorem configured_over_entry {α : Type} (a : α) (e : Option α) :
    effectiveSettings (some a) e = some a := rfl

/-- A `sid` in the service description equals the session identifier. -/
@[req "REQ-26512-13.2.4-004"]
def validSidSetting (sid : Option String) (sessionId : String) : Bool :=
  sid.all (fun s => s == sessionId)

/-- With a multipath preference a capable player negotiates multipath connections. -/
@[req "REQ-26512-13.2.4-005"]
def negotiatesMultipath (preferred capable : Bool) : Bool := preferred && capable

/-! ## The player in the client (clauses 13.2.1 and 13.2.6 and 13.2.7) -/

/-- What the application and the handler exchange with the player. -/
inductive PlayerExchange where
  | presentationSettings | eventNotifications | statusQueries | additional (name : String)
  deriving Repr

/-- The application may configure the presentation, be notified of events and query the status
through M7d, and further functions may exist. -/
@[req "REQ-26512-13.2.1-001" "REQ-26512-13.2.1-002" "REQ-26512-13.2.1-003"
  "REQ-26512-13.2.1-004"]
def applicationExchanges (extra : List String) : List PlayerExchange :=
  [.presentationSettings, .eventNotifications, .statusQueries] ++ extra.map .additional

/-- Status and events are also available through M7d. -/
@[req "REQ-26512-13.2.1-007" "REQ-26512-13.2.7-001"]
def usableByHandler (notifications status : List String) : List String := notifications ++ status

/-- Inputs of the throughput estimation: segments, the QoS monitoring results of M11d and, when
L4S marking is enabled and a low-level API exists, the ECN marks. -/
@[req "REQ-26512-13.2.1-005" "REQ-26512-13.2.1-006"]
def throughputInputs (qosResults l4sEnabled lowLevelApi : Bool) : List String :=
  "segments" :: (if qosResults then ["qos-monitoring"] else []) ++
    (if l4sEnabled && lowLevelApi then ["ecn"] else [])

/-- A 5GMSd DASH client supports the clause 13 APIs, and may support the multiple location
features. -/
@[req "REQ-26512-13.2.1-008" "REQ-26512-13.2.1-009"]
structure DashClient where
  clause13Apis : Bool := true
  extras : LocationCapabilities := {}

/-- The playback rate relative to normal speed, in hundredths. -/
@[req "REQ-26512-13.2.6-001"]
def playbackRate (speedPercent : Nat) : String :=
  toString (speedPercent / 100) ++ "." ++ toString (speedPercent / 10 % 10) ++
    toString (speedPercent % 10)

#guard playbackRate 200 == "2.00"

/-- A change of an operation point or a transport connection parameter is announced. -/
@[req "REQ-26512-13.2.6-002" "REQ-26512-13.2.6-005"]
def announcement (transport : Bool) : String :=
  if transport then "TRANSPORT_CONNECTION_STATUS_CHANGED" else "OPERATION_POINT_CHANGED"

/-- Operation modes and player-specific status parameters. -/
@[req "REQ-26512-13.2.6-003" "REQ-26512-13.2.6-004"]
structure PlayerStatus where
  /-- `vod` or a live mode; `vod` operates without latency requirements. -/
  mode : String
  specific : List (String × String) := []

end FiveGLean.TS26512
