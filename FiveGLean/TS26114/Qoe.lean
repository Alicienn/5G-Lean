/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 16: quality of experience metrics

The metric definitions as executable functions, the activation rules and the reporting.
Times are in ms unless said otherwise.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## General (clause 16.1) -/

/-- Kinds of MTSI entities. -/
inductive QoeEntity where
  | terminal | gateway
  deriving DecidableEq, Repr

/-- The feature is optional for a terminal and does not disturb the service; other clients,
such as gateways, should not report. A supporting client supports OMA-DM, measures by the
definitions and reports, during and at the end of the session. -/
@[req "REQ-26114-16.1-001" "REQ-26114-16.1-002" "REQ-26114-16.1-003"
  "REQ-26114-16.1-004"]
def mayReport (e : QoeEntity) (supports : Bool) : Bool := e == .terminal && supports

@[req "REQ-26114-16.1-005" "REQ-26114-16.2-001"]
inductive ReportTime where
  | duringSession | endOfSession
  deriving DecidableEq, Repr

/-! ## Corruption duration (clause 16.2.1) -/

/-- A media frame as the client sees it. -/
structure QoeFrame where
  /-- Normal play time. -/
  npt : Nat
  complete : Bool
  refresh : Bool
  /-- All referenced frames were good. -/
  refsGood : Bool
  deriving DecidableEq, Repr

/-- A good frame is completely received and either a refresh frame or one referencing only good
frames; a lost or degraded frame is corrupted. -/
@[req "REQ-26114-16.2.1-001"]
def goodFrame (f : QoeFrame) : Bool := f.complete && (f.refresh || f.refsGood)

/-- Corruption events as (last good NPT, first subsequent good NPT). The codec layer signals the
good frames (error tracking may derive them, decoding quality evaluation may not). -/
@[req "REQ-26114-16.2.1-002"]
def corruptionEvents : List QoeFrame → Option Nat → Bool → List (Nat × Nat)
  | [], _, _ => []
  | f :: rest, last, bad =>
    if goodFrame f then
      let tail := corruptionEvents rest (some f.npt) false
      if bad then (last.getD f.npt, f.npt) :: tail else tail
    else corruptionEvents rest last true

def totalCorruption (events : List (Nat × Nat)) : Nat :=
  (events.map fun e => e.2 - e.1).sum

/-- The second alternative: the corruption ends after `n` ms of complete frames or at a
complete refresh frame, whichever comes first; `n` defaults to one measurement interval for
video and one frame for other media. -/
@[req "REQ-26114-16.2.1-003" "REQ-26114-16.2.1-004"]
def defaultN (video : Bool) (intervalMs frameMs : Nat) (server : Option Nat) : Nat :=
  server.getD (if video then intervalMs else frameMs)

/-- How the corruption duration was computed, sent with the metric. -/
@[req "REQ-26114-16.2.1-005"]
def corruptionAlternative (codecLayerSignals : Bool) : String :=
  if codecLayerSignals then "a" else "b"

#guard corruptionEvents [⟨0, true, false, true⟩, ⟨20, false, false, true⟩,
  ⟨40, true, false, false⟩, ⟨60, true, true, true⟩] none false == [(0, 60)]

/-! ## Loss, frame rate, jitter and synchronization (clauses 16.2.2 to 16.2.5) -/

/-- The lengths of the runs of lost packets given the received flags in sequence order. -/
def lossRuns : List Bool → Nat → List Nat
  | [], n => if n = 0 then [] else [n]
  | true :: rest, n => (if n = 0 then [] else [n]) ++ lossRuns rest 0
  | false :: rest, n => lossRuns rest (n + 1)

/-- Total successively lost packets, number of loss events and received packets. -/
def successiveLoss (received : List Bool) : Nat × Nat × Nat :=
  ((lossRuns received 0).sum, (lossRuns received 0).length, (received.filter id).length)

#guard successiveLoss [true, false, false, true, false] == (3, 2, 2)

/-- Frames displayed per second, as a fraction (frames, ms). -/
def frameRate (displayed periodMs : Nat) : Nat × Nat := (displayed * 1000, periodMs)

/-- Playback jitter: the actual playback time differs from the expected one, that of the last
played frame plus the NPT difference, by more than the threshold `jt` (100 ms by default). -/
@[req "REQ-26114-16.2.4-001"]
def isJitter (lastPlayed lastNpt actual npt : Nat) (jt : Nat := 100) : Bool :=
  let expected := lastPlayed + (npt - lastNpt)
  decide (jt < max (actual - expected) (expected - actual))

/-- Lip sync loss: the offset between the video and audio playback times differs from the
expected offset by more than `st` (100 ms by default). -/
@[req "REQ-26114-16.2.5-001"]
def isSyncLoss (playOffset expectedOffset : Int) (st : Nat := 100) : Bool :=
  decide (st < (playOffset - expectedOffset).natAbs)

/-! ## Round trip, bit rate, codec and call setup (clauses 16.2.6 to 16.2.9) -/

/-- The vectors of round trip times: the last values of each resolution period. -/
structure RttVectors where
  network : List Nat
  internal : List Nat
  deriving DecidableEq, Repr

@[req "REQ-26114-16.2.6-001" "REQ-26114-16.2.6-002"]
def RttVectors.push (v : RttVectors) (network internal : Nat) : RttVectors :=
  ⟨v.network ++ [network], v.internal ++ [internal]⟩

/-- A speech frame for the bit rate: active speech bits, redundant copy or not. -/
structure ActiveFrame where
  activeBits : Nat
  speech : Bool
  redundant : Bool
  deriving DecidableEq, Repr

/-- Speech: active bits of the active frames over the time they cover, silence, DTX and
redundant frames excluded; partial redundancy counts only its non-redundant bits (in
`activeBits`). In bit/s; `frameMs` is the frame length. -/
@[req "REQ-26114-16.2.7-001" "REQ-26114-16.2.7-002"]
def averageSpeechBitrate (frames : List ActiveFrame) (frameMs : Nat) : Nat :=
  let active := frames.filter fun f => f.speech && !f.redundant
  if active.length = 0 ∨ frameMs = 0 then 0
  else (active.map (·.activeBits)).sum * 1000 / (active.length * frameMs)

/-- Other media: all RTP payload bits over the period. -/
def averageBitrate (payloadBits periodMs : Nat) : Nat :=
  if periodMs = 0 then 0 else payloadBits * 1000 / periodMs

@[req "REQ-26114-16.2.7-003"]
def pushAverage (vector : List Nat) (value : Nat) : List Nat := vector ++ [value]

/-- Codec information at the end of each resolution period, without white space. -/
@[req "REQ-26114-16.2.8-001" "REQ-26114-16.2.8-002"]
def codecInfoString (s : String) : String := String.ofList (s.toList.filter (· != ' '))

/-- Profile, level and tier as in SDP, semicolon separated; the image size actually used. -/
@[req "REQ-26114-16.2.8-003" "REQ-26114-16.2.8-004" "REQ-26114-16.2.8-005"]
def imageSizeString (width height : Nat) : String := s!"{width}x{height}"

#guard imageSizeString 320 240 == "320x240"

/-- Call setup time: from the transmitted INVITE to the first of 180 or 200. -/
@[req "REQ-26114-16.2.9-001"]
def callSetupTime (invite : Nat) (ringing ok : Option Nat) : Option Nat :=
  match ringing, ok with
  | some r, some o => some (min r o - invite)
  | some r, none => some (r - invite)
  | none, some o => some (o - invite)
  | none, none => none

/-! ## Configuration (clause 16.3) -/

/-- A configuration is evaluated only at the start of the QoE session; later changes do not
affect it. It comes from OMA-DM or from the QMC functionality of clause 16.5. -/
structure QoeConfig where
  metrics : List String
  /-- Maximum time between two reports in s, 0 leaving it to the client. -/
  sendingRate : Nat
  measureResolution : Option Nat
  measureRange : Option (Nat × Nat)
  deriving DecidableEq, Repr

@[req "REQ-26114-16.3-001" "REQ-26114-16.3-002" "REQ-26114-16.3-005"
  "REQ-26114-16.3-006"]
inductive ConfigSource where
  | omaDm | qmc
  deriving DecidableEq, Repr

/-- The configuration of an ongoing session. -/
@[req "REQ-26114-16.3-003" "REQ-26114-16.3-004"]
def sessionConfig (atStart : QoeConfig) (_received : Option QoeConfig) : QoeConfig := atStart

/-- The management object identifier. -/
@[req "REQ-26114-16.3-007"]
def mtsiqoeMoi : String := "urn:oma:mo:ext-3gpp-mtsiqoe:1.0"

/-- The node tree of the MO when the client supports it, including the APN used for reports,
which may avoid charging for them. -/
@[req "REQ-26114-16.3.1-001" "REQ-26114-16.3.1-002" "REQ-26114-16.3.1-003"
  "REQ-26114-16.3.1-004"]
structure QoeMo where
  enabled : Bool
  apn : Option String
  servers : List String
  deriving Repr

/-- Only the listed metrics are reported. -/
@[req "REQ-26114-16.3.2-001"]
def reported (c : QoeConfig) (available : List String) : List String :=
  available.filter c.metrics.contains

/-- The sending rate is set; 0 lets the client choose by events. -/
@[req "REQ-26114-16.3.2-002" "REQ-26114-16.3.2-003"]
def reportPeriod (c : QoeConfig) : Option Nat := if c.sendingRate = 0 then none
  else some c.sendingRate

/-- The resolution in s: `Measure-Resolution`, else the range, else the whole session. -/
@[req "REQ-26114-16.3.2-004" "REQ-26114-16.3.2-005" "REQ-26114-16.3.2-006"
  "REQ-26114-16.3.2-007"]
def resolution (c : QoeConfig) (session : Nat) : Nat :=
  c.measureResolution.getD
    (match c.measureRange with
      | some (a, b) => b - a
      | none => session)

/-- One range per measurement specification, in a format of the media, else the whole call. -/
@[req "REQ-26114-16.3.2-008" "REQ-26114-16.3.2-009" "REQ-26114-16.3.2-010"]
def measuredRange (c : QoeConfig) (call : Nat) : Nat × Nat := c.measureRange.getD (0, call)

/-! ## Reporting rules (clause 16.3.3) -/

/-- The reporting rules. Percentages are in thousandths of a percent. -/
inductive QoeRule where
  | onlyCallerReports
  | limitSessionInterval (minInterval : Nat)
  | samplePercentage (milliPercent : Nat)
  deriving DecidableEq, Repr

/-- The facts of the session a rule looks at; `random` is uniform in thousandths of a percent
over 0 to 100 %. -/
structure SessionFacts where
  caller : Bool
  sinceLastReportingCall : Option Nat
  random : Nat
  deriving DecidableEq, Repr

/-- One rule: sample percentage 100 always reports. -/
@[req "REQ-26114-16.3.3-001" "REQ-26114-16.3.3-002" "REQ-26114-16.3.3-005"]
def ruleHolds (s : SessionFacts) : QoeRule → Bool
  | .onlyCallerReports => s.caller
  | .limitSessionInterval m => s.sinceLastReportingCall.all fun d => decide (m ≤ d)
  | .samplePercentage p => decide (100000 ≤ p) || decide (s.random < p)

/-- All rules are ANDed, none meaning report always. -/
@[req "REQ-26114-16.3.3-003" "REQ-26114-16.3.3-004"]
def rulesHold (s : SessionFacts) (rules : List QoeRule) : Bool := rules.all (ruleHolds s)

theorem rulesHold_nil (s : SessionFacts) : rulesHold s [] = true := rfl

/-! ## Reporting (clause 16.4) -/

/-- Whether a session reports: nothing when disabled, else the rules decide. -/
@[req "REQ-26114-16.4.0-001" "REQ-26114-16.4.0-002"]
def reportsSession (enabled : Bool) (s : SessionFacts) (rules : List QoeRule) : Bool :=
  enabled && rulesHold s rules

theorem reportsSession_disabled (s : SessionFacts) (r : List QoeRule) :
    reportsSession false s r = false := rfl

/-- The minimum resolution and sending interval, in s. -/
def minResolution : Nat := 5
def minSendingRate : Nat := 30

/-- The part of a duration that starts at `start` and lasts `len` within each interval of
`resolution`: a metric covers only one interval, the rest goes to the next. -/
@[req "REQ-26114-16.4.0-003"]
def splitByInterval (resolution start len : Nat) : List (Nat × Nat) :=
  if _h : len = 0 ∨ resolution = 0 then []
  else
    let part := min len (resolution - start % resolution)
    (start / resolution, part) :: splitByInterval resolution (start + part) (len - part)
termination_by len
decreasing_by
  have : start % resolution < resolution := Nat.mod_lt _ (by omega)
  omega

#guard splitByInterval 10 7 8 == [(0, 3), (1, 5)]

/-- The intervals a report carries: those fully passed, plus the last, shorter one at the end
of the session, all then deleted. -/
@[req "REQ-26114-16.4.0-004" "REQ-26114-16.4.0-005" "REQ-26114-16.4.0-006"]
def takeReport {α : Type} (stored : List α) (ongoing : Option α) (atEnd : Bool) :
    List α × Option α :=
  if atEnd then (stored ++ ongoing.toList, none) else (stored, ongoing)

/-- How a report is carried: with OMA MO configuration, an HTTP POST of XML to a server of the
MO chosen at random, over its APN; compressed with GZIP only if `Format` asks. With QMC, as in
clause 16.5. -/
@[req "REQ-26114-16.4.0-007" "REQ-26114-16.4.0-008" "REQ-26114-16.4.0-009"
  "REQ-26114-16.4.0-012"]
def reportTransport (src : ConfigSource) (formatGzip : Bool) : String × Bool :=
  match src with
  | .omaDm => ("HTTP POST", formatGzip)
  | .qmc => ("RRC container", true)

/-- With a slice scope, the reports carry the S-NSSAI and DNN of the slice. -/
@[req "REQ-26114-16.4.0-010" "REQ-26114-16.4.0-011"]
def sliceReported (sliceScope : List Nat) (serviceSlice : Nat) : Bool :=
  sliceScope.contains serviceSlice

/-- The attributes of a report other than the media level metrics. -/
@[req "REQ-26114-16.4.0-013" "REQ-26114-16.4.0-014" "REQ-26114-16.4.0-015"
  "REQ-26114-16.4.0-016"]
structure QoeReportHeader where
  callId : String
  clientId : String
  startTime : Nat
  stopTime : Nat
  qoeReferenceId : Option Nat := none
  recordingSessionId : Option UInt16 := none
  deriving Repr

/-- The server may correct the client clock by the stop time. -/
@[req "REQ-26114-16.4.0-017" "REQ-26114-16.4.0-018"]
def correctedTime (serverReceive stopTime t : Nat) : Int :=
  (t : Int) + (serverReceive : Int) - (stopTime : Int)

/-- A media level report is identified by its port. -/
@[req "REQ-26114-16.4.0-019"]
def mediaId (port : Nat) : Nat := port

/-- With a `qoeReferenceId` from QMC, it is copied into every report together with the
recording session identifier, the same for all reports of a session. -/
@[req "REQ-26114-16.4.0-020" "REQ-26114-16.4.0-021" "REQ-26114-16.4.0-022"
  "REQ-26114-16.5.2-001"]
def stampReport (h : QoeReportHeader) (refId : Option Nat) (session : UInt16) :
    QoeReportHeader :=
  { h with qoeReferenceId := refId, recordingSessionId := refId.map fun _ => session }

/-! ## QoE measurement collection (clause 16.5) -/

/-- Access technologies of the QMC containers. -/
inductive QmcRat where
  | umts | lte | nr
  deriving DecidableEq, Repr

/-- Maximum sizes in bytes of the configuration and report containers. -/
@[req "REQ-26114-16.5.1-001" "REQ-26114-16.5.1-002" "REQ-26114-16.5.1-003"
  "REQ-26114-16.5.1-004"]
def maxConfigContainer : QmcRat → Nat
  | .umts | .lte => 1000
  | .nr => 8000

/-- The configuration is delivered uncompressed to the client, over RRC by the AT commands of
TS 27.007; reports are XML compressed with gzip in an octet string. -/
@[req "REQ-26114-16.5.1-005" "REQ-26114-16.5.1-006" "REQ-26114-16.5.1-007"
  "REQ-26114-16.5.1-008"]
def configAtCommand : QmcRat → String
  | .nr => "+CAPPLEVMCNR"
  | _ => "+CAPPLEVMC"

/-- A compressed report above the maximum size has unspecified behaviour in this version; the
report container maximum is given for UMTS and LTE. -/
@[req "REQ-26114-16.5.1-009" "REQ-26114-16.5.1-010" "REQ-26114-16.5.1-011"
  "REQ-26114-16.5.1-012"]
def reportFits (rat : QmcRat) (size : Nat) : Option Bool :=
  match rat with
  | .umts | .lte => some (decide (size ≤ 8000))
  | .nr => none

/-- The capability set in the RRC capability information. -/
@[req "REQ-26114-16.5.1-013"]
def qmcCapability : QmcRat → String
  | .umts => "QoE Measurement Collection for MTSI services"
  | .lte => "qoe-mtsi-MeasReport"
  | .nr => "qoe-MTSI-MeasReport"

/-- The messages of the report command: a recording session indication, carrying no report,
when a session starts. -/
inductive QmcMessage where
  | recordingSessionIndication
  | report (data : List UInt8)
  deriving DecidableEq, Repr

@[req "REQ-26114-16.5.1-014" "REQ-26114-16.5.1-015"]
def onSessionStart : QmcMessage := .recordingSessionIndication

/-- The release is notified to the client by the unsolicited result code of the AT command that
carries the configuration, with its start-stop parameter (command, parameter) set to "1"
(`+CAPPLEVMCNR` has `start-stop_measurement`, `+CAPPLEVMC` has `start-stop_reporting`,
TS 27.007). -/
@[req "REQ-26114-16.5.1-016"]
def releaseNotification (rat : QmcRat) : String × String × String :=
  (configAtCommand rat,
    if rat = .nr then "start-stop_measurement" else "start-stop_reporting", "1")

#guard releaseNotification .nr == ("+CAPPLEVMCNR", "start-stop_measurement", "1")
#guard releaseNotification .lte == ("+CAPPLEVMC", "start-stop_reporting", "1")

/-- On release of the configuration the client stops and discards what it collected. -/
@[req "REQ-26114-16.5.1-017"]
def onConfigRelease (_collected : List QmcMessage) : List QmcMessage := []

end FiveGLean.TS26114
