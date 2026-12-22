/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 clause 17: management of media adaptation

The parameters of the media adaptation management object and their effect: minimum rates and
quality, rate lists, initial settings, the packet loss rate state machine and media robustness.
Speech rates are in bit/s, video rates in kbit/s, times in ms and loss rates in tenths of a
percent.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The management object identifier. -/
@[req "REQ-26114-17.1-003" "REQ-26114-17.1-001"]
def mtsimaMoi : String := "urn:oma:mo:ext-3gpp-mtsima:1.0"

/-- The MO only shapes the expected bit rate trajectory: it can be read, not set, by the
client. -/
@[req "REQ-26114-17.1-002" "REQ-26114-17.2-001" "REQ-26114-17.2-002"]
def accessTypes : List String := ["Get"]

/-- The parameters selected control the adaptation as far as needed and may depend on the
session setup and on information about the access network. -/
@[req "REQ-26114-17.3-001" "REQ-26114-17.3-002" "REQ-26114-17.3-003"
  "REQ-26114-17.3-004"]
structure SetupFacts where
  speechCodec : String
  bandwidthKbps : Nat
  ecn : Bool
  bearerTechnology : Option String
  deriving Repr

/-! ## Rates and quality (leaf nodes) -/

/-- Of an absolute and a relative (percentage of the negotiated value) minimum, the larger. -/
@[req "REQ-26114-17.2-065" "REQ-26114-17.2-068" "REQ-26114-17.3.2-002"
  "REQ-26114-17.2-083"]
def minimumOf (negotiated : Nat) (absolute relative : Option Nat) : Option Nat :=
  match absolute, relative with
  | some a, some r => some (max a (negotiated * r / 100))
  | some a, none => some a
  | none, some r => some (negotiated * r / 100)
  | none, none => none

#guard minimumOf 500 (some 100) (some 50) == some 250

/-- The same for minimum frame rates. -/
@[req "REQ-26114-17.2-071" "REQ-26114-17.2-074" "REQ-26114-17.3.2-004"
  "REQ-26114-17.2-087"]
def minimumFrameRate := minimumOf

/-- The minimum media bit rate of the ECN leaf nodes: never below it on ECN-CE; a GBR known to
be lower replaces it. -/
@[req "REQ-26114-17.2-034" "REQ-26114-17.2-035" "REQ-26114-17.2-080"
  "REQ-26114-17.2-081"]
def ecnFloor (minRate : Nat) (gbr : Option Nat) : Nat :=
  match gbr with
  | some g => min g minRate
  | none => minRate

@[req "REQ-26114-17.2-082" "REQ-26114-17.2-086" "REQ-26114-17.2-084"
  "REQ-26114-17.2-085"]
theorem ecnFloor_le (m : Nat) (g : Option Nat) : ecnFloor m g ≤ m := by
  unfold ecnFloor; split <;> omega

/-- Minimum speech rate of ECN adaptation, and minimum video rates (absolute, proportion) used
by the encoder and during ECN adaptation. -/
@[req "REQ-26114-17.2-003" "REQ-26114-17.2-013" "REQ-26114-17.2-014"
  "REQ-26114-17.2-018"]
def encoderMinimum (negotiated : Nat) (absolute relative : Option Nat) : Nat :=
  (minimumOf negotiated absolute relative).getD 0

@[req "REQ-26114-17.2-019" "REQ-26114-17.2-063" "REQ-26114-17.2-066"]
def videoMinimumRate := minimumOf

@[req "REQ-26114-17.2-015" "REQ-26114-17.2-016" "REQ-26114-17.2-069"
  "REQ-26114-17.2-072"]
def videoMinimumFrameRate := minimumOf

/-- What the sender does with the video stream it cannot keep above the quality minimum. -/
inductive QualityFailure where
  | hold | dropAndRelease | continueBelow
  deriving DecidableEq, Repr

/-- The tri-valued `MIN_QUALITY/USAGE` parameter: hold the stream keeping the QoS
reservations, drop it releasing them, or continue. -/
@[req "REQ-26114-17.2-025" "REQ-26114-17.2-097" "REQ-26114-17.2-098"]
def qualityFailure : Nat → Option QualityFailure
  | 0 => some .continueBelow
  | 1 => some .hold
  | 2 => some .dropAndRelease
  | _ => none

/-- A sender unable to maintain the minimum bit rate, frame rate or quantization parameter
drops the video component or holds it. -/
@[req "REQ-26114-17.2-064" "REQ-26114-17.2-067" "REQ-26114-17.2-070"
  "REQ-26114-17.2-073"]
def belowMinimum (rate minRate fps minFps qp maxQp : Nat) : Bool :=
  decide (rate < minRate) || decide (fps < minFps) || decide (maxQp < qp)

@[req "REQ-26114-17.2-017" "REQ-26114-17.2-075" "REQ-26114-17.2-076"
  "REQ-26114-17.2-077"]
def qpAllowed (qp maxQp : Nat) : Bool := decide (qp ≤ maxQp)

/-- The initial video bit rate, a proportion of the negotiated one. -/
@[req "REQ-26114-17.2-026" "REQ-26114-17.2-099"]
def initialVideoRate (negotiated percent : Nat) : Nat := negotiated * percent / 100

/-- The highest supported rate at or below the indicated one. -/
@[req "REQ-26114-17.2-037" "REQ-26114-17.2-052"]
def supportedRate (supported : List Nat) (wanted : Nat) : Option Nat :=
  (supported.filter fun r => decide (r ≤ wanted)).max?

#guard supportedRate [4750, 5900, 12200] 6000 == some 5900

/-- Entries of a rate list, generic or per codec, possibly giving modes. -/
@[req "REQ-26114-17.2-038" "REQ-26114-17.2-039" "REQ-26114-17.2-053"
  "REQ-26114-17.2-054"]
structure RateEntry where
  codec : Option String
  modes : List Nat
  deriving Repr

/-- The rates of a list that the session negotiation leaves usable. -/
@[req "REQ-26114-17.2-040" "REQ-26114-17.2-055"]
def usableRates (list negotiated : List Nat) : List Nat := list.filter negotiated.contains

/-- With `mode-change-neighbor`, a change between two modes of the list may pass through the
intermediate ones. -/
@[req "REQ-26114-17.2-041" "REQ-26114-17.2-056"]
def neighbourPath (current target : Nat) : List Nat :=
  if current ≤ target then (List.range' (current + 1) (target - current))
  else (List.range' target (current - target)).reverse

#guard neighbourPath 2 5 == [3, 4, 5]
#guard neighbourPath 5 2 == [4, 3, 2]

/-- The stepwise rate of the `n`th congestion event, the last value repeated. -/
@[req "REQ-26114-17.2-078"]
def rateForEvent (list : List Nat) (n : Nat) : Option Nat :=
  (list[n]?).or list.getLast?

/-- Down-switch on ECN: directly to the minimum rate or stepwise by the list, as
`STEPWISE_DOWNSWITCH` says. -/
@[req "REQ-26114-17.2-036" "REQ-26114-17.2-033"]
def ecnTarget (stepwise : Bool) (minRate : Nat) (list : List Nat) (event : Nat) : Nat :=
  if stepwise then (rateForEvent list event).getD minRate else minRate

/-- Waiting times of the start of a session: before the first up-switch and at each step; with
ECN, the ECN values replace the ICM ones. -/
structure UpswitchTiming where
  initWait : Nat
  stepWait : Nat
  deriving DecidableEq, Repr

@[req "REQ-26114-17.2-004" "REQ-26114-17.2-005" "REQ-26114-17.2-042"
  "REQ-26114-17.2-043"]
def upswitchTiming (icm ecnValues : UpswitchTiming) (ecnUsed : Bool) : UpswitchTiming :=
  if ecnUsed then ecnValues else icm

@[req "REQ-26114-17.2-009" "REQ-26114-17.2-010" "REQ-26114-17.2-044"
  "REQ-26114-17.2-079"]
def congestionWait (configured : Option Nat) : Nat := configured.getD 5000

/-- The settings at the start of an RTP stream. -/
structure InitialSpeech where
  rate : Nat
  evsBandwidth : Option String
  ivasBandwidth : Option String
  redundancyOffsetSend : Int
  redundancyOffsetRecv : Int
  deriving Repr

/-- The initial partial redundancy offsets are -1, 0, 2, 3, 5 or 7. -/
@[req "REQ-26114-17.2-011" "REQ-26114-17.2-012" "REQ-26114-17.2-048"
  "REQ-26114-17.2-049"]
def validOffset (o : Int) : Bool := [-1, 0, 2, 3, 5, 7].contains o

/-- The initial codec mode and bandwidths. -/
@[req "REQ-26114-17.2-006" "REQ-26114-17.2-007" "REQ-26114-17.2-008"
  "REQ-26114-17.2-045"]
def initialSpeechValid (s : InitialSpeech) : Bool :=
  validOffset s.redundancyOffsetSend && validOffset s.redundancyOffsetRecv

@[req "REQ-26114-17.2-046" "REQ-26114-17.2-047"]
def initialBandwidth (signalled : Option String) (configured : String) : String :=
  signalled.getD configured

/-- The feedback intervals, encoder rate ramps and decongestion time: a decongestion time of 0
means no attempt, otherwise it may be repeated while congestion remains. -/
structure VideoTiming where
  increaseFeedback : Nat
  decreaseFeedback : Nat
  rampUp : Nat
  rampDown : Nat
  decongest : Nat
  deriving DecidableEq, Repr

@[req "REQ-26114-17.2-020" "REQ-26114-17.2-021" "REQ-26114-17.2-022"
  "REQ-26114-17.2-023"]
def feedbackInterval (t : VideoTiming) (increasing : Bool) : Nat :=
  if increasing then t.increaseFeedback else t.decreaseFeedback

/-- The bit rate after `ms` of ramping at the configured rate towards the new maximum. -/
@[req "REQ-26114-17.2-092" "REQ-26114-17.2-093"]
def rampedRate (t : VideoTiming) (current target ms : Nat) : Nat :=
  if current ≤ target then min target (current + t.rampUp * ms / 1000)
  else max target (current - t.rampDown * ms / 1000)

@[req "REQ-26114-17.2-024" "REQ-26114-17.2-094" "REQ-26114-17.2-095"
  "REQ-26114-17.2-096"]
def decongestPeriods (t : VideoTiming) (stillCongestedPeriods : Nat) : Nat :=
  if t.decongest = 0 then 0 else (stillCongestedPeriods + 1) * t.decongest

/-- A gap in arriving packets longer than `RTP_GAP` estimated frame periods means bursty loss
or severe congestion. -/
@[req "REQ-26114-17.2-088" "REQ-26114-17.2-089" "REQ-26114-17.3.2-005"
  "REQ-26114-17.3.2-006"]
def rtpGap (silence rtpGapFactor framePeriodEstimate : Nat) : Bool :=
  decide (rtpGapFactor * framePeriodEstimate < silence)

/-- Above the upper threshold of the play-out margin the sender may be asked for more, below
the lower one it should be asked for less, to keep the total delay within target and video in
step with speech. -/
@[req "REQ-26114-17.2-090" "REQ-26114-17.2-091" "REQ-26114-17.3.2-009"
  "REQ-26114-17.3.2-010"]
def marginSignal (margin low high : Nat) : Int :=
  if high < margin then 1 else if margin < low then -1 else 0

/-! ## The packet loss rate state machine -/

/-- The thresholds of `PLR`. -/
structure PlrThresholds where
  max : Nat
  low : Nat
  stateReversion : Nat
  redIneffective : Nat
  deriving DecidableEq, Repr

/-- What the receiver signals. -/
inductive PlrSignal where
  | moreRobust | probeHigher | revert | lowRateNoRedundancy | nothing
  deriving DecidableEq, Repr

/-- The state: whether a probe or a redundancy increase is under way. -/
inductive PlrState where
  | stable | probing | redundancy
  deriving DecidableEq, Repr

/-- One step of the receiver: above `MAX` ask for more robustness; below `LOW` probe upwards
(also from a probing state, going higher); a probe that sees more than `STATE_REVERSION` is
undone; redundancy that sees more than `RED_INEFFECTIVE` gives way to a low rate without
redundancy. -/
@[req "REQ-26114-17.2-027" "REQ-26114-17.2-028" "REQ-26114-17.2-029"
  "REQ-26114-17.2-030"]
def plrStep (t : PlrThresholds) (s : PlrState) (plr : Nat) : PlrState × PlrSignal :=
  match s with
  | .probing =>
    if t.stateReversion < plr then (.stable, .revert)
    else if plr < t.low then (.probing, .probeHigher)
    else (.probing, .nothing)
  | .redundancy =>
    if t.redIneffective < plr then (.stable, .lowRateNoRedundancy)
    else if plr < t.low then (.probing, .probeHigher)
    else (.redundancy, .nothing)
  | .stable =>
    if t.max < plr then (.redundancy, .moreRobust)
    else if plr < t.low then (.probing, .probeHigher)
    else (.stable, .nothing)

/-- A failed redundancy adaptation asks for a lower rate without redundancy. -/
@[req "REQ-26114-17.2-031" "REQ-26114-17.2-060" "REQ-26114-17.2-061"]
theorem redundancy_ineffective (t : PlrThresholds) (plr : Nat) (h : t.redIneffective < plr) :
    plrStep t .redundancy plr = (.stable, .lowRateNoRedundancy) := by
  simp [plrStep, h]

/-- A packet loss burst: `lost` or more packets in the latest `PLB/DURATION`. -/
@[req "REQ-26114-17.2-032" "REQ-26114-17.2-062"]
def packetLossBurst (lossTimes : List Nat) (now duration lost : Nat) : Bool :=
  decide (lost ≤ (lossTimes.filter fun t => decide (now ≤ t + duration)).length)

/-- After leaving a state and coming back, the machine does not return to the other state in
less than `T_HYST`; a request without the expected reaction within `T_RESPONSE` is considered
not received. -/
@[req "REQ-26114-17.2-050"]
def mayReturn (leftAt now tHyst : Nat) : Bool := decide (leftAt + tHyst ≤ now)

@[req "REQ-26114-17.2-051" "REQ-26114-17.3.1-004"]
def requestLost (sentAt now tResponse : Nat) (reacted : Bool) : Bool :=
  !reacted && decide (sentAt + tResponse < now)

/-! ## Media robustness (clause 17.4) -/

/-- A codec configuration of the list, least robust first, with the loss rates around it. -/
structure RobustnessLevel where
  redundancy : Nat
  high : Option Nat
  low : Option Nat
  deriving DecidableEq, Repr

/-- The least robust level has no low threshold and the most robust none high; a level the
codec does not support is never requested. -/
@[req "REQ-26114-17.2-057" "REQ-26114-17.4.1-001"]
def usableLevels (maxRedundancy : Nat) (levels : List RobustnessLevel) :
    List RobustnessLevel :=
  levels.filter fun l => decide (l.redundancy ≤ maxRedundancy)

/-- The level asked for after an estimate: one more robust above the high threshold, one less
below the low one, the gap between the two giving hysteresis. -/
@[req "REQ-26114-17.2-058" "REQ-26114-17.2-059"]
def nextLevel (levels : List RobustnessLevel) (current plr : Nat) : Nat :=
  match levels[current]? with
  | none => current
  | some l =>
    if l.high.any (· < plr) then min (current + 1) (levels.length - 1)
    else if l.low.any (plr < ·) then current - 1
    else current

/-- How the request is carried depends on the change: codec mode in-band CMR, redundancy
RTCP-APP, video TMMBR. -/
@[req "REQ-26114-17.4.1-002"]
def robustnessRequest (changesRedundancy video : Bool) : String :=
  if video then "TMMBR" else if changesRedundancy then "RTCP-APP" else "CMR"

/-! ## Rationale of speech and video adaptation (clause 17.3) -/

/-- The initial codec mode, with its rate and bandwidths, is used at the start of the stream,
for `INIT_WAIT` when ECN is not used. -/
@[req "REQ-26114-17.3.1-001" "REQ-26114-17.3.1-002" "REQ-26114-17.3.1-003"]
def usesInitialMode (elapsed initWait : Nat) (ecn : Bool) : Bool :=
  !ecn && decide (elapsed < initWait)

/-- A rapid reduction repeats or sends a new request, a graceful one accepts the current
status. -/
@[req "REQ-26114-17.3.1-005" "REQ-26114-17.3.1-006"]
def afterUnanswered (rapid : Bool) : Bool := rapid

/-- Video encoding, transport and play-out fit a total delay target and stay in step with
speech. -/
@[req "REQ-26114-17.3.2-001" "REQ-26114-17.3.2-007" "REQ-26114-17.3.2-008"
  "REQ-26114-17.3.2-003"]
def withinDelayTarget (total target : Nat) : Bool := decide (total ≤ target)

end FiveGLean.TS26114
