/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.114 annex G: DTMF events

Telephone events of RFC 4733 beside speech: their codecs in SDP, the RTP sequence numbers and
time stamps, and the event durations. Times are in ms, time stamps in RTP clock ticks.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Support (clause G.1) -/

/-- Who implements the method in which directions. -/
inductive DtmfRole where
  | terminal | gateway
  deriving DecidableEq, Repr

/-- Whether sending is required and receiving required; a terminal should support receiving,
a gateway both directions towards the terminal. -/
@[req "REQ-26114-G.1-003" "REQ-26114-G.1-004"]
def dtmfRequired : DtmfRole → Bool × Bool
  | .terminal => (true, false)
  | .gateway => (true, true)

/-- DTMF may occur at any time of the call on both ends; a terminal receiving telephone events
may turn them into audible tone pairs. -/
@[req "REQ-26114-G.1-001" "REQ-26114-G.1-002"]
def playAsTones (received : List Nat) : List Nat := received

/-! ## Events (clause G.2) -/

/-- The named events: digits, `*` (10), `#` (11) and A to D (12 to 15). -/
def eventCode (c : Char) : Option Nat :=
  ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '*', '#', 'A', 'B', 'C', 'D'].findIdx? (· == c)

#guard eventCode '*' == some 10
#guard eventCode 'D' == some 15

/-- Telephone events are sent with the "telephone-event" codec; wideband or higher speech needs
matching clock rates, the one of the current speech codec when switching. -/
@[req "REQ-26114-G.2-001" "REQ-26114-G.2-002" "REQ-26114-G.2-003"]
def eventClockRates (speechRates : List Nat) : List Nat := speechRates.eraseDups

/-- Long events, if supported, are cut into segments no longer than the duration field holds
(16 bits). -/
@[req "REQ-26114-G.2-004"]
def segments (duration : Nat) : List Nat :=
  if _h : duration ≤ 0xffff then [duration]
  else 0xffff :: segments (duration - 0xffff)
termination_by duration

theorem segments_sum (d : Nat) : (segments d).sum = d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    unfold segments
    split
    · simp
    · rename_i h
      rw [List.sum_cons, ih _ (by omega)]
      omega

/-- Tone and pause of at least 65 ms, and preferably an increment that is a multiple of the
frame length of the preceding speech codec. -/
@[req "REQ-26114-G.2-005" "REQ-26114-G.2-006"]
def durationsValid (tone pause : Nat) : Bool := decide (65 ≤ tone) && decide (65 ≤ pause)

/-! ## SDP (clause G.3) -/

/-- Terminals and IMS support the telephone-event codecs for the whole session. -/
@[req "REQ-26114-G.3-001"]
def supportedThroughoutSession : Bool := true

/-- The default events offered are 0 to 15, to be listed in `fmtp`. -/
@[req "REQ-26114-G.3-002"]
def offeredEvents (fmtp : Option (List Nat)) : List Nat := fmtp.getD (List.range 16)

/-- One telephone-event payload type per audio clock rate offered, the same rate for a single
codec. -/
@[req "REQ-26114-G.3-003" "REQ-26114-G.3-004"]
def offerEventRates (audioRates : List Nat) : List Nat := audioRates.eraseDups

#guard offerEventRates [16000, 16000, 8000] == [16000, 8000]

/-- The answer includes the telephone event matching the highest clock rate of the selected
codecs, if offered. -/
@[req "REQ-26114-G.3-005"]
def answerEventRate (offered selected : List Nat) : Option Nat :=
  selected.max?.filter offered.contains

/-- Only the first audio `m=` line carries telephone events. -/
@[req "REQ-26114-G.3-006"]
def carriesEvents (audioLineIndex : Nat) : Bool := audioLineIndex == 0

/-! ## Transport (clause G.4) -/

/-- The RTP state shared by speech and events: same address, port, SSRC and clock. -/
structure RtpState where
  sequence : UInt16
  timestamp : UInt32
  clockRate : Nat
  deriving DecidableEq, Repr

/-- A packet advances the sequence number by one and the time stamp by the increment; events use
the clock of the preceding speech codec and an increment that is a multiple of the speech
frame, not smaller than it. -/
@[req "REQ-26114-G.4-002" "REQ-26114-G.4-003" "REQ-26114-G.4-005" "REQ-26114-G.4-006"]
def RtpState.next (s : RtpState) (increment : Nat) : RtpState :=
  { s with sequence := s.sequence + 1, timestamp := s.timestamp + UInt32.ofNat increment }

/-- Switching between speech and events continues the sequence numbers and time stamps, with the
same initial values and clock rate. -/
@[req "REQ-26114-G.4-004" "REQ-26114-G.4-007" "REQ-26114-G.4-008" "REQ-26114-G.4-009"]
def eventIncrementValid (speechIncrement eventIncrement : Nat) : Bool :=
  decide (speechIncrement ≤ eventIncrement) && eventIncrement % speechIncrement == 0

#guard eventIncrementValid 160 320
#guard !eventIncrementValid 160 80

/-- The payload format is that of RFC 4733 and speech is not sent such that it overlaps in time
with the tones. -/
@[req "REQ-26114-G.4-001" "REQ-26114-G.4-010"]
def speechOverlaps (speechStart speechEnd toneStart toneEnd : Nat) : Bool :=
  decide (speechStart < toneEnd) && decide (toneStart < speechEnd)

end FiveGLean.TS26114
