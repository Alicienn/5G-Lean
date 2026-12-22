/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26114.Adaptation

/-!
# TS 26.114 clauses 10.3, 10.4 and 10.6: video and text rate adaptation

Rates are in bit/s and times in ms. The equations of clauses 10.3.4.2 and 10.3.7 are only in
the figures of the specification; they were read from a rendering of them.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Sender and receiver principles (clauses 10.3.1 to 10.3.3) -/

/-- The currently allowed bit rate: the lower of the negotiated rate and the rate allowed
after the last adaptation. -/
@[req "REQ-26114-10.3.3-001" "REQ-26114-10.3.3-002"]
def currentlyAllowed (negotiated : Nat) (lastAdaptation : Option Nat) : Nat :=
  min negotiated (lastAdaptation.getD negotiated)

theorem currentlyAllowed_le (n : Nat) (a : Option Nat) : currentlyAllowed n a ≤ n := by
  unfold currentlyAllowed; omega

/-- How a video sender reacts to packet loss and rate feedback. -/
inductive Recovery where
  | intraPeriod | intraMacroblockRefresh | fec | rateAdaptation
  deriving DecidableEq, Repr

/-- A sender adapts to nonzero loss in receiver reports, without the large reduction of
RFC 3448; it may combine the recovery techniques. -/
@[req "REQ-26114-10.3.1-001" "REQ-26114-10.3.1-002" "REQ-26114-10.3.1-006"
  "REQ-26114-10.3.1-007"]
def onLossReport (lossPercent : Nat) : List Recovery :=
  if lossPercent = 0 then [] else [.rateAdaptation, .intraPeriod, .intraMacroblockRefresh, .fec]

/-- Adaptation on reports and TMMBR applies unless the sender is told not to adapt. -/
@[req "REQ-26114-10.3.1-003" "REQ-26114-10.3.1-004"]
def adaptsRate (noRateAdaptation : Bool) : Bool := !noRateAdaptation

/-- A spatial quality and frame rate setting. -/
structure VideoPoint where
  pixels : Nat
  frameRate : Nat
  rate : Nat
  deriving DecidableEq, Repr

/-- Among the settings fitting the rate, one keeping the balance between image size and frame
rate: the largest product. -/
@[req "REQ-26114-10.3.1-005"]
def pickPoint (points : List VideoPoint) (rate : Nat) : Option VideoPoint :=
  (points.filter fun p => decide (p.rate ≤ rate)).foldl (init := none) fun best p =>
    match best with
    | none => some p
    | some b => if b.pixels * b.frameRate < p.pixels * p.frameRate then some p else some b

/-- A sender allowed to adapt takes the requested rate or a lower one and answers TMMBN. -/
@[req "REQ-26114-10.3.2-002" "REQ-26114-10.3.2-001"]
def onTmmbr (current requested : Nat) : Nat × Nat :=
  let r := min current requested
  (r, r)

@[req "REQ-26114-10.3.2-002"]
theorem onTmmbr_le (c q : Nat) : (onTmmbr c q).1 ≤ q := by
  simp only [onTmmbr]; omega

/-- TMMBR and TMMBN carry the best estimate of the measured packet overhead, else the
assumed default. -/
@[req "REQ-26114-10.3.2-003"]
def overheadFor (measured : Option Nat) (assumed : Nat) : Nat := measured.getD assumed

/-- What a receiver does on a change of its downlink allocation. -/
inductive AllocationReaction where
  | tmmbrThenUpdate | sipUpdate | nothing
  deriving DecidableEq, Repr

/-- An explicit network indication of the allocation leads to TMMBR, then after TMMBN to a SIP
UPDATE; without TMMBR to the UPDATE alone. ANBR is not such an indication. -/
@[req "REQ-26114-10.3.2-004" "REQ-26114-10.3.2-005" "REQ-26114-10.3.2-006"
  "REQ-26114-10.3.2-007"]
def onAllocationChange (explicitIndication tmmbrAllowed : Bool) : AllocationReaction :=
  if !explicitIndication then .nothing
  else if tmmbrAllowed then .tmmbrThenUpdate else .sipUpdate

/-- The sent and received bit rates show a difference a party can act on. -/
@[req "REQ-26114-10.3.2-008" "REQ-26114-10.3.2-009"]
def rateGap (sent received : Nat) : Nat := sent - received

/-- The RTCP bandwidth of the offer: no smaller than that of the RTCP transmission rules;
normally RS 0 and RR 5000 bit/s. -/
@[req "REQ-26114-10.3.2-010" "REQ-26114-10.3.2-011" "REQ-26114-10.3.2-012"
  "REQ-26114-10.3.2-013"]
def rtcpModifiers (needed : Nat) : Nat × Nat := (0, max 5000 needed)

/-- Triggers a sender uses: at least one from the reception reports, preferably ANBR too. -/
@[req "REQ-26114-10.3.3-003" "REQ-26114-10.3.3-004"]
def senderTriggersValid (usesReports _usesAnbr : Bool) : Bool := usesReports

/-- A receiver uses at least one trigger other than ECN. -/
@[req "REQ-26114-10.3.3-005"]
theorem receiverTriggers_ne_ecn : receiverTriggersValid [.ecn] = false := rfl

/-- The frames within which a reduction is detected: the required bound, and the recommended
one, for a reduction of `percent`, depending on whether a report is needed. -/
@[req "REQ-26114-10.3.3-006" "REQ-26114-10.3.3-007" "REQ-26114-10.3.3-008"
  "REQ-26114-10.3.3-009"]
def detectionFrames (percent : Nat) (needsReport : Bool) : Option Nat :=
  if 25 ≤ percent then some (if needsReport then 6 else 15)
  else if 10 ≤ percent then some (if needsReport then 3 else 8)
  else none

/-- A receiver using downlink ANBR asks for the highest rate below ANBR and every other
trigger. -/
@[req "REQ-26114-10.3.3-010"]
def tmmbrForAnbr (supported : List Nat) (anbr : Nat) (others : List Nat) : Option Nat :=
  (supported.filter fun r => decide (r < allowedRate anbr others)).max?

/-- A sender takes uplink ANBR into account, sends at the highest rate not above the minimum
of the triggers and reports it in TMMBN. -/
@[req "REQ-26114-10.3.3-011"]
def senderRate (supported : List Nat) (anbr : Nat) (others : List Nat) : Option Nat :=
  (supported.filter fun r => decide (r ≤ allowedRate anbr others)).max?

/-- A receiver has at least one method to estimate an increase. -/
@[req "REQ-26114-10.3.3-012"]
def receiverEstimatorValid (estimators : List Trigger) : Bool := !estimators.isEmpty

/-! ## Rate reduction and delay recovery (clause 10.3.4) -/

/-- The excess bits of the worst case algorithm, whose adaptation time is 1 s. -/
def excessBitsWc (prevRate newRate : Nat) : Nat := 1 * (prevRate - newRate)

/-- Excess bits of a sequence of frames of `bits` each, `frameMs` apart, at rate `newRate`. -/
def excessBits (newRate frameMs : Nat) (bits : List Nat) : Nat :=
  (bits.map fun b => b - newRate * frameMs / 1000).sum

/-- An immediate change to the requested rate has no excess. -/
@[req "REQ-26114-10.3.4.2-001"]
def immediateChange (_current requested : Nat) : Nat := requested

/-- The recommended and required bounds on the excess bits, in that order. -/
@[req "REQ-26114-10.3.4.2-002" "REQ-26114-10.3.4.2-004" "REQ-26114-10.3.4.2-005"
  "REQ-26114-10.3.4.2-006"]
def excessWithin (prevRate newRate excess : Nat) : Bool × Bool :=
  (decide (2 * excess ≤ excessBitsWc prevRate newRate),
   decide (excess ≤ excessBitsWc prevRate newRate))

/-- The recommendation is stricter than the requirement. -/
@[req "REQ-26114-10.3.4.2-005"]
theorem excessWithin_should_shall (p n e : Nat) (h : (excessWithin p n e).1 = true) :
    (excessWithin p n e).2 = true := by
  simp only [excessWithin, decide_eq_true_eq] at h ⊢; omega

/-- The rate compared with the request is an average over a window of at least five frames,
the encoder rate varying from frame to frame; lowering frame rate or resolution may take
longer. -/
@[req "REQ-26114-10.3.4.2-007" "REQ-26114-10.3.4.2-003"]
def windowRate (frameMs : Nat) (lastBits : List Nat) : Option Nat :=
  if 5 ≤ lastBits.length ∧ 0 < frameMs then
    some (lastBits.sum * 1000 / (lastBits.length * frameMs))
  else none

/-- Recommended and required deadlines of the adaptation after TMMBR, 1.5 and 2 times the
worst case adaptation time. -/
@[req "REQ-26114-10.3.4.2-008" "REQ-26114-10.3.4.2-009" "REQ-26114-10.3.4.2-010"]
def adaptDeadlineMs : Nat × Nat := (1500, 2000)

/-- The buffer left after one second sending at `rate` with `newRate` available. -/
def drain (newRate backlog rate : Nat) : Nat := backlog + rate - newRate

/-- In the delay recovery phase the rate is below the requested one, so the backlog shrinks
until it is empty. -/
@[req "REQ-26114-10.3.4.3-001"]
theorem drain_lt (newRate backlog rate : Nat) (h : rate < newRate) (hb : 0 < backlog) :
    drain newRate backlog rate < backlog := by
  unfold drain; omega

/-! ## Up-switching (clauses 10.3.5 and 10.3.7) -/

/-- A sender below the allowed rate climbs one step at a time, watching for loss and delay. -/
@[req "REQ-26114-10.3.5-001" "REQ-26114-10.3.5-002"]
def rampStep (current allowed step : Nat) (quality : Bool) : Nat :=
  if quality then min allowed (current + step) else current

theorem rampStep_le (c a s : Nat) (q : Bool) (h : c ≤ a) : rampStep c a s q ≤ a := by
  unfold rampStep; split <;> omega

/-- Recommended and required durations of the ramp up after a TMMBR increasing the rate. -/
@[req "REQ-26114-10.3.5-003" "REQ-26114-10.3.5-004"]
def rampDeadlineMs : Nat × Nat := (500, 1000)

/-- A TMMBR lowering the rate aborts the up-switch. -/
@[req "REQ-26114-10.3.5-005"]
def onTmmbrWhileRamping (current allowed requested : Nat) : Nat × Bool :=
  if requested < current then (requested, false) else (current, decide (current < allowed))

/-! ## Receiver requests (clauses 10.3.6 and 10.3.7) -/

/-- The highest rate a down-switch request may carry, and whether sending it is required, for
a throughput reduced by `percent` of the allowed rate. -/
@[req "REQ-26114-10.3.6-001" "REQ-26114-10.3.6-002" "REQ-26114-10.3.6-003"]
def downSwitch (allowed percent : Nat) : Option (Nat × Bool) :=
  if 25 < percent then some (allowed * 75 / 100, true)
  else if 10 < percent then some (allowed * 90 / 100, false)
  else none

theorem downSwitch_le (a p r : Nat) (b : Bool) (h : downSwitch a p = some (r, b)) : r ≤ a := by
  unfold downSwitch at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · simp at h

/-- How an RTCP packet is sent. -/
inductive FeedbackTiming where
  | early | regular
  deriving DecidableEq, Repr

/-- Down-switch requests are urgent, sent in AVPF early or immediate mode; up-switch requests
go with the regular compound packets. -/
@[req "REQ-26114-10.3.6-004" "REQ-26114-10.3.6-005" "REQ-26114-10.3.7-004"]
def timingOf (down : Bool) : FeedbackTiming := if down then .early else .regular

/-- The rate asked for when an increase of at least 5 % (recommended) is possible. -/
@[req "REQ-26114-10.3.7-001" "REQ-26114-10.3.7-002"]
def upRequestShould (allowed step negotiated : Nat) : Nat := min (allowed + step) negotiated

/-- With at least 15 % possible, the request is required and lies between these bounds. -/
@[req "REQ-26114-10.3.7-003"]
def upRequestRange (allowed step negotiated : Nat) : Nat × Nat :=
  (min (allowed + 8 * step / 10) negotiated, min (allowed + step) negotiated)

theorem upRequestShould_in_range (a s n : Nat) :
    (upRequestRange a s n).1 ≤ upRequestShould a s n ∧
      upRequestShould a s n ≤ (upRequestRange a s n).2 := by
  simp only [upRequestRange, upRequestShould]; omega

/-! ## Text adaptation and the use of bandwidth properties (clauses 10.4 and 10.6) -/

/-- The text transmission interval: raised under congestion, back to normal when the reports
show low loss (RFC 4103 clause 9). -/
@[req "REQ-26114-10.4-001" "REQ-26114-10.4-002"]
def textInterval (normal current : Nat) (congested lowLoss : Bool) : Nat :=
  if congested then 2 * current else if lowLoss then normal else current

/-- The bandwidth properties of `a=bw-info`. -/
structure RateBwInfo where
  maxSupported : Nat
  maxDesired : Nat
  minDesired : Nat
  minSupported : Nat
  deriving DecidableEq, Repr

/-- The ranges of the properties. -/
inductive BwRange where
  | redundancy | normal | keepAlive | stop
  deriving DecidableEq, Repr

/-- Which range a bit rate is in; below the Minimum Supported Bandwidth there is likely no
reason to continue the media. -/
@[req "REQ-26114-10.6-001" "REQ-26114-10.6-002" "REQ-26114-10.6-007"]
def bwRange (b : RateBwInfo) (rate : Nat) : BwRange :=
  if rate < b.minSupported then .stop
  else if rate < b.minDesired then .keepAlive
  else if rate ≤ b.maxDesired then .normal
  else .redundancy

/-- What a range adapts: the source encoding in the normal range, packetization unchanged;
frame rate, resolution or aggregation to keep the media alive; redundancy above. -/
inductive Lever where
  | sourceEncoding | frameRateResolutionAggregation | redundancy | none
  deriving DecidableEq, Repr

@[req "REQ-26114-10.6-003" "REQ-26114-10.6-005" "REQ-26114-10.6-006"]
def lever : BwRange → Lever
  | .normal => .sourceEncoding
  | .keepAlive => .frameRateResolutionAggregation
  | .redundancy => .redundancy
  | .stop => .none

/-- In the normal range, down fast and up slowly. -/
@[req "REQ-26114-10.6-004"]
def normalRangeStep (current target slowStep : Nat) : Nat :=
  if target < current then target else min target (current + slowStep)

/-- Redundancy is only added after the rate has been lowered at least to the Minimum Desired
Bandwidth. -/
def redundancyFirstReduce (b : RateBwInfo) (rate : Nat) (degraded : Bool) : Bool :=
  degraded && decide (rate ≤ b.minDesired)

end FiveGLean.TS26114
