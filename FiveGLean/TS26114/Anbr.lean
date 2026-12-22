/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26114.RateControl

/-!
# TS 26.114 clause 10.7: access network bit rate recommendation (ANBR)

The conceptual ANBR and ANBRQ messages, the value they stand for under the session limits, the
validity of a recommendation and the reactions on the uplink and the downlink.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-- The direction of a local access bearer. -/
inductive Direction where
  | uplink | downlink
  deriving DecidableEq, Repr

/-- A conceptual recommendation: one per bearer and direction, covering the sum of the RTP
streams of the bearer, including IP and higher layer overhead and RTCP. -/
@[req "REQ-26114-10.7.1-001" "REQ-26114-10.7.1-006"]
structure Anbr where
  bearer : Nat
  dir : Direction
  rate : Nat
  deriving DecidableEq, Repr

/-- ANBRQ asks for an update only before raising the bit rate. -/
@[req "REQ-26114-10.7.1-002" "REQ-26114-10.7.1-003"]
def anbrqAllowed (wanted current : Nat) : Bool := decide (current < wanted)

/-- The access technologies with a mapping of the conceptual messages. -/
inductive AccessMapping where
  | lte | nr | wlan
  deriving DecidableEq, Repr

/-- The name of the message, when one is defined: the MAC control elements of LTE and NR. Each
access has its own mapping, not necessarily one to one. -/
@[req "REQ-26114-10.7.1-004" "REQ-26114-10.7.1-005" "REQ-26114-10.7.4-001"
  "REQ-26114-10.7.5-001"]
def anbrMessage : AccessMapping → Option String
  | .lte | .nr => some "Recommended bit rate MAC CE"
  | .wlan => none

/-- The rate queried counts all the L2 and above headers. -/
@[req "REQ-26114-10.7.1-007"]
def queriedRate (ipRate l2AndAboveOverhead : Nat) : Nat := ipRate + l2AndAboveOverhead

/-- ANBR is a recommendation: above the lowest session limit (`b=`, `a=bw-info`, codec, MBR;
GBR is not a maximum) it stands for that limit, and it then snaps to the next lower signalled
codec rate. -/
@[req "REQ-26114-10.7.2-001" "REQ-26114-10.7.2-002"]
def anbrTarget (limits codecRates : List Nat) (anbr : Nat) : Option Nat :=
  (codecRates.filter fun r => decide (r ≤ allowedRate anbr limits)).max?

@[req "REQ-26114-10.7.2-001"]
theorem anbrTarget_le_limits (limits rates : List Nat) (anbr r l : Nat)
    (h : anbrTarget limits rates anbr = some r) (hl : l ∈ limits) : r ≤ l := by
  have hr := List.max?_mem h
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  exact Nat.le_trans hr.2 (allowedRate_le anbr limits l hl)

/-- What a terminal does with a recommendation. -/
inductive AnbrAction where
  | adapt | ignore | stopRtp
  deriving DecidableEq, Repr

/-- Zero recommends stopping RTP on the bearer without renegotiation, except on the bearer of
the first audio line. With a GBR bearer a value below GBR may be ignored. -/
@[req "REQ-26114-10.7.2-003" "REQ-26114-10.7.2-004"]
def anbrAction (rate gbr : Nat) (firstAudio ignoreBelowGbr : Bool) : AnbrAction :=
  if rate = 0 then (if firstAudio then .ignore else .stopRtp)
  else if ignoreBelowGbr && decide (rate < gbr) then .ignore
  else .adapt

@[req "REQ-26114-10.7.2-004"]
theorem firstAudio_never_stops (rate gbr : Nat) (ig : Bool) :
    anbrAction rate gbr true ig ≠ .stopRtp := by
  unfold anbrAction
  repeat' split
  all_goals simp_all

/-- RTCP goes on, when enabled, while RTP is stopped. -/
@[req "REQ-26114-10.7.2-005"]
def rtcpContinues (rtcpEnabled _rtpStopped : Bool) : Bool := rtcpEnabled

/-- The events that end the validity of a recommendation. -/
inductive ValidityEnd where
  | newAnbr (bearer : Nat) (dir : Direction) (rate : Nat)
  | bearerClosed (bearer : Nat)
  | sessionChanged
  deriving DecidableEq, Repr

/-- The recommendation in force after an event: replaced by one for the same bearer and
direction, dropped when the bearer closes or the session changes. -/
@[req "REQ-26114-10.7.3.1-003"]
def afterEvent (cur : Option Anbr) : ValidityEnd → Option Anbr
  | .newAnbr b d r =>
    match cur with
    | some a => if a.bearer = b ∧ a.dir = d then some ⟨b, d, r⟩ else some a
    | none => some ⟨b, d, r⟩
  | .bearerClosed b => cur.filter (·.bearer != b)
  | .sessionChanged => none

/-- The terminal adapts to the lowest of the recommendation and the other triggers, speech and
video alike. -/
@[req "REQ-26114-10.7.3.1-001" "REQ-26114-10.7.3.1-002"]
def combinedTarget (negotiated : Nat) (anbr : Option Anbr) (others : List Nat) : Nat :=
  allowedRate negotiated ((anbr.map (·.rate)).toList ++ others)

/-- ANBR and a "Request max" message for the sending direction combine as their minimum. -/
@[req "REQ-26114-10.7.3.2-001"]
def combinedUplink (anbr requestMax : Nat) : Nat := min anbr requestMax

/-- The steps of an uplink adaptation. -/
inductive UplinkStep where
  | switchNow | sendTmmbn (rate : Nat) | waitThenSwitch | query
  deriving DecidableEq, Repr

/-- What the sender does on an uplink recommendation. A reduction is immediate; for video, a
rate below the last TMMBR received makes the sender own the restriction and announce it in
TMMBN; an increase waits for the remote receiver to react to the announcement. Voice switches
at once in both directions. -/
@[req "REQ-26114-10.7.3.2-002" "REQ-26114-10.7.3.2-003" "REQ-26114-10.7.3.2-004"
  "REQ-26114-10.7.3.2-006"]
def onUplinkAnbr (video tmmbrSupported : Bool) (current target : Nat)
    (lastTmmbr : Option Nat) : List UplinkStep :=
  if !video || !tmmbrSupported then [.switchNow]
  else
    let owns := decide (target < lastTmmbr.getD (target + 1))
    let notice := if owns then [.sendTmmbn target] else []
    if target < current then .switchNow :: notice else notice ++ [.waitThenSwitch]

/-- An increase takes every trigger into account, possibly in several steps; the pre-announcing
TMMBN carries the recommendation itself rather than the first step. -/
@[req "REQ-26114-10.7.3.2-005"]
def increaseSteps (current target step : Nat) : List Nat :=
  if _h : current < target ∧ 0 < step then
    min target (current + step) :: increaseSteps (min target (current + step)) target step
  else []
termination_by target - current
decreasing_by omega

#guard increaseSteps 100 250 100 == [200, 250]

/-- On an increase asked by TMMBR or CMR, the sender applies the local uplink limit, and may
first query a recommendation believed stale. -/
@[req "REQ-26114-10.7.3.2-007" "REQ-26114-10.7.3.2-008" "REQ-26114-10.7.3.2-009"
  "REQ-26114-10.7.3.2-010"]
def onIncreaseRequest (requested : Nat) (anbr : Option Nat) (stale anbrqSupported : Bool) :
    Nat × Bool :=
  (min requested (anbr.getD requested), stale && anbrqSupported)

/-- The request a receiver sends on a downlink recommendation: none if the remote sender
already reports a lower limit in TMMBN, which it then owns. -/
@[req "REQ-26114-10.7.3.3-001" "REQ-26114-10.7.3.3-002" "REQ-26114-10.7.3.3-004"]
def downlinkRequest (anbr : Nat) (others : List Nat) (remoteTmmbn : Option Nat) : Option Nat :=
  let target := allowedRate anbr others
  if remoteTmmbn.getD (target + 1) < target then none else some target

/-- On a TMMBN raising the rate while the remote sender owns the restriction, the receiver
reconsiders and asks for less if its triggers say so; it may first query a stale
recommendation. -/
@[req "REQ-26114-10.7.3.3-003" "REQ-26114-10.7.3.3-005"]
def onTmmbn (notified anbr : Nat) (others : List Nat) (stale anbrqSupported : Bool) :
    Option Nat × Bool :=
  (if allowedRate anbr others < notified then some (allowedRate anbr others) else none,
   stale && anbrqSupported)

end FiveGLean.TS26114
