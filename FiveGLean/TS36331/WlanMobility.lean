/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.15: WLAN status monitoring

The WLAN status that the UE keeps and reports while it is configured with LWA,
LWIP or RCLWI, and timer T351.

Not modelled: the report message itself, the measurement entries removed on a
failure and the RCLWI release.
-/

namespace FiveGLean.TS36331.Wlan

/-- `status` of `VarWLAN-Status`. -/
inductive Status
  | successfulAssociation
  | failureWlanRadioLink
  | failureWlanUnavailable
  | failureTimeout
  | suspended
  | resumed
  deriving Repr, DecidableEq

/-- `VarWLAN-MobilityConfig` and `VarWLAN-Status`. -/
structure State where
  /-- Monitoring and connection attempts are running. -/
  monitoring : Bool := true
  t351 : Bool := false
  status : Option Status := none
  successReportRequested : Bool := false
  suspendAllowed : Bool := false
  rclwi : Bool := false
  deriving Repr, DecidableEq

/-- What the WLAN side reports, and the timer. -/
inductive Event
  | associated
  | failedRadioLink
  | failedUnavailable
  | temporarilyUnavailable
  | t351Expiry
  deriving Repr, DecidableEq

/-- Successful association: status, stop T351, report if requested (not with
RCLWI). -/
@[req "REQ-36331-5.6.15.4-002" "REQ-36331-5.6.15.4-003" "REQ-36331-5.6.15.4-004"
  "REQ-36331-5.6.15.4-015"]
def onAssociated (s : State) : State × Bool :=
  if s.status == some .suspended then ({ s with status := some .resumed }, true)
  else if s.rclwi then (s, false)
  else ({ s with status := some .successfulAssociation, t351 := false },
    s.successReportRequested)

/-- Failure of all WLANs: status by cause, stop T351 and monitoring, report. -/
@[req "REQ-36331-5.6.15.4-005" "REQ-36331-5.6.15.4-006" "REQ-36331-5.6.15.4-008"
  "REQ-36331-5.6.15.4-011"]
def onFailure (s : State) (st : Status) : State × Bool :=
  ({ s with status := some st, t351 := false, monitoring := false }, true)

/-- One event; the flag says whether a connection status report is sent. -/
@[req "REQ-36331-5.6.15.4-012" "REQ-36331-5.6.15.4-014" "REQ-36331-5.6.15.3-002"
  "REQ-36331-5.6.15.3-004"]
def step (s : State) (e : Event) : State × Bool :=
  if !s.monitoring then (s, false)
  else match e with
    | .associated => onAssociated s
    | .failedRadioLink => onFailure s .failureWlanRadioLink
    | .failedUnavailable => onFailure s .failureWlanUnavailable
    | .temporarilyUnavailable => onSuspend s
    | .t351Expiry => onExpiry s
where
  /-- Temporary unavailability, when suspension is allowed. -/
  onSuspend (s : State) : State × Bool :=
    if s.suspendAllowed then ({ s with status := some .suspended }, true) else (s, false)
  /-- Expiry of T351 (clause 5.6.15.3). -/
  onExpiry (s : State) : State × Bool :=
    if s.t351 then
      ({ s with status := some .failureTimeout, t351 := false, monitoring := false }, true)
    else (s, false)

/-- Once monitoring has stopped, nothing changes and nothing is sent. -/
theorem stopped (s : State) (e : Event) (h : s.monitoring = false) :
    step s e = (s, false) := by
  simp [step, h]

/-- A failure of all WLANs ends monitoring. -/
theorem failure_stops (s : State) (st : Status) :
    (onFailure s st).1.monitoring = false := rfl

end FiveGLean.TS36331.Wlan
