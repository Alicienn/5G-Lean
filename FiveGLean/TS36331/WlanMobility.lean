/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.6.15: WLAN status monitoring

The WLAN status that the UE keeps and reports while it is configured with LWA,
LWIP or RCLWI, and timer T351, as a state machine over what the WLAN side
reports.

Not modelled: the report message itself and the conditions under which a
connection counts as established after a reconfiguration.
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
  /-- The status in the last `WLANConnectionStatusReport`. -/
  lastReported : Option Status := none
  successReportRequested : Bool := false
  /-- `wlan-SuspendResumeAllowed`. -/
  suspendAllowed : Bool := false
  /-- `wlan-SuspendTriggersStatusReport`. -/
  suspendTriggersPdcp : Bool := false
  rclwi : Bool := false
  deriving Repr, DecidableEq

/-- What the UE does besides updating `VarWLAN-Status`. -/
inductive Action
  | report (status : Status)
  | pdcpStatusReport
  /-- Remove the WLAN entries of `VarMeasReportList`. -/
  | removeWlanMeasEntries
  /-- Release `rclwi-Configuration` and tell upper layers to move the traffic
  from WLAN. -/
  | releaseRclwiMoveFromWlan
  deriving Repr, DecidableEq

/-- Send a `WLANConnectionStatusReport` with the current status. -/
def sendReport (s : State) (st : Status) : State × List Action :=
  ({ s with status := some st, lastReported := some st }, [.report st])

/-- Successful association without RCLWI: record it, stop T351 and report it if
requested. -/
@[req "REQ-36331-5.6.15.4-002" "REQ-36331-5.6.15.4-003" "REQ-36331-5.6.15.4-004"]
def onSuccess (s : State) : State × List Action :=
  if s.rclwi then (s, [])
  else if s.successReportRequested then
    sendReport { s with t351 := false } .successfulAssociation
  else ({ s with status := some .successfulAssociation, t351 := false }, [])

/-- A connection established: the success steps and, when the last report said
suspended, the resume report. Both can apply. -/
@[req "REQ-36331-5.6.15.4-015" "REQ-36331-5.6.15.4-016"]
def onAssociated (s : State) : State × List Action :=
  let a := onSuccess s
  if s.suspendAllowed && s.lastReported == some .suspended then
    let b := sendReport a.1 .resumed
    (b.1, a.2 ++ b.2)
  else a

/-- Failure of all WLANs: status by cause, stop T351 and monitoring, report.
The WLAN measurement entries are removed for the UE internal problem, where the
text nests that step. -/
@[req "REQ-36331-5.6.15.4-008" "REQ-36331-5.6.15.4-009"]
def onFailure (s : State) (st : Status) : State × List Action :=
  ({ s with
      status := some st, lastReported := some st, t351 := false, monitoring := false,
      rclwi := false },
    (if st = .failureWlanUnavailable then [.removeWlanMeasEntries] else []) ++ [.report st] ++
      (if s.rclwi then [.releaseRclwiMoveFromWlan] else []))

/-- The UE internal problem removes the WLAN measurement entries. -/
@[req "REQ-36331-5.6.15.4-007"]
theorem unavailable_removes_entries (s : State) :
    .removeWlanMeasEntries ∈ (onFailure s .failureWlanUnavailable).2 := by
  simp [onFailure]

/-- With RCLWI the failure releases it and moves the traffic from WLAN; either
way monitoring ends. -/
@[req "REQ-36331-5.6.15.4-010" "REQ-36331-5.6.15.4-011"]
theorem failure_releases_rclwi (s : State) (st : Status) :
    (.releaseRclwiMoveFromWlan ∈ (onFailure s st).2 ↔ s.rclwi = true) ∧
      (onFailure s st).1.monitoring = false := by
  cases h : s.rclwi <;> by_cases hs : st = .failureWlanUnavailable <;> simp [onFailure, h, hs]

/-- Temporary unavailability, when suspension is allowed. -/
@[req "REQ-36331-5.6.15.4-012" "REQ-36331-5.6.15.4-013" "REQ-36331-5.6.15.4-014"]
def onSuspend (s : State) : State × List Action :=
  if s.suspendAllowed then
    let r := sendReport s .suspended
    (r.1, (if s.suspendTriggersPdcp then [.pdcpStatusReport] else []) ++ r.2)
  else (s, [])

/-- Expiry of T351 (clause 5.6.15.3). -/
@[req "REQ-36331-5.6.15.3-001" "REQ-36331-5.6.15.3-002" "REQ-36331-5.6.15.3-003"
  "REQ-36331-5.6.15.3-004"]
def onExpiry (s : State) : State × List Action :=
  if s.t351 then
    sendReport { s with t351 := false, monitoring := false } .failureTimeout
  else (s, [])

/-- What the WLAN side reports, and the timer. -/
inductive Event
  | associated
  | failedRadioLink
  | failedUnavailable
  | temporarilyUnavailable
  | t351Expiry
  deriving Repr, DecidableEq

/-- One event; nothing happens once monitoring has stopped. The cause of a
failure decides the status. -/
@[req "REQ-36331-5.6.15.4-005" "REQ-36331-5.6.15.4-006"]
def step (s : State) (e : Event) : State × List Action :=
  if !s.monitoring then (s, [])
  else match e with
    | .associated => onAssociated s
    | .failedRadioLink => onFailure s .failureWlanRadioLink
    | .failedUnavailable => onFailure s .failureWlanUnavailable
    | .temporarilyUnavailable => onSuspend s
    | .t351Expiry => onExpiry s

def run (s : State) : List Event → State × List Action
  | [] => (s, [])
  | e :: es =>
    let r := step s e
    let t := run r.1 es
    (t.1, r.2 ++ t.2)

/-- Once monitoring has stopped, nothing changes and nothing is sent, whatever
happens afterwards. -/
theorem stopped (s : State) (h : s.monitoring = false) (es : List Event) :
    run s es = (s, []) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [run, step, h, ih]

/-- T351 does not run once monitoring has stopped. -/
theorem t351_stopped_with_monitoring (s : State) (e : Event)
    (h : s.monitoring = false → s.t351 = false) :
    (step s e).1.monitoring = false → (step s e).1.t351 = false := by
  by_cases hm : s.monitoring = false
  · simpa [step, hm] using h
  · cases e <;>
      simp_all [step, onAssociated, onSuccess, onFailure, onSuspend, onExpiry, sendReport] <;>
      repeat' split <;> simp_all

/-- A resume is reported only on a new association, after a report that said
suspended. -/
theorem resume_only_after_suspension (s : State) (e : Event)
    (h : .report .resumed ∈ (step s e).2) :
    e = .associated ∧ s.lastReported = some .suspended := by
  cases hm : s.monitoring
  · simp [step, hm] at h
  cases e with
  | associated =>
    refine ⟨rfl, ?_⟩
    simp only [step, hm, onAssociated] at h
    by_cases hr : (s.suspendAllowed && s.lastReported == some .suspended) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hr
      exact hr.2
    · exfalso
      cases h1 : s.rclwi <;> cases h2 : s.successReportRequested <;>
        simp [hr, onSuccess, sendReport, h1, h2] at h
  | failedRadioLink => cases h1 : s.rclwi <;> simp [step, hm, onFailure, h1] at h
  | failedUnavailable => cases h1 : s.rclwi <;> simp [step, hm, onFailure, h1] at h
  | temporarilyUnavailable =>
    cases h1 : s.suspendAllowed <;> cases h2 : s.suspendTriggersPdcp <;>
      simp [step, hm, onSuspend, sendReport, h1, h2] at h
  | t351Expiry => cases h1 : s.t351 <;> simp [step, hm, onExpiry, sendReport, h1] at h

end FiveGLean.TS36331.Wlan
