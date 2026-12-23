/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.12: timers, barring, identities and WLAN configuration
when leaving RRC_CONNECTED or RRC_INACTIVE

The conditional reconfiguration clean up and the stored AS context are in
`Leaving.lean`.
-/

namespace FiveGLean.TS36331.LeaveActions

/-- Why and how the UE leaves. -/
structure Leave where
  suspension : Bool := false
  /-- From RRC_INACTIVE by a release carrying `idleModeMobilityControlInfo` or
  `altFreqPriorities`. -/
  inactiveReleaseWithPriorities : Bool := false
  /-- `waitTime` of a release to RRC_IDLE. -/
  waitTime : Option Nat := none
  fiveGc : Bool := false
  /-- Mobility from E-UTRA or an inter-RAT cell while T311 runs, or an
  inter-RAT reselection from RRC_INACTIVE. -/
  interRat : Bool := false
  running : List Nat := []
  t350Configured : Bool := false
  deriving Repr, DecidableEq

/-- The timers that survive leaving. -/
@[req "REQ-36331-5.3.12-010"]
def keptTimers : List Nat := [302, 320, 322, 323, 325, 330, 331]

/-- Timers stopped and barring started. -/
structure Timers where
  running : List Nat
  startT302 : Option Nat
  /-- Barring applies to all categories except 0 and 2. -/
  barringAll : Bool
  alleviation : Bool
  discardsPriorities : Bool
  deriving Repr, DecidableEq

/-- The timer part of the clause. -/
@[req "REQ-36331-5.3.12-003" "REQ-36331-5.3.12-007" "REQ-36331-5.3.12-008"
  "REQ-36331-5.3.12-009"]
def timers (l : Leave) : Timers :=
  let t302 := l.running.contains 302
  let t309 := l.running.contains 309
  let priorities := !l.inactiveReleaseWithPriorities
  let base := l.running.filter fun t => keptTimers.contains t
  let base := if priorities then base.filter fun t => t != 320 && t != 323 else base
  match l.waitTime with
  | some w => ⟨base, some w, true, t309, priorities⟩
  | none =>
    ⟨base.filter (· != 302), none, false, (t302 && l.fiveGc) || t309, priorities⟩

/-- A wait time keeps T302 running with the new value. -/
theorem wait_time (l : Leave) (w : Nat) (h : l.waitTime = some w) :
    (timers l).startT302 = some w ∧ (timers l).barringAll = true := by
  simp [timers, h]

/-- T309 never survives. -/
theorem t309_stopped (l : Leave) : 309 ∉ (timers l).running := by
  unfold timers
  cases l.waitTime <;> cases l.inactiveReleaseWithPriorities <;>
    simp [keptTimers]

/-- What is done on the WLAN configuration. -/
inductive Wlan
  /-- Start T350 and apply `rclwi-Configuration` or the SIB17 identities. -/
  | t350
  /-- Release the dedicated configuration and apply the common one. -/
  | common
  /-- Release the dedicated configuration. -/
  | release
  deriving Repr, DecidableEq

/-- Which WLAN rule applies. -/
@[req "REQ-36331-5.3.12-040" "REQ-36331-5.3.12-041" "REQ-36331-5.3.12-042"
  "REQ-36331-5.3.12-043"]
def wlan (l : Leave) : Wlan :=
  if l.interRat then .release else if l.t350Configured then .t350 else .common

/-- The common WLAN configuration or a release. -/
@[req "REQ-36331-5.3.12-046"]
theorem inter_rat_releases (l : Leave) (h : l.interRat = true) : wlan l = .release := by
  simp [wlan, h]

/-- What upper layers are told about measurement reports and segments. -/
structure Clears where
  applicationConfig : Bool := true
  applicationReports : Bool := true
  notConfiguredForReports : Bool := true
  segments : Bool := true
  lwa : Bool := true
  lwip : Bool := true
  crsChEst : Bool := true
  deriving Repr, DecidableEq

/-- Everything listed is discarded on every leave. -/
@[req "REQ-36331-5.3.12-037" "REQ-36331-5.3.12-038" "REQ-36331-5.3.12-039"
  "REQ-36331-5.3.12-047"]
def clears : Clears := {}

/-- The LWA, LWIP and CRS channel estimation releases. -/
@[req "REQ-36331-5.3.12-048" "REQ-36331-5.3.12-049" "REQ-36331-5.3.12-011"]
theorem releases_all : clears.lwa ∧ clears.lwip ∧ clears.crsChEst := by
  exact ⟨rfl, rfl, rfl⟩

/-- How upper layers learn of a suspension. -/
inductive Indication
  | idleSuspension
  | suspension
  | release (cause : Nat)
  deriving Repr, DecidableEq

/-- The indication to upper layers. -/
@[req "REQ-36331-5.3.12-024" "REQ-36331-5.3.12-025" "REQ-36331-5.3.12-035"]
def indication (l : Leave) (cause : Nat) : Indication :=
  if l.suspension then if l.fiveGc then .idleSuspension else .suspension else .release cause

/-- The identities stored on suspension follow the UE kind. -/
inductive Identity
  | iRntis
  | resumeIdentity
  deriving Repr, DecidableEq

/-- Which identities are stored. -/
@[req "REQ-36331-5.3.12-018" "REQ-36331-5.3.12-019"]
def storedIdentity (bl5gc : Bool) : Identity := if bl5gc then .iRntis else .resumeIdentity

end FiveGLean.TS36331.LeaveActions
