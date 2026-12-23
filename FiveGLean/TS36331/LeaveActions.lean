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
  /-- The UE leaves RRC_INACTIVE (otherwise RRC_CONNECTED). -/
  fromInactive : Bool := false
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
  /-- The `wlan-OffloadConfigCommon` of the RPLMN is broadcast. -/
  wlanCommonBroadcast : Bool := false
  crsChEstConfigured : Bool := false
  inactiveConfigured : Bool := false
  serviceTypeStored : Bool := false
  lwaConfigured : Bool := false
  lwipConfigured : Bool := false
  deriving Repr, DecidableEq

/-- Timers stopped and barring started. -/
structure Timers where
  running : List Nat
  startT302 : Option Nat
  /-- Barring applies to all categories except 0 and 2. -/
  barringAll : Bool
  alleviation : Bool
  discardsPriorities : Bool
  deriving Repr, DecidableEq

/-- The timers that survive leaving. -/
def keptTimers : List Nat := [302, 320, 322, 323, 325, 330, 331]

/-- The timer part of the clause: stop the running timers except T302, T320,
T322, T323, T325, T330 and T331, then handle T320, T323, T302 and T309. -/
@[req "REQ-36331-5.3.12-003" "REQ-36331-5.3.12-007" "REQ-36331-5.3.12-008" "REQ-36331-5.3.12-009"
  "REQ-36331-5.3.12-010"]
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
@[req "REQ-36331-5.3.12-040" "REQ-36331-5.3.12-041" "REQ-36331-5.3.12-042" "REQ-36331-5.3.12-043"
  "REQ-36331-5.3.12-046"]
def wlan (l : Leave) : Wlan :=
  if l.interRat then .release
  else if l.t350Configured then .t350
  else if l.wlanCommonBroadcast then .common else .release

/-- What the UE does besides timers and radio resources. -/
inductive Act
  | releaseCrsChEst
  | discardInactiveContext
  /-- Discard KeNB, KRRCenc, KRRCint and KUPenc. -/
  | discardKeys
  | releaseInactiveConfig
  | indicateIdleSuspension
  | indicateSuspension
  | indicateRelease (cause : Nat)
  | releaseServiceType
  /-- Upper layers clear the stored application layer measurement
  configuration. -/
  | clearAppLayerConfig
  | discardAppLayerReports
  | stopAppLayerReports
  | wlan (rule : Wlan)
  | discardSegments
  | releaseLwa
  | releaseLwip
  deriving Repr, DecidableEq

private def when_ (b : Bool) (a : List Act) : List Act := if b then a else []

/-- The actions of clause 5.3.12 on contexts, upper layers and configurations,
in the order of the clause; `cause` is the release cause. -/
@[req "REQ-36331-5.3.12-011" "REQ-36331-5.3.12-024" "REQ-36331-5.3.12-025" "REQ-36331-5.3.12-027"
  "REQ-36331-5.3.12-028" "REQ-36331-5.3.12-029" "REQ-36331-5.3.12-035" "REQ-36331-5.3.12-036"
  "REQ-36331-5.3.12-037" "REQ-36331-5.3.12-038" "REQ-36331-5.3.12-039" "REQ-36331-5.3.12-047"
  "REQ-36331-5.3.12-048" "REQ-36331-5.3.12-049"]
def actions (l : Leave) (cause : Nat) : List Act :=
  when_ l.crsChEstConfigured [.releaseCrsChEst] ++
  (if l.suspension then
    [if l.fiveGc then .indicateIdleSuspension else .indicateSuspension]
  else
    when_ l.fromInactive [.discardInactiveContext, .discardKeys] ++
    when_ l.inactiveConfigured [.releaseInactiveConfig] ++ [.indicateRelease cause]) ++
  when_ l.serviceTypeStored [.releaseServiceType] ++
  [.clearAppLayerConfig, .discardAppLayerReports, .stopAppLayerReports, .wlan (wlan l),
    .discardSegments] ++
  when_ l.lwaConfigured [.releaseLwa] ++ when_ l.lwipConfigured [.releaseLwip]

/-- A suspension keeps the inactive context and the keys. -/
theorem suspension_keeps_context (l : Leave) (c : Nat) (h : l.suspension = true) :
    Act.discardKeys ∉ actions l c := by
  have w : ∀ b a, Act.discardKeys ∉ a → Act.discardKeys ∉ when_ b a := by
    intro b a ha
    cases b <;> simp [when_, ha]
  cases h5 : l.fiveGc <;> simp [actions, h, h5, w]

/-- The identities stored on suspension follow the UE kind. -/
inductive Identity
  | iRntis
  | resumeIdentity
  deriving Repr, DecidableEq

/-- Which identities are stored: the full and short I-RNTI for a BL UE or UE in
CE connected to 5GC, else the `resumeIdentity`. -/
@[req "REQ-36331-5.3.12-018" "REQ-36331-5.3.12-019"]
def storedIdentity (bl5gc : Bool) : Identity := if bl5gc then .iRntis else .resumeIdentity

end FiveGLean.TS36331.LeaveActions
