/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.8.7: entering RRC_INACTIVE

The actions on entering RRC_INACTIVE.

Not modelled: the UE Inactive AS Context contents and the access barring
alleviation.
-/

namespace FiveGLean.TS36331.Inactive

/-- The UE timers that the procedure touches, and the radio bearers. -/
structure State where
  macReset : Bool := false
  defaultMacReleased : Bool := false
  /-- Running timers, by number. -/
  timers : List Nat := []
  /-- Established radio bearers; `0` is SRB0. -/
  bearers : List Nat := []
  /-- Radio bearers not suspended. -/
  active : List Nat := []
  rlcReestablished : List Nat := []
  suspendedIndicated : Bool := false
  inactive : Bool := false

/-- Timers that keep running. -/
def keeps : List Nat := [302, 309, 320, 323, 325, 330]

/-- The timers on entering RRC_INACTIVE: all but the listed ones stop, T309 too,
and T302 starts when a `waitTime` came with the release. -/
@[req "REQ-36331-5.3.8.7-003" "REQ-36331-5.3.8.7-005" "REQ-36331-5.3.8.7-007"]
def timersOnEnter (running : List Nat) (waitTime : Bool) : List Nat :=
  ((running.filter keeps.contains).filter fun t => t != 309) ++ (if waitTime then [302] else [])

/-- Entering RRC_INACTIVE: reset MAC, release the default MAC configuration and
re-establish RLC. -/
@[req "REQ-36331-5.3.8.7-002" "REQ-36331-5.3.8.7-004"]
def enter (s : State) (waitTime : Bool) : State :=
  { s with
    macReset := true
    defaultMacReleased := true
    timers := timersOnEnter s.timers waitTime
    rlcReestablished := s.bearers.filter fun b => b != 0 }

/-- The bearer, timer and upper layer part: start T380 when a periodic RNAU
timer is configured, suspend all bearers except SRB0, tell upper layers and
enter RRC_INACTIVE. -/
@[req "REQ-36331-5.3.8.7-016" "REQ-36331-5.3.8.7-017" "REQ-36331-5.3.8.7-019"
  "REQ-36331-5.3.8.7-020"]
def onSuspendRelease (s : State) (waitTime periodicRnau : Bool) : State :=
  let r := enter s waitTime
  { r with
    timers := r.timers ++ (if periodicRnau then [380] else [])
    active := r.active.filter fun b => b == 0
    suspendedIndicated := true
    inactive := true }

/-- Only SRB0 stays. -/
theorem only_srb0 (s : State) (w p : Bool) : ∀ b ∈ (onSuspendRelease s w p).active, b = 0 := by
  intro b hb
  simpa using (List.mem_filter.mp hb).2

/-- T309 does not run afterwards. -/
theorem t309_stopped (s : State) (w p : Bool) : 309 ∉ (onSuspendRelease s w p).timers := by
  cases w <;> cases p <;> simp [onSuspendRelease, enter, timersOnEnter, keeps]

end FiveGLean.TS36331.Inactive
