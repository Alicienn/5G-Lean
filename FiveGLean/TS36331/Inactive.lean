/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.8.7 and 5.2.2.9: entering RRC_INACTIVE, SIB2 flags

The actions on entering RRC_INACTIVE, and the indications of SIB2 that are
forwarded to upper layers or reported absent.

Not modelled: the UE Inactive AS Context contents and the access barring
alleviation.
-/

namespace FiveGLean.TS36331.Inactive

/-- The UE timers that the procedure touches, and the radio bearers. -/
structure State where
  macReset : Bool := false
  /-- Running timers, by number. -/
  timers : List Nat := []
  /-- Radio bearers not suspended; `0` is SRB0. -/
  active : List Nat := []
  suspendedIndicated : Bool := false
  inactive : Bool := false
  deriving Repr, DecidableEq

/-- Timers that keep running. -/
def keeps : List Nat := [302, 309, 320, 323, 325, 330]

/-- Entering RRC_INACTIVE: reset MAC, stop the timers except the listed ones,
start T302 when a `waitTime` came with the release, stop T309, start T380,
suspend all bearers except SRB0 and tell upper layers. -/
@[req "REQ-36331-5.3.8.7-002" "REQ-36331-5.3.8.7-003" "REQ-36331-5.3.8.7-005"
  "REQ-36331-5.3.8.7-007"]
def enter (s : State) (waitTime : Bool) : State :=
  let kept := (s.timers.filter keeps.contains).filter fun t => t != 309
  { macReset := true,
    timers := kept ++ (if waitTime then [302] else []) ++ [380],
    active := s.active.filter fun b => b == 0,
    suspendedIndicated := true,
    inactive := true }

/-- The bearer and timer part of the same procedure. -/
@[req "REQ-36331-5.3.8.7-016" "REQ-36331-5.3.8.7-017" "REQ-36331-5.3.8.7-019"
  "REQ-36331-5.3.8.7-020"]
def onSuspendRelease (s : State) (waitTime : Bool) : State := enter s waitTime

/-- Only SRB0 stays. -/
theorem only_srb0 (s : State) (w : Bool) : ∀ b ∈ (enter s w).active, b = 0 := by
  intro b hb
  simpa using (List.mem_filter.mp hb).2

/-- T380 runs afterwards and T309 does not. -/
theorem timers_after (s : State) (w : Bool) :
    380 ∈ (enter s w).timers ∧ 309 ∉ (enter s w).timers := by
  constructor
  · simp [enter]
  · cases w <;> simp [enter, keeps]

/-- What upper layers get for an optional indication of SIB2: its value, or that
it is absent. -/
@[req "REQ-36331-5.2.2.9-009" "REQ-36331-5.2.2.9-010" "REQ-36331-5.2.2.9-011"
  "REQ-36331-5.2.2.9-012"]
def forwardIndication (present : Option Nat) : Option Nat := present

/-- The user plane CIoT and RLOS indications, same rule. -/
@[req "REQ-36331-5.2.2.9-013" "REQ-36331-5.2.2.9-014" "REQ-36331-5.2.2.9-025"]
def forwardUpRlos (up rlos : Option Nat) : Option Nat × Option Nat := (up, rlos)

end FiveGLean.TS36331.Inactive
