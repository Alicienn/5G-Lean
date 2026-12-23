/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.4: on RRCConnectionSetup and RRCConnectionResume

The timers that are stopped, the availability indications of the setup complete
message and the header compression context on resume.

Not modelled: the security context, the radio configuration (see `UE.lean` and
`Bearers.lean`) and the identities included in the message.
-/

namespace FiveGLean.TS36331.ConnectionSetup

/-- Barring timers of the access classes. -/
@[req "REQ-36331-5.3.3.4-021" "REQ-36331-5.3.3.4-022" "REQ-36331-5.3.3.4-023"
  "REQ-36331-5.3.3.4-024"]
def barringTimers : List Nat := [303, 305, 306, 308]

/-- Reselection priority, offloading, GNSS and redirection timers. -/
@[req "REQ-36331-5.3.3.4-026" "REQ-36331-5.3.3.4-027" "REQ-36331-5.3.3.4-030"
  "REQ-36331-5.3.3.4-031"]
def idleTimers : List Nat := [320, 350, 360, 322]

/-- Idle measurements and the delta configuration of NB-IoT. -/
@[req "REQ-36331-5.3.3.4-032" "REQ-36331-5.3.3.4-034" "REQ-36331-5.3.3.4-036"]
def otherTimers : List Nat := [331, 323, 309]

/-- The running timers after entering RRC_CONNECTED. -/
def stopOnSetup (running : List Nat) : List Nat :=
  running.filter fun t => !([300, 302] ++ barringTimers ++ idleTimers ++ otherTimers).contains t

/-- None of the listed timers is left running. -/
theorem stopped (r : List Nat) (t : Nat)
    (h : t ∈ [300, 302] ++ barringTimers ++ idleTimers ++ otherTimers) :
    t ∉ stopOnSetup r := by
  intro hm
  have h2 := (List.mem_filter.mp hm).2
  rw [List.contains_iff_mem.mpr h] at h2
  cases h2

/-- The reports the UE holds. -/
structure Stored where
  rlfReport : Bool := false
  logMbsfn : Bool := false
  logMeas : Bool := false
  logBt : Bool := false
  logWlan : Bool := false
  connEstFail : Bool := false
  flightPath : Bool := false
  mobilityHistory : Bool := false
  idleMeas : Bool := false
  deriving Repr, DecidableEq

/-- The availability indications of `RRCConnectionSetupComplete`. -/
@[req "REQ-36331-5.3.3.4-076" "REQ-36331-5.3.3.4-077" "REQ-36331-5.3.3.4-078"
  "REQ-36331-5.3.3.4-079"]
structure Available where
  rlfInfo : Bool
  logMbsfn : Bool
  logMeas : Bool
  logBt : Bool
  logWlan : Bool
  connEstFail : Bool
  flightPath : Bool
  mobilityHistory : Bool
  idleMeas : Bool
  deriving Repr, DecidableEq

/-- Each indication is included exactly when the information is stored. -/
@[req "REQ-36331-5.3.3.4-068" "REQ-36331-5.3.3.4-073" "REQ-36331-5.3.3.4-074"
  "REQ-36331-5.3.3.4-075"]
def available (s : Stored) : Available :=
  ⟨s.rlfReport, s.logMbsfn, s.logMeas, s.logBt, s.logWlan, s.connEstFail, s.flightPath,
    s.mobilityHistory, s.idleMeas⟩

/-- What happens to the header compression context of the DRBs on resume. -/
inductive Rohc
  | continued
  | reset
  deriving Repr, DecidableEq

/-- `drb-ContinueROHC` keeps the context, otherwise it is reset. -/
@[req "REQ-36331-5.3.3.4-093" "REQ-36331-5.3.3.4-094" "REQ-36331-5.3.3.4-095"
  "REQ-36331-5.3.3.4-096"]
def resumeRohc (continueRohc : Bool) : Rohc := if continueRohc then .continued else .reset

end FiveGLean.TS36331.ConnectionSetup
