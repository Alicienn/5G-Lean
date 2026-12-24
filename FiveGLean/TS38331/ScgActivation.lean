/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.5.13a and 5.3.5.13b: SCG activation and deactivation

The UE actions when an SCG is activated or deactivated: radio link monitoring,
beam failure detection, the T310 and T312 timers, the SRB3 entities and the
random access on the PSCell. The requirement numbers are those of clause
5.3.5.13.8 because the converted specification attaches these clauses to it.
-/

namespace FiveGLean.TS38331.ScgActivation

open FiveGLean.Spec

/-- The monitoring state of an SCG. -/
structure Scg where
  activated : Bool := true
  rlmRunning : Bool := true
  bfdRunning : Bool := true
  t310 : Bool := false
  t312 : Bool := false
  n310 : Nat := 0
  n311 : Nat := 0
  deriving Repr, DecidableEq

/-- Indications and instructions. -/
inductive Action where
  | indicateActivated
  | indicateDeactivated
  | resumeRlm
  | resumeBfd
  | startBfd
  | stopBfd
  | discardSrb3Sdus
  | reestablishSrb3Rlc
  | randomAccessPscell
  deriving Repr, DecidableEq

/-- The activation actions: consider the SCG activated, resume radio link
monitoring and beam failure detection. -/
def activateMonitoring (s : Scg) : Scg :=
  { s with activated := true, rlmRunning := true, bfdRunning := true }

/-- Activation of an SCG that was deactivated: monitoring that was stopped is
resumed and lower layers are told. -/
def resume (s : Scg) : Scg × List Action :=
  if s.activated then (s, [])
  else (activateMonitoring s,
    (if s.rlmRunning then [] else [.resumeRlm]) ++ (if s.bfdRunning then [] else [.resumeBfd]) ++
      [.indicateActivated])

/-- The activation procedure: when the UE still has an SCG after the message and
it was deactivated, the SCG is considered activated, stopped monitoring is
resumed and lower layers are told. -/
@[req "REQ-38331-5.3.5.13.8-051" "REQ-38331-5.3.5.13.8-052" "REQ-38331-5.3.5.13.8-053"
  "REQ-38331-5.3.5.13.8-054"]
def activate (configuredAfter : Bool) (s : Scg) : Scg × List Action :=
  if configuredAfter then resume s else (s, [])

/-- After an activation the SCG is activated and monitored. -/
theorem activate_monitored (s : Scg) (h : s.activated = false) :
    (activate true s).1.activated = true ∧ (activate true s).1.rlmRunning = true ∧
      (activate true s).1.bfdRunning = true := by
  simp [activate, resume, h, activateMonitoring]

/-- Deactivation with `bfd-and-RLM`: radio link monitoring is performed and
lower layers are told to detect beam failures. -/
@[req "REQ-38331-5.3.5.13.8-058" "REQ-38331-5.3.5.13.8-059"]
def deactivateMonitored (bfdAndRlm : Bool) (s : Scg) : Scg × List Action :=
  if bfdAndRlm then ({ s with rlmRunning := true, bfdRunning := true }, [.startBfd])
  else (s, [])

/-- Deactivation without `bfd-and-RLM`: stop monitoring and the T310 and T312
timers and reset the counters. -/
@[req "REQ-38331-5.3.5.13.8-060" "REQ-38331-5.3.5.13.8-061" "REQ-38331-5.3.5.13.8-062"
  "REQ-38331-5.3.5.13.8-063"]
def deactivateUnmonitored (bfdAndRlm : Bool) (s : Scg) : Scg × List Action :=
  if bfdAndRlm then (s, [])
  else ({ s with rlmRunning := false, bfdRunning := false, t310 := false, t312 := false,
                 n310 := 0, n311 := 0 }, [.stopBfd])

/-- SRB3 is flushed when the UE was connected with the SCG activated, and SRB3
was configured and is not to be released. -/
@[req "REQ-38331-5.3.5.13.8-065" "REQ-38331-5.3.5.13.8-066"]
def flushSrb3 (wasConnectedActivated srb3Configured srb3Released : Bool) : List Action :=
  if wasConnectedActivated && srb3Configured && !srb3Released then
    [.discardSrb3Sdus, .reestablishSrb3Rlc]
  else []

/-- SCG deactivation: the SCG is considered deactivated and lower layers are
told, then the monitoring follows `bfd-and-RLM` and SRB3 is flushed. -/
@[req "REQ-38331-5.3.5.13.8-056" "REQ-38331-5.3.5.13.8-057"]
def deactivate (bfdAndRlm wasConnected srb3Configured srb3Released : Bool) (s : Scg) :
    Scg × List Action :=
  let m := deactivateMonitored bfdAndRlm { s with activated := false }
  let u := deactivateUnmonitored bfdAndRlm m.1
  (u.1, .indicateDeactivated :: m.2 ++ u.2
    ++ flushSrb3 (wasConnected && s.activated) srb3Configured srb3Released)

/-- A deactivated SCG without `bfd-and-RLM` has no running T310 or T312 and
is not monitored. -/
theorem deactivate_without_bfd (w c k : Bool) (s : Scg) :
    (deactivate false w c k s).1.rlmRunning = false ∧ (deactivate false w c k s).1.t310 = false ∧
      (deactivate false w c k s).1.t312 = false := by
  simp [deactivate, deactivateMonitored, deactivateUnmonitored]

/-- Without `bfd-and-RLM` the counters are reset too. -/
@[req "REQ-38331-5.3.5.13.8-064"]
theorem counters_reset_without_bfd (w c k : Bool) (s : Scg) :
    (deactivate false w c k s).1.n310 = 0 ∧ (deactivate false w c k s).1.n311 = 0 := by
  simp [deactivate, deactivateMonitored, deactivateUnmonitored]

/-- On activation of a previously deactivated SCG, random access is needed when
`bfd-and-RLM` was not configured before the message or the lower layers ask for
it. -/
@[req "REQ-38331-5.3.5.13.8-072"]
def randomAccessNeeded (wasDeactivated bfdAndRlm lowerNeedsRa : Bool) : Bool :=
  wasDeactivated && (!bfdAndRlm || lowerNeedsRa)

/-- Activation triggered by a reconfiguration or an E-UTRA reconfiguration of a
previously deactivated SCG. -/
@[req "REQ-38331-5.3.5.13.8-068" "REQ-38331-5.3.5.13.8-069" "REQ-38331-5.3.5.13.8-070"
  "REQ-38331-5.3.5.13.8-071"]
def activateOnReconfiguration (bfdAndRlm lowerNeedsRa : Bool) (s : Scg) : Scg × List Action :=
  let r := resume s
  (r.1, r.2 ++ (if randomAccessNeeded (!s.activated) bfdAndRlm lowerNeedsRa then
    [.randomAccessPscell] else []))

/-- Random access is only ordered on activation of a deactivated SCG. -/
theorem random_access_only_on_activation (b r : Bool) (s : Scg)
    (h : Action.randomAccessPscell ∈ (activateOnReconfiguration b r s).2) :
    s.activated = false ∧ (b = false ∨ r = true) := by
  unfold activateOnReconfiguration resume randomAccessNeeded at h
  obtain ⟨a, rl, bf, t310, t312, n310, n311⟩ := s
  cases a <;> cases rl <;> cases bf <;> cases b <;> cases r <;> simp at h ⊢

/-! ## FR2 UL gap (5.3.5.13c) -/

/-- The UE's FR2 UL gap configuration: UGRP and gap length in ms and
`gapOffset`. -/
structure UlGap where
  ugrp : Nat
  gapOffset : Nat
  deriving Repr, DecidableEq

/-- `SFN mod T = FLOOR(gapOffset/10)` with `T = CEIL(UGRP/10)`, and the
subframe `gapOffset mod 10` for a UGRP longer than 5 ms, else `gapOffset` or
`gapOffset + 5`. -/
def UlGap.starts (g : UlGap) (sfn subframe : Nat) : Bool :=
  sfn % ((g.ugrp + 9) / 10) == g.gapOffset / 10 &&
  (if g.ugrp > 5 then subframe == g.gapOffset % 10
   else subframe == g.gapOffset || subframe == g.gapOffset + 5)

#guard ({ ugrp := 40, gapOffset := 23 } : UlGap).starts 2 3
#guard !({ ugrp := 40, gapOffset := 23 } : UlGap).starts 2 4
-- With UGRP 5 ms the gap starts twice per radio frame.
#guard ({ ugrp := 5, gapOffset := 1 } : UlGap).starts 0 1
#guard ({ ugrp := 5, gapOffset := 1 } : UlGap).starts 0 6

end FiveGLean.TS38331.ScgActivation
