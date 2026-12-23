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
@[req "REQ-38331-5.3.5.13.8-050" "REQ-38331-5.3.5.13.8-051" "REQ-38331-5.3.5.13.8-052"
  "REQ-38331-5.3.5.13.8-053"]
def activateMonitoring (s : Scg) : Scg :=
  { s with activated := true, rlmRunning := true, bfdRunning := true }

/-- Activation after a reconfiguration of a UE with a deactivated SCG. -/
@[req "REQ-38331-5.3.5.13.8-054"]
def activate (s : Scg) : Scg × List Action :=
  if s.activated then (s, [])
  else (activateMonitoring s, [.resumeRlm, .resumeBfd, .indicateActivated])

/-- After an activation the SCG is activated and monitored. -/
@[req "REQ-38331-5.3.5.13.8-068" "REQ-38331-5.3.5.13.8-070" "REQ-38331-5.3.5.13.8-071"]
theorem activate_monitored (s : Scg) (h : s.activated = false) :
    (activate s).1.activated = true ∧ (activate s).1.rlmRunning = true ∧
      (activate s).1.bfdRunning = true := by
  simp [activate, h, activateMonitoring]

/-- Deactivation with `bfd-and-RLM`: monitoring continues. -/
@[req "REQ-38331-5.3.5.13.8-056" "REQ-38331-5.3.5.13.8-057" "REQ-38331-5.3.5.13.8-058"
  "REQ-38331-5.3.5.13.8-059"]
def deactivateMonitored (s : Scg) : Scg × List Action :=
  ({ s with activated := false, rlmRunning := true, bfdRunning := true },
    [.indicateDeactivated, .startBfd])

/-- Deactivation without `bfd-and-RLM`: stop monitoring and the T310 and T312
timers and reset the counters. -/
@[req "REQ-38331-5.3.5.13.8-060" "REQ-38331-5.3.5.13.8-061" "REQ-38331-5.3.5.13.8-062"
  "REQ-38331-5.3.5.13.8-063"]
def deactivateUnmonitored (s : Scg) : Scg × List Action :=
  ({ s with activated := false, rlmRunning := false, bfdRunning := false, t310 := false,
            t312 := false, n310 := 0, n311 := 0 },
    [.indicateDeactivated, .stopBfd])

/-- SRB3 is flushed when the SCG was activated, connected and SRB3 is not to be
released. -/
@[req "REQ-38331-5.3.5.13.8-065" "REQ-38331-5.3.5.13.8-066"]
def flushSrb3 (wasConnectedActivated srb3Kept : Bool) : List Action :=
  if wasConnectedActivated && srb3Kept then [.discardSrb3Sdus, .reestablishSrb3Rlc] else []

/-- SCG deactivation. -/
@[req "REQ-38331-5.3.5.13.8-055"]
def deactivate (bfdAndRlm wasConnectedActivated srb3Kept : Bool) (s : Scg) : Scg × List Action :=
  let r := if bfdAndRlm then deactivateMonitored s else deactivateUnmonitored s
  (r.1, r.2 ++ flushSrb3 (wasConnectedActivated && s.activated) srb3Kept)

/-- A deactivated SCG without `bfd-and-RLM` has no running T310 or T312 and
is not monitored. -/
theorem deactivate_without_bfd (w k : Bool) (s : Scg) :
    (deactivate false w k s).1.rlmRunning = false ∧ (deactivate false w k s).1.t310 = false ∧
      (deactivate false w k s).1.t312 = false := by
  simp [deactivate, deactivateUnmonitored]

/-- Without `bfd-and-RLM` the counters are reset too. -/
@[req "REQ-38331-5.3.5.13.8-064"]
theorem counters_reset_without_bfd (w k : Bool) (s : Scg) :
    (deactivate false w k s).1.n310 = 0 ∧ (deactivate false w k s).1.n311 = 0 := by
  simp [deactivate, deactivateUnmonitored]

/-- Activation triggered by a reconfiguration or an E-UTRA reconfiguration of a
previously deactivated SCG: random access on the PSCell when `bfd-and-RLM` was
not configured or the lower layers need it. -/
@[req "REQ-38331-5.3.5.13.8-067" "REQ-38331-5.3.5.13.8-069"]
def activateOnReconfiguration (bfdAndRlm lowerNeedsRa : Bool) (s : Scg) : Scg × List Action :=
  let r := activate s
  (r.1, r.2 ++ (if !s.activated && (!bfdAndRlm || lowerNeedsRa) then [.randomAccessPscell]
    else []))

/-- Random access is only ordered on activation of a deactivated SCG. -/
@[req "REQ-38331-5.3.5.13.8-072"]
theorem random_access_only_on_activation (b r : Bool) (s : Scg)
    (h : Action.randomAccessPscell ∈ (activateOnReconfiguration b r s).2) :
    s.activated = false ∧ (b = false ∨ r = true) := by
  cases hs : s.activated <;> cases b <;> cases r <;>
    simp_all [activateOnReconfiguration, activate]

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

/-- `ul-GapFR2-Config`: `setup` replaces a configured gap, `release` removes it. -/
@[req "REQ-38331-5.3.5.13.8-073"]
def ulGapConfig (setup : Option UlGap) (_previous : Option UlGap) : Option UlGap := setup

#guard ({ ugrp := 40, gapOffset := 23 } : UlGap).starts 2 3
#guard !({ ugrp := 40, gapOffset := 23 } : UlGap).starts 2 4
-- With UGRP 5 ms the gap starts twice per radio frame.
#guard ({ ugrp := 5, gapOffset := 1 } : UlGap).starts 0 1
#guard ({ ugrp := 5, gapOffset := 1 } : UlGap).starts 0 6

end FiveGLean.TS38331.ScgActivation
