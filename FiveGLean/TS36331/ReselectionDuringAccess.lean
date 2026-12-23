/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.5: cell (re)selection while a connection is being
established or access is barred

Which timers are stopped, what happens to the pending request and what upper
layers are told. The actions of leaving RRC_INACTIVE (5.3.12) are a flag.
-/

namespace FiveGLean.TS36331.ReselectionDuringAccess

/-- The state relevant to the clause. -/
structure State where
  fiveGc : Bool
  inactive : Bool
  running : List Nat
  /-- An `RRCConnectionResumeRequest` was sent and not answered. -/
  resumePending : Bool := false
  earlyReactivation : Bool := false
  deriving Repr, DecidableEq

/-- What the UE does. -/
structure Actions where
  stopped : List Nat := []
  /-- Leave RRC_INACTIVE with release cause `RRC Resume failure`. -/
  leaveInactive : Bool := false
  /-- The actions of 5.3.16.4 (5GC) or 5.3.3.7 (EPC). -/
  barringAlleviation : Bool := false
  resetMac : Bool := false
  releaseMacConfig : Bool := false
  /-- RLC re-established; SRB1 suspended; or the actions of 5.3.3.9a. -/
  reestablishRlc : Bool := false
  suspendSrb1 : Bool := false
  resumeFailureActions : Bool := false
  informUpperLayers : Bool := false
  deriving Repr, DecidableEq

/-- The barring timers of EPC. -/
def barring : List Nat := [302, 303, 305, 306, 308, 395]

/-- 5GC: T309 and T302 running when the cell changes. -/
@[req "REQ-36331-5.3.3.5-002" "REQ-36331-5.3.3.5-003" "REQ-36331-5.3.3.5-004"
  "REQ-36331-5.3.3.5-005"]
def on5gcBarring (s : State) : Actions :=
  let t309 := s.running.contains 309
  let t302 := s.running.contains 302
  if t302 && s.inactive then { stopped := s.running.filter (· == 309), leaveInactive := true }
  else
    { stopped := s.running.filter fun t => t == 309 || t == 302
      barringAlleviation := t302 || t309 }

/-- A failed resume or establishment with T300 running. -/
@[req "REQ-36331-5.3.3.5-009" "REQ-36331-5.3.3.5-010" "REQ-36331-5.3.3.5-011"
  "REQ-36331-5.3.3.5-012"]
def onT300 (s : State) : Actions :=
  if s.resumePending then
    { stopped := [300], resetMac := true
      resumeFailureActions := s.earlyReactivation
      reestablishRlc := !s.earlyReactivation
      suspendSrb1 := !s.earlyReactivation
      informUpperLayers := true }
  else
    { stopped := [300], resetMac := true, releaseMacConfig := true, reestablishRlc := true
      informUpperLayers := true }

/-- The second part of the clause: the request in progress and EPC barring. -/
@[req "REQ-36331-5.3.3.5-006" "REQ-36331-5.3.3.5-007" "REQ-36331-5.3.3.5-008"]
def pending (s : State) : Actions :=
  if s.inactive then { leaveInactive := s.running.contains 300 }
  else
    let stoppedBarring :=
      if s.fiveGc then [] else s.running.filter fun t => barring.contains t
    let base : Actions := if s.running.contains 300 then onT300 s else {}
    { base with stopped := stoppedBarring ++ base.stopped,
                barringAlleviation := !stoppedBarring.isEmpty }

/-- The outcome of a cell reselection: the 5GC barring timers first, then the
pending request. -/
def onReselection (s : State) : Actions :=
  let first : Actions :=
    if s.fiveGc && (s.running.contains 309 || s.running.contains 302) then on5gcBarring s
    else {}
  let rest := pending s
  { rest with
    stopped := first.stopped ++ rest.stopped
    leaveInactive := first.leaveInactive || rest.leaveInactive
    barringAlleviation := first.barringAlleviation || rest.barringAlleviation }

/-- Nothing happens while no relevant timer runs. -/
theorem idle_nothing : onReselection ⟨false, false, [], false, false⟩ = {} := rfl

/-- A UE in RRC_INACTIVE whose resume is in progress leaves it. -/
theorem inactive_resume_fails (s : State) (hi : s.inactive = true)
    (h : s.running.contains 300 = true) : (onReselection s).leaveInactive = true := by
  have h' : (pending s).leaveInactive = true := by
    unfold pending
    rw [hi]
    exact h
  simp only [onReselection, h', Bool.or_true]

/-- Without a pending resume request the MAC configuration is released. -/
@[req "REQ-36331-5.3.3.5-014"]
theorem connection_pending (s : State) (h : s.resumePending = false) :
    (onT300 s).releaseMacConfig = true := by
  simp [onT300, h]

/-- After re-establishing RLC, SRB1 is suspended. -/
@[req "REQ-36331-5.3.3.5-013" "REQ-36331-5.3.3.5-015"]
theorem resume_pending (s : State) (h : s.resumePending = true) (he : s.earlyReactivation = false) :
    (onT300 s).reestablishRlc = true ∧ (onT300 s).suspendSrb1 = true ∧
      (onT300 s).informUpperLayers = true := by
  simp [onT300, h, he]

end FiveGLean.TS36331.ReselectionDuringAccess
