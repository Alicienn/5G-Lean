/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.8: connected mode measurements of NB-IoT

The NRSRP reference, T326 and when intra and inter frequency measurements are
performed.
-/

namespace FiveGLean.TS36331.NbConnMeas

structure State where
  reference : Int
  t326 : Bool
  deriving Repr, DecidableEq

/-- On entering connected mode. -/
@[req "REQ-36331-5.5.8-001" "REQ-36331-5.5.8-002" "REQ-36331-5.5.8-003"]
def enter (serving : Int) (relaxedFulfilled : Bool) : State := ⟨serving, !relaxedFulfilled⟩

/-- After a measurement the reference follows a drop larger than the
threshold and restarts T326. -/
@[req "REQ-36331-5.5.8-004" "REQ-36331-5.5.8-005" "REQ-36331-5.5.8-006" "REQ-36331-5.5.8-007"]
def measured (criteria : Bool) (nrsrp offset delta : Int) (s : State) : State :=
  let level := nrsrp - offset
  if criteria && decide (delta < s.reference - level) then ⟨level, true⟩ else s

theorem reference_updated (nrsrp offset delta : Int) (s : State)
    (h : delta < s.reference - (nrsrp - offset)) :
    (measured true nrsrp offset delta s).reference = nrsrp - offset := by
  simp [measured, h]

/-- Measurements are triggered by the level, by time to the end of service or
by distance to the reference location. -/
@[req "REQ-36331-5.5.8-008" "REQ-36331-5.5.8-009" "REQ-36331-5.5.8-010" "REQ-36331-5.5.8-011"]
def performs (criteria t326 : Bool) (level threshold : Int) (beforeTService farEnough : Bool) :
    Bool :=
  ((!criteria || t326) && decide (level < threshold)) || beforeTService || farEnough

end FiveGLean.TS36331.NbConnMeas
