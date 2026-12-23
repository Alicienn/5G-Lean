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

/-- On entering connected mode, with `neighCellMeasCriteria` in SIB3-NB: the
reference is the last serving cell result, and T326 starts unless the relaxed
monitoring criterion was fulfilled. -/
@[req "REQ-36331-5.5.8-002"]
def enter (criteria relaxedFulfilled : Bool) (serving : Int) (s : State) : State :=
  if criteria then ⟨serving, !relaxedFulfilled⟩ else s

/-- The value with which T326 is started on entering connected mode: with
`neighCellMeasCriteria` and the relaxed monitoring criterion not fulfilled. -/
@[req "REQ-36331-5.5.8-003"]
def t326OnEnter (criteria relaxedFulfilled : Bool) (tMeasureDeltaP : Nat) : Option Nat :=
  if criteria && !relaxedFulfilled then some tMeasureDeltaP else none

/-- After a measurement the reference follows a drop larger than the
threshold and restarts T326. -/
@[req "REQ-36331-5.5.8-006"]
def measured (criteria : Bool) (nrsrp offset delta : Int) (s : State) : State :=
  let level := nrsrp - offset
  if criteria && decide (delta < s.reference - level) then ⟨level, true⟩ else s

/-- The value with which T326 is started or restarted by that measurement. -/
@[req "REQ-36331-5.5.8-007"]
def t326Start (criteria : Bool) (nrsrp offset delta : Int) (tMeasureDeltaP : Nat)
    (s : State) : Option Nat :=
  if criteria && decide (delta < s.reference - (nrsrp - offset)) then some tMeasureDeltaP
  else none

theorem reference_updated (nrsrp offset delta : Int) (s : State)
    (h : delta < s.reference - (nrsrp - offset)) :
    (measured true nrsrp offset delta s).reference = nrsrp - offset := by
  simp [measured, h]

/-- `referenceLocation` and `distanceThresh` of SIB31-NB, with the distances of
the UE to a fixed reference location and to the serving cell reference location
derived from ephemeris and epoch time. -/
structure Distance where
  moving : Bool
  toFixed : Int
  toMoving : Int
  threshold : Int

/-- The distance condition, for a fixed or a moving reference location. -/
def far (d : Distance) : Bool :=
  decide (d.threshold < if d.moving then d.toMoving else d.toFixed)

/-- Measurements are performed by the level criterion, before the end of the
service announced by `t-Service` (`serviceEnding`, the UE chooses when to
start) or by the distance to the reference location. -/
@[req "REQ-36331-5.5.8-009" "REQ-36331-5.5.8-010" "REQ-36331-5.5.8-011"]
def performs (criteria t326 : Bool) (level threshold : Int) (serviceEnding : Bool)
    (location : Option Distance) : Bool :=
  ((!criteria || t326) && decide (level < threshold)) || serviceEnding || location.any far

end FiveGLean.TS36331.NbConnMeas
