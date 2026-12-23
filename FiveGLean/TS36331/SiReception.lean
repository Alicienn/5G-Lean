/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.2.3, 5.2.3a and 5.2.3b: reception of SI messages

The window start of BL, CE, NB-IoT and MBMS-dedicated acquisition and the
subframes that are not used inside a window.
-/

namespace FiveGLean.TS36331.SiReception

/-- The `x` of an ordinary message and of positioning SI with offset. -/
@[req "REQ-36331-5.2.3-008" "REQ-36331-5.2.3-011" "REQ-36331-5.2.3-012"]
def x (m n w : Nat) : Nat := m * w + (n - 1) * w

/-- NB-IoT: the window starts in the frames with
`(1024 H-SFN + SFN) mod T = x / 10 + offset`. -/
@[req "REQ-36331-5.2.3-009"]
def nbStarts (v T hsfn sfn offset subframe : Nat) : Bool :=
  subframe == 0 && (1024 * hsfn + sfn) % T == v / 10 + offset

/-- BL and CE: subframe 0 of the frames with `SFN mod T = x / 10`. -/
@[req "REQ-36331-5.2.3-010"]
def brStarts (v T sfn subframe : Nat) : Bool := subframe == 0 && sfn % T == v / 10

/-- Positioning SI with `si-posOffset` is shifted by 8 frames. -/
@[req "REQ-36331-5.2.3-013"]
def brPosStarts (v T sfn subframe : Nat) : Bool := subframe == 0 && sfn % T == v / 10 + 8

theorem br_periodic (v T sfn sf : Nat) : brStarts v T (sfn + T) sf = brStarts v T sfn sf := by
  simp [brStarts, Nat.add_mod_right]

/-- A normal acquisition: subframe `a = x mod 10` of the frames with
`SFN mod T = x / 10`. -/
@[req "REQ-36331-5.2.3-017" "REQ-36331-5.2.3-018" "REQ-36331-5.2.3-019"]
def starts (n w T sfn subframe : Nat) : Bool :=
  subframe == x 0 n w % 10 && sfn % T == x 0 n w / 10

/-- A subframe of the window. -/
structure Subframe where
  sfn : Nat
  index : Nat
  mbsfn : Bool
  uplinkTdd : Bool
  deriving Repr, DecidableEq

/-- Excluded from reception. -/
@[req "REQ-36331-5.2.3-020" "REQ-36331-5.2.3-021" "REQ-36331-5.2.3-022" "REQ-36331-5.2.3-023"]
def excluded (s : Subframe) : Bool :=
  s.mbsfn || (s.index == 5 && s.sfn % 2 == 0) || s.uplinkTdd

/-- The subframes used in a window. -/
@[req "REQ-36331-5.2.3-014" "REQ-36331-5.2.3-016"]
def usable (window : List Subframe) : List Subframe := window.filter fun s => !excluded s

theorem usable_not_excluded (w : List Subframe) : ∀ s ∈ usable w, excluded s = false := by
  intro s hs
  simpa using (List.mem_filter.mp hs).2

/-- With too few subframes in one set of radio frames, the following ones are
used too. -/
@[req "REQ-36331-5.2.3-015"]
def framesNeeded (perSet needed : Nat) : Nat := (needed + perSet - 1) / perSet

/-- The UE shall. -/
@[req "REQ-36331-5.2.3-001" "REQ-36331-5.2.3-007"]
def acquire (window : List Subframe) : List Subframe := usable window

end FiveGLean.TS36331.SiReception
