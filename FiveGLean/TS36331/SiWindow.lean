/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.2.3: start of the SI window

Where the window of the `n`-th SI message starts, given the window length `w`
in subframes and the periodicity `T` in radio frames.

Not modelled: the subframes excluded inside the window and NB-IoT.
-/

namespace FiveGLean.TS36331.SiWindow

/-- `x = (n - 1) w`. -/
@[req "REQ-36331-5.2.3-002"]
def offset (n w : Nat) : Nat := (n - 1) * w

/-- The number `m` of SI messages of periodicity 80 ms (8 radio frames) in
`schedulingInfoList` and `schedulingInfoListExt`. -/
@[req "REQ-36331-5.2.3-004"]
def mCount (periodicitiesRf : List Nat) : Nat := (periodicitiesRf.filter (· == 8)).length

/-- `x = m w + (n - 1) w` for positioning SI with `si-posOffset`, `m` being the
number of SI messages of periodicity 80 ms. -/
@[req "REQ-36331-5.2.3-005"]
def posOffset (m n w : Nat) : Nat := m * w + (n - 1) * w

/-- The window starts at subframe `x mod 10` of the frames with
`SFN mod T = x / 10`. -/
@[req "REQ-36331-5.2.3-003"]
def starts (x T sfn subframe : Nat) : Bool :=
  subframe == x % 10 && sfn % T == x / 10

/-- With `si-posOffset` the frame is shifted by 8. -/
@[req "REQ-36331-5.2.3-006"]
def posStarts (x T sfn subframe : Nat) : Bool :=
  subframe == x % 10 && sfn % T == x / 10 + 8

/-- Windows of different SI messages start at different offsets. -/
theorem offset_injective (a b w : Nat) (ha : 0 < a) (hb : 0 < b) (hw : 0 < w)
    (h : offset a w = offset b w) : a = b := by
  have := Nat.eq_of_mul_eq_mul_right hw h
  omega

/-- A window starts exactly once per period. -/
theorem starts_periodic (x T sfn sf : Nat) : starts x T (sfn + T) sf = starts x T sfn sf := by
  simp [starts, Nat.add_mod_right]

-- Third SI message, 20 ms windows: subframe 0 of frames 4, 12, ...
example : starts (offset 3 20) 8 12 0 = true := by decide

end FiveGLean.TS36331.SiWindow
