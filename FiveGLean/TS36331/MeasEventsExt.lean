/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.4: the other E-UTRA measurement events

Events C1, C2 (CSI-RS), W1 to W3 (WLAN), V1, V2 (sidelink congestion), H1, H2
(aerial UE), D1, D2 (location) and T1 (time). The inequalities are not part of
the converted text: they were read in the equation objects of the locked
document.
Quantities are integers in a common unit of each event.
-/

namespace FiveGLean.TS36331.MeasEventsExt

/-- Event C1, CSI-RS resource above a threshold: entering condition. -/
@[req "REQ-36331-5.5.4.9-002"]
def c1Enter (mcr ocr hys th : Int) : Bool := decide (th < mcr + ocr - hys)

/-- Event C1, CSI-RS resource above a threshold: leaving condition. -/
@[req "REQ-36331-5.5.4.9-003"]
def c1Leave (mcr ocr hys th : Int) : Bool := decide (mcr + ocr + hys < th)

/-- Event C2, CSI-RS resource offset better than the reference resource: entering condition. -/
@[req "REQ-36331-5.5.4.10-002"]
def c2Enter (mcr ocr mref oref hys off : Int) : Bool := decide (mref + oref + off < mcr + ocr - hys)

/-- Event C2, CSI-RS resource offset better than the reference resource: leaving condition. -/
@[req "REQ-36331-5.5.4.10-003"]
def c2Leave (mcr ocr mref oref hys off : Int) : Bool := decide (mcr + ocr + hys < mref + oref + off)

/-- Event W1, WLAN above a threshold while no mobility set is stored: entering condition. -/
@[req "REQ-36331-5.5.4.11-002"]
def w1Enter (noSet : Bool) (mn hys th : Int) : Bool := noSet && decide (th < mn - hys)

/-- Event W1, WLAN above a threshold while no mobility set is stored: leaving condition. -/
@[req "REQ-36331-5.5.4.11-003"]
def w1Leave (_noSet : Bool) (mn hys th : Int) : Bool := decide (mn + hys < th)

/-- Event W2, the mobility set below one threshold and another WLAN above a second: entering condition. -/
@[req "REQ-36331-5.5.4.12-002"]
def w2Enter (ms mn hys th1 th2 : Int) : Bool := decide (ms + hys < th1) && decide (th2 < mn - hys)

/-- Event W2, the mobility set below one threshold and another WLAN above a second: leaving condition. -/
@[req "REQ-36331-5.5.4.12-003"]
def w2Leave (ms mn hys th1 th2 : Int) : Bool := decide (th1 < ms - hys) || decide (mn + hys < th2)

/-- Event W3, the mobility set below a threshold: entering condition. -/
@[req "REQ-36331-5.5.4.13-002"]
def w3Enter (ms hys th : Int) : Bool := decide (ms + hys < th)

/-- Event W3, the mobility set below a threshold: leaving condition. -/
@[req "REQ-36331-5.5.4.13-003"]
def w3Leave (ms hys th : Int) : Bool := decide (th < ms - hys)

/-- Event V1, channel busy ratio above a threshold: entering condition. -/
@[req "REQ-36331-5.5.4.14-002"]
def v1Enter (ms hys th : Int) : Bool := decide (th < ms - hys)

/-- Event V1, channel busy ratio above a threshold: leaving condition. -/
@[req "REQ-36331-5.5.4.14-003"]
def v1Leave (ms hys th : Int) : Bool := decide (ms + hys < th)

/-- Event V2, channel busy ratio below a threshold: entering condition. -/
@[req "REQ-36331-5.5.4.15-002"]
def v2Enter (ms hys th : Int) : Bool := decide (ms + hys < th)

/-- Event V2, channel busy ratio below a threshold: leaving condition. -/
@[req "REQ-36331-5.5.4.15-003"]
def v2Leave (ms hys th : Int) : Bool := decide (th < ms - hys)

/-- Event H1, aerial UE height above the reference plus offset: entering condition. -/
@[req "REQ-36331-5.5.4.16-002"]
def h1Enter (height hys ref off : Int) : Bool := decide (ref + off < height - hys)

/-- Event H1, aerial UE height above the reference plus offset: leaving condition. -/
@[req "REQ-36331-5.5.4.16-003"]
def h1Leave (height hys ref off : Int) : Bool := decide (height + hys < ref + off)

/-- Event H2, aerial UE height below the reference plus offset: entering condition. -/
@[req "REQ-36331-5.5.4.17-002"]
def h2Enter (height hys ref off : Int) : Bool := decide (height + hys < ref + off)

/-- Event H2, aerial UE height below the reference plus offset: leaving condition. -/
@[req "REQ-36331-5.5.4.17-003"]
def h2Leave (height hys ref off : Int) : Bool := decide (ref + off < height - hys)

/-- Event D1, far from the first reference location and near the second: entering condition. -/
@[req "REQ-36331-5.5.4.20-002"]
def d1Enter (ml1 ml2 hys th1 th2 : Int) : Bool := decide (th1 < ml1 - hys) && decide (ml2 + hys < th2)

/-- Event D1, far from the first reference location and near the second: leaving condition. -/
@[req "REQ-36331-5.5.4.20-003"]
def d1Leave (ml1 ml2 hys th1 th2 : Int) : Bool := decide (ml1 + hys < th1) || decide (th2 < ml2 - hys)

/-- Event T1, time inside the window that starts at the threshold: entering condition. -/
@[req "REQ-36331-5.5.4.21-002"]
def t1Enter (mt start _duration : Int) : Bool := decide (start < mt)

/-- Event T1, time inside the window that starts at the threshold: leaving condition. -/
@[req "REQ-36331-5.5.4.21-003"]
def t1Leave (mt start duration : Int) : Bool := decide (start + duration < mt)

/-- Event D2, the same test as D1 against moving reference locations: entering condition. -/
@[req "REQ-36331-5.5.4.22-002"]
def d2Enter (ml1 ml2 hys th1 th2 : Int) : Bool := d1Enter ml1 ml2 hys th1 th2

/-- Event D2, the same test as D1 against moving reference locations: leaving condition. -/
@[req "REQ-36331-5.5.4.22-003"]
def d2Leave (ml1 ml2 hys th1 th2 : Int) : Bool := d1Leave ml1 ml2 hys th1 th2

/-- With a non-negative hysteresis V1 does not enter and leave at once. -/
theorem v1_exclusive (ms hys th : Int) (h : 0 ≤ hys) :
    ¬ (v1Enter ms hys th = true ∧ v1Leave ms hys th = true) := by
  simp only [v1Enter, v1Leave, decide_eq_true_eq]
  omega

/-- The same for D1. -/
theorem d1_exclusive (ml1 ml2 hys th1 th2 : Int) (h : 0 ≤ hys) :
    ¬ (d1Enter ml1 ml2 hys th1 th2 = true ∧ d1Leave ml1 ml2 hys th1 th2 = true) := by
  simp only [d1Enter, d1Leave, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- A T1 window with a non-negative duration: once left, it was entered. -/
theorem t1_left_entered (mt start duration : Int) (h : 0 ≤ duration)
    (hl : t1Leave mt start duration = true) : t1Enter mt start duration = true := by
  simp only [t1Enter, t1Leave, decide_eq_true_eq] at *
  omega

end FiveGLean.TS36331.MeasEventsExt
