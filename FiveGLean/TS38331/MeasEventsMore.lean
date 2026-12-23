/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5.4.10 to 5.5.4.28: further measurement events

Interference (I1), sidelink channel busy ratio (C1, C2), distance (D1, D2),
time (T1), relay (X1, X2, Y1, Y2, Z1) and aerial altitude events (H1, H2 and
their combinations with A3, A4 and A5). The events A1 to A6, B1 and B2 are in
`FiveGLean.TS38331.MeasEvents`.

All quantities are integers in one unit per comparison. The inequalities of
D1, D2, C1 and C2 are images in the converted text; they were taken from the
equation objects of the specification (see `docs/FROM_MEMORY.md`).
-/

namespace FiveGLean.TS38331.MeasEvents2

open FiveGLean.Spec

/-- The entering condition `x - hys > thresh` shared by many events. -/
def above (x hys thresh : Int) : Bool := decide (x - hys > thresh)

/-- The condition `x + hys < thresh`. -/
def below (x hys thresh : Int) : Bool := decide (x + hys < thresh)

/-- With a hysteresis that is not negative, a quantity is never both. -/
theorem not_below_of_above (x hys thresh : Int) (h : 0 ≤ hys) (ha : above x hys thresh = true) :
    below x hys thresh = false := by
  simp only [above, below, decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
  omega

theorem not_above_of_below (x hys thresh : Int) (h : 0 ≤ hys) (hb : below x hys thresh = true) :
    above x hys thresh = false := by
  simp only [above, below, decide_eq_true_eq, decide_eq_false_iff_not] at hb ⊢
  omega

/-! ## I1, C1 and C2 -/

@[req "REQ-38331-5.5.4.10-001" "REQ-38331-5.5.4.10-002"]
def i1Enter (mi hys thresh : Int) : Bool := above mi hys thresh

@[req "REQ-38331-5.5.4.10-003"]
def i1Leave (mi hys thresh : Int) : Bool := below mi hys thresh

@[req "REQ-38331-5.5.4.11-001" "REQ-38331-5.5.4.11-002"]
def c1Enter (cbr hys thresh : Int) : Bool := above cbr hys thresh

@[req "REQ-38331-5.5.4.11-003"]
def c1Leave (cbr hys thresh : Int) : Bool := below cbr hys thresh

@[req "REQ-38331-5.5.4.12-001" "REQ-38331-5.5.4.12-002"]
def c2Enter (cbr hys thresh : Int) : Bool := below cbr hys thresh

@[req "REQ-38331-5.5.4.12-003"]
def c2Leave (cbr hys thresh : Int) : Bool := above cbr hys thresh

theorem i1_exclusive (x hys t : Int) (h : 0 ≤ hys) (he : i1Enter x hys t = true) :
    i1Leave x hys t = false := not_below_of_above x hys t h he

/-! ## D1 and D2: distances to two reference locations -/

@[req "REQ-38331-5.5.4.15-001" "REQ-38331-5.5.4.15-002"]
def d1Enter (ml1 ml2 hys thresh1 thresh2 : Int) : Bool :=
  above ml1 hys thresh1 && below ml2 hys thresh2

@[req "REQ-38331-5.5.4.15-003"]
def d1Leave (ml1 ml2 hys thresh1 thresh2 : Int) : Bool :=
  below ml1 hys thresh1 || above ml2 hys thresh2

/-- D2 has the conditions of D1 with moving reference locations. -/
@[req "REQ-38331-5.5.4.15-004" "REQ-38331-5.5.4.15-005"]
def d2Enter (ml1 ml2 hys thresh1 thresh2 : Int) : Bool := d1Enter ml1 ml2 hys thresh1 thresh2

@[req "REQ-38331-5.5.4.15-006"]
def d2Leave (ml1 ml2 hys thresh1 thresh2 : Int) : Bool := d1Leave ml1 ml2 hys thresh1 thresh2

theorem d1_exclusive (a b hys t1 t2 : Int) (h : 0 ≤ hys) (he : d1Enter a b hys t1 t2 = true) :
    d1Leave a b hys t1 t2 = false := by
  simp only [d1Enter, Bool.and_eq_true] at he
  simp [d1Leave, not_below_of_above a hys t1 h he.1, not_above_of_below b hys t2 h he.2]

/-! ## T1: a time window -/

@[req "REQ-38331-5.5.4.16-001" "REQ-38331-5.5.4.16-002"]
def t1Enter (mt thresh : Int) : Bool := decide (mt > thresh)

@[req "REQ-38331-5.5.4.16-003"]
def t1Leave (mt thresh duration : Int) : Bool := decide (mt > thresh + duration)

/-- Unlike the other events, leaving T1 happens while its entering condition
still holds: the window closes. -/
theorem t1_leave_enter (mt thresh duration : Int) (hd : 0 ≤ duration)
    (h : t1Leave mt thresh duration = true) : t1Enter mt thresh = true := by
  simp only [t1Leave, t1Enter, decide_eq_true_eq] at h ⊢
  omega

/-! ## Relay events X1, X2, Y1, Y2, Z1 -/

/-- X1: the serving relay is weak and an NR cell is strong. -/
@[req "REQ-38331-5.5.4.17-001" "REQ-38331-5.5.4.17-002"]
def x1Enter (mr mn ofn ocn hys thresh1 thresh2 : Int) : Bool :=
  below mr hys thresh1 && above (mn + ofn + ocn) hys thresh2

@[req "REQ-38331-5.5.4.17-003"]
def x1Leave (mr mn ofn ocn hys thresh1 thresh2 : Int) : Bool :=
  above mr hys thresh1 || below (mn + ofn + ocn) hys thresh2

@[req "REQ-38331-5.5.4.18-001" "REQ-38331-5.5.4.18-002"]
def x2Enter (mr hys thresh : Int) : Bool := below mr hys thresh

@[req "REQ-38331-5.5.4.18-003"]
def x2Leave (mr hys thresh : Int) : Bool := above mr hys thresh

/-- Y1: the PCell is weak and a candidate relay is strong. -/
@[req "REQ-38331-5.5.4.19-001" "REQ-38331-5.5.4.19-002"]
def y1Enter (mp mr hys thresh1 thresh2 : Int) : Bool :=
  below mp hys thresh1 && above mr hys thresh2

@[req "REQ-38331-5.5.4.19-003"]
def y1Leave (mp mr hys thresh1 thresh2 : Int) : Bool :=
  above mp hys thresh1 || below mr hys thresh2

@[req "REQ-38331-5.5.4.20-001" "REQ-38331-5.5.4.20-002"]
def y2Enter (mr hys thresh : Int) : Bool := above mr hys thresh

@[req "REQ-38331-5.5.4.20-003"]
def y2Leave (mr hys thresh : Int) : Bool := below mr hys thresh

/-- Z1: the serving relay is weak and a candidate relay is strong. -/
@[req "REQ-38331-5.5.4.20-004" "REQ-38331-5.5.4.20-005"]
def z1Enter (mr mn hys thresh1 thresh2 : Int) : Bool :=
  below mr hys thresh1 && above mn hys thresh2

@[req "REQ-38331-5.5.4.20-006"]
def z1Leave (mr mn hys thresh1 thresh2 : Int) : Bool :=
  above mr hys thresh1 || below mn hys thresh2

theorem x1_exclusive (mr mn ofn ocn hys t1 t2 : Int) (h : 0 ≤ hys)
    (he : x1Enter mr mn ofn ocn hys t1 t2 = true) : x1Leave mr mn ofn ocn hys t1 t2 = false := by
  simp only [x1Enter, Bool.and_eq_true] at he
  simp [x1Leave, not_above_of_below mr hys t1 h he.1, not_below_of_above _ hys t2 h he.2]

theorem y1_exclusive (mp mr hys t1 t2 : Int) (h : 0 ≤ hys) (he : y1Enter mp mr hys t1 t2 = true) :
    y1Leave mp mr hys t1 t2 = false := by
  simp only [y1Enter, Bool.and_eq_true] at he
  simp [y1Leave, not_above_of_below mp hys t1 h he.1, not_below_of_above mr hys t2 h he.2]

theorem z1_exclusive (mr mn hys t1 t2 : Int) (h : 0 ≤ hys) (he : z1Enter mr mn hys t1 t2 = true) :
    z1Leave mr mn hys t1 t2 = false := y1_exclusive mr mn hys t1 t2 h he

/-! ## Altitude events H1, H2 and their combinations -/

@[req "REQ-38331-5.5.4.21-001" "REQ-38331-5.5.4.21-002"]
def h1Enter (ms hys thresh : Int) : Bool := above ms hys thresh

@[req "REQ-38331-5.5.4.21-003"]
def h1Leave (ms hys thresh : Int) : Bool := below ms hys thresh

@[req "REQ-38331-5.5.4.22-001" "REQ-38331-5.5.4.22-002"]
def h2Enter (ms hys thresh : Int) : Bool := below ms hys thresh

@[req "REQ-38331-5.5.4.22-003"]
def h2Leave (ms hys thresh : Int) : Bool := above ms hys thresh

/-- The radio quantities of an A3 comparison: the neighbour with its offsets
against the SpCell with its offsets and the event offset. -/
structure A3Quantities where
  neighbour : Int
  spcell : Int
  offset : Int
  hys : Int
  deriving Repr

def A3Quantities.enter (q : A3Quantities) : Bool := above q.neighbour q.hys (q.spcell + q.offset)

def A3Quantities.leave (q : A3Quantities) : Bool := below q.neighbour q.hys (q.spcell + q.offset)

theorem A3Quantities.exclusive (q : A3Quantities) (h : 0 ≤ q.hys) (he : q.enter = true) :
    q.leave = false := not_below_of_above _ _ _ h he

/-- A3H1: A3 while the UE is above an altitude. `Mp` is taken from the
SpCell. -/
@[req "REQ-38331-5.5.4.23-001" "REQ-38331-5.5.4.23-002" "REQ-38331-5.5.4.23-004"]
def a3h1Enter (q : A3Quantities) (ms hys2 thresh : Int) : Bool := q.enter && h1Enter ms hys2 thresh

@[req "REQ-38331-5.5.4.23-003"]
def a3h1Leave (q : A3Quantities) (ms hys2 thresh : Int) : Bool := q.leave || h1Leave ms hys2 thresh

@[req "REQ-38331-5.5.4.24-001" "REQ-38331-5.5.4.24-002" "REQ-38331-5.5.4.24-004"]
def a3h2Enter (q : A3Quantities) (ms hys2 thresh : Int) : Bool := q.enter && h2Enter ms hys2 thresh

@[req "REQ-38331-5.5.4.24-003"]
def a3h2Leave (q : A3Quantities) (ms hys2 thresh : Int) : Bool := q.leave || h2Leave ms hys2 thresh

/-- A4H1: a neighbour above a threshold while the UE is above an altitude. -/
@[req "REQ-38331-5.5.4.25-001" "REQ-38331-5.5.4.25-002"]
def a4h1Enter (mn hys1 thresh1 ms hys2 thresh2 : Int) : Bool :=
  above mn hys1 thresh1 && h1Enter ms hys2 thresh2

@[req "REQ-38331-5.5.4.25-003"]
def a4h1Leave (mn hys1 thresh1 ms hys2 thresh2 : Int) : Bool :=
  below mn hys1 thresh1 || h1Leave ms hys2 thresh2

@[req "REQ-38331-5.5.4.26-001" "REQ-38331-5.5.4.26-002"]
def a4h2Enter (mn hys1 thresh1 ms hys2 thresh2 : Int) : Bool :=
  above mn hys1 thresh1 && h2Enter ms hys2 thresh2

@[req "REQ-38331-5.5.4.26-003"]
def a4h2Leave (mn hys1 thresh1 ms hys2 thresh2 : Int) : Bool :=
  below mn hys1 thresh1 || h2Leave ms hys2 thresh2

/-- A5H1: A5 (SpCell weak, neighbour strong) while the UE is above an
altitude. -/
@[req "REQ-38331-5.5.4.27-001" "REQ-38331-5.5.4.27-002" "REQ-38331-5.5.4.27-004"]
def a5h1Enter (mp mn hys1 thresh1 thresh2 ms hys2 thresh3 : Int) : Bool :=
  below mp hys1 thresh1 && above mn hys1 thresh2 && h1Enter ms hys2 thresh3

@[req "REQ-38331-5.5.4.27-003"]
def a5h1Leave (mp mn hys1 thresh1 thresh2 ms hys2 thresh3 : Int) : Bool :=
  above mp hys1 thresh1 || below mn hys1 thresh2 || h1Leave ms hys2 thresh3

@[req "REQ-38331-5.5.4.28-001" "REQ-38331-5.5.4.28-002" "REQ-38331-5.5.4.28-004"]
def a5h2Enter (mp mn hys1 thresh1 thresh2 ms hys2 thresh3 : Int) : Bool :=
  below mp hys1 thresh1 && above mn hys1 thresh2 && h2Enter ms hys2 thresh3

@[req "REQ-38331-5.5.4.28-003"]
def a5h2Leave (mp mn hys1 thresh1 thresh2 ms hys2 thresh3 : Int) : Bool :=
  above mp hys1 thresh1 || below mn hys1 thresh2 || h2Leave ms hys2 thresh3

/-- The combined aerial events never enter and leave at once. -/
theorem a3h1_exclusive (q : A3Quantities) (ms hys2 t : Int) (h1 : 0 ≤ q.hys) (h2 : 0 ≤ hys2)
    (he : a3h1Enter q ms hys2 t = true) : a3h1Leave q ms hys2 t = false := by
  simp only [a3h1Enter, Bool.and_eq_true] at he
  simp [a3h1Leave, q.exclusive h1 he.1, h1Leave, not_below_of_above ms hys2 t h2 he.2]

theorem a5h2_exclusive (mp mn hys1 t1 t2 ms hys2 t3 : Int) (h1 : 0 ≤ hys1) (h2 : 0 ≤ hys2)
    (he : a5h2Enter mp mn hys1 t1 t2 ms hys2 t3 = true) :
    a5h2Leave mp mn hys1 t1 t2 ms hys2 t3 = false := by
  simp only [a5h2Enter, h2Enter, Bool.and_eq_true] at he
  simp [a5h2Leave, h2Leave, not_above_of_below mp hys1 t1 h1 he.1.1,
    not_below_of_above mn hys1 t2 h1 he.1.2, not_above_of_below ms hys2 t3 h2 he.2]

/-! ## Examples -/

#guard d1Enter 500 100 10 400 200 && !d1Leave 500 100 10 400 200
#guard t1Enter 12 10 && !t1Leave 12 10 5

end FiveGLean.TS38331.MeasEvents2
