/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.5.4.2 to 5.5.4.9: entering and leaving conditions of events A1 to A6, B1, B2

Every measurement event of the measurement reporting procedure has an entering
and a leaving condition, each an inequality over measurement results, offsets and
a hysteresis. All quantities are modelled as integers in one common unit (the
specification expresses `Ms`, `Mn`, `Mp` in dBm or dB, offsets and `Hys` in dB,
thresholds in the unit of the measurement; the ASN.1 coding granularity of the
IEs is not part of the inequalities). Inequalities are computable `Bool`
functions, so the conditions can be run against test vectors.

The conditions are used with `EventState`: an event is *triggered* once the
entering condition has held and stays so until the leaving condition holds.

Main results: for non-negative hysteresis entering and leaving never hold
together (so the event state is well defined), the A1/A2 pair and the A3/A4 style
conditions are mirror images, and the composite events A5 and B2 enter only if
both of their two inequalities hold.
-/

namespace FiveGLean.TS38331.MeasEvents

open FiveGLean.Spec

/-! ### Single-cell events A1 and A2 (serving cell) -/

/-- Event A1 entering condition A1-1: `Ms - Hys > Thresh`. -/
@[req "REQ-38331-5.5.4.2-002"]
def a1Enter (ms hys thresh : Int) : Bool := decide (ms - hys > thresh)

/-- Event A1 leaving condition A1-2: `Ms + Hys < Thresh`. -/
@[req "REQ-38331-5.5.4.2-003"]
def a1Leave (ms hys thresh : Int) : Bool := decide (ms + hys < thresh)

/-- Event A2 entering condition A2-1: `Ms + Hys < Thresh`. -/
@[req "REQ-38331-5.5.4.3-002"]
def a2Enter (ms hys thresh : Int) : Bool := decide (ms + hys < thresh)

/-- Event A2 leaving condition A2-2: `Ms - Hys > Thresh`. -/
@[req "REQ-38331-5.5.4.3-003"]
def a2Leave (ms hys thresh : Int) : Bool := decide (ms - hys > thresh)

/-! ### Neighbour events A3, A4, A6 and inter-RAT B1 -/

/-- Event A3 entering condition A3-1:
`Mn + Ofn + Ocn - Hys > Mp + Ofp + Ocp + Off`. -/
@[req "REQ-38331-5.5.4.4-002"]
def a3Enter (mn ofn ocn mp ofp ocp hys off : Int) : Bool :=
  decide (mn + ofn + ocn - hys > mp + ofp + ocp + off)

/-- Event A3 leaving condition A3-2:
`Mn + Ofn + Ocn + Hys < Mp + Ofp + Ocp + Off`. -/
@[req "REQ-38331-5.5.4.4-003"]
def a3Leave (mn ofn ocn mp ofp ocp hys off : Int) : Bool :=
  decide (mn + ofn + ocn + hys < mp + ofp + ocp + off)

/-- Event A4 entering condition A4-1: `Mn + Ofn + Ocn - Hys > Thresh`. -/
@[req "REQ-38331-5.5.4.5-002"]
def a4Enter (mn ofn ocn hys thresh : Int) : Bool := decide (mn + ofn + ocn - hys > thresh)

/-- Event A4 leaving condition A4-2: `Mn + Ofn + Ocn + Hys < Thresh`. -/
@[req "REQ-38331-5.5.4.5-003"]
def a4Leave (mn ofn ocn hys thresh : Int) : Bool := decide (mn + ofn + ocn + hys < thresh)

/-- Event A6 entering condition A6-1: `Mn + Ocn - Hys > Ms + Ocs + Off`. -/
@[req "REQ-38331-5.5.4.7-002"]
def a6Enter (mn ocn ms ocs hys off : Int) : Bool := decide (mn + ocn - hys > ms + ocs + off)

/-- Event A6 leaving condition A6-2: `Mn + Ocn + Hys < Ms + Ocs + Off`. -/
@[req "REQ-38331-5.5.4.7-003"]
def a6Leave (mn ocn ms ocs hys off : Int) : Bool := decide (mn + ocn + hys < ms + ocs + off)

/-- Event B1 entering condition B1-1: `Mn + Ofn + Ocn - Hys > Thresh`. -/
@[req "REQ-38331-5.5.4.8-002"]
def b1Enter (mn ofn ocn hys thresh : Int) : Bool := decide (mn + ofn + ocn - hys > thresh)

/-- Event B1 leaving condition B1-2: `Mn + Ofn + Ocn + Hys < Thresh`. -/
@[req "REQ-38331-5.5.4.8-003"]
def b1Leave (mn ofn ocn hys thresh : Int) : Bool := decide (mn + ofn + ocn + hys < thresh)

/-! ### Two-threshold events A5 and B2 -/

/-- Event A5 entering condition: both A5-1 (`Mp + Hys < Thresh1`) and A5-2
(`Mn + Ofn + Ocn - Hys > Thresh2`) hold. -/
@[req "REQ-38331-5.5.4.6-002"]
def a5Enter (mp mn ofn ocn hys th1 th2 : Int) : Bool :=
  decide (mp + hys < th1) && decide (mn + ofn + ocn - hys > th2)

/-- Event A5 leaving condition: A5-3 (`Mp - Hys > Thresh1`) or A5-4
(`Mn + Ofn + Ocn + Hys < Thresh2`) holds, at least one of the two. -/
@[req "REQ-38331-5.5.4.6-003"]
def a5Leave (mp mn ofn ocn hys th1 th2 : Int) : Bool :=
  decide (mp - hys > th1) || decide (mn + ofn + ocn + hys < th2)

/-- Event B2 entering condition: both B2-1 (`Mp + Hys < Thresh1`) and B2-2
(`Mn + Ofn + Ocn - Hys > Thresh2`) hold. -/
@[req "REQ-38331-5.5.4.9-002"]
def b2Enter (mp mn ofn ocn hys th1 th2 : Int) : Bool :=
  decide (mp + hys < th1) && decide (mn + ofn + ocn - hys > th2)

/-- Event B2 leaving condition: B2-3 (`Mp - Hys > Thresh1`) or B2-4
(`Mn + Ofn + Ocn + Hys < Thresh2`) holds, at least one of the two. -/
@[req "REQ-38331-5.5.4.9-003"]
def b2Leave (mp mn ofn ocn hys th1 th2 : Int) : Bool :=
  decide (mp - hys > th1) || decide (mn + ofn + ocn + hys < th2)

/-! ### The serving cell that gives `Mp` -/

/-- The results of one serving cell with the offsets of its measurement object
and of the cell. -/
structure ServingResult where
  spCell : Bool
  m : Int
  offsetFrequency : Int := 0
  offsetCell : Int := 0
  deriving Repr, DecidableEq

/-- Event A3 takes `Mp`, `Ofp` and `Ocp` from the SpCell, whatever the other
serving cells measure. -/
@[req "REQ-38331-5.5.4.4-004"]
def a3EnterServing (serving : List ServingResult) (mn ofn ocn hys off : Int) : Bool :=
  (serving.find? (·.spCell)).any fun p =>
    a3Enter mn ofn ocn p.m p.offsetFrequency p.offsetCell hys off

/-- Event A5 takes `Mp` from the SpCell. -/
@[req "REQ-38331-5.5.4.6-004"]
def a5EnterServing (serving : List ServingResult) (mn ofn ocn hys th1 th2 : Int) : Bool :=
  (serving.find? (·.spCell)).any fun p => a5Enter p.m mn ofn ocn hys th1 th2

/-! ### Event state -/

/-- Next triggered flag of an event for one cell: a cell that is not triggered
becomes triggered when the entering condition holds, a triggered cell stops
being triggered when the leaving condition holds. -/
def step (triggered enter leave : Bool) : Bool :=
  if triggered then !leave else enter

/-! ### Theorems -/

/-- With a non-negative hysteresis, A1 entering and leaving are never both true. -/
theorem a1_exclusive (ms hys thresh : Int) (h : 0 ≤ hys) :
    ¬ (a1Enter ms hys thresh = true ∧ a1Leave ms hys thresh = true) := by
  simp only [a1Enter, a1Leave, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, A2 entering and leaving are never both true. -/
theorem a2_exclusive (ms hys thresh : Int) (h : 0 ≤ hys) :
    ¬ (a2Enter ms hys thresh = true ∧ a2Leave ms hys thresh = true) := by
  simp only [a2Enter, a2Leave, decide_eq_true_eq]; omega

/-- Events A1 and A2 on the same serving cell and threshold are mirror images:
the leaving condition of one is the entering condition of the other. -/
theorem a1_a2_mirror (ms hys thresh : Int) :
    a1Enter ms hys thresh = a2Leave ms hys thresh ∧
    a1Leave ms hys thresh = a2Enter ms hys thresh := by
  simp [a1Enter, a1Leave, a2Enter, a2Leave]

/-- With a non-negative hysteresis, A3 entering and leaving are never both true. -/
theorem a3_exclusive (mn ofn ocn mp ofp ocp hys off : Int) (h : 0 ≤ hys) :
    ¬ (a3Enter mn ofn ocn mp ofp ocp hys off = true ∧
       a3Leave mn ofn ocn mp ofp ocp hys off = true) := by
  simp only [a3Enter, a3Leave, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, A4 entering and leaving are never both true. -/
theorem a4_exclusive (mn ofn ocn hys thresh : Int) (h : 0 ≤ hys) :
    ¬ (a4Enter mn ofn ocn hys thresh = true ∧ a4Leave mn ofn ocn hys thresh = true) := by
  simp only [a4Enter, a4Leave, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, A6 entering and leaving are never both true. -/
theorem a6_exclusive (mn ocn ms ocs hys off : Int) (h : 0 ≤ hys) :
    ¬ (a6Enter mn ocn ms ocs hys off = true ∧ a6Leave mn ocn ms ocs hys off = true) := by
  simp only [a6Enter, a6Leave, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, B1 entering and leaving are never both true. -/
theorem b1_exclusive (mn ofn ocn hys thresh : Int) (h : 0 ≤ hys) :
    ¬ (b1Enter mn ofn ocn hys thresh = true ∧ b1Leave mn ofn ocn hys thresh = true) := by
  simp only [b1Enter, b1Leave, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, A5 entering and leaving are never both true. -/
theorem a5_exclusive (mp mn ofn ocn hys th1 th2 : Int) (h : 0 ≤ hys) :
    ¬ (a5Enter mp mn ofn ocn hys th1 th2 = true ∧
       a5Leave mp mn ofn ocn hys th1 th2 = true) := by
  simp only [a5Enter, a5Leave, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- With a non-negative hysteresis, B2 entering and leaving are never both true. -/
theorem b2_exclusive (mp mn ofn ocn hys th1 th2 : Int) (h : 0 ≤ hys) :
    ¬ (b2Enter mp mn ofn ocn hys th1 th2 = true ∧
       b2Leave mp mn ofn ocn hys th1 th2 = true) := by
  simp only [b2Enter, b2Leave, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- A5 is A2 on the serving side and A4 on the neighbour side: entering A5 holds
exactly when A2 entering (threshold 1, on `Mp`) and A4 entering (threshold 2)
both hold. -/
theorem a5_enter_iff (mp mn ofn ocn hys th1 th2 : Int) :
    a5Enter mp mn ofn ocn hys th1 th2 =
      (a2Enter mp hys th1 && a4Enter mn ofn ocn hys th2) := by
  simp [a5Enter, a2Enter, a4Enter]

/-- A triggered event stays triggered as long as its leaving condition does not hold. -/
theorem step_stable (enter leave : Bool) (h : leave = false) : step true enter leave = true := by
  simp [step, h]

-- Test vectors (units: dB).
-- A1: serving -80 dBm, Hys 2, threshold -90: entering (-82 > -90), not leaving.
#guard a1Enter (-80) 2 (-90) && !a1Leave (-80) 2 (-90)
-- A2 on the same numbers is the opposite.
#guard !a2Enter (-80) 2 (-90) && a2Leave (-80) 2 (-90)
-- A3: neighbour -75, serving -80, Off 3, Hys 1: -76 > -77 entering.
#guard a3Enter (-75) 0 0 (-80) 0 0 1 3
-- Inside the hysteresis band neither condition holds.
#guard !a3Enter (-78) 0 0 (-80) 0 0 1 3 && !a3Leave (-78) 0 0 (-80) 0 0 1 3
-- A5: serving -100 < -95 - 2 and neighbour -85 - 2 > -90.
#guard a5Enter (-100) (-85) 0 0 2 (-95) (-90)
-- B2 leaves when the serving cell recovers.
#guard b2Leave (-80) (-85) 0 0 2 (-95) (-90)
-- An SCell stronger than the neighbour does not stop A3, which compares with the SpCell.
#guard a3EnterServing [⟨false, -60, 0, 0⟩, ⟨true, -80, 0, 0⟩] (-75) 0 0 1 3

end FiveGLean.TS38331.MeasEvents
