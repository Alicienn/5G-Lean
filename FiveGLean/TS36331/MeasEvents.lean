/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.MeasEvents

/-!
# TS 36.331 clause 5.5.4: E-UTRA measurement events

The inequalities of events A1 to A6, B1 and B2 of E-UTRA RRC have the same
form as those of NR RRC, so they are the functions of
`FiveGLean.TS38331.MeasEvents`, linked here to the E-UTRA requirements. The
E-UTRA names differ for the events after A5: E-UTRA B1 and B2 are inter-RAT
events, which in EN-DC measure NR neighbours.
-/

namespace FiveGLean.TS36331.MeasEvents

open FiveGLean.TS38331

/-- A measurement event of `reportConfigEUTRA` or `reportConfigInterRAT`, with
its thresholds and offset. -/
inductive Event where
  | a1 (thresh : Int)
  | a2 (thresh : Int)
  | a3 (off : Int)
  | a4 (thresh : Int)
  | a5 (th1 th2 : Int)
  | a6 (off : Int)
  | b1 (thresh : Int)
  | b2 (th1 th2 : Int)
  deriving Repr, DecidableEq

/-- The measurements of one evaluation: serving result `ms` (the PCell or
PSCell, or the SCell for A6), neighbour result `mn`, frequency and cell
offsets of the neighbour (`ofn`, `ocn`) and of the serving cell (`ofp`,
`ocp`). -/
structure Sample where
  ms : Int
  mn : Int := 0
  ofn : Int := 0
  ocn : Int := 0
  ofp : Int := 0
  ocp : Int := 0
  deriving Repr, DecidableEq

/-- The entering condition of an event (clauses 5.5.4.2 to 5.5.4.8). -/
@[req "REQ-36331-5.5.4.2-002" "REQ-36331-5.5.4.3-002" "REQ-36331-5.5.4.4-002"
  "REQ-36331-5.5.4.5-002"]
def entering (e : Event) (hys : Int) (x : Sample) : Bool :=
  match e with
  | .a1 th => MeasEvents.a1Enter x.ms hys th
  | .a2 th => MeasEvents.a2Enter x.ms hys th
  | .a3 off => MeasEvents.a3Enter x.mn x.ofn x.ocn x.ms x.ofp x.ocp hys off
  | .a4 th => MeasEvents.a4Enter x.mn x.ofn x.ocn hys th
  | .a5 t1 t2 => MeasEvents.a5Enter x.ms x.mn x.ofn x.ocn hys t1 t2
  | .a6 off => MeasEvents.a6Enter x.mn x.ocn x.ms x.ocp hys off
  | .b1 th => MeasEvents.b1Enter x.mn x.ofn x.ocn hys th
  | .b2 t1 t2 => MeasEvents.b2Enter x.ms x.mn x.ofn x.ocn hys t1 t2

/-- The leaving condition of an event. -/
@[req "REQ-36331-5.5.4.2-003" "REQ-36331-5.5.4.3-003" "REQ-36331-5.5.4.4-003"
  "REQ-36331-5.5.4.5-003"]
def leaving (e : Event) (hys : Int) (x : Sample) : Bool :=
  match e with
  | .a1 th => MeasEvents.a1Leave x.ms hys th
  | .a2 th => MeasEvents.a2Leave x.ms hys th
  | .a3 off => MeasEvents.a3Leave x.mn x.ofn x.ocn x.ms x.ofp x.ocp hys off
  | .a4 th => MeasEvents.a4Leave x.mn x.ofn x.ocn hys th
  | .a5 t1 t2 => MeasEvents.a5Leave x.ms x.mn x.ofn x.ocn hys t1 t2
  | .a6 off => MeasEvents.a6Leave x.mn x.ocn x.ms x.ocp hys off
  | .b1 th => MeasEvents.b1Leave x.mn x.ofn x.ocn hys th
  | .b2 t1 t2 => MeasEvents.b2Leave x.ms x.mn x.ofn x.ocn hys t1 t2

/-- With a non-negative hysteresis no event enters and leaves at once. -/
theorem exclusive (e : Event) (hys : Int) (x : Sample) (h : 0 ≤ hys) :
    ¬ (entering e hys x = true ∧ leaving e hys x = true) := by
  cases e <;> simp only [entering, leaving]
  · exact MeasEvents.a1_exclusive _ _ _ h
  · exact MeasEvents.a2_exclusive _ _ _ h
  · exact MeasEvents.a3_exclusive _ _ _ _ _ _ _ _ h
  · exact MeasEvents.a4_exclusive _ _ _ _ _ h
  · exact MeasEvents.a5_exclusive _ _ _ _ _ _ _ h
  · exact MeasEvents.a6_exclusive _ _ _ _ _ _ h
  · exact MeasEvents.b1_exclusive _ _ _ _ _ h
  · exact MeasEvents.b2_exclusive _ _ _ _ _ _ _ h

/-- A sample that fulfils the entering condition does not fulfil the leaving
one. -/
theorem entering_not_leaving (e : Event) (hys : Int) (x : Sample) (h : 0 ≤ hys)
    (he : entering e hys x = true) : leaving e hys x = false := by
  cases hl : leaving e hys x
  · rfl
  · exact absurd ⟨he, hl⟩ (exclusive e hys x h)

/-- Event A5: serving worse than threshold 1 and neighbour better than
threshold 2; it is left when either stops holding. -/
@[req "REQ-36331-5.5.4.6-002" "REQ-36331-5.5.4.6-003"]
theorem a5_conditions (t1 t2 hys : Int) (x : Sample) :
    entering (.a5 t1 t2) hys x =
        (decide (x.ms + hys < t1) && decide (x.mn + x.ofn + x.ocn - hys > t2)) ∧
      leaving (.a5 t1 t2) hys x =
        (decide (x.ms - hys > t1) || decide (x.mn + x.ofn + x.ocn + hys < t2)) := ⟨rfl, rfl⟩

/-- Event A6: neighbour offset better than the SCell. -/
@[req "REQ-36331-5.5.4.6-007" "REQ-36331-5.5.4.6-008"]
theorem a6_conditions (off hys : Int) (x : Sample) :
    entering (.a6 off) hys x = decide (x.mn + x.ocn - hys > x.ms + x.ocp + off) ∧
      leaving (.a6 off) hys x = decide (x.mn + x.ocn + hys < x.ms + x.ocp + off) := ⟨rfl, rfl⟩

/-- Event B1: inter-RAT neighbour (NR in EN-DC) better than a threshold. -/
@[req "REQ-36331-5.5.4.7-002" "REQ-36331-5.5.4.7-003"]
theorem b1_conditions (th hys : Int) (x : Sample) :
    entering (.b1 th) hys x = decide (x.mn + x.ofn + x.ocn - hys > th) ∧
      leaving (.b1 th) hys x = decide (x.mn + x.ofn + x.ocn + hys < th) := ⟨rfl, rfl⟩

/-- Event B2: PCell worse than threshold 1 and inter-RAT neighbour better than
threshold 2. -/
@[req "REQ-36331-5.5.4.8-002" "REQ-36331-5.5.4.8-003"]
theorem b2_conditions (t1 t2 hys : Int) (x : Sample) :
    entering (.b2 t1 t2) hys x =
        (decide (x.ms + hys < t1) && decide (x.mn + x.ofn + x.ocn - hys > t2)) ∧
      leaving (.b2 t1 t2) hys x =
        (decide (x.ms - hys > t1) || decide (x.mn + x.ofn + x.ocn + hys < t2)) := ⟨rfl, rfl⟩

/-- One evaluation with `timeToTrigger`: `held` counts the consecutive samples
for which the pending condition (entering when not triggered, leaving when
triggered) has been fulfilled; after `ttt + 1` of them the state flips. -/
structure State where
  triggered : Bool := false
  held : Nat := 0
  deriving Repr, DecidableEq

def step (e : Event) (hys : Int) (ttt : Nat) (s : State) (x : Sample) : State :=
  let c := if s.triggered then leaving e hys x else entering e hys x
  if !c then { s with held := 0 }
  else if ttt ≤ s.held then { triggered := !s.triggered, held := 0 }
  else { s with held := s.held + 1 }

/-- A sample that does not fulfil the pending condition never changes whether
the event is triggered. -/
theorem step_stable (e : Event) (hys : Int) (ttt : Nat) (s : State) (x : Sample)
    (h : (if s.triggered then leaving e hys x else entering e hys x) = false) :
    (step e hys ttt s x).triggered = s.triggered := by
  simp [step, h]

/-- Event B1 on an NR neighbour (EN-DC): triggered after two good samples with
a time-to-trigger of one sample. -/
example : ((List.replicate 2 ({ ms := -90, mn := -80 } : Sample)).foldl
    (step (.b1 (-100)) 2 1) {}).triggered = true := by decide

end FiveGLean.TS36331.MeasEvents
