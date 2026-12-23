/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.5.2.3: the CGI reporting timer

The length of T321 by radio access technology, frequency range and UE
category, and the reset of the reporting state of an added identity.
-/

namespace FiveGLean.TS36331.CgiTimer

inductive Object
  | eutra (siRequestForHo category0 : Bool)
  | utraFdd (siRequestForHo : Bool)
  | utraTdd (siRequestForHo : Bool)
  | nrFr1
  | nrFr2 (autonomousGaps : Bool)
  | other
  deriving Repr, DecidableEq

/-- T321 for an E-UTRA object: short with `si-RequestForHO`, shorter still for
a category 0 UE. -/
@[req "REQ-36331-5.5.2.3-006" "REQ-36331-5.5.2.3-007" "REQ-36331-5.5.2.3-008"]
def eutraMs : (siRequestForHo category0 : Bool) → Nat
  | true, true => 190
  | true, false => 150
  | false, _ => 1000

/-- T321 for a UTRA object. -/
@[req "REQ-36331-5.5.2.3-009"]
def utraMs (tdd siRequestForHo : Bool) : Nat :=
  if siRequestForHo then (if tdd then 1000 else 2000) else 8000

/-- T321 for an NR object in FR2. -/
@[req "REQ-36331-5.5.2.3-011" "REQ-36331-5.5.2.3-012"]
def nrFr2Ms (autonomousGaps : Bool) : Nat := if autonomousGaps then 5000 else 16000

/-- T321 in milliseconds. -/
@[req "REQ-36331-5.5.2.3-010" "REQ-36331-5.5.2.3-013"]
def durationMs : Object → Nat
  | .eutra si category0 => eutraMs si category0
  | .utraFdd si => utraMs false si
  | .utraTdd si => utraMs true si
  | .nrFr1 => 2000
  | .nrFr2 gaps => nrFr2Ms gaps
  | .other => 8000

theorem nr_and_other :
    durationMs .nrFr1 = 2000 ∧ durationMs (.nrFr2 true) = 5000 ∧
      durationMs (.nrFr2 false) = 16000 ∧ durationMs .other = 8000 := by
  decide

theorem positive (o : Object) : 0 < durationMs o := by
  cases o with
  | eutra a b => cases a <;> cases b <;> decide
  | utraFdd a => cases a <;> decide
  | utraTdd a => cases a <;> decide
  | nrFr1 => decide
  | nrFr2 a => cases a <;> decide
  | other => decide

/-- The reporting state of one measurement identity. `timeToTrigger` says that a
time to trigger is being measured for it. -/
structure State where
  entry : Bool
  periodicTimer : Bool
  timeToTrigger : Bool
  t321 : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.5.2.3-005"]
def add (_s : State) (cgi : Option Object) : State :=
  { entry := false, periodicTimer := false, timeToTrigger := false,
    t321 := cgi.map durationMs }

theorem add_resets (s : State) (o : Option Object) :
    (add s o).entry = false ∧ (add s o).periodicTimer = false ∧
      (add s o).timeToTrigger = false := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS36331.CgiTimer
