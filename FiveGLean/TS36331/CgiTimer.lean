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

/-- T321 in milliseconds. -/
@[req "REQ-36331-5.5.2.3-006" "REQ-36331-5.5.2.3-007" "REQ-36331-5.5.2.3-008"
  "REQ-36331-5.5.2.3-009"]
def durationMs : Object → Nat
  | .eutra true true => 190
  | .eutra true false => 150
  | .eutra false _ => 1000
  | .utraFdd true => 2000
  | .utraTdd true => 1000
  | .utraFdd false => 8000
  | .utraTdd false => 8000
  | .nrFr1 => 2000
  | .nrFr2 true => 5000
  | .nrFr2 false => 16000
  | .other => 8000

@[req "REQ-36331-5.5.2.3-010" "REQ-36331-5.5.2.3-011" "REQ-36331-5.5.2.3-012"
  "REQ-36331-5.5.2.3-013"]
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

/-- Adding or replacing an identity stops whichever timer runs and drops its
report entry. -/
structure State where
  entry : Bool
  periodicTimer : Bool
  t321 : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-36331-5.5.2.3-001" "REQ-36331-5.5.2.3-005"]
def add (_s : State) (cgi : Option Object) : State := ⟨false, false, cgi.map durationMs⟩

theorem add_resets (s : State) (o : Option Object) :
    (add s o).entry = false ∧ (add s o).periodicTimer = false := ⟨rfl, rfl⟩

end FiveGLean.TS36331.CgiTimer
