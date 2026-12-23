/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.16.2: outcome of unified access control

The remaining verdicts of the initiation, the NB-IoT procedure and what is
told to upper layers. The barring check is in `AccessControl.lean`.
-/

namespace FiveGLean.TS36331.UacOutcome

inductive Verdict
  | allowed
  | barred
  deriving Repr, DecidableEq

/-- The list configuration of the PLMN: explicit entry, implicit index, or
nothing. -/
inductive Config
  | explicit (entry : Option (Option Nat))
  | implicit (infoSet : Option Nat)
  | absent
  deriving Repr, DecidableEq

/-- The information set on which the check runs, if any: without one the
attempt is allowed. -/
@[req "REQ-36331-5.3.16.2-019" "REQ-36331-5.3.16.2-020" "REQ-36331-5.3.16.2-021"
  "REQ-36331-5.3.16.2-024"]
def infoSet : Config → Option Nat
  | .explicit (some (some i)) => some i
  | .implicit (some i) => some i
  | _ => none

@[req "REQ-36331-5.3.16.2-025" "REQ-36331-5.3.16.2-026"]
def verdict (check : Nat → Verdict) (c : Config) : Verdict :=
  (infoSet c).elim .allowed check

theorem no_entry_allowed (check : Nat → Verdict) (c : Config) (h : infoSet c = none) :
    verdict check c = .allowed := by
  simp [verdict, h]

/-- What upper layers hear. -/
inductive Report
  | barred
  | allowed
  | silent
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.16.2-031" "REQ-36331-5.3.16.2-044" "REQ-36331-5.3.16.2-045"
  "REQ-36331-5.3.16.2-046"]
def report (requested : Bool) (v : Verdict) : Report :=
  if requested then (match v with | .barred => .barred | .allowed => .allowed) else .silent

/-- NB-IoT: a running T309 bars, Access Category 0 and a cleared barring bit
pass, else the per category configuration. -/
@[req "REQ-36331-5.3.16.2-032"]
def nbIot (t309 categoryZero abBarring5gc : Bool) (check : Verdict) : Verdict :=
  if t309 then .barred
  else if categoryZero || !abBarring5gc then .allowed
  else check

theorem nb_zero_allowed (b : Bool) (c : Verdict) : nbIot false true b c = .allowed := rfl

end FiveGLean.TS36331.UacOutcome
