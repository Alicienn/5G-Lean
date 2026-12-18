/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Semantics
import FiveGLean.TS38413.General.Values

/-! Properties of the whole rule table of `Semantics`. -/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1

/-- A violation is only ever caused by a rule of the "shall be present" kind whose condition
holds (so a sender that satisfies every condition-triggered inclusion is never in violation). -/
theorem violation_needs_trigger (f : Facts) (v : Val) :
    ∀ r ∈ allRules, r.violated f v = true → r.trig f v = true := by
  intro r _ h
  exact (SemRule.violated_iff r f v h).2.1

/-- An ignored IE is a present IE. -/
theorem ignored_implies_present (f : Facts) (v : Val) :
    ∀ r ∈ allRules, r.ignored f v = true → r.tgt v = true :=
  fun r _ h => SemRule.ignored_tgt r f v h

/-- Every rule of the table is decidable on every value: it either holds or is violated. -/
theorem rule_total (r : SemRule) (f : Facts) (v : Val) :
    r.violated f v = true ∨ r.violated f v = false := by
  cases r.violated f v <;> simp

/-- A container satisfying a conditional rule has the IE exactly when the condition holds. -/
theorem conditional_iff (r : SemRule) (h : r.kind = .requiredIf) (f : Facts) (v : Val)
    (hok : r.ok f v = true) : r.trig f v = r.tgt v := SemRule.ok_requiredIf r h f v hok

end FiveGLean.TS38413.General
