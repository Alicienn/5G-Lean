/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502: rules of the data model tables (clause 6.1.6)

Each row of an attribute table is a set of rules about one attribute of a message:

* when the attribute shall, should or shall not be present;
* which value it shall carry when it is present (optionally only under a condition).

A data type declares three enumerations: its attributes `A`, the facts `F` about the context that
  the
presence conditions talk about, and the values `V` that the table distinguishes (what a value
denotes, for example "the GPSI of the user", not its encoding). A message is a partial map from
attributes to values, so every rule set is executable (`violations`, `valid`).

A "may be present" sentence does not forbid anything, so it only contributes a `permitted` rule.
-/

namespace FiveGLean.TS29502.Data

/-- Conditions of the tables: facts of the context, presence of other attributes, connectives. -/
inductive Cond (A F : Type) where
  /-- Always true. -/
  | always
  /-- A fact of the context holds. -/
  | is (f : F)
  /-- Another attribute is present in the message. -/
  | has (a : A)
  /-- Negation. -/
  | not (c : Cond A F)
  /-- Conjunction. -/
  | and (c d : Cond A F)
  /-- Disjunction. -/
  | or (c d : Cond A F)

/-- A message: the value of each present attribute. -/
abbrev Msg (A V : Type) := A → Option V

variable {A F V : Type}

/-- Evaluate a condition in a context and a message. -/
def Cond.eval (facts : F → Bool) (m : Msg A V) : Cond A F → Bool
  | .always => true
  | .is f => facts f
  | .has a => (m a).isSome
  | .not c => !c.eval facts m
  | .and c d => c.eval facts m && d.eval facts m
  | .or c d => c.eval facts m || d.eval facts m

/-- Obligation on the presence of an attribute. -/
inductive Level where
  /-- "shall be present". -/
  | shall
  /-- "should be present". -/
  | should
  /-- "may be present" (and attribute rows that only constrain the value). -/
  | may
  /-- "shall not be present". -/
  | shallNot
  deriving DecidableEq, Repr

/-- One rule of an attribute table. -/
structure Rule (A F V : Type) where
  /-- The attribute. -/
  attr : A
  /-- Obligation on presence. -/
  level : Level
  /-- Condition under which the obligation applies. -/
  cond : Cond A F
  /-- Allowed values when present and `valueCond` holds (empty: no constraint). -/
  values : List V
  /-- Condition under which `values` applies. -/
  valueCond : Cond A F

/-- "shall be present" if `c`; `vs` are the allowed values. -/
def shall (a : A) (c : Cond A F) (vs : List V := []) (vc : Cond A F := .always) : Rule A F V :=
  ⟨a, .shall, c, vs, vc⟩

/-- "should be present" if `c`. -/
def should (a : A) (c : Cond A F) (vs : List V := []) : Rule A F V := ⟨a, .should, c, vs, .always⟩

/-- "may be present" under `c`; a value constraint applies whenever present. -/
def permitted (a : A) (c : Cond A F) (vs : List V := []) : Rule A F V := ⟨a, .may, c, vs, .always⟩

/-- "shall not be present" if `c`. -/
def shallNot (a : A) (c : Cond A F) : Rule A F V := ⟨a, .shallNot, c, [], .always⟩

/-- A value constraint: when present and `c` holds, the value is one of `vs`. -/
def holds (a : A) (vs : List V) (c : Cond A F := .always) : Rule A F V := ⟨a, .may, .always, vs, c⟩

variable [BEq V]

/-- Whether the message respects a rule. A `should` rule never makes a message invalid. -/
def Rule.ok (facts : F → Bool) (m : Msg A V) (r : Rule A F V) : Bool :=
  (match r.level with
    | .shall => !r.cond.eval facts m || (m r.attr).isSome
    | .shallNot => !r.cond.eval facts m || (m r.attr).isNone
    | .should => true
    | .may => true) &&
  (match m r.attr with
    | some v => r.values.isEmpty || !r.valueCond.eval facts m || r.values.contains v
    | none => true)

/-- The rules that the message violates. -/
def violations (rules : List (Rule A F V)) (facts : F → Bool) (m : Msg A V) : List (Rule A F V) :=
  rules.filter fun r => !r.ok facts m

/-- Whether the message respects all the rules. -/
def valid (rules : List (Rule A F V)) (facts : F → Bool) (m : Msg A V) : Bool :=
  rules.all fun r => r.ok facts m

/-- The attributes that a "should" rule recommends but that are absent. -/
def missingRecommended (rules : List (Rule A F V)) (facts : F → Bool) (m : Msg A V) : List A :=
  rules.filterMap fun r =>
    if r.level == .should && r.cond.eval facts m && (m r.attr).isNone then some r.attr else none

/-- Build a message from a list of attribute values. -/
def msg [DecidableEq A] (l : List (A × V)) : Msg A V :=
  fun a => (l.find? fun p => p.1 = a).map (·.2)

/-- Build a context from the list of the facts that hold. -/
def ctx [BEq F] (l : List F) : F → Bool := fun f => l.contains f

/-- A valid message carries every mandatory attribute. -/
theorem valid_required {rules : List (Rule A F V)} {facts : F → Bool} {m : Msg A V}
    (h : valid rules facts m = true) {r : Rule A F V} (hr : r ∈ rules) (hl : r.level = .shall)
    (hc : r.cond.eval facts m = true) : (m r.attr).isSome = true := by
  have := List.all_eq_true.mp h r hr
  simp only [Rule.ok, hl, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.1

/-- A valid message carries no forbidden attribute. -/
theorem valid_forbidden {rules : List (Rule A F V)} {facts : F → Bool} {m : Msg A V}
    (h : valid rules facts m = true) {r : Rule A F V} (hr : r ∈ rules) (hl : r.level = .shallNot)
    (hc : r.cond.eval facts m = true) : (m r.attr).isNone = true := by
  have := List.all_eq_true.mp h r hr
  simp only [Rule.ok, hl, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this.1

/-- A valid message has, for every constrained attribute that it carries, one of the allowed
  values. -/
theorem valid_value [LawfulBEq V] {rules : List (Rule A F V)} {facts : F → Bool} {m : Msg A V}
    (h : valid rules facts m = true) {r : Rule A F V} (hr : r ∈ rules) {v : V}
    (hm : m r.attr = some v) (hne : r.values ≠ []) (hc : r.valueCond.eval facts m = true) :
    v ∈ r.values := by
  have h' := List.all_eq_true.mp h r hr
  simp only [Rule.ok, Bool.and_eq_true] at h'
  have h2 := h'.2
  simp [hm, hc, hne] at h2
  exact h2

end FiveGLean.TS29502.Data
