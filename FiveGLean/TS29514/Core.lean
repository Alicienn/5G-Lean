/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.514: vocabulary of the Npcf_PolicyAuthorization procedures

Three executable kinds of normative statement are used throughout the TS 29.514 modules:

* `Rule` (shared with the other service based interfaces): presence and value of an attribute in a
  request, response or notification;
* `Duty`: an action that an actor shall (or may) perform when a condition holds;
* `Reject`: an error response (HTTP status and application error `cause`) that the PCF returns
  when a condition holds.

Conditions talk about facts of the context (`F "..."`) and about the presence of attributes
(`H "..."`).
-/

namespace FiveGLean.TS29514

export FiveGLean.TS29502.Data (Cond Rule Level Msg shall should permitted shallNot holds valid
  violations msg ctx)

/-- Conditions over named facts and named attributes. -/
abbrev C := Cond String String

/-- Attribute rules over named attributes and values. -/
abbrev R := Rule String String String

/-- A fact of the context holds. -/
def F (s : String) : C := .is s
/-- An attribute is present. -/
def H (s : String) : C := .has s
/-- Always. -/
def T : C := .always
/-- Negation. -/
def N (c : C) : C := .not c
/-- Conjunction of a list of conditions. -/
def All (l : List C) : C := l.foldr .and .always
/-- Disjunction of a list of conditions. -/
def Any (l : List C) : C := l.foldr .or (.not .always)

/-- The entities that the procedures give obligations to. -/
inductive Actor where
  /-- The NF service consumer (AF, NEF, TSCTSF, PCF for the UE...). -/
  | consumer
  /-- The PCF for the PDU session, or the PCF for the UE. -/
  | pcf
  deriving DecidableEq, Repr

/-- Strength of an obligation. -/
inductive Strength where
  | shall
  | should
  | may
  deriving DecidableEq, Repr

/-- `actor` shall (should, may) perform `act` when `cond` holds. -/
structure Duty where
  actor : Actor
  strength : Strength
  cond : C
  act : String

/-- "The NF service consumer shall ...". -/
def cShall (c : C) (act : String) : Duty := ⟨.consumer, .shall, c, act⟩
/-- "The NF service consumer may ...". -/
def cMay (c : C) (act : String) : Duty := ⟨.consumer, .may, c, act⟩
/-- "The NF service consumer should ...". -/
def cShould (c : C) (act : String) : Duty := ⟨.consumer, .should, c, act⟩
/-- "The PCF shall ...". -/
def pShall (c : C) (act : String) : Duty := ⟨.pcf, .shall, c, act⟩
/-- "The PCF may ...". -/
def pMay (c : C) (act : String) : Duty := ⟨.pcf, .may, c, act⟩
/-- "The PCF should ...". -/
def pShould (c : C) (act : String) : Duty := ⟨.pcf, .should, c, act⟩

/-- The actions of `actor` with the given strength that are due in a context. -/
def due (ds : List Duty) (actor : Actor) (strength : Strength) (facts : String → Bool)
    (m : Msg String String) : List String :=
  ds.filterMap fun d =>
    if d.actor == actor && d.strength == strength && d.cond.eval facts m then some d.act else none

/-- An action is due exactly when some duty of the table with a true condition names it. -/
theorem mem_due {ds : List Duty} {a : Actor} {s : Strength} {facts : String → Bool}
    {m : Msg String String} {x : String} :
    x ∈ due ds a s facts m ↔
      ∃ d ∈ ds, d.actor = a ∧ d.strength = s ∧ d.cond.eval facts m = true ∧ d.act = x := by
  unfold due
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨d, hd, hc.1.1, hc.1.2, hc.2, Option.some.inj h⟩
    · exact absurd h (by simp)
  · rintro ⟨d, hd, h1, h2, h3, h4⟩
    exact ⟨d, hd, by simp [h1, h2, h3, h4]⟩

/-- An error response of the PCF. `mandatory` distinguishes "shall reject" from "may reject". -/
structure Reject where
  status : Nat
  cause : String
  mandatory : Bool
  cond : C

/-- "The PCF shall reject the request with `status` and `cause`". -/
def rej (status : Nat) (cause : String) (c : C) : Reject := ⟨status, cause, true, c⟩
/-- "The PCF may reject the request with `status` and `cause`". -/
def mayRej (status : Nat) (cause : String) (c : C) : Reject := ⟨status, cause, false, c⟩

/-- The first mandatory rejection that applies, if any. A "may reject" row is only applied when the
  operator policy (`local`) chooses it. -/
def decide_ (rs : List Reject) (facts : String → Bool) (m : Msg String String)
    («local» : String → Bool := fun _ => false) : Option Reject :=
  rs.find? fun r => (r.mandatory || «local» r.cause) && r.cond.eval facts m

/-- A request is accepted only if no mandatory rejection applies to it. -/
theorem accepted_no_mandatory {rs : List Reject} {facts : String → Bool}
    {m : Msg String String} {l : String → Bool} (h : decide_ rs facts m l = none)
    {r : Reject} (hr : r ∈ rs) (hm : r.mandatory = true) : r.cond.eval facts m = false := by
  have := List.find?_eq_none.mp h r hr
  simpa [hm] using this

/-- A rejection is always justified by a row of the table whose condition holds. -/
theorem rejected_justified {rs : List Reject} {facts : String → Bool} {m : Msg String String}
    {l : String → Bool} {r : Reject} (h : decide_ rs facts m l = some r) :
    r ∈ rs ∧ r.cond.eval facts m = true := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true] at h2
  exact ⟨h1, h2.2⟩

end FiveGLean.TS29514
