/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.518: conditions on the attributes of the API data types (clause 6.x.6)

A data type is a table of attributes (`Attr`). The sentences of the tables
("this IE shall be present if ...", "when present it shall contain ...") are
`Rule`s over an instance: the attributes present with their values, the
situations that hold, and the source of each attribute's content.

Situations (`Cond.atom`) are facts about the sender's context, such as "the
feature is supported", that the message itself does not carry.
-/

namespace FiveGLean.TS29518.Data

/-- One attribute row: name, data type, presence column and cardinality. -/
structure Attr where
  name : String
  dataType : String
  presence : String
  cardinality : String
  deriving DecidableEq, Repr

/-- Condition of a rule. -/
inductive Cond where
  | tt
  /-- A situation of the sender. -/
  | atom (name : String)
  /-- Another attribute is present. -/
  | has (attr : String)
  | not (c : Cond)
  | and (a b : Cond)
  | or (a b : Cond)
  deriving Repr

/-- An instance of a data type, with the sender's context. -/
structure Instance where
  /-- Present attributes with their value. -/
  values : List (String × String) := []
  /-- Situations that hold. -/
  atoms : List String := []
  /-- What each attribute's content was taken from. -/
  sources : List (String × String) := []
  deriving Repr

def Instance.has (i : Instance) (a : String) : Bool := i.values.any (·.1 == a)

def Instance.value (i : Instance) (a : String) : Option String :=
  (i.values.find? (·.1 == a)).map (·.2)

def Cond.eval (i : Instance) : Cond → Bool
  | .tt => true
  | .atom n => i.atoms.contains n
  | .has a => i.has a
  | .not c => !c.eval i
  | .and a b => a.eval i && b.eval i
  | .or a b => a.eval i || b.eval i

/-- One sentence of a data type table. -/
inductive Rule where
  /-- Shall be present when the condition holds. -/
  | required (attr : String) (c : Cond)
  /-- Shall be absent when the condition holds. -/
  | forbidden (attr : String) (c : Cond)
  /-- May be present when the condition holds: a permission. -/
  | may (attr : String) (c : Cond)
  /-- Should be present when the condition holds: a recommendation. -/
  | should (attr : String) (c : Cond)
  /-- When present, the content is taken from `source`. -/
  | content (attr : String) (source : String)
  /-- When the condition holds, the attribute has this value. -/
  | value (attr : String) (v : String) (c : Cond)
  /-- When present, the attribute has this value. -/
  | fixed (attr : String) (v : String)
  deriving Repr

def Rule.attr : Rule → String
  | .required a _ | .forbidden a _ | .may a _ | .should a _ | .content a _
  | .value a _ _ | .fixed a _ => a

/-- Whether an instance respects a rule. Permissions and recommendations do not
constrain conformance. -/
def Rule.ok (i : Instance) : Rule → Bool
  | .required a c => !c.eval i || i.has a
  | .forbidden a c => !c.eval i || !i.has a
  | .may _ _ => true
  | .should _ _ => true
  | .content a s => !i.has a || (i.sources.find? (·.1 == a)).map (·.2) == some s
  | .value a v c => !c.eval i || i.value a == some v
  | .fixed a v => !i.has a || i.value a == some v

/-- Recommendations that an instance does not follow. -/
def Rule.unheeded (i : Instance) : Rule → Bool
  | .should a c => c.eval i && !i.has a
  | _ => false

/-- An instance conforms to a type: mandatory attributes present, only known
attributes, and every rule respected. -/
def conforms (type : List Attr) (rules : List Rule) (i : Instance) : Bool :=
  type.all (fun a => a.presence != "M" || i.has a.name) &&
  i.values.all (fun v => type.any (·.name == v.1)) &&
  rules.all (·.ok i)

theorem conforms_rules {t rs i} (h : conforms t rs i = true) : ∀ r ∈ rs, r.ok i = true := by
  unfold conforms at h
  simp only [Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2

theorem required_holds {t rs i a c} (h : conforms t rs i = true)
    (hm : Rule.required a c ∈ rs) (hc : c.eval i = true) : i.has a = true := by
  have := conforms_rules h _ hm
  simpa [Rule.ok, hc] using this

end FiveGLean.TS29518.Data
