/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.DataRules

/-!
# TS 29.520: the statements made by the Nnwdaf procedures and data types

The service descriptions of clause 4 and the data type tables of clause 5 are
lists of conditional statements about one message exchange: which attributes a
message carries, what a party does, and how a request is answered. Each
sentence is one value of `Rule` (attributes of a message), `Duty` (behaviour of
a party), `Request` (method and resource URI) or `Reply` (status code).

Conditions and instances are those of `FiveGLean.TS29518.Data`. Situations are
atoms: `ev=X` (the event is X), `feat=X` (feature X is supported), `notif=X`
(notification method X), or a named fact about the sender that the message does
not carry.
-/

namespace FiveGLean.TS29520

export FiveGLean.TS29518.Data (Cond Instance Attr)

open FiveGLean.TS29518.Data

/-- One statement about the attributes of a message. -/
inductive Rule where
  /-- Shall be present when the condition holds. -/
  | required (attr : String) (c : Cond)
  /-- Shall be absent when the condition holds. -/
  | forbidden (attr : String) (c : Cond)
  /-- May be present when the condition holds: a permission. -/
  | may (attr : String) (c : Cond)
  /-- Should be present when the condition holds: a recommendation. -/
  | should (attr : String) (c : Cond)
  /-- At least one of the attributes shall be present. -/
  | anyOf (attrs : List String) (c : Cond)
  /-- Exactly one of the attributes shall be present. -/
  | oneOf (attrs : List String) (c : Cond)
  /-- The attributes shall not all be present together. -/
  | exclusive (attrs : List String) (c : Cond)
  /-- When present, the content is taken from `source`. -/
  | content (attr : String) (source : String)
  /-- When the condition holds, the attribute has this value. -/
  | value (attr : String) (v : String) (c : Cond)
  /-- When present, the attribute has this value. -/
  | fixed (attr : String) (v : String)
  deriving Repr

/-- Whether an instance respects a rule. Permissions and recommendations do not
constrain conformance. -/
def Rule.ok (i : Instance) : Rule → Bool
  | .required a c => !c.eval i || i.has a
  | .forbidden a c => !c.eval i || !i.has a
  | .may _ _ => true
  | .should _ _ => true
  | .anyOf as c => !c.eval i || as.any i.has
  | .oneOf as c => !c.eval i || (as.filter i.has).length == 1
  | .exclusive as c => !c.eval i || !as.all i.has
  | .content a s => !i.has a || (i.sources.find? (·.1 == a)).map (·.2) == some s
  | .value a v c => !c.eval i || i.value a == some v
  | .fixed a v => !i.has a || i.value a == some v

/-- An instance respects every rule of a list. -/
def respects (rules : List Rule) (i : Instance) : Bool := rules.all (·.ok i)

theorem respects_mem {rs i r} (h : respects rs i = true) (hr : r ∈ rs) : r.ok i = true :=
  List.all_eq_true.mp h r hr

/-- A required attribute of a respected list is present when its condition holds. -/
theorem respects_required {rs i a c} (h : respects rs i = true)
    (hr : Rule.required a c ∈ rs) (hc : c.eval i = true) : i.has a = true := by
  have := respects_mem h hr
  simpa [Rule.ok, hc] using this

/-- A forbidden attribute of a respected list is absent when its condition holds. -/
theorem respects_forbidden {rs i a c} (h : respects rs i = true)
    (hr : Rule.forbidden a c ∈ rs) (hc : c.eval i = true) : i.has a = false := by
  have := respects_mem h hr
  simpa [Rule.ok, hc] using this

/-- How strongly a party is bound to an action. -/
inductive Strength where
  | shall
  | shallNot
  | should
  | may
  deriving DecidableEq, Repr

/-- One statement about the behaviour of a party. -/
structure Duty where
  actor : String
  action : String
  strength : Strength
  when_ : Cond
  deriving Repr

/-- Whether the actions performed by the actor respect the duty. -/
def Duty.ok (i : Instance) (done : List String) (d : Duty) : Bool :=
  match d.strength with
  | .shall => !d.when_.eval i || done.contains d.action
  | .shallNot => !d.when_.eval i || !done.contains d.action
  | .should | .may => true

/-- The actions that are mandatory in a situation. -/
def mandatory (ds : List Duty) (i : Instance) : List String :=
  (ds.filter fun d => d.strength == .shall && d.when_.eval i).map (·.action)

/-- Performing exactly the mandatory actions satisfies every obligation. -/
theorem mandatory_shall (ds : List Duty) (i : Instance) (d : Duty) (hd : d ∈ ds)
    (hs : d.strength = .shall) : d.ok i (mandatory ds i) = true := by
  unfold Duty.ok
  rw [hs]
  cases h : d.when_.eval i
  · rfl
  · have : d.action ∈ mandatory ds i :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hs, h]⟩, rfl⟩
    simpa using this

/-- HTTP methods of the Nnwdaf services. -/
inductive Method where
  | get
  | post
  | put
  | patch
  | delete
  deriving DecidableEq, Repr

/-- A request: method and resource URI below `{apiRoot}`. -/
structure Request where
  method : Method
  path : String
  deriving DecidableEq, Repr

/-- The answer to a request in a situation: status code and `cause`. -/
structure Reply where
  status : Nat
  cause : String := ""
  when_ : Cond
  deriving Repr

/-- The first reply of a table whose situation holds. -/
def answer (rs : List Reply) (i : Instance) : Option Reply :=
  rs.find? (·.when_.eval i)

theorem answer_applies {rs i r} (h : answer rs i = some r) : r ∈ rs ∧ r.when_.eval i = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some (p := fun r : Reply => r.when_.eval i) h⟩

end FiveGLean.TS29520
