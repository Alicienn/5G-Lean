/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 6 and 6.1: need codes, conditional presence, suffixed fields

The vocabulary shared by the field descriptions of chapter 6: what a UE does
with a field that is absent (need codes), when a conditional field has to be
present (conditional presence tables) and how an extension field with a version
suffix relates to the original one.
-/

namespace FiveGLean.TS36331.Fields

/-- Need codes of optional downlink fields (clause 6.1). -/
inductive Need where
  /-- `Need ON`: no action when the field is absent. -/
  | on
  /-- `Need OR`: the UE discontinues the existing value when the field is absent. -/
  | or
  /-- `Need OP`: the behaviour on absence is specified elsewhere. -/
  | op
  deriving Repr, DecidableEq

/-- The value the UE holds after a message that does not contain the field.
`rule` is the behaviour stated explicitly in the description of the field or in
the conditional presence table, if any; it takes priority over continuing to use
the existing value. -/
@[req "REQ-36331-6.1-001"]
def afterAbsent {α : Type} (rule : Option (Option α → Option α)) (stored : Option α) : Option α :=
  match rule with
  | some f => f stored
  | none => stored

/-- A field with `Need OP` needs a stated behaviour on absence. -/
@[req "REQ-36331-6.1-002"]
def opBehaviourStated {α : Type} (need : Need) (rule : Option (Option α → Option α)) : Bool :=
  match need with
  | .op => rule.isSome
  | _ => true

/-- `Need ON`: the UE keeps the existing value. -/
@[req "REQ-36331-6.1-003"]
def onAbsentOn {α : Type} (stored : Option α) : Option α := afterAbsent none stored

/-- `Need OR`: the UE stops using and deletes the existing value. -/
@[req "REQ-36331-6.1-004"]
def onAbsentOr {α : Type} (_stored : Option α) : Option α := none

/-- In system information `Need ON` is read as `Need OR`. -/
@[req "REQ-36331-6.1-005"]
def inSystemInformation : Need → Need
  | .on => .or
  | n => n

/-- System information never leaves a field on `Need ON`. -/
theorem systemInformation_not_on (n : Need) : inSystemInformation n ≠ .on := by
  cases n <;> decide

/-- An extension field or extension group used in downlink, with the need code
of its own declaration if it has one. -/
inductive Ext where
  | node (id : Nat) (need : Option Need) (children : List Ext)
  deriving Inhabited

/-- A parent that includes child extension fields carries no need code, at any
depth. -/
@[req "REQ-36331-6.1-006"]
def Ext.wellFormed : Ext → Bool
  | .node _ need children =>
    (children.isEmpty || need.isNone) && allWellFormed children
where
  /-- `wellFormed` of every child. -/
  allWellFormed : List Ext → Bool
    | [] => true
    | c :: cs => c.wellFormed && allWellFormed cs

/-- The identifiers of the fields that the UE releases when the extension
group above them is absent: the descent goes through the fields without need
code and stops at the first need code, applying it. -/
@[req "REQ-36331-6.1-007" "REQ-36331-6.1-008"]
def Ext.releasedBelow : List Ext → List Nat
  | [] => []
  | .node id need children :: rest =>
    (match need with
      | some .or => [id]
      | some _ => []
      | none => releasedBelow children) ++ releasedBelow rest

/-- A field with `Need ON` shields everything under it: nothing below it is
released when its ancestors are absent. -/
theorem releasedBelow_shielded (id : Nat) (children : List Ext) :
    Ext.releasedBelow [.node id (some .on) children] = [] := by
  simp [Ext.releasedBelow]

/-- A child with `Need OR` below a parent without need code is released. -/
theorem releasedBelow_nested (p c : Nat) :
    Ext.releasedBelow [.node p none [.node c (some .or) []]] = [c] := by
  simp [Ext.releasedBelow]

/-! ## Conditional presence -/

/-- What a conditional presence condition says about a field in one context. -/
inductive Presence where
  | mandatory
  | optional (need : Need)
  /-- Not present; `release` says whether the UE deletes the existing value. -/
  | notPresent (release : Bool)
  deriving Repr, DecidableEq

/-- Whether a message may carry (or omit) the field. -/
def Presence.admits (p : Presence) (present : Bool) : Bool :=
  match p with
  | .mandatory => present
  | .optional _ => true
  | .notPresent _ => !present

/-- The value the UE holds after a message: `received` is the field of the
message. -/
def Presence.stored {α : Type} (p : Presence) (stored received : Option α) : Option α :=
  match received, p with
  | some v, _ => some v
  | none, .optional .or => none
  | none, .notPresent true => none
  | none, _ => stored

/-- "Mandatory present if `c`; otherwise not present and the UE deletes it". -/
def mandatoryElseDelete (c : Bool) : Presence := if c then .mandatory else .notPresent true

/-- "Optionally present with need code `n` if `c`; otherwise not present and the
UE deletes it". -/
def optionalElseDelete (c : Bool) (n : Need) : Presence :=
  if c then .optional n else .notPresent true

/-- When the condition fails, an existing value does not survive. -/
theorem mandatoryElseDelete_clears {α : Type} (s : Option α) :
    (mandatoryElseDelete false).stored s none = none := rfl

theorem optionalElseDelete_clears {α : Type} (n : Need) (s : Option α) :
    (optionalElseDelete false n).stored s none = none := rfl

/-- A message that is admitted for a mandatory field contains it. -/
theorem mandatory_admits_only_present (p : Bool) (h : Presence.mandatory.admits p = true) :
    p = true := h

/-- A field with `Need ON` keeps its value when the message leaves it out. -/
theorem need_on_keeps {α : Type} (s : Option α) :
    (Presence.optional .on).stored s none = s := rfl

/-- Duplex mode of the cell a condition refers to. -/
inductive Duplex where
  | fdd
  | tdd
  deriving Repr, DecidableEq

/-! ## Suffixed fields -/

/-- The value in use when a field exists without suffix and with a version
suffix: the suffixed one, whenever it is signalled. -/
def suffixed {α : Type} (base : α) (ext : Option α) : α := ext.getD base

theorem suffixed_some {α : Type} (b e : α) : suffixed b (some e) = e := rfl

theorem suffixed_none {α : Type} (b : α) : suffixed b none = b := rfl

/-- Once the suffixed field is signalled, the original one has no effect. -/
theorem suffixed_ignores_base {α : Type} (b b' e : α) :
    suffixed b (some e) = suffixed b' (some e) := rfl

end FiveGLean.TS36331.Fields
