/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514 clause 5.6: common vocabulary of the data model
-/

namespace FiveGLean.TS29514.DataModel

/-- The "P" column of an attribute table. -/
inductive Presence where
  /-- Mandatory. -/
  | m
  /-- Conditional. -/
  | c
  /-- Optional. -/
  | o
  deriving DecidableEq, Repr

/-- One row of an attribute table. `max = none` stands for "N". -/
structure Attr where
  name : String
  dataType : String
  presence : Presence
  min : Nat
  max : Option Nat
  applicability : String
  deriving Repr

/-- Shorthand for one row. -/
def attr (name dataType : String) (p : Presence) (min : Nat) (max : Option Nat)
    (applicability : String := "") : Attr :=
  ⟨name, dataType, p, min, max, applicability⟩

/-- The mandatory attributes of `table` that are absent from `present`. -/
def missingMandatory (table : List Attr) (present : List String) : List String :=
  table.filterMap fun a => if a.presence = .m ∧ a.name ∉ present then some a.name else none

/-- The attributes of `present` that the table does not define. -/
def unknownAttrs (table : List Attr) (present : List String) : List String :=
  present.filter fun p => table.all fun a => a.name != p

/-- Whether `n` occurrences of the attribute respect its cardinality. -/
def cardinalityOk (a : Attr) (n : Nat) : Bool :=
  decide (a.min ≤ n) && a.max.all fun hi => decide (n ≤ hi)

/-- No mandatory attribute is missing exactly when every mandatory row is present. -/
theorem missingMandatory_eq_nil {table : List Attr} {present : List String} :
    missingMandatory table present = [] ↔
      ∀ a ∈ table, a.presence = .m → a.name ∈ present := by
  simp [missingMandatory, List.filterMap_eq_nil_iff]

/-- Only attributes (or values) of `allowed` are present. -/
def onlyThese (allowed present : List String) : Bool :=
  present.all fun p => allowed.contains p

/-- Hexadecimal digit as restricted by the string formats: "0" to "9" or "A" to "F". -/
def isUpperHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F')

/-- A string of exactly `n` upper case hexadecimal digits. -/
def isHexString (n : Nat) (s : String) : Bool :=
  s.toList.length == n && s.toList.all isUpperHex

end FiveGLean.TS29514.DataModel
