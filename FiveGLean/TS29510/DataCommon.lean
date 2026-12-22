/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29502.DataRules

/-!
# TS 29.510: shared formats of the data model (clause 6)

String formats, map keys, shared-data placeholders and the generic attribute rules (reused from
`FiveGLean.TS29502.DataRules`, with attributes, facts and values named by strings).
-/

namespace FiveGLean.TS29510.Data

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- One row of an attribute table: attributes, facts and values are named by strings. -/
abbrev R := Rule String String String

/-- A map key is a JSON string of at most 32 characters. -/
def validMapKey (k : String) : Bool := k.length ≤ 32

/-- A map: unique keys, each a valid key. -/
def validKeys (keys : List String) : Bool := keys.all validMapKey && keys.eraseDups == keys

/-- Lower or upper case hexadecimal digit. -/
def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- The groups of a UUID version 4 (RFC 9562): 8-4-4-4-12 hexadecimal characters, version `4`,
variant `8`, `9`, `a` or `b`. -/
def isUuidV4 (s : String) : Bool :=
  match s.splitOn "-" with
  | [a, b, c, d, e] =>
    a.length == 8 && b.length == 4 && c.length == 4 && d.length == 4 && e.length == 12 &&
    [a, b, c, d, e].all (fun g => g.toList.all isHex) &&
    c.toList.head? == some '4' &&
    (d.toList.head?.map (fun x => "89abAB".toList.contains x) == some true)
  | _ => false

#guard isUuidV4 "f81d4fae-7dec-41d0-a765-00a0c91e6bf6"
#guard !isUuidV4 "f81d4fae-7dec-11d0-a765-00a0c91e6bf6"

/-- A receiver compares UUIDs without case. -/
def uuidEq (a b : String) : Bool := a.toLower == b.toLower

#guard uuidEq "AB12" "ab12"

/-- A sender writes hexadecimal letters in lower case. -/
def senderUuid (s : String) : String := s.toLower

/-- A string of decimal digits only. -/
def digitsOnly (s : String) : Bool := !s.isEmpty && s.toList.all Char.isDigit

/-- A boolean attribute that is absent counts as `false`. -/
def flag (v : Option Bool) : Bool := v.getD false

/-- An attribute whose absence means "every value of the list". -/
def orAll {α : Type} (v : Option (List α)) (all : List α) : List α := v.getD all

/-- An IE whose only allowed value is `true` when present. -/
def trueOnly (v : Option Bool) : Bool := v != some false

/-- In shared data a mandatory attribute carries a placeholder, ignored by the receiver: the
individual value wins. -/
def mergeShared {α : Type} (individual : Option α) (shared : Option α) : Option α :=
  individual.orElse fun _ => shared

theorem mergeShared_individual {α : Type} (v : α) (s : Option α) :
    mergeShared (some v) s = some v := rfl

/-- The placeholder of a mandatory string attribute in shared data. -/
def sharedPlaceholder : String := "NULL"

/-- The Nil UUID. -/
def nilUuid : String := "00000000-0000-0000-0000-000000000000"

/-- A DNN: the Network Identifier, optionally followed by an Operator Identifier. -/
structure Dnn where
  /-- Network Identifier. -/
  networkId : String
  /-- Operator Identifier. -/
  operatorId : Option String := none
  deriving DecidableEq, Repr

/-- The textual form of a DNN. -/
def Dnn.text (d : Dnn) : String :=
  d.networkId ++ (d.operatorId.map ("." ++ ·)).getD ""

end FiveGLean.TS29510.Data
