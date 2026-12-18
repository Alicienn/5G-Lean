/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38413.Message

/-!
# Reading the components of NGAP information elements (TS 38.413 clause 9)

The IE semantics of clauses 9.2 and 9.3 constrain the presence of an IE with respect to
another IE of the same message or container ("this IE shall be present if the X IE is set to
the value ..."). To state those rules once, over the abstract values `ASN1.Val` produced by the
generic PER decoder, a `Layout` records where the named components of an ASN.1 type sit:

* `Layout.seq root ext`: a SEQUENCE whose root components are `root` in declaration order (an
  absent OPTIONAL component is `none`), the last one being `iE-Extensions` when the type has
  one; `ext` lists the entries of its `ProtocolExtensionContainer` by `ProtocolIE-ID`. The
  `iE-Extensions` value is `.seqOf` of `.seq [some (.int id), some (.enum crit), some value] _`
  (a `ProtocolExtensionField`);
* `Layout.ies ids`: a message or transfer IE container (`ProtocolIE-Container`): the value is
  `.seq [some (.seqOf items)] _` with the same item shape.

`msgVal` turns a decoded message into the second form, so the rules apply uniformly to
messages, transfer IEs and nested IEs.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1

/-- Where the named components of an ASN.1 type sit in its abstract value. -/
inductive Layout where
  | seq (root : List String) (ext : List (Nat × String))
  | ies (ids : List (Nat × String))
  deriving Repr, Inhabited

/-- The index of an ENUMERATED value. -/
def valEnum? : Val → Option Nat
  | .enum i => some i
  | _ => none

/-- The id and value of a `ProtocolIE-Field` / `ProtocolExtensionField`. -/
def itemOfVal : Val → Option (Nat × Val)
  | .seq (some (.int i) :: _ :: some v :: _) _ => if i < 0 then none else some (i.toNat, v)
  | _ => none

/-- The value of the item with identifier `id` in a list of IE fields. -/
def findItem (items : List Val) (id : Nat) : Option Val :=
  (items.filterMap itemOfVal).lookup id

/-- The decoded message as a `ProtocolIE-Container` value. -/
def msgVal (m : NgMsg) : Val :=
  .seq [some (.seqOf (m.ies.map fun i => .seq [some (.int i.id), some (.enum (match i.crit with
    | .reject => 0 | .ignore => 1 | .notify => 2)), some i.val] []))] []

namespace Layout

/-- The names of the root components of a SEQUENCE layout. -/
def rootNames : Layout → List String
  | .seq root _ => root
  | .ies _ => []

/-- The identifier of a named extension IE or container IE. -/
def idOf (L : Layout) (n : String) : Option Nat :=
  match L with
  | .seq _ ext => (ext.find? (·.2 == n)).map (·.1)
  | .ies ids => (ids.find? (·.2 == n)).map (·.1)

/-- The value of the component or IE named `n` of `v`, `none` when absent (or when the value
does not have the shape of the layout). -/
def get (L : Layout) (v : Val) (n : String) : Option Val :=
  match L, v with
  | .seq root _, .seq comps _ =>
    match root.findIdx? (· == n) with
    | some i => (comps[i]?).bind (fun c => c)
    | none =>
      match L.idOf n, root.findIdx? (· == "iE-Extensions") with
      | some eid, some j =>
        match (comps[j]?).bind (fun c => c) with
        | some (.seqOf items) => findItem items eid
        | _ => none
      | _, _ => none
  | .ies _, .seq (some (.seqOf items) :: _) _ =>
    (L.idOf n).bind (findItem items)
  | _, _ => none

/-- Whether the component or IE named `n` is present. -/
def has (L : Layout) (v : Val) (n : String) : Bool := (L.get v n).isSome

/-- The ENUMERATED index of a component. -/
def enumIdx (L : Layout) (v : Val) (n : String) : Option Nat := (L.get v n).bind valEnum?

/-- Whether bit number `k` (0 = leftmost = first bit) of a BIT STRING component is `1`. -/
def bitSet (L : Layout) (v : Val) (n : String) (k : Nat) : Bool :=
  match L.get v n with
  | some (.bits bs) => bs.getD k false
  | _ => false

/-- Whether an ENUMERATED component has one of the indices `is`. -/
def enumIn (L : Layout) (v : Val) (n : String) (is : List Nat) : Bool :=
  match L.enumIdx v n with
  | some i => is.contains i
  | none => false

end Layout

/-- The messages of `NgMsg` as values of a `Layout.ies` layout. -/
def msgGet (L : Layout) (m : NgMsg) (n : String) : Option Val := L.get (msgVal m) n

end FiveGLean.TS38413.General
