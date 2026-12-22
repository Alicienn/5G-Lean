/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec

/-!
# TS 24.526: octet-level building blocks

Length-prefixed strings, optional fields and lists of typed items, shared by the URSP
(clause 5.2) and ANDSP (clause 5.3) codecs.

A list of typed items has no per-item length, so a receiver that meets an unknown type
identifier cannot find the next item. `parseList` therefore returns the items read so far
together with the unknown identifier and the octets that follow it (clause 4.2.3).
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A string preceded by its length on `k` octets. -/
def lp (k : Nat) : Codec Bytes where
  encode v := beEncode k v.length ++ v
  decode := do
    let n ← Decoder.beNat k
    Decoder.take n
  wf v := v.length < 256 ^ k

theorem lp_roundTrip (k : Nat) : (lp k).RoundTrip := by
  intro v rest h
  simp only [lp, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.beNat_append k v.length (v ++ rest) h)]
  exact Decoder.take_append v rest

/-- A field that is present only when an indicator says so. -/
def optDecode {α : Type} (c : Codec α) (present : Bool) : Decoder (Option α) :=
  if present then do return some (← c.decode) else pure none

/-- Encoding of an optional field. -/
def optEncode {α : Type} (c : Codec α) : Option α → Bytes
  | some x => c.encode x
  | none => []

/-- The optional value is well formed when it is present. -/
def optWf {α : Type} (c : Codec α) : Option α → Prop
  | some x => c.wf x
  | none => True

theorem optDecode_encode {α : Type} {c : Codec α} (h : c.RoundTrip) (o : Option α)
    (rest : Bytes) (w : optWf c o) :
    optDecode c o.isSome (optEncode c o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some x =>
    simp only [optDecode, optEncode, Option.isSome_some, ite_true]
    rw [Decoder.bind_ok (h x rest w)]
    rfl

/-- What follows the last recognised item of a list: nothing, or an unknown type identifier
and the octets after it. -/
abbrev Unknown := Option (UInt8 × Bytes)

/-- Encoding of the unrecognised tail. -/
def Unknown.encode : Unknown → Bytes
  | none => []
  | some (t, r) => t :: r

/-- Reads items while their type identifier is known. `fuel` bounds the number of items. -/
def parseFuel {α : Type} (known : UInt8 → Bool) (d : Decoder α) :
    Nat → Bytes → Except DecodeError (List α × Unknown)
  | _, [] => .ok ([], none)
  | 0, _ :: _ => .error (.invalid "item without octets")
  | n + 1, t :: r =>
    if known t then
      match d (t :: r) with
      | .ok (x, rest) =>
        (parseFuel known d n rest).map fun p => (x :: p.1, p.2)
      | .error e => .error e
    else .ok ([], some (t, r))

/-- Reads a whole field as a list of items. -/
def parseList {α : Type} (known : UInt8 → Bool) (d : Decoder α) (bs : Bytes) :
    Except DecodeError (List α × Unknown) :=
  parseFuel known d bs.length bs

/-- The octets of a list of items. -/
def encodeItems {α : Type} (enc : α → Bytes) (l : List α) : Bytes := l.flatMap enc

/-- What `parseList` needs to know about one item. -/
structure ItemOk {α : Type} (known : UInt8 → Bool) (d : Decoder α) (enc : α → Bytes) (x : α) :
    Prop where
  /-- The encoding starts with a known type identifier. -/
  head : ∃ t r, enc x = t :: r ∧ known t = true
  /-- The item decoder reads the item back. -/
  read : ∀ rest, d (enc x ++ rest) = .ok (x, rest)

/-- The unrecognised tail is well formed when its identifier is unknown. -/
def Unknown.Wf (known : UInt8 → Bool) : Unknown → Prop
  | none => True
  | some (t, _) => known t = false

theorem parseFuel_encode {α : Type} {known : UInt8 → Bool} {d : Decoder α} {enc : α → Bytes}
    (u : Unknown) (hu : u.Wf known) :
    ∀ (l : List α) (n : Nat), (∀ x ∈ l, ItemOk known d enc x) →
      (encodeItems enc l ++ u.encode).length ≤ n →
      parseFuel known d n (encodeItems enc l ++ u.encode) = .ok (l, u) := by
  intro l
  induction l with
  | nil =>
    intro n _ hn
    cases u with
    | none => simp [encodeItems, Unknown.encode, parseFuel]
    | some p =>
      obtain ⟨t, r⟩ := p
      simp only [encodeItems, List.flatMap_nil, List.nil_append, Unknown.encode] at hn ⊢
      cases n with
      | zero => simp at hn
      | succ n =>
        have : known t = false := hu
        simp [parseFuel, this]
  | cons x l ih =>
    intro n hl hn
    have hx := hl x (by simp)
    obtain ⟨t, r, he, hk⟩ := hx.head
    have hsplit : encodeItems enc (x :: l) ++ u.encode =
        enc x ++ (encodeItems enc l ++ u.encode) := by
      simp [encodeItems]
    rw [hsplit] at hn ⊢
    have hread := hx.read (encodeItems enc l ++ u.encode)
    rw [he] at hn hread ⊢
    simp only [List.cons_append] at hn hread ⊢
    cases n with
    | zero => simp at hn
    | succ n =>
      have hlen : (encodeItems enc l ++ u.encode).length ≤ n := by
        simp only [List.length_cons, List.length_append] at hn ⊢
        omega
      simp only [parseFuel, hk, ite_true, hread]
      rw [ih n (fun y hy => hl y (by simp [hy])) hlen]
      rfl

/-- Round trip of a list of items followed by an optional unrecognised tail. -/
theorem parseList_encode {α : Type} {known : UInt8 → Bool} {d : Decoder α} {enc : α → Bytes}
    (l : List α) (u : Unknown) (hl : ∀ x ∈ l, ItemOk known d enc x) (hu : u.Wf known) :
    parseList known d (encodeItems enc l ++ u.encode) = .ok (l, u) :=
  parseFuel_encode u hu l _ hl (Nat.le_refl _)

end FiveGLean.TS24526
