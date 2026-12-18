/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# Helpers for the 5GSM information elements of TS 24.501 clause 9.11.4

Bit-field access on octets, bounded splitting of byte strings and a generic
decoder for concatenated items, shared by the modules `SmA` to `SmE`.
Bit positions of `fld` and `flag` are counted from zero at the least
significant bit (bit 1 of the 3GPP figures is position 0).
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-- The field of `len` bits whose least significant bit is at 0-based position `lo`. -/
def fld (b : UInt8) (lo len : Nat) : Nat := b.toNat / 2 ^ lo % 2 ^ len

/-- The bit at 0-based position `i`. -/
def flag (b : UInt8) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

/-- `1` for `true`, `0` for `false`. -/
def bn (b : Bool) : Nat := if b then 1 else 0


theorem bn_le (b : Bool) : bn b ≤ 1 := by cases b <;> simp [bn]

theorem toNat_octet_mod (n : Nat) : (octet n).toNat = n % 256 := by simp [octet]

/-- A flag equals `a` iff the corresponding bit of the number is `bn a`. -/
theorem flag_octet_iff (n i : Nat) (a : Bool) :
    flag (octet n) i = a ↔ n % 256 / 2 ^ i % 2 = bn a := by
  cases a <;> simp [flag, bn, toNat_octet_mod] <;> omega

theorem fld_octet (n lo len : Nat) : fld (octet n) lo len = n % 256 / 2 ^ lo % 2 ^ len := by
  simp [fld, toNat_octet_mod]

theorem flag_iff (b : UInt8) (i : Nat) (a : Bool) :
    flag b i = a ↔ b.toNat / 2 ^ i % 2 = bn a := by
  cases a <;> simp [flag, bn] <;> omega

/-- Splits a byte string after `n` octets, failing if it is shorter. -/
def split? (n : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

theorem split?_append (xs rest : Bytes) : split? xs.length (xs ++ rest) = some (xs, rest) := by
  simp [split?]

theorem split?_append' (n : Nat) (xs rest : Bytes) (h : xs.length = n) :
    split? n (xs ++ rest) = some (xs, rest) := by
  subst h; exact split?_append xs rest

theorem split?_self (n : Nat) (xs : Bytes) (h : xs.length = n) : split? n xs = some (xs, []) := by
  simpa using split?_append' n xs [] h

theorem split?_cons1 (x : UInt8) (rest : Bytes) : split? 1 (x :: rest) = some ([x], rest) := by
  simpa using split?_append' 1 [x] rest rfl

/-- Accepts a decoding result only if all octets were consumed. -/
def whole {α : Type} : Option (α × Bytes) → Option α
  | some (x, []) => some x
  | _ => none

theorem whole_some {α : Type} (x : α) : whole (some (x, [])) = some x := rfl

/-- Decodes a concatenation of items with `dec`, using `fuel` as bound on the number of items
(every item consumes at least one octet, so the length of the input is enough). -/
def decodeItems {α : Type} (dec : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, bs@(_ :: _) =>
    match dec bs with
    | none => none
    | some (x, rest) =>
      match decodeItems dec n rest with
      | none => none
      | some xs => some (x :: xs)

/-- Encodes a list of items by concatenation. -/
def encodeItems {α : Type} (enc : α → Bytes) (xs : List α) : Bytes := xs.flatMap enc

/-- Round trip of concatenated items, from the round trip of one item followed by any rest.
Each encoded item has to be non-empty. -/
theorem decodeItems_encodeItems {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (wf : α → Prop) (hne : ∀ x, wf x → enc x ≠ [])
    (h : ∀ x rest, wf x → dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (n : Nat), (∀ x ∈ xs, wf x) → xs.length ≤ n →
      decodeItems dec n (encodeItems enc xs) = some xs := by
  intro xs
  induction xs with
  | nil => intro n _ _; simp [encodeItems, decodeItems]
  | cons x xs ih =>
    intro n hw hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hl; omega⟩
    have hx := hw x (by simp)
    have hne' := hne x hx
    have : encodeItems enc (x :: xs) = enc x ++ encodeItems enc xs := by simp [encodeItems]
    have ih' := ih m (fun y hy => hw y (by simp [hy])) (by simp at hl; omega)
    have h1 := h x (encodeItems enc xs) hx
    rcases hE : enc x with _ | ⟨b, bs⟩
    · exact absurd hE hne'
    · rw [hE] at h1
      rw [this, hE]
      simp only [List.cons_append, decodeItems]
      simp only [List.cons_append] at h1
      rw [h1]
      simp [ih']

/-- Length of `encodeItems`. -/
theorem length_encodeItems {α : Type} (enc : α → Bytes) (xs : List α) :
    (encodeItems enc xs).length = (xs.map (fun x => (enc x).length)).sum := by
  simp [encodeItems, List.length_flatMap]

theorem fld_lt (b : UInt8) (lo len : Nat) : fld b lo len < 2 ^ len :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The field of `len` bits at 0-based position `lo`, as an element of `Fin (2 ^ len)`. -/
def fin' (b : UInt8) (lo len : Nat) : Fin (2 ^ len) := ⟨fld b lo len, fld_lt b lo len⟩

theorem fin'_val (b : UInt8) (lo len : Nat) : (fin' b lo len).val = fld b lo len := rfl

/-- Decodes exactly `n` items. -/
def decodeN {α : Type} (dec : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α × Bytes)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match dec bs with
    | none => none
    | some (x, r) =>
      match decodeN dec n r with
      | none => none
      | some (xs, r') => some (x :: xs, r')

theorem decodeN_encodeItems {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (wf : α → Prop) (h : ∀ x rest, wf x → dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : Bytes), (∀ x ∈ xs, wf x) →
      decodeN dec xs.length (encodeItems enc xs ++ rest) = some (xs, rest) := by
  intro xs
  induction xs with
  | nil => intro rest _; simp [encodeItems, decodeN]
  | cons x xs ih =>
    intro rest hw
    have : encodeItems enc (x :: xs) ++ rest = enc x ++ (encodeItems enc xs ++ rest) := by
      simp [encodeItems]
    rw [this, List.length_cons, decodeN, h x _ (hw x (by simp))]
    simp only []
    rw [ih rest (fun y hy => hw y (by simp [hy]))]

/-- Decodes a whole byte string as a concatenation of items. -/
def decodeAll {α : Type} (dec : Bytes → Option (α × Bytes)) (bs : Bytes) : Option (List α) :=
  decodeItems dec bs.length bs

theorem length_le_encodeItems {α : Type} (enc : α → Bytes) (wf : α → Prop)
    (hne : ∀ x, wf x → enc x ≠ []) :
    ∀ xs : List α, (∀ x ∈ xs, wf x) → xs.length ≤ (encodeItems enc xs).length := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro hw
    have h1 := ih (fun y hy => hw y (by simp [hy]))
    have h2 : 0 < (enc x).length := List.length_pos_iff.mpr (hne x (hw x (by simp)))
    simp [encodeItems] at *
    omega

theorem decodeAll_encodeItems {α : Type} (enc : α → Bytes) (dec : Bytes → Option (α × Bytes))
    (wf : α → Prop) (hne : ∀ x, wf x → enc x ≠ [])
    (h : ∀ x rest, wf x → dec (enc x ++ rest) = some (x, rest))
    (xs : List α) (hw : ∀ x ∈ xs, wf x) :
    decodeAll dec (encodeItems enc xs) = some xs :=
  decodeItems_encodeItems enc dec wf hne h xs _ hw (length_le_encodeItems enc wf hne xs hw)

/-- A one-octet identifier, a one-octet length and the contents. -/
structure Tlv where
  id : UInt8
  val : Bytes
  deriving Repr, DecidableEq

namespace Tlv

def enc (t : Tlv) : Bytes := t.id :: octet t.val.length :: t.val

def dec : Bytes → Option (Tlv × Bytes)
  | i :: l :: rest =>
    match split? l.toNat rest with
    | none => none
    | some (v, r) => some (⟨i, v⟩, r)
  | _ => none

/-- The contents fit the one-octet length. -/
def wf (t : Tlv) : Prop := t.val.length < 256

theorem dec_enc (t : Tlv) (rest : Bytes) (h : t.wf) : dec (enc t ++ rest) = some (t, rest) := by
  obtain ⟨i, v⟩ := t
  simp only [wf] at h
  simp only [enc, dec, List.cons_append, toNat_octet_mod, Nat.mod_eq_of_lt h]
  rw [split?_append]

theorem enc_ne (t : Tlv) : enc t ≠ [] := by simp [enc]

end Tlv

/-- Parameter update by extension: a new parameter replaces an old one with the same identifier,
the other old parameters are kept. -/
def extendParams {α : Type} (key : α → UInt8) (old new : List α) : List α :=
  old.filter (fun o => !new.any (fun n => key n == key o)) ++ new

/-- A big-endian two-octet number. -/
def be16 (n : Nat) : Bytes := beEncode 2 n

theorem be16_ne (n : Nat) : be16 n ≠ [] := by simp [be16, beEncode]

theorem beDecode_be16 (n : Nat) (h : n < 65536) : beDecode (be16 n) = n := by
  rw [be16, beDecode_beEncode]; simpa using h


theorem be16_eq (n : Nat) : be16 n = [octet (n / 256 % 256), octet (n % 256)] := by
  simp [be16, beEncode]

theorem beDecode_two (x y : UInt8) : beDecode [x, y] = x.toNat * 256 + y.toNat := by
  simp [beDecode]

/-- A two-octet length indicator followed by the contents. -/
def lp16 (b : Bytes) : Bytes := be16 b.length ++ b

/-- Reads a two-octet length indicator and that many octets. -/
def unlp16 : Bytes → Option (Bytes × Bytes)
  | x :: y :: rest => split? (x.toNat * 256 + y.toNat) rest
  | _ => none

theorem unlp16_lp16 (b rest : Bytes) (h : b.length < 65536) :
    unlp16 (lp16 b ++ rest) = some (b, rest) := by
  simp only [lp16, be16_eq, List.cons_append, List.nil_append, unlp16, toNat_octet_mod]
  have : b.length / 256 % 256 % 256 * 256 + b.length % 256 % 256 = b.length := by omega
  rw [this]
  exact split?_append b rest

theorem unlp16_lp16' (b : Bytes) (h : b.length < 65536) : unlp16 (lp16 b) = some (b, []) := by
  simpa using unlp16_lp16 b [] h

theorem lp16_ne (b : Bytes) : lp16 b ≠ [] := by simp [lp16, be16_eq]

/-- A one-octet length indicator followed by the contents. -/
def lp8 (b : Bytes) : Bytes := octet b.length :: b

/-- Reads a one-octet length indicator and that many octets. -/
def unlp8 : Bytes → Option (Bytes × Bytes)
  | l :: rest => split? l.toNat rest
  | _ => none

theorem unlp8_lp8 (b rest : Bytes) (h : b.length < 256) : unlp8 (lp8 b ++ rest) = some (b, rest) := by
  simp only [lp8, List.cons_append, unlp8, toNat_octet_mod, Nat.mod_eq_of_lt h]
  exact split?_append b rest


/-! ## Port ranges and PLMN identities -/

/-- A port range: the lowest port number (two octets) followed by the highest. -/
def portRangeBytes (r : Nat × Nat) : Bytes := beEncode 2 r.1 ++ beEncode 2 r.2

def decPortRange (bs : Bytes) : Option ((Nat × Nat) × Bytes) :=
  match split? 4 bs with
  | none => none
  | some (v, r) => some ((beDecode (v.take 2), beDecode (v.drop 2)), r)

theorem decPortRange_enc (r : Nat × Nat) (rest : Bytes) (h : r.1 < 65536 ∧ r.2 < 65536) :
    decPortRange (portRangeBytes r ++ rest) = some (r, rest) := by
  obtain ⟨lo, hi⟩ := r
  obtain ⟨h1, h2⟩ := h
  simp only [portRangeBytes, decPortRange]
  rw [split?_append' 4 (beEncode 2 lo ++ beEncode 2 hi) rest (by simp)]
  have e1 : (beEncode 2 lo ++ beEncode 2 hi).take 2 = beEncode 2 lo := by
    simpa using List.take_left (l₁ := beEncode 2 lo) (l₂ := beEncode 2 hi)
  have e2 : (beEncode 2 lo ++ beEncode 2 hi).drop 2 = beEncode 2 hi := by
    simpa using List.drop_left (l₁ := beEncode 2 lo) (l₂ := beEncode 2 hi)
  simp only [e1, e2, beDecode_beEncode]
  have : lo % 256 ^ 2 = lo := Nat.mod_eq_of_lt (by simpa using h1)
  have : hi % 256 ^ 2 = hi := Nat.mod_eq_of_lt (by simpa using h2)
  simp_all

/-- Takes a port range if the field is present. -/
def optPortRange (present : Bool) (bs : Bytes) : Option (Option (Nat × Nat) × Bytes) :=
  if present then
    match decPortRange bs with
    | none => none
    | some (r, rest) => some (some r, rest)
  else some (none, bs)

theorem optPortRange_enc (o : Option (Nat × Nat)) (rest : Bytes)
    (h : ∀ r, o = some r → r.1 < 65536 ∧ r.2 < 65536) :
    optPortRange o.isSome ((o.map portRangeBytes).getD [] ++ rest) = some (o, rest) := by
  cases o with
  | none => simp [optPortRange]
  | some r => simp [optPortRange, decPortRange_enc r rest (h r rfl)]

/-- A PLMN identity as three octets (octets 6 to 8 of the TMGI IE of TS 24.008 and the PLMN
identity of TS 24.501): MCC digit 2 and 1, MNC digit 3 and MCC digit 3, MNC digit 2 and 1.
A two-digit MNC has `mnc3 = none`, coded as the filler `1111` in bits 8 to 5 of the second
octet. -/
structure PlmnId where
  mcc1 : Fin 10
  mcc2 : Fin 10
  mcc3 : Fin 10
  mnc1 : Fin 10
  mnc2 : Fin 10
  mnc3 : Option (Fin 10)
  deriving Repr, DecidableEq

namespace PlmnId

def digitOf (n : Fin 16) : Option (Fin 10) := if h : n.val < 10 then some ⟨n.val, h⟩ else none

def fin16 (d : Fin 10) : Fin 16 := ⟨d.val, by omega⟩

theorem digitOf_fin16 (d : Fin 10) : digitOf (fin16 d) = some d := by
  obtain ⟨d, hd⟩ := d
  simp [digitOf, fin16, hd]

/-- "If a network operator decides to use only two digits in the MNC, bits 5 to 8 of octet k+8
shall be coded as '1111'." -/
@[req "REQ-24501-9.11.4.31-005" "REQ-24501-9.11.4.31-006" "REQ-24501-9.11.4.31-007"]
def encode (p : PlmnId) : Bytes :=
  [ofNibbles (fin16 p.mcc2) (fin16 p.mcc1),
   ofNibbles (match p.mnc3 with | none => 15 | some d => fin16 d) (fin16 p.mcc3),
   ofNibbles (fin16 p.mnc2) (fin16 p.mnc1)]

def decode : Bytes → Option PlmnId
  | [a, b, c] => do
    let mcc2 ← digitOf (hi a)
    let mcc1 ← digitOf (lo a)
    let mcc3 ← digitOf (lo b)
    let mnc1 ← digitOf (lo c)
    let mnc2 ← digitOf (hi c)
    if hi b = 15 then some ⟨mcc1, mcc2, mcc3, mnc1, mnc2, none⟩
    else do
      let mnc3 ← digitOf (hi b)
      some ⟨mcc1, mcc2, mcc3, mnc1, mnc2, some mnc3⟩
  | _ => none

theorem decode_encode (p : PlmnId) : decode (encode p) = some p := by
  obtain ⟨a, b, c, d, e, f⟩ := p
  rcases f with _ | f
  · simp [encode, decode, digitOf_fin16]
  · have : fin16 f ≠ 15 := by
      intro h
      have := congrArg Fin.val h
      simp [fin16] at this
      omega
    simp [encode, decode, digitOf_fin16, this]

end PlmnId


/-! ## Optional fields -/

/-- Takes `n` octets if the field is present. -/
def optTake (present : Bool) (n : Nat) (bs : Bytes) : Option (Option Bytes × Bytes) :=
  if present then
    match split? n bs with
    | none => none
    | some (a, r) => some (some a, r)
  else some (none, bs)

theorem optTake_enc (o : Option Bytes) (n : Nat) (rest : Bytes)
    (h : ∀ a, o = some a → a.length = n) : optTake o.isSome n (o.getD [] ++ rest) = some (o, rest) := by
  cases o with
  | none => simp [optTake]
  | some a => simp [optTake, split?_append' _ _ _ (h a rfl)]

/-- Takes one octet if the field is present. -/
def optByte (present : Bool) : Bytes → Option (Option UInt8 × Bytes)
  | b :: r => if present then some (some b, r) else some (none, b :: r)
  | [] => if present then none else some (none, [])

@[simp] theorem optByte_false (bs : Bytes) : optByte false bs = some (none, bs) := by
  cases bs <;> simp [optByte]

@[simp] theorem optByte_true_cons (x : UInt8) (r : Bytes) : optByte true (x :: r) = some (some x, r) := by
  simp [optByte]

theorem optByte_enc (o : Option UInt8) (rest : Bytes) :
    optByte o.isSome (o.toList ++ rest) = some (o, rest) := by
  cases o <;> cases rest <;> simp [optByte]

/-- Takes a length-prefixed octet string (one-octet length) if the field is present. -/
def optLp8 (present : Bool) (bs : Bytes) : Option (Option Bytes × Bytes) :=
  if present then
    match unlp8 bs with
    | none => none
    | some (a, r) => some (some a, r)
  else some (none, bs)

theorem optLp8_enc (o : Option Bytes) (rest : Bytes) (h : ∀ a, o = some a → a.length < 256) :
    optLp8 o.isSome ((o.map lp8).getD [] ++ rest) = some (o, rest) := by
  cases o with
  | none => simp [optLp8]
  | some a => simp [optLp8, unlp8_lp8 _ _ (h a rfl)]

end FiveGLean.TS24501.IE.Sm
