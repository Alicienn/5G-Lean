/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.IE.Basic

/-!
# TS 24.501 clauses 9.11.3.31 to 9.11.3.60: typed information elements (part A)

Value parts only (no IEI, no length indicator; the half octet for type 1 IEs).
This file holds the parsing toolkit; the IEs are in `Mm2D` (small and medium), `Mm2B`
(access categories, payload container, service area list)
and `Mm2C` (SOR and UE parameters update transparent containers).
-/

namespace FiveGLean.TS24501.IE.Mm2

open FiveGLean.Core FiveGLean.Core.Bytes

variable {α : Type}

/-! ## Parsing toolkit -/

/-- A parser consumes a prefix of the input and returns the value and the rest. -/
abbrev Parser (α : Type) := Bytes → Option (α × Bytes)

/-- One-octet length indicator followed by the contents. -/
def encLen1 (b : Bytes) : Bytes := UInt8.ofNat b.length :: b

def parseLen1 : Parser Bytes
  | [] => none
  | l :: r => if l.toNat ≤ r.length then some (r.take l.toNat, r.drop l.toNat) else none

theorem toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem parseLen1_encLen1 {b : Bytes} (h : b.length < 256) (r : Bytes) :
    parseLen1 (encLen1 b ++ r) = some (b, r) := by
  simp [encLen1, parseLen1, toNat_ofNat_lt h]

/-- Two-octet length indicator (big endian) followed by the contents. -/
def encLen2 (b : Bytes) : Bytes := octet (b.length / 256) :: octet b.length :: b

def parseLen2 : Parser Bytes
  | a :: c :: r =>
    if a.toNat * 256 + c.toNat ≤ r.length then
      some (r.take (a.toNat * 256 + c.toNat), r.drop (a.toNat * 256 + c.toNat))
    else none
  | _ => none

theorem parseLen2_encLen2 {b : Bytes} (h : b.length < 65536) (r : Bytes) :
    parseLen2 (encLen2 b ++ r) = some (b, r) := by
  have h1 : (octet (b.length / 256)).toNat = b.length / 256 := toNat_octet (by omega)
  have h2 : (octet b.length).toNat = b.length % 256 := by
    simp [octet]
  have h3 : b.length / 256 * 256 + b.length % 256 = b.length := by omega
  simp [encLen2, parseLen2, h1, h2, h3]

/-- Parse elements until the input is exhausted (the fuel bounds the number of elements). -/
def parseMany (p : Parser α) : Nat → Bytes → Option (List α)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b@(_ :: _) =>
    match p b with
    | none => none
    | some (x, r) => (parseMany p n r).map (x :: ·)

theorem parseMany_flatMap {p : Parser α} {e : α → Bytes}
    (hp : ∀ x r, p (e x ++ r) = some (x, r)) (hne : ∀ x, e x ≠ []) :
    ∀ (xs : List α) (n : Nat), xs.length ≤ n → parseMany p n (xs.flatMap e) = some xs
  | [], n, _ => by cases n <;> simp [parseMany]
  | x :: xs, n, h => by
    cases n with
    | zero => simp at h
    | succ n =>
      have ih := parseMany_flatMap hp hne xs n (by simpa using h)
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (hne x)
      have := hp x (xs.flatMap e)
      rw [List.flatMap_cons]
      rw [hc] at this ⊢
      rw [List.cons_append] at this
      simp [parseMany, this, ih]

theorem parseMany_flatMap_mem {p : Parser α} {e : α → Bytes}
    (hne : ∀ x, e x ≠ []) :
    ∀ (xs : List α) (n : Nat), (∀ x ∈ xs, ∀ r, p (e x ++ r) = some (x, r)) →
      xs.length ≤ n → parseMany p n (xs.flatMap e) = some xs
  | [], n, _, _ => by cases n <;> simp [parseMany]
  | x :: xs, n, hp, h => by
    cases n with
    | zero => simp at h
    | succ n =>
      have ih := parseMany_flatMap_mem hne xs n
        (fun y hy => hp y (List.mem_cons_of_mem _ hy)) (by simpa using h)
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (hne x)
      have := hp x (List.mem_cons_self ..) (xs.flatMap e)
      rw [List.flatMap_cons]
      rw [hc] at this ⊢
      rw [List.cons_append] at this
      simp [parseMany, this, ih]

/-- Parse exactly `n` elements. -/
def parseCount (p : Parser α) : Nat → Parser (List α)
  | 0, b => some ([], b)
  | n + 1, b =>
    match p b with
    | none => none
    | some (x, r) =>
      match parseCount p n r with
      | none => none
      | some (xs, r') => some (x :: xs, r')

theorem parseCount_flatMap {p : Parser α} {e : α → Bytes}
    (hp : ∀ x r, p (e x ++ r) = some (x, r)) :
    ∀ (xs : List α) (r : Bytes), parseCount p xs.length (xs.flatMap e ++ r) = some (xs, r)
  | [], r => by simp [parseCount]
  | x :: xs, r => by
    have ih := parseCount_flatMap hp xs r
    simp [parseCount, List.flatMap_cons, hp, ih]

theorem parseCount_flatMap_mem {p : Parser α} {e : α → Bytes} :
    ∀ (xs : List α) (r : Bytes), (∀ x ∈ xs, ∀ r, p (e x ++ r) = some (x, r)) →
      parseCount p xs.length (xs.flatMap e ++ r) = some (xs, r)
  | [], r, _ => by simp [parseCount]
  | x :: xs, r, hp => by
    have ih := parseCount_flatMap_mem xs r (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    have hx := hp x (List.mem_cons_self ..)
    simp [parseCount, List.flatMap_cons, hx, ih]

/-- Parse at most `n` elements and ignore the remaining octets (the receiver
rule "store the first n values and ignore the remaining octets"). -/
def parseFirst (p : Parser α) : Nat → Bytes → Option (List α)
  | 0, _ => some []
  | _ + 1, [] => some []
  | n + 1, b@(_ :: _) =>
    match p b with
    | none => none
    | some (x, r) => (parseFirst p n r).map (x :: ·)

theorem parseFirst_flatMap {p : Parser α} {e : α → Bytes}
    (hp : ∀ x r, p (e x ++ r) = some (x, r)) (hne : ∀ x, e x ≠ []) :
    ∀ (xs : List α) (n : Nat), parseFirst p n (xs.flatMap e) = some (xs.take n)
  | [], n => by cases n <;> simp [parseFirst]
  | x :: xs, n => by
    cases n with
    | zero => simp [parseFirst]
    | succ n =>
      have ih := parseFirst_flatMap hp hne xs n
      obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (hne x)
      have := hp x (xs.flatMap e)
      rw [List.flatMap_cons]
      rw [hc] at this ⊢
      rw [List.cons_append] at this
      simp [parseFirst, this, ih]

theorem length_le_flatMap {e : α → Bytes} (hne : ∀ x, e x ≠ []) :
    ∀ xs : List α, xs.length ≤ (xs.flatMap e).length
  | [] => by simp
  | x :: xs => by
    have := length_le_flatMap hne xs
    have h1 : 0 < (e x).length := List.length_pos_iff.mpr (hne x)
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- Strict decoding of a whole byte string as a list of elements. -/
def decodeAll (p : Parser α) (b : Bytes) : Option (List α) := parseMany p b.length b

theorem decodeAll_flatMap {p : Parser α} {e : α → Bytes}
    (hp : ∀ x r, p (e x ++ r) = some (x, r)) (hne : ∀ x, e x ≠ []) (xs : List α) :
    decodeAll p (xs.flatMap e) = some xs :=
  parseMany_flatMap hp hne xs _ (length_le_flatMap hne xs)

theorem decodeAll_flatMap_mem {p : Parser α} {e : α → Bytes} (hne : ∀ x, e x ≠ [])
    (xs : List α) (hp : ∀ x ∈ xs, ∀ r, p (e x ++ r) = some (x, r)) :
    decodeAll p (xs.flatMap e) = some xs :=
  parseMany_flatMap_mem hne xs _ hp (length_le_flatMap hne xs)

/-- Element with a one-octet length indicator. -/
def lv1Parser (dec : Bytes → Option α) : Parser α := fun b =>
  match parseLen1 b with
  | none => none
  | some (c, r) => (dec c).map fun x => (x, r)

def lv1Enc (enc : α → Bytes) (x : α) : Bytes := encLen1 (enc x)

theorem lv1Parser_enc {dec : Bytes → Option α} {enc : α → Bytes}
    (h : ∀ x, dec (enc x) = some x) {x : α} (hl : (enc x).length < 256) (r : Bytes) :
    lv1Parser dec (lv1Enc enc x ++ r) = some (x, r) := by
  simp [lv1Parser, lv1Enc, parseLen1_encLen1 hl, h]

theorem lv1Parser_enc' {dec : Bytes → Option α} {enc : α → Bytes} {x : α}
    (h : dec (enc x) = some x) (hl : (enc x).length < 256) (r : Bytes) :
    lv1Parser dec (lv1Enc enc x ++ r) = some (x, r) := by
  simp [lv1Parser, lv1Enc, parseLen1_encLen1 hl, h]

theorem lv1Enc_ne (enc : α → Bytes) (x : α) : lv1Enc enc x ≠ [] := by simp [lv1Enc, encLen1]

/-- Element with a two-octet length indicator. -/
def lv2Parser (dec : Bytes → Option α) : Parser α := fun b =>
  match parseLen2 b with
  | none => none
  | some (c, r) => (dec c).map fun x => (x, r)

def lv2Enc (enc : α → Bytes) (x : α) : Bytes := encLen2 (enc x)

theorem lv2Parser_enc {dec : Bytes → Option α} {enc : α → Bytes}
    (h : ∀ x, dec (enc x) = some x) {x : α} (hl : (enc x).length < 65536) (r : Bytes) :
    lv2Parser dec (lv2Enc enc x ++ r) = some (x, r) := by
  simp [lv2Parser, lv2Enc, parseLen2_encLen2 hl, h]

theorem lv2Parser_enc' {dec : Bytes → Option α} {enc : α → Bytes} {x : α}
    (h : dec (enc x) = some x) (hl : (enc x).length < 65536) (r : Bytes) :
    lv2Parser dec (lv2Enc enc x ++ r) = some (x, r) := by
  simp [lv2Parser, lv2Enc, parseLen2_encLen2 hl, h]

theorem lv2Enc_ne (enc : α → Bytes) (x : α) : lv2Enc enc x ≠ [] := by simp [lv2Enc, encLen2]

/-! ## Flag helpers -/

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- A half octet from four flags, `a` in bit 1 to `d` in bit 4. -/
def nib (a b c d : Bool) : Fin 16 :=
  ⟨b2n a + 2 * b2n b + 4 * b2n c + 8 * b2n d, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

/-- Bit `i` (counted from 0, that is bit 1 is `i = 0`) of a half octet. -/
def nibBit (n : Fin 16) (i : Nat) : Bool := n.val / 2 ^ i % 2 == 1

theorem nib_bits (a b c d : Bool) :
    nibBit (nib a b c d) 0 = a ∧ nibBit (nib a b c d) 1 = b ∧
    nibBit (nib a b c d) 2 = c ∧ nibBit (nib a b c d) 3 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- An octet from eight flags, `f0` in bit 1 to `f7` in bit 8. -/
def flagsOctet (f0 f1 f2 f3 f4 f5 f6 f7 : Bool) : UInt8 :=
  octet (b2n f0 + 2 * b2n f1 + 4 * b2n f2 + 8 * b2n f3 + 16 * b2n f4 + 32 * b2n f5 +
    64 * b2n f6 + 128 * b2n f7)

theorem bit_flagsOctet (f0 f1 f2 f3 f4 f5 f6 f7 : Bool) :
    let o := flagsOctet f0 f1 f2 f3 f4 f5 f6 f7
    bit o 1 = f0 ∧ bit o 2 = f1 ∧ bit o 3 = f2 ∧ bit o 4 = f3 ∧
    bit o 5 = f4 ∧ bit o 6 = f5 ∧ bit o 7 = f6 ∧ bit o 8 = f7 := by
  revert f0 f1 f2 f3 f4 f5 f6 f7
  decide +kernel

/-- Opaque contents with the length bound of the clause. -/
structure Opaque (maxLen : Nat) where
  bytes : Bytes
  deriving Repr, DecidableEq

namespace Opaque
def encode {m : Nat} (o : Opaque m) : Bytes := o.bytes
def decode (m : Nat) (b : Bytes) : Option (Opaque m) := if b.length ≤ m then some ⟨b⟩ else none
def Wf {m : Nat} (o : Opaque m) : Prop := o.bytes.length ≤ m
theorem decode_encode {m : Nat} (o : Opaque m) (h : o.Wf) : decode m o.encode = some o := by
  obtain ⟨b⟩ := o
  simp only [decode, encode, Wf] at *; simp [h]
end Opaque

/-! ## PLMN identity and tracking area code (shared) -/

/-- MCC and MNC as in the figures: three MCC digits, two MNC digits and an
optional third MNC digit (coded `1111` when absent). -/
structure PlmnId where
  mcc : Fin 10 × Fin 10 × Fin 10
  mnc1 : Fin 10
  mnc2 : Fin 10
  mnc3 : Option (Fin 10)
  deriving Repr, DecidableEq

namespace PlmnId

/-- BCD coding; a two-digit MNC is coded with MNC digit 3 `1111`. -/
@[req "REQ-24501-9.11.3.49-007" "REQ-24501-9.11.3.49-008" "REQ-24501-9.11.3.49-009"]
def encode (p : PlmnId) : Bytes :=
  [ofNibbles (digitNibble p.mcc.2.1) (digitNibble p.mcc.1),
   ofNibbles (match p.mnc3 with | none => filler | some d => digitNibble d)
     (digitNibble p.mcc.2.2),
   ofNibbles (digitNibble p.mnc2) (digitNibble p.mnc1)]

def decode : Bytes → Option PlmnId
  | [a, b, c] =>
    match nibbleDigit? (lo a), nibbleDigit? (hi a), nibbleDigit? (lo b),
        nibbleDigit? (lo c), nibbleDigit? (hi c) with
    | some m1, some m2, some m3, some n1, some n2 =>
      if hi b = filler then some ⟨(m1, m2, m3), n1, n2, none⟩
      else (nibbleDigit? (hi b)).map fun n3 => ⟨(m1, m2, m3), n1, n2, some n3⟩
    | _, _, _, _, _ => none
  | _ => none

theorem decode_encode (p : PlmnId) : decode p.encode = some p := by
  obtain ⟨⟨m1, m2, m3⟩, n1, n2, n3⟩ := p
  cases n3 with
  | none => simp [encode, decode]
  | some d =>
    have := filler_ne_digitNibble d
    simp [encode, decode, Ne.symm this]
end PlmnId

theorem PlmnId.encode_eq (p : PlmnId) :
    ∃ a b c, p.encode = [a, b, c] ∧ PlmnId.decode [a, b, c] = some p :=
  ⟨_, _, _, rfl, PlmnId.decode_encode p⟩

/-- If the MNC has two digits, MNC digit 3 is coded as `1111` (bits 8 to 5 of octet 3). -/
theorem PlmnId.mnc_two_digits_filler (p : PlmnId) (h : p.mnc3 = none) :
    ∃ a b c, p.encode = [a, b, c] ∧ hi b = filler := by
  obtain ⟨⟨m1, m2, m3⟩, n1, n2, n3⟩ := p
  simp only at h; subst h
  exact ⟨_, _, _, rfl, by simp⟩

/-- A tracking area code: three octets, bit 8 of the first octet most significant. -/
abbrev Tac := Fin (2 ^ 24)

def encodeTac (t : Tac) : Bytes := beEncode 3 t.val
def decodeTac (a b c : UInt8) : Tac :=
  ⟨beDecode [a, b, c], by have := beDecode_lt [a, b, c]; simpa using this⟩

theorem decodeTac_encodeTac (t : Tac) :
    ∃ a b c, encodeTac t = [a, b, c] ∧ decodeTac a b c = t := by
  refine ⟨octet (t.val / 256 ^ 2 % 256), octet (t.val / 256 ^ 1 % 256),
    octet (t.val / 256 ^ 0 % 256), by simp [encodeTac, beEncode], ?_⟩
  apply Fin.ext
  have := beDecode_beEncode_of_lt (k := 3) (n := t.val) t.isLt
  simpa [encodeTac, beEncode, decodeTac] using this

end FiveGLean.TS24501.IE.Mm2
