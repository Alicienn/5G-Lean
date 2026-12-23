/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.ServiceTable
import FiveGLean.TS24501.IE.Mm2A

/-!
# TS 31.102: coding tools shared by the elementary files

Three codings recur in clause 4: unused bytes filled with 'FF', BER-TLV data objects followed
by 'FF' padding, and alpha identifiers (SMS default 7-bit alphabet with bit 8 set to 0, or
UCS2). Each has a round-trip theorem that the files of the other modules instantiate.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Padding with 'FF' -/

/-- Fill a field of `size` bytes with the content, unused bytes set to 'FF'. -/
def padFF (size : Nat) (content : Bytes) : Bytes :=
  content ++ List.replicate (size - content.length) 0xFF

theorem padFF_length (size : Nat) (content : Bytes) (h : content.length ≤ size) :
    (padFF size content).length = size := by
  simp [padFF]; omega

theorem padFF_take (size : Nat) (content : Bytes) :
    (padFF size content).take content.length = content := by
  simp [padFF]

theorem padFF_unused (size : Nat) (content : Bytes) :
    ∀ b ∈ (padFF size content).drop content.length, b = 0xFF := by
  intro b hb
  simp [padFF] at hb
  exact hb.2

/-! ## BER-TLV data objects (ISO/IEC 8825-1 length coding) -/

/-- A data object with a one-byte tag. -/
structure Tlv where
  tag : UInt8
  value : Bytes
  deriving DecidableEq, Repr

/-- A data object the coding can carry: the tag is not the padding byte and the length fits in
two length bytes. -/
def Tlv.Wf (t : Tlv) : Prop := t.tag ≠ 0xFF ∧ t.value.length < 65536

/-- The length field: short form below 128, else '81' or '82' followed by the length. -/
def berLength (n : Nat) : Bytes :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else [0x82, UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

/-- Reads a length field. -/
def readLength : Bytes → Option (Nat × Bytes)
  | [] => none
  | b :: r =>
    if b.toNat < 128 then some (b.toNat, r)
    else if b = 0x81 then
      match r with
      | c :: r' => some (c.toNat, r')
      | [] => none
    else if b = 0x82 then
      match r with
      | c :: d :: r' => some (c.toNat * 256 + d.toNat, r')
      | _ => none
    else none

theorem readLength_berLength (n : Nat) (h : n < 65536) (r : Bytes) :
    readLength (berLength n ++ r) = some (n, r) := by
  unfold berLength
  by_cases h1 : n < 128
  · have : (UInt8.ofNat n).toNat = n := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp [h1, readLength, this]
  by_cases h2 : n < 256
  · have : (UInt8.ofNat n).toNat = n := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp [h1, h2, readLength, this]
  · have a : (UInt8.ofNat (n / 256)).toNat = n / 256 :=
      UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    have b : (UInt8.ofNat (n % 256)).toNat = n % 256 :=
      UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp [h1, h2, readLength, a]
    omega

def Tlv.encode (t : Tlv) : Bytes := t.tag :: (berLength t.value.length ++ t.value)

/-- Concatenation of data objects. -/
def encodeTlvs (l : List Tlv) : Bytes := l.flatMap Tlv.encode

/-- Reads data objects until the input ends or a 'FF' padding byte; `fuel` bounds the number of
objects. -/
def decodeTlvsFuel : Nat → Bytes → Option (List Tlv)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, t :: r =>
    if t = 0xFF then some []
    else
      match readLength r with
      | some (n, r') =>
        if n ≤ r'.length then
          (decodeTlvsFuel fuel (r'.drop n)).map (⟨t, r'.take n⟩ :: ·)
        else none
      | none => none

def decodeTlvs (bs : Bytes) : Option (List Tlv) := decodeTlvsFuel bs.length bs

theorem decodeTlvsFuel_pad (fuel k : Nat) (h : 0 < fuel ∨ k = 0) :
    decodeTlvsFuel fuel (List.replicate k 0xFF) = some [] := by
  cases k with
  | zero => cases fuel <;> rfl
  | succ k =>
    cases fuel with
    | zero => omega
    | succ f => simp [List.replicate_succ, decodeTlvsFuel]

theorem decodeTlvsFuel_encode (l : List Tlv) (hw : ∀ t ∈ l, t.Wf) (k fuel : Nat)
    (hf : (encodeTlvs l ++ List.replicate k 0xFF).length ≤ fuel) :
    decodeTlvsFuel fuel (encodeTlvs l ++ List.replicate k 0xFF) = some l := by
  induction l generalizing fuel with
  | nil =>
    refine decodeTlvsFuel_pad fuel k ?_
    simp [encodeTlvs] at hf
    omega
  | cons t l ih =>
    have ht := hw t (List.mem_cons_self ..)
    have hl : ∀ u ∈ l, u.Wf := fun u hu => hw u (List.mem_cons_of_mem _ hu)
    have e : encodeTlvs (t :: l) ++ List.replicate k 0xFF =
        t.tag :: (berLength t.value.length ++
          (t.value ++ (encodeTlvs l ++ List.replicate k 0xFF))) := by
      simp [encodeTlvs, Tlv.encode]
    rw [e] at hf ⊢
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hlen : (encodeTlvs l ++ List.replicate k 0xFF).length ≤ f := by
        simp only [List.length_cons, List.length_append] at hf ⊢; omega
      simp only [decodeTlvsFuel, ht.1, ite_false, readLength_berLength _ ht.2]
      simp [ih hl f hlen]

/-- Round trip of a file made of data objects and 'FF' padding. -/
theorem decodeTlvs_encode (l : List Tlv) (hw : ∀ t ∈ l, t.Wf) (k : Nat) :
    decodeTlvs (encodeTlvs l ++ List.replicate k 0xFF) = some l :=
  decodeTlvsFuel_encode l hw k _ (Nat.le_refl _)

/-- A data object file of a given size: the objects, then 'FF'. -/
def tlvFile (size : Nat) (l : List Tlv) : Bytes := padFF size (encodeTlvs l)

theorem decodeTlvs_tlvFile (size : Nat) (l : List Tlv) (hw : ∀ t ∈ l, t.Wf) :
    decodeTlvs (tlvFile size l) = some l :=
  decodeTlvs_encode l hw _

/-- The value of the first data object carrying a tag. -/
def lookupTag (l : List Tlv) (tag : UInt8) : Option Bytes := (l.find? (·.tag == tag)).map (·.value)

/-! ## PLMN and digit codings -/

/-- A PLMN as coded in the files (TS 24.008 and TS 24.501). -/
abbrev Plmn := FiveGLean.TS24501.IE.Mm2.PlmnId

/-- An unused PLMN entry is 'FF FF FF'. -/
def unusedPlmn : Bytes := [0xFF, 0xFF, 0xFF]

/-- Code an optional PLMN entry. -/
def encodePlmnEntry : Option Plmn → Bytes
  | some p => p.encode
  | none => unusedPlmn

/-- Decode a PLMN entry: 'FF FF FF' is an unused entry. -/
def decodePlmnEntry (b : Bytes) : Option (Option Plmn) :=
  if b = unusedPlmn then some none
  else (FiveGLean.TS24501.IE.Mm2.PlmnId.decode b).map some

theorem plmn_encode_ne_unused (p : Plmn) : p.encode ≠ unusedPlmn := by
  intro h
  have h1 := FiveGLean.TS24501.IE.Mm2.PlmnId.decode_encode p
  have h2 : FiveGLean.TS24501.IE.Mm2.PlmnId.decode unusedPlmn = none := by rfl
  rw [h, h2] at h1
  cases h1

theorem decodePlmnEntry_encode (p : Option Plmn) :
    decodePlmnEntry (encodePlmnEntry p) = some p := by
  cases p with
  | none => rfl
  | some p =>
    simp [decodePlmnEntry, encodePlmnEntry, plmn_encode_ne_unused p,
      FiveGLean.TS24501.IE.Mm2.PlmnId.decode_encode]

/-- Digit strings in fixed-size fields: two digits per byte, the unused nibbles 'F'. -/
def encodeDigits (size : Nat) (ds : List (Fin 10)) : Bytes := padFF size (bcdEncode ds)

/-- Reads a digit string back: stop at the padding bytes. -/
def decodeDigits (bs : Bytes) : Option (List (Fin 10)) := bcdDecode (bs.takeWhile (· != 0xFF))

theorem ofNibbles_digit_ne_FF (h : Fin 16) (d : Fin 10) : ofNibbles h (digitNibble d) ≠ 0xFF := by
  intro e
  have h1 : (lo (ofNibbles h (digitNibble d))).val = d.val := by rw [lo_ofNibbles]; rfl
  have h2 : (lo (0xFF : UInt8)).val = 15 := by decide
  rw [e, h2] at h1
  omega

theorem bcdEncode_ne_FF (ds : List (Fin 10)) : ∀ b ∈ bcdEncode ds, b ≠ 0xFF := by
  induction ds using bcdEncode.induct with
  | case1 => simp [bcdEncode]
  | case2 d =>
    intro b hb
    simp [bcdEncode] at hb
    subst hb
    exact ofNibbles_digit_ne_FF _ _
  | case3 d e rest ih =>
    intro b hb
    simp [bcdEncode] at hb
    rcases hb with rfl | hb
    · exact ofNibbles_digit_ne_FF _ _
    · exact ih b hb

theorem decodeDigits_encode (size : Nat) (ds : List (Fin 10)) :
    decodeDigits (encodeDigits size ds) = some ds := by
  have h : (bcdEncode ds ++ List.replicate (size - (bcdEncode ds).length) 0xFF).takeWhile
      (· != 0xFF) = bcdEncode ds := by
    rw [List.takeWhile_append_of_pos (fun a ha => by simpa using bcdEncode_ne_FF ds a ha)]
    simp
  unfold decodeDigits encodeDigits padFF
  rw [h, bcdDecode_bcdEncode]

/-! ## Alpha identifiers -/

/-- A character of the SMS default 7-bit alphabet, coded on one byte with bit 8 set to 0. -/
abbrev Sms7 := Fin 128

/-- A UCS2 code unit other than 'FFFF', which marks unused space. -/
abbrev Ucs2 := { c : Fin 65536 // c.val ≠ 65535 }

/-- The text of an alpha identifier: one of the two codings of the specification. -/
inductive AlphaText where
  | sms7 (s : List Sms7)
  | ucs2 (s : List Ucs2)

/-- Code units on two bytes. -/
def ucs2Bytes (c : Ucs2) : Bytes := [UInt8.ofNat (c.val.val / 256), UInt8.ofNat (c.val.val % 256)]

/-- The bytes of a text, before padding: the UCS2 option starts with '80'. -/
def alphaBytes : AlphaText → Bytes
  | .sms7 s => s.map fun c => UInt8.ofNat c.val
  | .ucs2 s => 0x80 :: s.flatMap ucs2Bytes

/-- A left justified alpha identifier in a field of `size` bytes, unused bytes 'FF'. -/
def encodeAlpha (size : Nat) (t : AlphaText) : Bytes := padFF size (alphaBytes t)

/-- Reads SMS default alphabet characters until a byte with bit 8 set. -/
def readSms7 : Bytes → List Sms7
  | [] => []
  | b :: r => if h : b.toNat < 128 then ⟨b.toNat, h⟩ :: readSms7 r else []

/-- Reads UCS2 code units until 'FF FF' or the end. -/
def readUcs2 : Bytes → List Ucs2
  | a :: b :: r =>
    let v := a.toNat * 256 + b.toNat
    if h : v < 65535 then ⟨⟨v, by omega⟩, by simp; omega⟩ :: readUcs2 r else []
  | _ => []

def decodeAlpha : Bytes → AlphaText
  | 0x80 :: r => .ucs2 (readUcs2 r)
  | bs => .sms7 (readSms7 bs)

theorem readSms7_encode (s : List Sms7) (k : Nat) :
    readSms7 (s.map (fun c => UInt8.ofNat c.val) ++ List.replicate k 0xFF) = s := by
  induction s with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => simp [List.replicate_succ, readSms7]
  | cons c s ih =>
    have : (UInt8.ofNat c.val).toNat = c.val := UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    simp [readSms7, this, ih]

theorem readUcs2_encode (s : List Ucs2) (k : Nat) :
    readUcs2 (s.flatMap ucs2Bytes ++ List.replicate k 0xFF) = s := by
  induction s with
  | nil =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => simp [List.replicate_succ, readUcs2]
  | cons c s ih =>
    have hv := c.property
    have hlt := c.val.isLt
    have a : (UInt8.ofNat (c.val.val / 256)).toNat = c.val.val / 256 :=
      UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    have b : (UInt8.ofNat (c.val.val % 256)).toNat = c.val.val % 256 :=
      UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
    have e : c.val.val / 256 * 256 + c.val.val % 256 = c.val.val := by omega
    have h : c.val.val < 65535 := by omega
    have step : (c :: s).flatMap ucs2Bytes ++ List.replicate k 0xFF =
        UInt8.ofNat (c.val.val / 256) :: UInt8.ofNat (c.val.val % 256) ::
          (s.flatMap ucs2Bytes ++ List.replicate k 0xFF) := by
      rw [List.flatMap_cons, List.append_assoc]; rfl
    rw [step, readUcs2]
    simp only [a, b, e, h, dite_true, ih]

/-- Round trip of the alpha identifier, for both codings. A non-empty SMS text or a field with
padding is never mistaken for UCS2 because SMS bytes stay below '80'. -/
theorem decodeAlpha_encode (size : Nat) (t : AlphaText) :
    decodeAlpha (encodeAlpha size t) = t := by
  cases t with
  | ucs2 s =>
    simp [encodeAlpha, padFF, alphaBytes, decodeAlpha, readUcs2_encode]
  | sms7 s =>
    have key : decodeAlpha (encodeAlpha size (.sms7 s)) = .sms7 (readSms7 (encodeAlpha size
        (.sms7 s))) := by
      unfold decodeAlpha
      split
      · rename_i r h
        have : ∀ b ∈ (encodeAlpha size (.sms7 s)).head?, b ≠ 0x80 := by
          intro b hb e
          subst e
          cases s with
          | nil =>
            simp [encodeAlpha, padFF, alphaBytes, List.head?_replicate] at hb
          | cons c s =>
            simp [encodeAlpha, padFF, alphaBytes] at hb
            have := congrArg UInt8.toNat hb
            rw [UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)] at this
            simp at this
            omega
        rw [h] at this
        exact absurd rfl (this 0x80 rfl)
      · rfl
    rw [key]
    simp [encodeAlpha, padFF, alphaBytes, readSms7_encode]

end FiveGLean.TS31102
