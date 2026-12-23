/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.Core.Spec

/-!
# TS 29.561 clause 22.2: Media Related Information

The information the UPF takes from the media stream and puts in the GTP-U header: PDU Set
marking, burst size, time to next burst and the expedited transfer indication. It is byte
aligned, with a version, a bitmask (bits are numbered from the most significant one) and the
fields the bitmask announces.

`Mri.decode_encode` is the round trip: decoding an encoding followed by any padding gives the
value back, which is what "zero-padding bits shall be ignored" requires.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes

/-! ## The value -/

/-- The PDU Set marking: End PDU (E), Reserved (R, 2 bits), End of Data Burst (D), PDU Set
Importance (4 bits), PDU Set Sequence Number (10 bits), PDU Sequence Number within the set
(6 bits), and the optional PDU Set Size (24 bits) and Number of PDUs (16 bits). -/
structure Marking where
  endPdu : Bool
  reserved : Nat
  endBurst : Bool
  psi : Nat
  pssn : Nat
  psn : Nat
  pssize : Option Nat
  npds : Option Nat
  deriving DecidableEq, Repr

/-- The optional fields exist only within the marking, as NOTE 1 of the figure says. -/
structure Mri where
  marking : Option Marking
  bsize : Option Nat
  ttnb : Option Nat
  eti : Option Bool
  deriving DecidableEq, Repr

/-- Every field fits its width. -/
def Marking.wf (m : Marking) : Prop :=
  m.reserved < 4 ∧ m.psi < 16 ∧ m.pssn < 1024 ∧ m.psn < 64 ∧
    (∀ x ∈ m.pssize, x < 256 ^ 3) ∧ (∀ x ∈ m.npds, x < 256 ^ 2)

def Mri.wf (m : Mri) : Prop :=
  (∀ x ∈ m.marking, x.wf) ∧ (∀ x ∈ m.bsize, x < 256 ^ 3) ∧ (∀ x ∈ m.ttnb, x < 256 ^ 3)

/-! ## Encoding -/

/-- A field of `k` octets when present. -/
def optField (k : Nat) : Option Nat → Bytes
  | some v => beEncode k v
  | none => []

/-- The two octets of the version and bitmask. Octet 0 holds the version (bits 0 to 2, zero for
version 1) and the flags of marking, PSSize, NPDS, BSize and TTNB; octet 1 the flag of the
expedited transfer indication (bit 0), spare bits and the extension bit (bit 7). -/
def flagByte (mark pssize npds bsize ttnb : Bool) : Nat :=
  16 * mark.toNat + 8 * pssize.toNat + 4 * npds.toNat + 2 * bsize.toNat + ttnb.toNat

/-- The spare bits are set to zero. -/
@[req "REQ-29561-22.2-002"]
def secondByte (eti : Bool) : Nat := 128 * eti.toNat

theorem spare_bits_zero (e : Bool) : secondByte e / 2 % 64 = 0 ∧ secondByte e % 2 = 0 := by
  cases e <;> decide

def Marking.encode (m : Marking) : Bytes :=
  octet (128 * m.endPdu.toNat + 32 * m.reserved + 16 * m.endBurst.toNat + m.psi) ::
    (beEncode 2 (m.pssn * 64 + m.psn) ++ optField 3 m.pssize ++ optField 2 m.npds)

def markingBytes : Option Marking → Bytes
  | some k => k.encode
  | none => []

def etiBytes : Option Bool → Bytes
  | some b => [octet (128 * b.toNat)]
  | none => []

/-- Byte aligned encoding: version and bitmask, then the fields. -/
@[req "REQ-29561-22.2-001"]
def Mri.encode (m : Mri) : Bytes :=
  octet (flagByte m.marking.isSome (m.marking.any (·.pssize.isSome))
      (m.marking.any (·.npds.isSome)) m.bsize.isSome m.ttnb.isSome) ::
    octet (secondByte m.eti.isSome) ::
      (markingBytes m.marking ++ optField 3 m.bsize ++ optField 3 m.ttnb ++ etiBytes m.eti)

/-! ## Decoding -/

/-- Read `k` octets when the flag says the field is there. -/
def readOpt (present : Bool) (k : Nat) (b : Bytes) : Option (Option Nat × Bytes) :=
  if present then
    if k ≤ b.length then some (some (beDecode (b.take k)), b.drop k) else none
  else some (none, b)

/-- Skip the extension octets of the bitmask: each may say that another follows. -/
def skipExtension : Bool → Bytes → Option Bytes
  | false, b => some b
  | true, o :: rest => skipExtension (o.toNat % 2 == 1) rest
  | true, [] => none

def readMarking (pssize npds : Bool) : Bytes → Option (Marking × Bytes)
  | a :: b1 :: b2 :: rest => do
    let seq := beDecode [b1, b2]
    let (size, r1) ← readOpt pssize 3 rest
    let (num, r2) ← readOpt npds 2 r1
    pure (⟨a.toNat / 128 == 1, a.toNat / 32 % 4, a.toNat / 16 % 2 == 1, a.toNat % 16,
      seq / 64, seq % 64, size, num⟩, r2)
  | _ => none

/-- The expedited transfer indication, when the flag announces it. -/
def readEti (present : Bool) (b : Bytes) : Option (Option Bool) :=
  if present then b.head?.map (fun x => some (x.toNat / 128 == 1)) else some none

/-- Decode the MRI. Octets after the announced fields, such as zero padding, are ignored; the
optional marking fields without the marking are refused. -/
@[req "REQ-29561-22.2-003"]
def Mri.decode : Bytes → Option Mri
  | b0 :: b1 :: rest => do
    guard (b0.toNat / 32 = 0)
    let mark := b0.toNat / 16 % 2 == 1
    let size := b0.toNat / 8 % 2 == 1
    let num := b0.toNat / 4 % 2 == 1
    let bs := b0.toNat / 2 % 2 == 1
    let tt := b0.toNat % 2 == 1
    let et := b1.toNat / 128 == 1
    let r0 ← skipExtension (b1.toNat % 2 == 1) rest
    let (mkg, r1) ←
      if mark then (readMarking size num r0).map (fun p => (some p.1, p.2))
      else if size || num then none else some (none, r0)
    let (bsize, r2) ← readOpt bs 3 r1
    let (ttnb, r3) ← readOpt tt 3 r2
    let eti ← readEti et r3
    pure ⟨mkg, bsize, ttnb, eti⟩
  | _ => none

/-! ## Round trip -/

theorem readOpt_optField (o : Option Nat) (k : Nat) (r : Bytes) (h : ∀ x ∈ o, x < 256 ^ k) :
    readOpt o.isSome k (optField k o ++ r) = some (o, r) := by
  cases o with
  | none => rfl
  | some v =>
    have hl : (beEncode k v).length = k := length_beEncode _ _
    have hd : beDecode (beEncode k v) = v := beDecode_beEncode_of_lt (h v rfl)
    simp [readOpt, optField, hl, hd, List.take_left' hl, List.drop_left' hl]

theorem readMarking_encode (m : Marking) (h : m.wf) (r : Bytes) :
    readMarking m.pssize.isSome m.npds.isSome (m.encode ++ r) = some (m, r) := by
  obtain ⟨e, rr, d, p, sn, n, size, num⟩ := m
  obtain ⟨hr, hp, hsn, hn, hsize, hnum⟩ := h
  simp only at hr hp hsn hn hsize hnum
  have hv : sn * 64 + n < 256 ^ 2 := by omega
  have e2 : beEncode 2 (sn * 64 + n) =
      [octet ((sn * 64 + n) / 256 % 256), octet ((sn * 64 + n) % 256)] := by simp [beEncode]
  have d2 : beDecode [octet ((sn * 64 + n) / 256 % 256), octet ((sn * 64 + n) % 256)] =
      sn * 64 + n := by rw [← e2, beDecode_beEncode_of_lt hv]
  have hfirst : (octet (128 * e.toNat + 32 * rr + 16 * d.toNat + p)).toNat =
      128 * e.toNat + 32 * rr + 16 * d.toNat + p :=
    toNat_octet (by cases e <;> cases d <;> simp [Bool.toNat] <;> omega)
  have k1 := readOpt_optField size 3 (optField 2 num ++ r) hsize
  have k2 := readOpt_optField num 2 r hnum
  simp only [Marking.encode, e2, List.cons_append, List.nil_append, List.append_assoc,
    readMarking, d2, k1, hfirst, Option.bind_eq_bind, Option.bind_some, k2, Option.pure_def]
  have q1 : ((128 * e.toNat + 32 * rr + 16 * d.toNat + p) / 128 == 1) = e := by
    cases e <;> cases d <;> simp [Bool.toNat] <;> omega
  have q2 : (128 * e.toNat + 32 * rr + 16 * d.toNat + p) / 32 % 4 = rr := by
    cases e <;> cases d <;> simp [Bool.toNat] <;> omega
  have q3 : ((128 * e.toNat + 32 * rr + 16 * d.toNat + p) / 16 % 2 == 1) = d := by
    cases e <;> cases d <;> simp [Bool.toNat] <;> omega
  have q4 : (128 * e.toNat + 32 * rr + 16 * d.toNat + p) % 16 = p := by
    cases e <;> cases d <;> simp [Bool.toNat] <;> omega
  have q5 : (sn * 64 + n) / 64 = sn := by omega
  have q6 : (sn * 64 + n) % 64 = n := by omega
  rw [q1, q2, q3, q4, q5, q6]

theorem guard_holds {p : Prop} [Decidable p] (hp : p) : (guard p : Option Unit) = some () := by
  simp [guard, hp]

theorem flagByte_bits (a b c d e : Bool) :
    flagByte a b c d e / 32 = 0 ∧ (flagByte a b c d e / 16 % 2 == 1) = a ∧
    (flagByte a b c d e / 8 % 2 == 1) = b ∧ (flagByte a b c d e / 4 % 2 == 1) = c ∧
    (flagByte a b c d e / 2 % 2 == 1) = d ∧ (flagByte a b c d e % 2 == 1) = e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- **Round trip**, with any trailing padding. -/
theorem Mri.decode_encode (m : Mri) (h : m.wf) (pad : Bytes) :
    Mri.decode (m.encode ++ pad) = some m := by
  obtain ⟨mk, bs, tt, et⟩ := m
  obtain ⟨hm, hbs, htt⟩ := h
  simp only at hm hbs htt
  have hflag : ∀ a b c d e, (octet (flagByte a b c d e)).toNat = flagByte a b c d e := by
    intro a b c d e
    exact toNat_octet (by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide)
  have hsec : ∀ b, (octet (secondByte b)).toNat = secondByte b := by
    intro b; exact toNat_octet (by cases b <;> decide)
  have hsec1 : ∀ b, (secondByte b % 2 == 1) = false := by intro b; cases b <;> rfl
  have hsec2 : ∀ b, (secondByte b / 128 == 1) = b := by intro b; cases b <;> rfl
  have heti : readEti et.isSome (etiBytes et ++ pad) = some et := by
    cases et with
    | none => rfl
    | some b => cases b <;> rfl
  have ktt := readOpt_optField tt 3 (etiBytes et ++ pad) htt
  have kbs := readOpt_optField bs 3 (optField 3 tt ++ (etiBytes et ++ pad)) hbs
  obtain ⟨fb1, fb2, fb3, fb4, fb5, fb6⟩ := flagByte_bits mk.isSome (mk.any (·.pssize.isSome))
    (mk.any (·.npds.isSome)) bs.isSome tt.isSome
  simp only [Mri.encode, List.cons_append, List.append_assoc, Mri.decode, hflag, hsec, fb1, fb2,
    fb3, fb4, fb5, fb6, hsec1, hsec2, skipExtension]
  cases mk with
  | none =>
    simp only [markingBytes, Option.any_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.or_self,
      List.nil_append, guard_holds, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      kbs, ktt, heti]
  | some k =>
    have km := readMarking_encode k (hm k rfl)
      (optField 3 bs ++ (optField 3 tt ++ (etiBytes et ++ pad)))
    simp only [markingBytes, Option.any_some, Option.isSome_some, ↓reduceIte, guard_holds, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, km, Option.map_some, kbs, ktt, heti]

/-- The longest MRI has 17 octets, so one octet can carry its length. -/
theorem Mri.encode_length (m : Mri) : m.encode.length ≤ 19 := by
  obtain ⟨mk, bs, tt, et⟩ := m
  have key : ∀ (k : Nat) (o : Option Nat), (optField k o).length ≤ k := by
    intro k o
    cases o <;> simp [optField]
  have hm : (markingBytes mk).length ≤ 8 := by
    cases mk with
    | none => simp [markingBytes]
    | some k =>
      have a := key 3 k.pssize
      have b := key 2 k.npds
      simp [markingBytes, Marking.encode]
      omega
  have h3 := key 3 bs
  have h4 := key 3 tt
  have he : (etiBytes et).length ≤ 1 := by cases et <;> simp [etiBytes]
  simp only [Mri.encode, List.length_cons, List.length_append]
  omega

/-- A version other than 1 is refused. -/
theorem Mri.decode_version (b0 b1 : UInt8) (r : Bytes) (h : 32 ≤ b0.toNat) :
    Mri.decode (b0 :: b1 :: r) = none := by
  simp only [Mri.decode]
  rw [guard_false_of (by omega)]
  rfl
where
  guard_false_of {p : Prop} [Decidable p] (hp : ¬ p) : (guard p : Option Unit) = failure := by
    simp [guard, hp]

end FiveGLean.TS29561
