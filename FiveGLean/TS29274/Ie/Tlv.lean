/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS29244.Header
import FiveGLean.TS29274.Registry

/-!
# TS 29.274 information element framing (clauses 8.1 and 8.2)

Every GTPv2-C information element is TLIV coded: type (1 octet), length
(2 octets), spare and instance (1 octet) and value. Grouped IEs carry a list of
IEs in their value, so one list codec serves both messages and grouped IEs.
-/

namespace FiveGLean.TS29274

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-- A TLIV information element. -/
structure Ie where
  /-- IE type (Table 8.1-1); 254 announces an IE Type Extension. -/
  type : Nat
  /-- Instance (bits 4 to 1 of octet 4). -/
  inst : Nat := 0
  /-- Value octets. -/
  content : List UInt8 := []
  /-- Bits 8 to 5 of octet 4: spare, except where an IE figure places flags
  there (clause 8.120). -/
  spare : Nat := 0
  deriving DecidableEq, Repr

/-- Field widths of a TLIV header. -/
@[req "REQ-29274-8.1-001" "REQ-29274-8.1-002"]
def Ie.wf (ie : Ie) : Bool :=
  decide (ie.type < 256) && decide (ie.inst < 16) && decide (ie.content.length < 65536) &&
    decide (ie.spare < 16)

/-- Encode an IE; the length field counts the value octets only and the spare
bits of octet 4 are zero unless the IE puts flags there. -/
@[req "REQ-29274-8.1-007" "REQ-29274-8.1-008"]
def Ie.encode (ie : Ie) : List UInt8 :=
  [Bytes.octet ie.type] ++ Bytes.beEncode 2 ie.content.length ++
    [Bytes.octet (ie.spare * 16 + ie.inst)] ++
    ie.content

/-- Decode one IE, returning the remaining octets. Bits 8 to 5 of octet 4
are kept apart from the instance. -/
@[req "REQ-29274-8.1-009" "REQ-29274-6.1.2-001"]
def Ie.decode : List UInt8 → Option (Ie × List UInt8)
  | t :: l1 :: l2 :: i :: r =>
    let n := l1.toNat * 256 + l2.toNat
    if r.length < n then none
    else
      let ie : Ie :=
        { type := t.toNat, inst := i.toNat % 16, content := r.take n, spare := i.toNat / 16 }
      some (ie, r.drop n)
  | _ => none

theorem Ie.decode_length_lt {bs r : List UInt8} {ie : Ie} (h : Ie.decode bs = some (ie, r)) :
    r.length < bs.length := by
  unfold Ie.decode at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · cases h
      simp only [List.length_drop, List.length_cons]
      omega
  · cases h

theorem Ie.decode_encode (ie : Ie) (rest : List UInt8) (h : ie.wf = true) :
    Ie.decode (ie.encode ++ rest) = some (ie, rest) := by
  obtain ⟨t, i, c, s⟩ := ie
  simp only [Ie.wf, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ht, hi⟩, hc⟩, hs⟩ := h
  have e : Bytes.beEncode 2 c.length =
      [Bytes.octet (c.length / 256 % 256), Bytes.octet (c.length % 256)] := by
    simp [Bytes.beEncode]
  have hn : (Bytes.octet (c.length / 256 % 256)).toNat * 256 +
      (Bytes.octet (c.length % 256)).toNat = c.length := by
    rw [Bytes.toNat_octet (by omega), Bytes.toNat_octet (by omega)]
    omega
  simp only [Ie.encode, e, List.cons_append, List.nil_append, Ie.decode, hn,
    Bytes.toNat_octet ht, Bytes.toNat_octet (show s * 16 + i < 256 by omega),
    show (s * 16 + i) % 16 = i by omega, show (s * 16 + i) / 16 = s by omega]
  simp

/-- Encode a list of IEs (message body or grouped IE value). -/
def encodeIes (l : List Ie) : List UInt8 := l.flatMap Ie.encode

/-- Decode at most `fuel` IEs, consuming the whole input. -/
def decodeIesFuel : Nat → List UInt8 → Option (List Ie)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, b :: bs =>
    match Ie.decode (b :: bs) with
    | none => none
    | some (ie, r) => (decodeIesFuel fuel r).map (ie :: ·)

/-- Decode IEs until the input is exhausted. -/
def decodeIes (bs : List UInt8) : Option (List Ie) := decodeIesFuel bs.length bs

theorem decodeIesFuel_encode (l : List Ie) (h : l.all Ie.wf = true) :
    ∀ fuel, (encodeIes l).length ≤ fuel → decodeIesFuel fuel (encodeIes l) = some l := by
  induction l with
  | nil => intro fuel _; cases fuel <;> simp [encodeIes, decodeIesFuel]
  | cons x xs ih =>
    intro fuel hf
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e : encodeIes (x :: xs) = x.encode ++ encodeIes xs := by simp [encodeIes]
    have d : Ie.decode (x.encode ++ encodeIes xs) = some (x, encodeIes xs) :=
      Ie.decode_encode x _ h.1
    have ne : x.encode ++ encodeIes xs = Bytes.octet x.type ::
        (Bytes.beEncode 2 x.content.length ++ [Bytes.octet (x.spare * 16 + x.inst)] ++ x.content ++
          encodeIes xs) := by simp [Ie.encode]
    have len : (encodeIes xs).length < (encodeIes (x :: xs)).length := by
      rw [e]
      exact Ie.decode_length_lt d
    rw [e, ne]
    rw [ne] at d
    match fuel, hf with
    | 0, hf => omega
    | n + 1, hf =>
      simp only [decodeIesFuel, d]
      rw [ih h.2 n (by omega)]
      rfl

theorem decodeIes_encode (l : List Ie) (h : l.all Ie.wf = true) :
    decodeIes (encodeIes l) = some l := decodeIesFuel_encode l h _ (Nat.le_refl _)

/-- Value of a grouped IE: its member IEs, each with its own 4-octet header. -/
def Ie.group (type inst : Nat) (members : List Ie) : Ie :=
  { type, inst, content := encodeIes members }

/-- Members of a received grouped IE. -/
def Ie.members (ie : Ie) : Option (List Ie) := decodeIes ie.content

theorem Ie.members_group (type inst : Nat) (members : List Ie) (h : members.all Ie.wf = true) :
    (Ie.group type inst members).members = some members := decodeIes_encode members h

/-! ## IE Type Extension (clause 8.2.1A) -/

/-- IE type that announces an IE Type Extension field. -/
def ieTypeExtensionMarker : Nat := 254

/-- Build an IE identified by an extended type. -/
@[req "REQ-29274-8.2.1A-001" "REQ-29274-8.2.1A-002"]
def Ie.extended (ext inst : Nat) (value : List UInt8) : Ie :=
  { type := ieTypeExtensionMarker, inst, content := Bytes.beEncode 2 ext ++ value }

/-- Extended type values, encoded in binary on two octets. -/
@[req "REQ-29274-8.2.1A-003"]
def extTypeInRange (ext : Nat) : Bool := decide (256 ≤ ext) && decide (ext ≤ 65535)

/-- Extended type and value of an IE of type 254. -/
def Ie.extType? (ie : Ie) : Option (Nat × List UInt8) :=
  if ie.type = ieTypeExtensionMarker then readNat 2 ie.content else none

theorem Ie.extType?_extended (ext inst : Nat) (value : List UInt8) (h : ext < 65536) :
    (Ie.extended ext inst value).extType? = some (ext, value) := by
  simp [Ie.extType?, Ie.extended, readNat_beEncode_append (w := 2) value (by simpa using h)]

end FiveGLean.TS29274
