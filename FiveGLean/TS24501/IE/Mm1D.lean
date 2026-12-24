/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A

/-!
# TS 24.501 clause 9.11.3 (part D): tracking area identities

* 9.11.3.8 5GS tracking area identity
* 9.11.3.9 5GS tracking area identity list
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## 5GS tracking area identity (9.11.3.8) -/

/-- A tracking area identity: PLMN and TAC (value part of the type 3 IE: six octets). -/
structure Tai where
  plmn : Plmn
  tac : Tac
  deriving Repr, DecidableEq

namespace Tai

/-- Coding with full hexadecimal representation of the stored values is allowed
(any half octet), the ME accepts a two-digit MNC coded with `1111`. -/
@[req "REQ-24501-9.11.3.8-002" "REQ-24501-9.11.3.8-010" "REQ-24501-9.11.3.8-013"]
def encode (t : Tai) : Bytes := t.plmn.encode ++ t.tac.encode

def decode : Bytes → Option Tai
  | a :: b :: c :: rest =>
    if rest.length = 3 then some ⟨Plmn.ofOctets a b c, Tac.ofBytes rest⟩ else none
  | _ => none

theorem decode_encode (t : Tai) : decode t.encode = some t := by
  obtain ⟨p, tac⟩ := t
  simp [encode, Plmn.encode, decode, Plmn.ofOctets, Tac.ofBytes_encode]

/-- The TAC value that marks a TAI as deleted: all bits one except the least significant
bit, which is zero. -/
@[req "REQ-24501-9.11.3.8-014"]
def deletedTac : Tac := ⟨0xFFFFFE, by decide⟩

/-- A deleted TAI keeps the MCC and MNC of the TAI that is deleted. -/
@[req "REQ-24501-9.11.3.8-001"]
def delete (t : Tai) : Tai := ⟨t.plmn, deletedTac⟩

/-- "If a USIM is inserted in a mobile equipment with the tracking area code containing all
zeros, then the mobile equipment shall recognise this TAC as part of a deleted TAI." -/
@[req "REQ-24501-9.11.3.8-015"]
def isDeleted (t : Tai) : Prop := t.tac = deletedTac ∨ t.tac = 0

/-- "When receiving such an MCC [or MNC, containing hexadecimal digits that are not decimal
digits], the network shall treat the TAI as deleted." -/
@[req "REQ-24501-9.11.3.8-003" "REQ-24501-9.11.3.8-011"]
def networkTreatsAsDeleted (t : Tai) : Prop := ¬ t.plmn.wf ∨ t.isDeleted

theorem delete_isDeleted (t : Tai) : t.delete.isDeleted := Or.inl rfl

theorem delete_plmn (t : Tai) : t.delete.plmn = t.plmn := rfl

end Tai

-- TAI of PLMN 001/01 with TAC 1: octets 2 to 7 of the figure.
#guard (Tai.encode ⟨⟨0, 0, 1, 0, 1, 15⟩, 1⟩) = [0x00, 0xF1, 0x10, 0x00, 0x00, 0x01]
#guard (Tai.decode [0x00, 0xF1, 0x10, 0x00, 0x00, 0x01]) = some ⟨⟨0, 0, 1, 0, 1, 15⟩, 1⟩
-- A deleted TAI keeps its PLMN and has TAC 0xFFFFFE.
#guard (Tai.encode (Tai.delete ⟨⟨0, 0, 1, 0, 1, 15⟩, 1⟩)) = [0x00, 0xF1, 0x10, 0xFF, 0xFF, 0xFE]
#guard (Tai.decode [0x00, 0xF1, 0x10, 0x00, 0x00]) = none

/-! ## 5GS tracking area identity list (9.11.3.9) -/

/-- Reading a TAC off the front of a byte string. -/
def Tac.decodePrefix : Bytes → Option (Tac × Bytes)
  | a :: b :: c :: r => some (Tac.ofBytes [a, b, c], r)
  | _ => none

theorem Tac.decodePrefix_encode (t : Tac) (r : Bytes) : Tac.decodePrefix (t.encode ++ r) = some (t, r) := by
  have h := Tac.ofBytes_encode t
  obtain ⟨a, b, c, hc⟩ : ∃ a b c, t.encode = [a, b, c] := ⟨_, _, _, rfl⟩
  rw [hc] at h ⊢
  simp [Tac.decodePrefix, h]

def Tai.decodePrefix : Bytes → Option (Tai × Bytes)
  | a :: b :: c :: r =>
    match Tac.decodePrefix r with
    | some (t, r') => some (⟨Plmn.ofOctets a b c, t⟩, r')
    | none => none
  | _ => none

theorem Tai.decodePrefix_encode (t : Tai) (r : Bytes) :
    Tai.decodePrefix (t.encode ++ r) = some (t, r) := by
  obtain ⟨p, tac⟩ := t
  simp [Tai.encode, Plmn.encode, Tai.decodePrefix, Plmn.ofOctets, Tac.decodePrefix_encode]

/-- A partial tracking area identity list. -/
inductive PartialTaiList where
  /-- Type of list "00": TACs of one PLMN, non-consecutive values. -/
  | nonConsecutive (plmn : Plmn) (tacs : List Tac)
  /-- Type of list "01": `count` consecutive TACs of one PLMN, starting at `first`. -/
  | consecutive (plmn : Plmn) (first : Tac) (count : Nat)
  /-- Type of list "10": TAIs of different PLMNs. -/
  | differentPlmns (tais : List Tai)
  deriving Repr, DecidableEq

namespace PartialTaiList

/-- Number of TAIs (1 to 16). -/
def count : PartialTaiList → Nat
  | nonConsecutive _ ts => ts.length
  | consecutive _ _ k => k
  | differentPlmns ts => ts.length

def wf (p : PartialTaiList) : Prop := 1 ≤ p.count ∧ p.count ≤ 16

instance (p : PartialTaiList) : Decidable p.wf := by unfold wf; infer_instance

/-- The TAIs of the partial list; "the TAC values of the other k-1 TAIs are TAC+1, TAC+2,
..., TAC+k-1". -/
def tais : PartialTaiList → List Tai
  | nonConsecutive p ts => ts.map (⟨p, ·⟩)
  | consecutive p f k => (List.range k).map fun i => ⟨p, f + Fin.ofNat _ i⟩
  | differentPlmns ts => ts

/-- Type of list (bits 7 to 6 of the first octet). -/
def typeBits : PartialTaiList → Nat
  | nonConsecutive .. => 0
  | consecutive .. => 1
  | differentPlmns _ => 2

/-- "Bit 8 of octet 1 is spare and shall be coded as zero." The number of elements `k` is
coded as `k - 1` in bits 5 to 1. -/
@[req "REQ-24501-9.11.3.9-004"]
def encode (p : PartialTaiList) : Bytes :=
  octet (p.typeBits * 32 + (p.count - 1)) ::
    match p with
    | nonConsecutive pl ts => pl.encode ++ ts.flatMap Tac.encode
    | consecutive pl f _ => pl.encode ++ f.encode
    | differentPlmns ts => ts.flatMap Tai.encode

/-- "All other values [of the number of elements] are unused and shall be interpreted as 16,
if received by the UE." -/
@[req "REQ-24501-9.11.3.9-003"]
def numElements (v : Nat) : Nat := if v ≤ 15 then v + 1 else 16

def decTacs : Nat → Bytes → Option (List Tac × Bytes)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match Tac.decodePrefix bs with
    | some (t, r) => (decTacs k r).map fun (ts, r') => (t :: ts, r')
    | none => none

def decTais : Nat → Bytes → Option (List Tai × Bytes)
  | 0, bs => some ([], bs)
  | k + 1, bs =>
    match Tai.decodePrefix bs with
    | some (t, r) => (decTais k r).map fun (ts, r') => (t :: ts, r')
    | none => none

/-- Decodes one partial list off the front. The reserved type of list "11" is rejected. -/
def decode : Bytes → Option (PartialTaiList × Bytes)
  | [] => none
  | o :: r =>
    let k := numElements (field o 1 5)
    match field o 6 2 with
    | 0 =>
      match Plmn.decode r with
      | some (pl, r1) => (decTacs k r1).map fun (ts, r2) => (nonConsecutive pl ts, r2)
      | none => none
    | 1 =>
      match Plmn.decode r with
      | some (pl, r1) => (Tac.decodePrefix r1).map fun (f, r2) => (consecutive pl f k, r2)
      | none => none
    | 2 => (decTais k r).map fun (ts, r2) => (differentPlmns ts, r2)
    | _ => none

theorem decTacs_encode (ts : List Tac) (r : Bytes) :
    decTacs ts.length (ts.flatMap Tac.encode ++ r) = some (ts, r) := by
  induction ts with
  | nil => simp [decTacs]
  | cons t ts ih => simp [decTacs, Tac.decodePrefix_encode, ih]

theorem decTais_encode (ts : List Tai) (r : Bytes) :
    decTais ts.length (ts.flatMap Tai.encode ++ r) = some (ts, r) := by
  induction ts with
  | nil => simp [decTais]
  | cons t ts ih => simp [decTais, Tai.decodePrefix_encode, ih]

theorem numElements_sub (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 16) : numElements (k - 1) = k := by
  unfold numElements; split <;> omega

theorem decode_encode (p : PartialTaiList) (h : p.wf) (r : Bytes) :
    decode (p.encode ++ r) = some (p, r) := by
  obtain ⟨h1, h2⟩ := h
  have hk := numElements_sub p.count h1 h2
  cases p with
  | nonConsecutive pl ts =>
    simp only [count] at h1 h2 hk
    have hv : 0 * 32 + (ts.length - 1) < 256 := by omega
    have e1 : field (octet (0 * 32 + (ts.length - 1))) 6 2 = 0 := by
      rw [field_octet hv]; simp; omega
    have e2 : field (octet (0 * 32 + (ts.length - 1))) 1 5 = ts.length - 1 := by
      rw [field_octet hv]; simp; omega
    simp only [encode, typeBits, count, List.cons_append, decode, e1, e2, hk]
    simp [Plmn.decode_encode, decTacs_encode]
  | consecutive pl f k =>
    simp only [count] at h1 h2 hk
    have hv : 1 * 32 + (k - 1) < 256 := by omega
    have e1 : field (octet (1 * 32 + (k - 1))) 6 2 = 1 := by
      rw [field_octet hv]; simp; omega
    have e2 : field (octet (1 * 32 + (k - 1))) 1 5 = k - 1 := by
      rw [field_octet hv]; simp; omega
    simp only [encode, typeBits, count, List.cons_append, decode, e1, e2, hk]
    simp [Plmn.decode_encode, Tac.decodePrefix_encode]
  | differentPlmns ts =>
    simp only [count] at h1 h2 hk
    have hv : 2 * 32 + (ts.length - 1) < 256 := by omega
    have e1 : field (octet (2 * 32 + (ts.length - 1))) 6 2 = 2 := by
      rw [field_octet hv]; simp; omega
    have e2 : field (octet (2 * 32 + (ts.length - 1))) 1 5 = ts.length - 1 := by
      rw [field_octet hv]; simp; omega
    simp only [encode, typeBits, count, List.cons_append, decode, e1, e2, hk]
    simp [decTais_encode]

theorem encode_length_pos (p : PartialTaiList) : 0 < p.encode.length := by
  simp [encode]

end PartialTaiList

/-- Value part of the 5GS tracking area identity list IE: one or several partial lists.
The same coding (without the length octet) is the "TAIs list" of the ciphering data set
(where an empty list is allowed) and of the LADN information. -/
structure TaiList where
  parts : List PartialTaiList
  deriving Repr, DecidableEq

namespace TaiList

def encode (l : TaiList) : Bytes := l.parts.flatMap PartialTaiList.encode

/-- All TAIs, in order. -/
def tais (l : TaiList) : List Tai := l.parts.flatMap PartialTaiList.tais

/-- Parses partial lists until 16 TAIs are parsed (`c` counts them); the remaining octets are
ignored without being parsed. -/
def decodeParts : Nat → Nat → Bytes → Option (List PartialTaiList)
  | _, _, [] => some []
  | 0, _, _ => none
  | n + 1, c, bs =>
    if 16 ≤ c then some []
    else
      match PartialTaiList.decode bs with
      | some (p, r) => (decodeParts n (c + p.count) r).map (p :: ·)
      | none => none

/-- Every partial list takes at least one octet, so the number of octets bounds the number
of partial lists. "If more than 16 TAIs are included in this information element, the UE shall
store the first 16 TAIs and ignore the remaining octets of the information element": once 16
TAIs are parsed, a malformed tail does not reject the IE. The partial list that contains the
16th TAI is kept whole; `received` is what the UE stores. -/
def decode (bs : Bytes) : Option TaiList := (decodeParts bs.length 0 bs).map (⟨·⟩)

/-- "The UE shall store the complete list received. If more than 16 TAIs are included in this
information element, the UE shall store the first 16 TAIs and ignore the remaining octets of
the information element." -/
@[req "REQ-24501-9.11.3.9-001" "REQ-24501-9.11.3.9-002"]
def storedTais (l : TaiList) : List Tai := l.tais.take 16

/-- What the UE stores from the octets of a received TAI list IE: the TAIs are parsed until the
16th, the rest of the IE is not read, and only the first 16 TAIs are stored. -/
@[req "REQ-24501-9.11.3.9-002"]
def received (bs : Bytes) : Option (List Tai) := (decode bs).map storedTais

/-- Well-formedness of a TAI list IE: at least one partial list, at most 16 TAIs, value part
of 7 to 112 octets (IE length 9 to 114 octets). -/
def wf (l : TaiList) : Prop :=
  l.parts ≠ [] ∧ (∀ p ∈ l.parts, p.wf) ∧ (l.parts.map PartialTaiList.count).sum ≤ 16 ∧
  7 ≤ l.encode.length ∧ l.encode.length ≤ 112

theorem decodeParts_encode (ps : List PartialTaiList) (hw : ∀ p ∈ ps, p.wf) :
    ∀ n c, ps.length ≤ n → c + (ps.map PartialTaiList.count).sum ≤ 16 →
      decodeParts n c (ps.flatMap PartialTaiList.encode) = some ps := by
  induction ps with
  | nil => intro n c _ _; simp [decodeParts]
  | cons p ps ih =>
    intro n c hn hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hp : p.wf := hw p (by simp)
    have hps : ∀ q ∈ ps, q.wf := fun q hq => hw q (by simp [hq])
    have hne : p.encode ++ ps.flatMap PartialTaiList.encode ≠ [] := by simp [PartialTaiList.encode]
    simp only [List.map_cons, List.sum_cons] at hc
    have h16 : ¬ 16 ≤ c := by have := hp.1; omega
    simp only [List.flatMap_cons]
    cases hh : p.encode ++ ps.flatMap PartialTaiList.encode with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeParts, ite_eq_right h16, PartialTaiList.decode_encode p hp]
      · simp [ih hps m (c + p.count) (by simp at hn; omega) (by omega)]
      · exact hne

theorem length_le_encode (ps : List PartialTaiList) :
    ps.length ≤ (ps.flatMap PartialTaiList.encode).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have := PartialTaiList.encode_length_pos p
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem decode_encode_of_forall (l : TaiList) (hw : ∀ p ∈ l.parts, p.wf)
    (hc : (l.parts.map PartialTaiList.count).sum ≤ 16) : decode l.encode = some l := by
  simp only [decode, encode]
  rw [decodeParts_encode l.parts hw _ 0 (length_le_encode l.parts) (by omega)]
  rfl

theorem decode_encode (l : TaiList) (h : l.wf) : decode l.encode = some l :=
  decode_encode_of_forall l h.2.1 h.2.2.1

/-- Well-formedness of a TAI list used as a length-prefixed field of another IE (an empty list
is allowed there): every partial list is well-formed, at most 16 TAIs in total, and the value
part fits the length octet. -/
def wfLv (l : TaiList) : Prop :=
  (∀ p ∈ l.parts, p.wf) ∧ (l.parts.map PartialTaiList.count).sum ≤ 16 ∧ l.encode.length < 256

/-- The length and value part, starting with the second octet of the IE. -/
def encodeLv (l : TaiList) : Bytes := lv l.encode

theorem decodeLv (l : TaiList) (h : l.wfLv) (r : Bytes) :
    (takeLv (l.encodeLv ++ r)).bind (fun (b, r') => (decode b).map (·, r')) = some (l, r) := by
  simp [encodeLv, takeLv_lv h.2.2, decode_encode_of_forall l h.1 h.2.1]

end TaiList

-- Two TAIs of PLMN 001/01 with TAC 1 and 2, non-consecutive (type 00, 2 elements):
-- octet 1 = 0000 0001, PLMN 00 F1 10, TAC 00 00 01, TAC 00 00 02.
#guard (TaiList.encode ⟨[.nonConsecutive ⟨0, 0, 1, 0, 1, 15⟩ [1, 2]]⟩) =
  [0x01, 0x00, 0xF1, 0x10, 0, 0, 1, 0, 0, 2]
-- Three consecutive TACs starting at 0x10 (type 01, 3 elements): octet 1 = 0010 0010.
#guard (TaiList.encode ⟨[.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 0x10 3]⟩) =
  [0x22, 0x00, 0xF1, 0x10, 0, 0, 0x10]
#guard (TaiList.decode [0x22, 0x00, 0xF1, 0x10, 0, 0, 0x10]).map (·.tais.map (·.tac.val)) =
  some [0x10, 0x11, 0x12]
-- Different PLMNs (type 10, 2 elements): octet 1 = 0100 0001.
#guard (TaiList.decode [0x41, 0x00, 0xF1, 0x10, 0, 0, 1, 0x00, 0xF1, 0x20, 0, 0, 2]).isSome
-- Reserved type of list 11 is rejected; the number of elements 31 is read as 16.
#guard (TaiList.decode [0x61, 0x00, 0xF1, 0x10, 0, 0, 1]).isNone
#guard (PartialTaiList.numElements 31) = 16
-- Octets after the 16th TAI are ignored, even malformed ones (here the reserved type of list 11).
#guard (TaiList.decode ((TaiList.mk [.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 1 16]).encode ++
  [0x60, 0xFF])).map (·.tais.length) = some 16
#guard (TaiList.received ((TaiList.mk [.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 1 15,
  .consecutive ⟨0, 0, 1, 0, 1, 15⟩ 100 4]).encode ++ [0x60, 0xFF])).map (·.length) = some 16
-- Before the 16th TAI, a malformed partial list still rejects the IE.
#guard (TaiList.decode ((TaiList.mk [.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 1 15]).encode ++
  [0x60, 0xFF])).isNone
-- More than 16 TAIs: only the first 16 are stored.
#guard ((TaiList.mk [.nonConsecutive ⟨0, 0, 1, 0, 1, 15⟩ ((List.range 16).map (Fin.ofNat _)),
  .nonConsecutive ⟨0, 0, 1, 0, 1, 15⟩ [5]]).storedTais.length) = 16
example : (TaiList.mk [.consecutive ⟨0, 0, 1, 0, 1, 15⟩ 0x10 3]).wf := by
  refine ⟨by simp, by decide, by decide, by decide, by decide⟩

end FiveGLean.TS24501.IE.Mm1

-- waived: REQ-24501-9.11.3.8-006 national regulation (PCS 1900 for NA mandates a 3-digit MNC),
--   a deployment constraint, not a coding rule of the IE
-- waived: REQ-24501-9.11.3.8-012 network behaviour towards a UE that sends a 3-digit MNC to a
--   network using a 2-digit MNC depends on the network configuration; the IE coding accepts
--   both forms (`Plmn.wf`)
