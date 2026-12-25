/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Ce
import FiveGLean.Core.Spec

/-!
# TS 38.321 clauses 6.1.1, 6.1.2, 6.2.1: MAC subheaders and the DL-SCH / UL-SCH MAC PDU

In plain words: a MAC PDU is a sequence of subPDUs. Each subPDU is a subheader
followed by a MAC SDU, a MAC control element or padding. The subheader says
what follows (the LCID, possibly extended by a one- or two-octet eLCID) and,
except for fixed-size control elements, padding and UL CCCH SDUs, how long it
is (an 8-bit or 16-bit L field selected by the F bit).

* Subheader formats (figures 6.1.2-1 to 6.1.2-3): `R/F/LCID/L` with an 8-bit or
  16-bit L, with a one-octet (LCID 34) or two-octet (LCID 33) eLCID in between,
  and `(LX)/R/LCID` (+ eLCID) without L. The R bit is written 0; on receipt
  the reserved bits are ignored (6.1.1).
* A MAC PDU is delimited by the lower layer (one transport block), so
  `decodePdu` reads a whole octet string. Padding runs to the end of the PDU
  (its subheader has no L field), so it can only be the last subPDU.
* The placement rules of 6.1.2 (DL: control elements, then SDUs, then padding;
  UL: SDUs, then control elements, then padding) are the checked predicates
  `OrderedDl` and `OrderedUl`.

Which subheaders carry an L field is decided by the LCID: fixed-size control
elements (`CeKind.fixedSize`), padding (LCID 63) and UL CCCH SDUs (fixed 48 or
64 bits) have none.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Link direction of a MAC PDU: DL-SCH, UL-SCH or SL-SCH. -/
inductive Direction where
  | dl | ul | sl
  deriving Repr, DecidableEq, Inhabited

/-- The LCID part of a subheader: a 6-bit LCID, the LCID 34 with a one-octet
eLCID, the LCID 33 with a two-octet eLCID, or (UL, figure 6.1.2-3) the LX bit
set with a 6-bit codepoint of table 6.2.1-2c. -/
inductive LcidField where
  | lcid (n : Nat)
  | elcid1 (e : Nat)
  | elcid2 (e : Nat)
  | lx (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- How the length of the payload of a subPDU is known. -/
inductive LenClass where
  /-- An L field in the subheader. -/
  | explicit
  /-- No L field, a fixed number of octets. -/
  | fixed (n : Nat)
  /-- No L field, the payload is the rest of the PDU (padding). -/
  | toEnd
  deriving Repr, DecidableEq

/-- Length class of a UL CCCH SDU: LCID 0 and 52 are 64 and 48 bits, 35 and 36
the RedCap versions (table 6.2.1-2). -/
def ulCcchSize (n : Nat) : Option Nat :=
  if n = 0 ∨ n = 36 then some 8 else if n = 52 ∨ n = 35 then some 6 else none

/-- Whether the subheader has an L field and, if not, the payload length
(6.1.2: "except for fixed sized MAC CE, padding, and MAC SDU containing UL CCCH"). -/
def lenClass (dir : Direction) : LcidField → LenClass
  | .lcid n =>
    if n = 63 then .toEnd
    else match dir with
      | .dl => if 35 ≤ n then (match (CeKind.ofDlLcid (DlLcid.ofCode n)).bind CeKind.fixedSize with
          | some k => .fixed k | none => .explicit) else .explicit
      | .ul => match ulCcchSize n with
          | some k => .fixed k
          | none => if 35 ≤ n then (match (CeKind.ofUlLcid (UlLcid.ofCode n)).bind CeKind.fixedSize with
              | some k => .fixed k | none => .explicit) else .explicit
      | .sl => if 39 ≤ n then (match (CeKind.ofSlLcid (SlLcid.ofCode n)).bind CeKind.fixedSize with
              | some k => .fixed k | none => .explicit) else .explicit
  | .elcid1 e =>
    match dir with
    | .dl => match (CeKind.ofDlElcid (DlElcid.ofCode e)).bind CeKind.fixedSize with
      | some k => .fixed k | none => .explicit
    | .ul => match (CeKind.ofUlElcid (UlElcid.ofCode e)).bind CeKind.fixedSize with
      | some k => .fixed k | none => .explicit
    | .sl => .explicit
  | .elcid2 _ => .explicit
  | .lx n => .fixed (if n % 2 = 0 then 6 else 8)

/-- A subPDU: the LCID field of its subheader and its payload (MAC SDU, control
element or padding octets). -/
structure SubPdu where
  lcid : LcidField
  payload : Bytes
  deriving Repr, DecidableEq, Inhabited

/-- The LCID field values that can be written. -/
def LcidField.Wf (dir : Direction) : LcidField → Prop
  | .lcid n => n < 64 ∧ n ≠ 33 ∧ n ≠ 34
  | .elcid1 e => e < 256
  | .elcid2 e => e < 65536
  | .lx n => dir = .ul ∧ n < 20

/-- A well-formed subPDU: well-formed LCID field and a payload of the length
the subheader allows (an L field holds at most 65535). -/
def SubPdu.Wf (dir : Direction) (s : SubPdu) : Prop :=
  s.lcid.Wf dir ∧
  (match lenClass dir s.lcid with
   | .explicit => s.payload.length < 65536
   | .fixed n => s.payload.length = n
   | .toEnd => True)

/-- The 6 bits of the LCID field of the first subheader octet. -/
def LcidField.bits : LcidField → Nat
  | .lcid n => n
  | .elcid1 _ => 34
  | .elcid2 _ => 33
  | .lx n => n

/-- The eLCID octets that follow the first octet. -/
def LcidField.ext : LcidField → Bytes
  | .elcid1 e => [octet e]
  | .elcid2 e => beEncode 2 e
  | _ => []

/-- Encoding of a subheader: figures 6.1.2-1 (R/F/LCID/L, 8-bit L), 6.1.2-2
(16-bit L; F = 1 iff the payload has 256 octets or more, 6.2.1), 6.1.2-3
(R/R/LCID, or LX/R/LCID) and the variants with eLCID. -/
def encodeSubheader (dir : Direction) (s : SubPdu) : Bytes :=
  match lenClass dir s.lcid with
  | .explicit =>
    let big := 256 ≤ s.payload.length
    octet ((if big then 64 else 0) + s.lcid.bits) :: s.lcid.ext ++
      (if big then beEncode 2 s.payload.length else [octet s.payload.length])
  | _ =>
    octet ((match s.lcid with | .lx _ => 128 | _ => 0) + s.lcid.bits) :: s.lcid.ext

/-- Encoding of a subPDU. -/
def encodeSubPdu (dir : Direction) (s : SubPdu) : Bytes := encodeSubheader dir s ++ s.payload

/-- Reads the LCID field after the first octet `a`. -/
def decodeLcidField (dir : Direction) (a : UInt8) (r : Bytes) :
    Except DecodeError (LcidField × Bytes) :=
  let n := a.toNat % 64
  if dir = .ul ∧ a.toNat / 128 = 1 then .ok (.lx n, r)
  else if n = 34 then
    match r with
    | e :: r' => .ok (.elcid1 e.toNat, r')
    | [] => .error (.truncated 1 0)
  else if n = 33 then
    match r with
    | e1 :: e2 :: r' => .ok (.elcid2 (e1.toNat * 256 + e2.toNat), r')
    | _ => .error (.truncated 2 r.length)
  else .ok (.lcid n, r)

/-- The rest of a subheader and the payload, after the first octet `a`. -/
def decodeAfterFirst (dir : Direction) (a : UInt8) (r : Bytes) :
    Except DecodeError (SubPdu × Bytes) :=
    match decodeLcidField dir a r with
    | .error e => .error e
    | .ok (f, r1) =>
      match lenClass dir f with
      | .explicit =>
        let big := a.toNat / 64 % 2 = 1
        let k := if big then 2 else 1
        if k ≤ r1.length then
          let len := beDecode (r1.take k)
          let r2 := r1.drop k
          if len ≤ r2.length then .ok ({ lcid := f, payload := r2.take len }, r2.drop len)
          else .error (.truncated len r2.length)
        else .error (.truncated k r1.length)
      | .fixed n =>
        if n ≤ r1.length then .ok ({ lcid := f, payload := r1.take n }, r1.drop n)
        else .error (.truncated n r1.length)
      | .toEnd => .ok ({ lcid := f, payload := r1 }, [])

/-- Decoder of one subPDU; reserved bits are ignored (6.1.1). -/
def decodeSubPdu (dir : Direction) (bs : Bytes) : Except DecodeError (SubPdu × Bytes) :=
  match bs with
  | [] => .error (.truncated 1 0)
  | a :: r => decodeAfterFirst dir a r

/-- The MAC entity ignores the value of the Reserved bit of a downlink subheader (clause 6.1.1):
two downlink subPDUs whose first octets differ only in the most significant bit, which is `R`,
decode to the same result. -/
@[req "REQ-38321-6.1.1-001"]
theorem decodeSubPdu_dl_reserved (a b : UInt8) (r : Bytes) (h : a.toNat % 128 = b.toNat % 128) :
    decodeSubPdu .dl (a :: r) = decodeSubPdu .dl (b :: r) := by
  have h64 : a.toNat % 64 = b.toNat % 64 := by omega
  have hF : a.toNat / 64 % 2 = b.toNat / 64 % 2 := by omega
  simp [decodeSubPdu, decodeAfterFirst, decodeLcidField, h64, hF]

/-- Decodes subPDUs up to the end of the input (`fuel` bounds their number). -/
def decodeSubPdus (dir : Direction) : Nat → Bytes → Except DecodeError (List SubPdu)
  | _, [] => .ok []
  | 0, _ => .error (.invalid "too many subPDUs")
  | n + 1, bs =>
    match decodeSubPdu dir bs with
    | .error e => .error e
    | .ok (s, r) =>
      match decodeSubPdus dir n r with
      | .error e => .error e
      | .ok ss => .ok (s :: ss)

/-- A MAC PDU (clause 6.1.2) is the concatenation of its subPDUs. -/
def encodePdu (dir : Direction) (ss : List SubPdu) : Bytes :=
  (ss.map (encodeSubPdu dir)).flatten

/-- Decoder of a whole MAC PDU. -/
def decodePdu (dir : Direction) (bs : Bytes) : Except DecodeError (List SubPdu) :=
  decodeSubPdus dir bs.length bs

/-- Well-formed PDUs: every subPDU is well-formed and only the last subPDU can
be one without L field that runs to the end (padding). -/
def PduWf (dir : Direction) : List SubPdu → Prop
  | [] => True
  | [s] => s.Wf dir
  | s :: ss => s.Wf dir ∧ lenClass dir s.lcid ≠ .toEnd ∧ PduWf dir ss

/-! ### Round trip -/

/-- 1 for the LX variant, 0 otherwise. -/
def LcidField.isLx : LcidField → Nat
  | .lx _ => 1
  | _ => 0

theorem LcidField.bits_lt (dir : Direction) (f : LcidField) (hf : f.Wf dir) : f.bits < 64 := by
  cases f <;> simp_all [LcidField.Wf, LcidField.bits] <;> omega

theorem decodeLcidField_encode (dir : Direction) (f : LcidField) (hf : f.Wf dir)
    (a : UInt8) (ha : a.toNat % 64 = f.bits) (hl : a.toNat / 128 = f.isLx)
    (r : Bytes) :
    decodeLcidField dir a (f.ext ++ r) = .ok (f, r) := by
  cases f with
  | lcid n =>
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [LcidField.bits, LcidField.isLx] at ha hl
    have : ¬ (dir = .ul ∧ a.toNat / 128 = 1) := by omega
    simp [decodeLcidField, LcidField.ext, ha, this, h2, h3]
  | elcid1 e =>
    simp only [LcidField.bits, LcidField.isLx] at ha hl
    have : ¬ (dir = .ul ∧ a.toNat / 128 = 1) := by omega
    simp [decodeLcidField, LcidField.ext, ha, this, toNat_octet (show e < 256 from hf)]
  | elcid2 e =>
    simp only [LcidField.bits, LcidField.isLx] at ha hl
    have : ¬ (dir = .ul ∧ a.toNat / 128 = 1) := by omega
    simp [decodeLcidField, LcidField.ext, beEncode, ha, this, toNat_octet, Nat.mod_lt]
    have he : e < 65536 := hf
    omega
  | lx n =>
    obtain ⟨hd, hn⟩ := hf
    simp only [LcidField.isLx] at hl
    simp [decodeLcidField, LcidField.ext, hd, hl, LcidField.bits] at *
    omega

theorem explicit_not_lx (dir : Direction) (f : LcidField) (h : lenClass dir f = .explicit) :
    f.isLx = 0 := by
  cases f <;> simp_all [lenClass, LcidField.isLx]

theorem decodeSubPdu_encode (dir : Direction) (s : SubPdu) (rest : Bytes) (hs : s.Wf dir)
    (hend : lenClass dir s.lcid = .toEnd → rest = []) :
    decodeSubPdu dir (encodeSubPdu dir s ++ rest) = .ok (s, rest) := by
  obtain ⟨hf, hl⟩ := hs
  have hb := LcidField.bits_lt dir s.lcid hf
  have hlx := fun h => explicit_not_lx dir s.lcid h
  unfold encodeSubPdu encodeSubheader
  cases hc : lenClass dir s.lcid with
  | explicit =>
    have hx := hlx hc
    simp only [hc] at hl ⊢
    by_cases hbig : 256 ≤ s.payload.length
    · have ha : (octet (64 + s.lcid.bits)).toNat = 64 + s.lcid.bits := toNat_octet (by omega)
      simp only [hbig, ite_true, List.cons_append, List.append_assoc]
      show decodeAfterFirst dir _ _ = _
      unfold decodeAfterFirst
      rw [decodeLcidField_encode dir s.lcid hf (octet (64 + s.lcid.bits)) (by omega) (by omega)]
      simp only [hc]
      have hk : (beEncode 2 s.payload.length ++ (s.payload ++ rest)).take 2 = beEncode 2 s.payload.length :=
        List.take_left' (length_beEncode 2 _)
      have hd : (beEncode 2 s.payload.length ++ (s.payload ++ rest)).drop 2 = s.payload ++ rest :=
        List.drop_left' (length_beEncode 2 _)
      have hdec := beDecode_beEncode_of_lt (show s.payload.length < 256 ^ 2 by omega)
      have hF : (octet (64 + s.lcid.bits)).toNat / 64 % 2 = 1 := by omega
      simp [hF, hk, hd, hdec]
    · have ha : (octet s.lcid.bits).toNat = s.lcid.bits := toNat_octet (by omega)
      have hlen : (octet s.payload.length).toNat = s.payload.length := toNat_octet (by omega)
      simp only [hbig, ite_false, Nat.zero_add, List.nil_append, List.cons_append, List.append_assoc]
      show decodeAfterFirst dir _ _ = _
      unfold decodeAfterFirst
      rw [decodeLcidField_encode dir s.lcid hf (octet s.lcid.bits) (by omega) (by omega)]
      simp only [hc]
      have hF : ¬ ((octet s.lcid.bits).toNat / 64 % 2 = 1) := by omega
      simp [hF, hlen, beDecode]
  | fixed n =>
    simp only [hc] at hl ⊢
    have ha : (octet ((match s.lcid with | .lx _ => 128 | _ => 0) + s.lcid.bits)).toNat
        = s.lcid.isLx * 128 + s.lcid.bits := by
      rw [toNat_octet]
      · cases s.lcid <;> simp [LcidField.isLx]
      · have := hf; cases hh : s.lcid <;> simp_all [LcidField.Wf, LcidField.bits] <;> omega
    simp only [List.cons_append, List.append_assoc]
    show decodeAfterFirst dir _ _ = _
    unfold decodeAfterFirst
    rw [decodeLcidField_encode dir s.lcid hf _ (by omega) (by omega)]
    simp only [hc]
    have hn : n ≤ (s.payload ++ rest).length := by simp [hl]
    simp [hl]
  | toEnd =>
    have hr := hend hc
    subst hr
    simp only [hc] at hl ⊢
    have ha : (octet ((match s.lcid with | .lx _ => 128 | _ => 0) + s.lcid.bits)).toNat
        = s.lcid.isLx * 128 + s.lcid.bits := by
      rw [toNat_octet]
      · cases s.lcid <;> simp [LcidField.isLx]
      · have := hf; cases hh : s.lcid <;> simp_all [LcidField.Wf, LcidField.bits] <;> omega
    simp only [List.cons_append, List.append_assoc]
    show decodeAfterFirst dir _ _ = _
    unfold decodeAfterFirst
    rw [decodeLcidField_encode dir s.lcid hf _ (by omega) (by omega)]
    simp only [hc]
    simp

theorem encodeSubPdu_ne_nil (dir : Direction) (s : SubPdu) : encodeSubPdu dir s ≠ [] := by
  unfold encodeSubPdu encodeSubheader
  cases lenClass dir s.lcid <;> simp

theorem decodeSubPdus_succ (dir : Direction) (n : Nat) (bs : Bytes) (h : bs ≠ []) :
    decodeSubPdus dir (n + 1) bs =
      (match decodeSubPdu dir bs with
       | .error e => .error e
       | .ok (s, r) =>
         match decodeSubPdus dir n r with
         | .error e => .error e
         | .ok ss => .ok (s :: ss)) := by
  cases bs with
  | nil => exact absurd rfl h
  | cons a r => rfl

theorem decodeSubPdus_encode (dir : Direction) (ss : List SubPdu) :
    ∀ n, PduWf dir ss → ss.length ≤ n → decodeSubPdus dir n (encodePdu dir ss) = .ok ss := by
  induction ss with
  | nil => intro n _ _; cases n <;> rfl
  | cons s ss ih =>
    intro n hw hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hne : encodePdu dir (s :: ss) = encodeSubPdu dir s ++ encodePdu dir ss := by
      simp [encodePdu]
    have hne2 : encodeSubPdu dir s ++ encodePdu dir ss ≠ [] := fun h =>
      encodeSubPdu_ne_nil dir s (List.append_eq_nil_iff.mp h).1
    rw [hne, decodeSubPdus_succ dir n' _ hne2]
    cases ss with
    | nil =>
      have hs : s.Wf dir := hw
      have e0 : encodeSubPdu dir s ++ encodePdu dir [] = encodeSubPdu dir s ++ [] := rfl
      rw [e0, decodeSubPdu_encode dir s [] hs (fun _ => rfl)]
      cases n' <;> rfl
    | cons s2 ss2 =>
      obtain ⟨hs, hc, hw2⟩ := hw
      rw [decodeSubPdu_encode dir s _ hs (fun h => absurd h hc)]
      simp only
      rw [ih n' hw2 (by simpa using hn)]

/-- Round trip of the MAC PDU codec: decoding the encoding of a well-formed
sequence of subPDUs gives it back. -/
theorem decodePdu_encodePdu (dir : Direction) (ss : List SubPdu) (h : PduWf dir ss) :
    decodePdu dir (encodePdu dir ss) = .ok ss := by
  unfold decodePdu
  apply decodeSubPdus_encode dir ss _ h
  clear h
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have : encodePdu dir (s :: ss) = encodeSubPdu dir s ++ encodePdu dir ss := by simp [encodePdu]
    rw [this, List.length_append]
    have := encodeSubPdu_ne_nil dir s
    have : 0 < (encodeSubPdu dir s).length := List.length_pos_iff.mpr this
    simp only [List.length_cons]
    omega

/-! ### Placement rules of 6.1.2 -/

/-- What a subPDU carries. -/
inductive SubKind where
  | sdu | ce | padding | other
  deriving Repr, DecidableEq

/-- Classification of a subPDU by its LCID: padding (LCID 63), MAC CE (an LCID
or eLCID of a control element of clause 6.1.3), reserved codepoints, or MAC SDU. -/
def kindOf (dir : Direction) : LcidField → SubKind
  | .lcid n =>
    if n = 63 then .padding
    else match dir with
      | .dl => if n = 0 ∨ (1 ≤ n ∧ n ≤ 32) then .sdu
               else if (CeKind.ofDlLcid (DlLcid.ofCode n)).isSome then .ce else .other
      | .ul => if n = 0 ∨ (1 ≤ n ∧ n ≤ 32) ∨ n = 35 ∨ n = 36 ∨ n = 52 then .sdu
               else if (CeKind.ofUlLcid (UlLcid.ofCode n)).isSome then .ce else .other
      | .sl => if n ≤ 52 then .sdu
               else if (CeKind.ofSlLcid (SlLcid.ofCode n)).isSome then .ce else .other
  | .elcid1 e =>
    match dir with
    | .dl => if (CeKind.ofDlElcid (DlElcid.ofCode e)).isSome then .ce else .other
    | .ul => if (CeKind.ofUlElcid (UlElcid.ofCode e)).isSome then .ce else .other
    | .sl => .other
  | .elcid2 _ => .sdu
  | .lx _ => .sdu

/-- Position of a kind in the order of a DL MAC PDU (figure 6.1.2-4): MAC CEs,
then MAC SDUs, then padding. -/
def rankDl : SubKind → Nat
  | .ce => 0 | .sdu => 1 | .padding => 2 | .other => 1

/-- Position of a kind in the order of a UL MAC PDU (figure 6.1.2-5): MAC SDUs,
then MAC CEs, then padding. -/
def rankUl : SubKind → Nat
  | .sdu => 0 | .other => 0 | .ce => 1 | .padding => 2

/-- The placement rules of 6.1.2 as a checked predicate on the kinds of the
subPDUs of a PDU: "DL MAC subPDU(s) with MAC CE(s) is placed before any MAC
subPDU with MAC SDU and MAC subPDU with padding", "UL MAC subPDU(s) with MAC
CE(s) is placed after all the MAC subPDU(s) with MAC SDU and before the MAC
subPDU with padding"; at most one padding subPDU, at the end. -/
def Ordered (dir : Direction) (ss : List SubPdu) : Prop :=
  let ks := ss.map (fun s => kindOf dir s.lcid)
  let rank := match dir with | .dl => rankDl | .ul => rankUl | .sl => rankUl
  ks.Pairwise (fun a b => rank a ≤ rank b) ∧ ks.count .padding ≤ 1

instance (dir : Direction) (ss : List SubPdu) : Decidable (Ordered dir ss) := by
  unfold Ordered; infer_instance

/-! ### BFR MAC CEs (clauses 6.1.3.23 and 6.1.3.43) -/

/-- The control element format that a subPDU carries, if its LCID or eLCID identifies one. -/
def SubPdu.ceKind? (dir : Direction) (s : SubPdu) : Option CeKind :=
  match s.lcid with
  | .lcid n =>
    match dir with
    | .dl => CeKind.ofDlLcid (DlLcid.ofCode n)
    | .ul => CeKind.ofUlLcid (UlLcid.ofCode n)
    | .sl => CeKind.ofSlLcid (SlLcid.ofCode n)
  | .elcid1 e =>
    match dir with
    | .dl => CeKind.ofDlElcid (DlElcid.ofCode e)
    | .ul => CeKind.ofUlElcid (UlElcid.ofCode e)
    | .sl => none
  | _ => none

/-- The formats of the BFR MAC CE of clause 6.1.3.23 (BFR and Truncated BFR, one or four octets
of C_i). -/
def CeKind.isBfr : CeKind → Bool
  | .bfrOneOctet | .truncatedBfrOneOctet | .bfrFourOctets | .truncatedBfrFourOctets => true
  | _ => false

/-- The formats of the MAC CE for BFR of clause 6.1.3.43 (Enhanced BFR and Truncated Enhanced
BFR). -/
def CeKind.isEnhancedBfr : CeKind → Bool
  | .enhancedBfrOneOctet | .truncatedEnhancedBfrOneOctet | .enhancedBfrFourOctets
  | .truncatedEnhancedBfrFourOctets => true
  | _ => false

/-- Number of subPDUs of a PDU that carry a control element satisfying `p`. -/
def countCe (dir : Direction) (p : CeKind → Bool) (ss : List SubPdu) : Nat :=
  (ss.filter fun s => (s.ceKind? dir).any p).length

open FiveGLean.Spec in
/-- "A MAC PDU shall contain at most one BFR MAC CE" (6.1.3.23) and "at most one MAC CE for BFR"
(6.1.3.43): at most one of all BFR formats, enhanced or not. -/
@[req "REQ-38321-6.1.3.23-001" "REQ-38321-6.1.3.43-001"]
def AtMostOneBfr (dir : Direction) (ss : List SubPdu) : Prop :=
  countCe dir (fun k => k.isBfr || k.isEnhancedBfr) ss ≤ 1

instance (dir : Direction) (ss : List SubPdu) : Decidable (AtMostOneBfr dir ss) := by
  unfold AtMostOneBfr; infer_instance

open FiveGLean.Spec in
/-- At most one Pre-emptive BSR or Extended Pre-emptive BSR MAC CE per MAC PDU. -/
@[req "REQ-38321-5.4.7-009"]
def AtMostOnePreemptiveBsr (dir : Direction) (ss : List SubPdu) : Prop :=
  countCe dir (fun k => k == .preEmptiveBsr || k == .extendedPreEmptiveBsr) ss ≤ 1

instance (dir : Direction) (ss : List SubPdu) : Decidable (AtMostOnePreemptiveBsr dir ss) := by
  unfold AtMostOnePreemptiveBsr; infer_instance

open FiveGLean.Spec in
/-- At most one Timing Advance Report MAC CE per MAC PDU. -/
@[req "REQ-38321-5.4.8-005"]
def AtMostOneTaReport (dir : Direction) (ss : List SubPdu) : Prop :=
  countCe dir (· == .timingAdvanceReport) ss ≤ 1

instance (dir : Direction) (ss : List SubPdu) : Decidable (AtMostOneTaReport dir ss) := by
  unfold AtMostOneTaReport; infer_instance

/-- The DSR MAC CEs, single entry or multiple entry. -/
def CeKind.isDsr : CeKind → Bool
  | .singleEntryDsr | .multipleEntryDsr => true
  | _ => false

open FiveGLean.Spec in
/-- At most one DSR MAC CE per MAC PDU (5.4.9). -/
@[req "REQ-38321-5.4.9-008"]
def AtMostOneDsr (dir : Direction) (ss : List SubPdu) : Prop :=
  countCe dir CeKind.isDsr ss ≤ 1

instance (dir : Direction) (ss : List SubPdu) : Decidable (AtMostOneDsr dir ss) := by
  unfold AtMostOneDsr; infer_instance

open FiveGLean.Spec in
/-- A MAC PDU holds no DSR MAC CE when it includes all PDCP SDUs associated with all the pending
DSRs (5.4.9). `pending`: for each pending DSR, the PDCP SDUs associated with it; `included`: the
PDCP SDUs that the MAC PDU includes. An SDU is named by a number unique in the MAC entity. -/
@[req "REQ-38321-5.4.9-009"]
def NoDsrCeWhenAllIncluded (dir : Direction) (ss : List SubPdu) (pending : List (List Nat))
    (included : List Nat) : Prop :=
  (∀ sdus ∈ pending, ∀ sdu ∈ sdus, sdu ∈ included) → countCe dir CeKind.isDsr ss = 0

instance (dir : Direction) (ss : List SubPdu) (pending : List (List Nat)) (included : List Nat) :
    Decidable (NoDsrCeWhenAllIncluded dir ss pending included) := by
  unfold NoDsrCeWhenAllIncluded; infer_instance

/-- A valid MAC PDU: well-formed subPDUs, placement rules of 6.1.2, and at most one MAC CE for
BFR, for Pre-emptive BSR and for Timing Advance reporting. -/
def PduValid (dir : Direction) (ss : List SubPdu) : Prop :=
  PduWf dir ss ∧ Ordered dir ss ∧ AtMostOneBfr dir ss ∧ AtMostOnePreemptiveBsr dir ss ∧
    AtMostOneTaReport dir ss ∧ AtMostOneDsr dir ss

/-- Valid PDUs round-trip through the codec. -/
theorem decodePdu_encodePdu_valid (dir : Direction) (ss : List SubPdu) (h : PduValid dir ss) :
    decodePdu dir (encodePdu dir ss) = .ok ss :=
  decodePdu_encodePdu dir ss h.1

end FiveGLean.TS38321
