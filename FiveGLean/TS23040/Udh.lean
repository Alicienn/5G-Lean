/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Tpdu

/-!
# TS 23.040: the TP-User-Data-Header (clause 9.2.3.24)

The header is a length octet followed by information elements (identifier, length,
data). In GSM 7 bit user data, fill bits follow it so that the message text starts on a
septet boundary; in 8 bit and UCS2 data the text follows octet aligned.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- An information element of the header. -/
structure IE where
  iei : UInt8
  data : Bytes
  deriving DecidableEq, Repr

namespace IE

/-- The length octet counts the data octets only. -/
@[req "REQ-23040-9.2.3.24-004"]
def encode (i : IE) : Bytes := i.iei :: UInt8.ofNat i.data.length :: i.data

def size (i : IE) : Nat := 2 + i.data.length

theorem length_encode (i : IE) : i.encode.length = i.size := by
  simp [encode, size]; omega

end IE

/-- The octets of the elements. -/
def ieOctets (l : List IE) : Bytes := l.flatMap IE.encode

/-- Total size of the elements. -/
def ieSize (l : List IE) : Nat := (l.map IE.size).sum

theorem length_ieOctets (l : List IE) : (ieOctets l).length = ieSize l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [ieOctets, List.flatMap_cons, List.length_append, ieSize, List.map_cons,
      List.sum_cons, IE.length_encode] at ih ⊢
    omega

/-- Reads elements until the header is exhausted; `none` when the final element has too
few or too many octets. Elements are accepted in any order. -/
@[req "REQ-23040-9.2.3.24-006"]
def parseIes : Bytes → Option (List IE)
  | [] => some []
  | [_] => none
  | iei :: len :: rest =>
    if len.toNat ≤ rest.length then
      (parseIes (rest.drop len.toNat)).map fun l => ⟨iei, rest.take len.toNat⟩ :: l
    else none
  termination_by bs => bs.length
  decreasing_by simp; omega

/-- A header: its size in the length octet, which counts neither itself nor the fill
bits. -/
@[req "REQ-23040-9.2.3.24-005"]
def encodeHeader (l : List IE) : Bytes := UInt8.ofNat (ieSize l) :: ieOctets l

/-- A header fits in the user data and its elements are short enough. -/
def headerWf (l : List IE) : Prop := ieSize l ≤ 139

theorem size_le_ieSize {l : List IE} {i : IE} (h : i ∈ l) : i.size ≤ ieSize l := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    simp only [ieSize, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      unfold ieSize at this
      omega

theorem data_length_lt {l : List IE} (h : headerWf l) {i : IE} (hi : i ∈ l) :
    i.data.length < 256 := by
  have h' : i.size ≤ ieSize l := size_le_ieSize hi
  unfold IE.size at h'
  unfold headerWf at h
  omega

theorem parseIes_ieOctets {l : List IE} (h : ∀ i ∈ l, i.data.length < 256) :
    parseIes (ieOctets l) = some l := by
  induction l with
  | nil => simp [ieOctets, parseIes]
  | cons i l ih =>
    have hi := h i (by simp)
    have hn : (UInt8.ofNat i.data.length).toNat = i.data.length := by
      rw [UInt8.toNat_ofNat']; omega
    have ih' := ih (fun j hj => h j (by simp [hj]))
    simp only [ieOctets, List.flatMap_cons, IE.encode, List.cons_append]
    rw [parseIes, hn]
    have hle : i.data.length ≤ (i.data ++ l.flatMap IE.encode).length := by simp
    rw [ite_eq_left hle]
    simp only [List.drop_left, List.take_left]
    simp only [ieOctets] at ih'
    rw [ih']
    rfl

/-- The elements of a user data header and the octets that follow it; an inconsistent
header is ignored as a whole (no element), the message still being skipped to. -/
@[req "REQ-23040-9.2.3.24-009"]
def decodeHeader : Decoder (List IE) := do
  let udhl ← Decoder.byte
  let body ← Decoder.take udhl.toNat
  return (parseIes body).getD []

theorem decodeHeader_encodeHeader {l : List IE} (h : headerWf l) (rest : Bytes) :
    decodeHeader (encodeHeader l ++ rest) = .ok (l, rest) := by
  have hn : (UInt8.ofNat (ieSize l)).toNat = ieSize l := by
    rw [UInt8.toNat_ofNat']; unfold headerWf at h; omega
  unfold decodeHeader encodeHeader
  rw [List.cons_append, Decoder.bind_ok (Decoder.byte_cons _ _), hn,
    Decoder.bind_ok (Decoder.take_append_of_length (length_ieOctets l) rest),
    parseIes_ieOctets (fun _ hi => data_length_lt h hi)]
  rfl

theorem length_encodeHeader (l : List IE) : (encodeHeader l).length = 1 + ieSize l := by
  simp [encodeHeader, length_ieOctets]; omega

/-! ## User data with a header -/

/-- Number of septets taken by a header of `n` octets, fill bits included. -/
def headerSeptets (n : Nat) : Nat := (8 * n + 6) / 7

/-- Number of fill bits after a header of `n` octets. -/
def fillBits (n : Nat) : Nat := 7 * headerSeptets n - 8 * n

/-- At most 6 fill bits put the text on the next septet boundary. -/
@[req "REQ-23040-9.2.3.24-014"]
theorem fillBits_boundary (n : Nat) : fillBits n < 7 ∧ (8 * n + fillBits n) % 7 = 0 := by
  unfold fillBits headerSeptets; omega

/-- The user data of a message: the three codings of the short message itself. -/
@[req "REQ-23040-9.2.3.24-013"]
inductive Text where
  | gsm7 (septets : List Septet)
  | data8 (octets : Bytes)
  | ucs2 (octets : Bytes)
  deriving DecidableEq, Repr

/-- GSM 7 bit user data with a header: the header octets, fill bits, then the text. The
TP-UDL counts the header septets and the text septets. -/
@[req "REQ-23040-9.2.3.24-003"]
def gsmWithHeader (ies : List IE) (text : List Septet) : Ud :=
  let h := encodeHeader ies
  let all := septetsOf (headerSeptets h.length) (leDecode h) ++ text
  ⟨all.length, packSeptets all⟩

/-- 8 bit or UCS2 user data with a header: the text starts on an octet boundary, with
no padding. TP-UDL counts the header and the text octets. -/
@[req "REQ-23040-9.2.3.24-016"]
def octetsWithHeader (ies : List IE) (text : Bytes) : Ud :=
  ⟨(encodeHeader ies ++ text).length, encodeHeader ies ++ text⟩

theorem septetsValue_append (a b : List Septet) :
    septetsValue (a ++ b) = septetsValue a + 128 ^ a.length * septetsValue b := by
  induction a with
  | nil => simp [septetsValue]
  | cons s a ih =>
    simp only [List.cons_append, septetsValue, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (128 ^ a.length) 128, Nat.mul_assoc]
    omega

@[simp] theorem length_septetsOf (n v : Nat) : (septetsOf n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [septetsOf, ih]

theorem septetsValue_septetsOf {n v : Nat} (h : v < 128 ^ n) :
    septetsValue (septetsOf n v) = v := by
  induction n generalizing v with
  | zero => simp at h; simp [septetsOf, septetsValue, h]
  | succ n ih =>
    rw [septetsOf, septetsValue, ih (by rw [Nat.pow_succ] at h; omega)]
    simp only []
    omega

theorem leEncode_leDecode (bs : Bytes) : leEncode bs.length (leDecode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := b.toNat_lt
    have h1 : (b.toNat + 256 * leDecode bs) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * leDecode bs) / 256 = leDecode bs := by omega
    simp only [List.length_cons, leDecode, leEncode, h1, h2, ih, UInt8.ofNat_toNat]

theorem take_leEncode {k m : Nat} (h : k ≤ m) (v : Nat) :
    (leEncode m v).take k = leEncode k (v % 256 ^ k) := by
  induction k generalizing m v with
  | zero => simp [leEncode]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have e1 : v % 256 ^ (k + 1) % 256 = v % 256 := by
        rw [Nat.pow_succ', Nat.mod_mul_right_mod]
      have e2 : v % 256 ^ (k + 1) / 256 = v / 256 % 256 ^ k := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      simp only [leEncode, List.take_succ_cons, ih (by omega : k ≤ m), e1, e2]

/-- The header octets are the leading octets of packed GSM 7 bit data, and the text
septets come back after them: nothing of the message is lost in the fill bits. -/
theorem gsmWithHeader_split (ies : List IE) (text : List Septet) :
    (gsmWithHeader ies text).data.take (encodeHeader ies).length = encodeHeader ies ∧
      (unpackSeptets (gsmWithHeader ies text).udl (gsmWithHeader ies text).data).drop
        (headerSeptets (encodeHeader ies).length) = text := by
  generalize hh : encodeHeader ies = h
  have hk : 8 * h.length ≤ 7 * headerSeptets h.length := by unfold headerSeptets; omega
  have hlt : leDecode h < 128 ^ headerSeptets h.length := by
    refine Nat.lt_of_lt_of_le (leDecode_lt h) ?_
    have e1 : 256 ^ h.length = 2 ^ (8 * h.length) := by rw [Nat.pow_mul]
    have e2 : 128 ^ headerSeptets h.length = 2 ^ (7 * headerSeptets h.length) := by
      rw [Nat.pow_mul]
    rw [e1, e2]
    exact Nat.pow_le_pow_right (by decide) hk
  constructor
  · simp only [gsmWithHeader, hh, packSeptets]
    rw [take_leEncode]
    · have hdvd : 256 ^ h.length ∣ 128 ^ headerSeptets h.length := by
        have e1 : 256 ^ h.length = 2 ^ (8 * h.length) := by rw [Nat.pow_mul]
        have e2 : 128 ^ headerSeptets h.length = 2 ^ (7 * headerSeptets h.length) := by
          rw [Nat.pow_mul]
        rw [e1, e2]
        exact Nat.pow_dvd_pow 2 hk
      rw [septetsValue_append, septetsValue_septetsOf hlt, length_septetsOf]
      have : (leDecode h + 128 ^ headerSeptets h.length * septetsValue text) % 256 ^ h.length
          = leDecode h := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_mul_right _ _)),
          Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (leDecode_lt h)]
      rw [this, leEncode_leDecode]
    · simp only [List.length_append, length_septetsOf, septetOctets]
      unfold headerSeptets
      omega
  · simp only [gsmWithHeader, hh, unpack_pack]
    exact List.drop_left' (length_septetsOf _ _)

/-- The header decodes from GSM 7 bit user data. -/
theorem decodeHeader_gsm {ies : List IE} (h : headerWf ies) (text : List Septet) :
    ∃ rest, decodeHeader (gsmWithHeader ies text).data = .ok (ies, rest) := by
  have hs := (gsmWithHeader_split ies text).1
  refine ⟨(gsmWithHeader ies text).data.drop (encodeHeader ies).length, ?_⟩
  have e := decodeHeader_encodeHeader h
    ((gsmWithHeader ies text).data.drop (encodeHeader ies).length)
  have e' : encodeHeader ies ++ (gsmWithHeader ies text).data.drop (encodeHeader ies).length
      = (gsmWithHeader ies text).data := by
    conv => lhs; lhs; rw [← hs]
    exact List.take_append_drop _ _
  rwa [e'] at e

/-- The header and the text of 8 bit or UCS2 user data come back unchanged. -/
theorem decodeHeader_octets {ies : List IE} (h : headerWf ies) (text : Bytes) :
    decodeHeader (octetsWithHeader ies text).data = .ok (ies, text) :=
  decodeHeader_encodeHeader h text

/-- The user data is either the message alone or a header followed by it, according to
TP-UDHI. A receiver that does not handle headers skips it by its length octet. -/
@[req "REQ-23040-9.2.3.24-001" "REQ-23040-9.2.3.24-017"]
def splitUd (udhi : Bool) (data : Bytes) : List IE × Bytes :=
  if udhi then
    match decodeHeader data with
    | .ok (ies, rest) => (ies, rest)
    | .error _ => ([], data)
  else ([], data)

/-- A mobile may begin the message itself with a carriage return (`0x0D` of the default
alphabet) so that a mobile ignoring the header overwrites it on the display. -/
@[req "REQ-23040-9.2.3.24-015"]
def crFirst (add : Bool) (text : List Septet) : List Septet :=
  if add then ⟨0x0D, by decide⟩ :: text else text

/-! ## The information element identifiers -/

/-- Classification of an element. -/
inductive Classification where
  | smsControl
  | emsControl
  | emsContent
  deriving DecidableEq, Repr

/-- The table of identifiers: classification and repeatability, `none` for reserved
identifiers and for the ones whose repeatability is defined elsewhere. -/
@[req "REQ-23040-9.2.3.24-011"]
def ieiInfo (iei : UInt8) : Option (Classification × Option Bool) :=
  match iei.toNat with
  | 0x00 => some (.smsControl, some false)
  | 0x01 => some (.smsControl, some true)
  | 0x04 => some (.smsControl, some false)
  | 0x05 => some (.smsControl, some false)
  | 0x06 => some (.smsControl, some false)
  | 0x07 => some (.smsControl, some true)
  | 0x08 => some (.smsControl, some false)
  | 0x09 => some (.smsControl, none)
  | 0x0A => some (.emsControl, some true)
  | 0x0B => some (.emsContent, some true)
  | 0x0C => some (.emsContent, some true)
  | 0x0D => some (.emsContent, some true)
  | 0x0E => some (.emsContent, some true)
  | 0x0F => some (.emsContent, some true)
  | 0x10 => some (.emsContent, some true)
  | 0x11 => some (.emsContent, some true)
  | 0x12 => some (.emsContent, some true)
  | 0x13 => some (.emsControl, some true)
  | 0x14 => some (.emsContent, some true)
  | 0x15 => some (.emsControl, some true)
  | 0x16 => some (.emsControl, some false)
  | 0x17 => some (.emsControl, some true)
  | 0x18 => some (.emsContent, some true)
  | 0x19 => some (.emsContent, some true)
  | 0x1A => some (.emsControl, some false)
  | 0x20 => some (.smsControl, some false)
  | 0x21 => some (.smsControl, some true)
  | 0x22 => some (.smsControl, some false)
  | 0x23 => some (.smsControl, some false)
  | 0x24 => some (.smsControl, some false)
  | 0x25 => some (.smsControl, some false)
  | 0x26 => some (.smsControl, some true)
  | n =>
    if 0x70 ≤ n ∧ n ≤ 0x7F then some (.smsControl, none)
    else if 0x80 ≤ n ∧ n ≤ 0x9F then some (.smsControl, none)
    else if 0xC0 ≤ n ∧ n ≤ 0xDF then some (.smsControl, none)
    else none

/-- Whether a receiver knows the identifier at all. -/
def ieiDefined (iei : UInt8) : Bool := (ieiInfo iei).isSome

/-- The elements a receiver uses: reserved or unsupported identifiers are skipped,
using the length of each element to reach the next one. -/
@[req "REQ-23040-9.2.3.24-012"]
def supported (handles : UInt8 → Bool) (l : List IE) : List IE :=
  l.filter fun i => ieiDefined i.iei && handles i.iei

/-- The group of a non-repeatable element: the elements with the same meaning, so that
the 8 bit and 16 bit forms of the ports or of the concatenation exclude each other. -/
def group (iei : UInt8) : Option Nat :=
  match ieiInfo iei with
  | some (_, some false) =>
    some (if iei == 0x04 || iei == 0x05 then 0x100
      else if iei == 0x00 || iei == 0x08 then 0x101 else iei.toNat)
  | _ => none

/-- Whether a later element of the list replaces `i`. -/
def replaced (i : IE) (later : List IE) : Bool :=
  match group i.iei with
  | some g => later.any fun j => group j.iei == some g
  | none => false

/-- The elements to use: of elements that may not be repeated or exclude each other,
only the last occurrence. -/
@[req "REQ-23040-9.2.3.24-007" "REQ-23040-9.2.3.24-008"]
def effective : List IE → List IE
  | [] => []
  | i :: l => if replaced i l then effective l else i :: effective l

theorem effective_sublist (l : List IE) : List.Sublist (effective l) l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons i l ih =>
    unfold effective
    split
    · exact List.Sublist.cons _ ih
    · exact List.Sublist.cons_cons _ ih

/-- At most one element of each exclusive group remains. -/
theorem effective_group_unique (g : Nat) (l : List IE) :
    ((effective l).filter fun i => group i.iei == some g).length ≤ 1 := by
  induction l with
  | nil => simp [effective]
  | cons i l ih =>
    unfold effective
    split
    · exact ih
    · rename_i hr
      by_cases hg : group i.iei == some g
      · have hg' : group i.iei = some g := by simpa using hg
        have : (effective l).filter (fun i => group i.iei == some g) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj
          have hj' := (effective_sublist l).subset hj
          unfold replaced at hr
          rw [hg'] at hr
          simp only [List.any_eq_true, not_exists, not_and] at hr
          exact hr j hj'
        simp [hg, this]
      · simp [hg, ih]

/-- The last element of a group is always kept. -/
theorem effective_keeps_last (l : List IE) (i : IE) : i ∈ effective (l ++ [i]) := by
  induction l with
  | nil =>
    have h : replaced i [] = false := by unfold replaced; cases group i.iei <;> rfl
    simp [effective, h]
  | cons j l ih =>
    simp only [List.cons_append, effective]
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

end FiveGLean.TS23040
