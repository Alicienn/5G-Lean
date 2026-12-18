/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1B
import FiveGLean.TS24501.IE.Mm1D

/-!
# TS 24.501 clause 9.11.3 (part F): CAG information list, CIoT small data container,
# Ciphering key data

* 9.11.3.18A CAG information list
* 9.11.3.18B CIoT small data container
* 9.11.3.18C Ciphering key data
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## CAG information list (9.11.3.18A) -/

/-- One entry: the PLMN, the CAG-only indication (bit 1 of octet q+4) and the allowed CAG-IDs
(32 bits each). Bit 2 of that octet may be set to 1 in the USIM (note 3) and is not modelled;
bits 8 to 2 are spare. -/
structure CagEntry where
  plmn : Plmn
  cagOnly : Bool
  cagIds : List (Fin (2 ^ 32))
  deriving Repr, DecidableEq

namespace CagEntry

/-- At most 62 CAG-IDs, so that the length of entry contents (4 + 4m) fits one octet. -/
def wf (e : CagEntry) : Prop := e.plmn.wf ∧ e.cagIds.length ≤ 62

/-- Entry contents without the length octet. -/
def content (e : CagEntry) : Bytes :=
  e.plmn.encode ++ octet (b2n e.cagOnly) :: e.cagIds.flatMap fun i => beEncode 4 i.val

/-- "Length of entry contents" followed by the contents; the length is 4 if there is no allowed
CAG-ID for the PLMN (note 2). -/
def encode (e : CagEntry) : Bytes := lv e.content

def decIds : Bytes → List (Fin (2 ^ 32))
  | a :: b :: c :: d :: r => MobileIdentity.decTmsi [a, b, c, d] :: decIds r
  | _ => []

theorem decIds_encode (ids : List (Fin (2 ^ 32))) :
    decIds (ids.flatMap fun i => beEncode 4 i.val) = ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨a, b, c, d, h⟩ : ∃ a b c d, beEncode 4 i.val = [a, b, c, d] := ⟨_, _, _, _, rfl⟩
    have h2 := MobileIdentity.decTmsi_encode i
    rw [h] at h2
    simp [h, decIds, h2, ih]

def decodeContent : Bytes → Option CagEntry
  | a :: b :: c :: o :: rest =>
    if rest.length % 4 = 0 then
      some ⟨Plmn.ofOctets a b c, bit o 1, decIds rest⟩
    else none
  | _ => none

theorem flatMap_be4_length (ids : List (Fin (2 ^ 32))) :
    (ids.flatMap fun i => beEncode 4 i.val).length = 4 * ids.length := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp [ih]; omega

theorem length_content (e : CagEntry) : e.content.length = 4 + 4 * e.cagIds.length := by
  simp only [content, Plmn.encode, List.length_append, List.length_cons, List.length_nil,
    flatMap_be4_length]
  omega

theorem decodeContent_content (e : CagEntry) : decodeContent e.content = some e := by
  obtain ⟨p, f, ids⟩ := e
  have hb : bit (octet (b2n f)) 1 = f := by
    have := b2n_le f
    apply bit_of_field
    rw [field_octet (by omega)]; simp; omega
  have hm : (ids.flatMap fun i => beEncode 4 i.val).length % 4 = 0 := by
    rw [flatMap_be4_length]; omega
  simp only [content, Plmn.encode, List.cons_append, List.nil_append, decodeContent]
  simp only [hm, ↓reduceIte, hb, decIds_encode]
  simp [Plmn.ofOctets]

theorem decode_encode (e : CagEntry) (h : e.wf) (r : Bytes) :
    (takeLv (e.encode ++ r)).bind (fun (c, r') => (decodeContent c).map (·, r')) = some (e, r) := by
  have hl : e.content.length < 256 := by
    have := length_content e
    have := h.2
    omega
  simp [encode, takeLv_lv hl, decodeContent_content]

end CagEntry

/-- The CAG information list: entries (empty when no subscription data for the list exists,
note 1: the length of the contents is then 0). -/
structure CagInformationList where
  entries : List CagEntry
  deriving Repr, DecidableEq

namespace CagInformationList

/-- Note 4: "For a given PLMN ID, there shall be up to one Entry containing the MCC value and
the MNC value of the PLMN ID." -/
def wf (l : CagInformationList) : Prop :=
  (∀ e ∈ l.entries, e.wf) ∧ (l.entries.map (·.plmn)).Nodup

def encode (l : CagInformationList) : Bytes := l.entries.flatMap CagEntry.encode

def decodeEntries : Nat → Bytes → Option (List CagEntry)
  | _, [] => some []
  | 0, _ => none
  | n + 1, bs =>
    match takeLv bs with
    | none => none
    | some (c, r) =>
      match CagEntry.decodeContent c with
      | none => none
      | some e => (decodeEntries n r).map (e :: ·)

def decode (bs : Bytes) : Option CagInformationList := (decodeEntries bs.length bs).map (⟨·⟩)

theorem decodeEntries_encode (es : List CagEntry) (hw : ∀ e ∈ es, e.wf) :
    ∀ n, es.length ≤ n → decodeEntries n (es.flatMap CagEntry.encode) = some es := by
  induction es with
  | nil => intro n _; simp [decodeEntries]
  | cons e es ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : e.wf := hw e (by simp)
    have h2 : ∀ x ∈ es, x.wf := fun x hx => hw x (by simp [hx])
    have hl : e.content.length < 256 := by
      have := CagEntry.length_content e
      have := h1.2
      omega
    have hne : e.encode ++ es.flatMap CagEntry.encode ≠ [] := by simp [CagEntry.encode, lv]
    simp only [List.flatMap_cons]
    cases hh : e.encode ++ es.flatMap CagEntry.encode with
    | nil => exact absurd hh hne
    | cons a b =>
      rw [← hh, decodeEntries]
      · simp [CagEntry.encode, takeLv_lv hl, CagEntry.decodeContent_content,
          ih h2 m (by simp at hn; omega)]
      · exact hne

theorem length_le_encode (es : List CagEntry) :
    es.length ≤ (es.flatMap CagEntry.encode).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : 0 < e.encode.length := by simp [CagEntry.encode, lv]
    omega

theorem decode_encode (l : CagInformationList) (h : l.wf) : decode l.encode = some l := by
  simp only [decode, encode]
  rw [decodeEntries_encode l.entries h.1 _ (length_le_encode l.entries)]
  rfl

end CagInformationList

-- One entry: PLMN 001/01, CAG only, one CAG-ID 0x00000001:
-- length 8, PLMN 00 F1 10, octet q+4 = 0000 0001, CAG-ID 00 00 00 01.
#guard (CagInformationList.encode ⟨[⟨⟨0, 0, 1, 0, 1, 15⟩, true, [1]⟩]⟩) =
  [8, 0x00, 0xF1, 0x10, 0x01, 0, 0, 0, 1]
-- No allowed CAG-ID for the PLMN: the length of the entry contents is 4 (note 2).
#guard (CagInformationList.encode ⟨[⟨⟨0, 0, 1, 0, 1, 15⟩, false, []⟩]⟩) = [4, 0x00, 0xF1, 0x10, 0x00]
#guard (CagInformationList.decode [8, 0x00, 0xF1, 0x10, 0x01, 0, 0, 0, 1]) =
  some ⟨[⟨⟨0, 0, 1, 0, 1, 15⟩, true, [1]⟩]⟩
-- Empty contents: no subscription data (note 1).
#guard (CagInformationList.decode []) = some ⟨[]⟩
#guard (CagInformationList.decode [5, 0, 0, 0, 0, 0]).isNone

/-! ## CIoT small data container (9.11.3.18B) -/

/-- Value part of the CIoT small data container. The data type is in bits 8 to 6 of octet 3
(000 control plane user data, 001 SMS, 010 location services message container); the other
values are spare. -/
inductive CiotSmallDataContainer where
  /-- Control plane user data: DDX (bits 5-4) and PDU session identity (bits 3-1, 0 meaning
  none assigned). The figure and the table disagree on the bit positions (see the report);
  the figure is followed. -/
  | userData (ddx : Fin 4) (pduSessionId : Fin 8) (data : Bytes)
  | sms (data : Bytes)
  /-- Location services message container: DDX, additional information (routing
  information from the upper layer location service application), message payload. -/
  | lcs (ddx : Fin 4) (additional : Bytes) (data : Bytes)
  deriving Repr, DecidableEq

namespace CiotSmallDataContainer

/-- The IE is 4 to 257 octets: the value part has 2 to 255 octets. -/
def wf (c : CiotSmallDataContainer) : Prop :=
  (match c with
   | .userData _ _ _ => True
   | .sms _ => True
   | .lcs _ a _ => a.length < 256)

/-- "When the Data type is "SMS", Bits 1 to 5 of octet 3 are spare and shall be coded as zero."
"Bits 3 to 1 of octet 3 are spare and shall be encoded as zero" (location services message
container). -/
@[req "REQ-24501-9.11.3.18B-002" "REQ-24501-9.11.3.18B-003"]
def encode : CiotSmallDataContainer → Bytes
  | userData ddx psi d => octet (0 * 32 + ddx.val * 8 + psi.val) :: d
  | sms d => octet (1 * 32) :: d
  | lcs ddx a d => octet (2 * 32 + ddx.val * 8) :: (lv a ++ d)

/-- "All other values [of the data type] are spare. If received they shall be ignored."
(`none`: the container is ignored.) -/
@[req "REQ-24501-9.11.3.18B-001"]
def decode : Bytes → Option CiotSmallDataContainer
  | [] => none
  | o :: r =>
    match field o 6 3 with
    | 0 => some (userData ⟨field o 4 2, by simpa using field_lt o 4 2⟩
        ⟨field o 1 3, by simpa using field_lt o 1 3⟩ r)
    | 1 => some (sms r)
    | 2 =>
      match takeLv r with
      | some (a, d) => some (lcs ⟨field o 4 2, by simpa using field_lt o 4 2⟩ a d)
      | none => none
    | _ => none

theorem decode_encode (c : CiotSmallDataContainer) (h : c.wf) : decode c.encode = some c := by
  cases c with
  | userData ddx psi d =>
    have h1 := ddx.isLt; have h2 := psi.isLt
    have hv : 0 * 32 + ddx.val * 8 + psi.val < 256 := by omega
    have e1 : field (octet (0 * 32 + ddx.val * 8 + psi.val)) 6 3 = 0 := by
      rw [field_octet hv]; simp; omega
    have e2 : field (octet (0 * 32 + ddx.val * 8 + psi.val)) 4 2 = ddx.val := by
      rw [field_octet hv]; simp; omega
    have e3 : field (octet (0 * 32 + ddx.val * 8 + psi.val)) 1 3 = psi.val := by
      rw [field_octet hv]; simp <;> omega
    simp only [encode, decode, e1, e2, e3]
    all_goals rfl
  | sms d =>
    simp [encode, decode, field_octet]
  | lcs ddx a d =>
    have h1 := ddx.isLt
    have hv : 2 * 32 + ddx.val * 8 < 256 := by omega
    have e1 : field (octet (2 * 32 + ddx.val * 8)) 6 3 = 2 := by
      rw [field_octet hv]; simp; omega
    have e2 : field (octet (2 * 32 + ddx.val * 8)) 4 2 = ddx.val := by
      rw [field_octet hv]; simp; omega
    simp only [encode, decode, e1, e2, takeLv_lv h]
    all_goals rfl

end CiotSmallDataContainer

-- Control plane user data, DDX = 01, PDU session identity 5: octet 3 = 000 01 101.
#guard CiotSmallDataContainer.encode (.userData 1 5 [0xAA]) = [0x0D, 0xAA]
-- SMS: octet 3 = 001 00000.
#guard CiotSmallDataContainer.encode (.sms [0x01, 0x02]) = [0x20, 0x01, 0x02]
-- Location services message container, DDX = 10, no additional information: 010 10 000, length 0.
#guard CiotSmallDataContainer.encode (.lcs 2 [] [0x07]) = [0x50, 0x00, 0x07]
#guard CiotSmallDataContainer.decode [0x50, 0x00, 0x07] = some (.lcs 2 [] [0x07])
-- Spare data types are ignored.
#guard CiotSmallDataContainer.decode [0x60, 0x01] = none

end FiveGLean.TS24501.IE.Mm1
