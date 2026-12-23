/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Elements

/-!
# TS 23.040: segmentation and reassembly of concatenated short messages
(clauses 9.2.3.24.1 and 9.2.3.24.8)

A message is a list of characters that must not be cut: a septet or an escape pair of the
GSM 7 bit default alphabet, an octet of 8 bit data, or a UCS2 character. The sender
splits it greedily into segments, and the receiver rebuilds it from the segments in any
order, with duplicates and with segments of other messages in between.
-/

namespace FiveGLean.TS23040

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Splitting without cutting a character -/

section Split

variable {α : Type} (size : α → Nat)

/-- The longest prefix of `l` whose sizes add up to at most `c`, and the rest. -/
def takeFit : Nat → List α → List α × List α
  | _, [] => ([], [])
  | c, a :: l =>
    if size a ≤ c then (a :: (takeFit (c - size a) l).1, (takeFit (c - size a) l).2)
    else ([], a :: l)

theorem takeFit_append (c : Nat) (l : List α) :
    (takeFit size c l).1 ++ (takeFit size c l).2 = l := by
  induction l generalizing c with
  | nil => simp [takeFit]
  | cons a l ih =>
    unfold takeFit
    split
    · simp [ih]
    · simp

theorem takeFit_sum (c : Nat) (l : List α) : ((takeFit size c l).1.map size).sum ≤ c := by
  induction l generalizing c with
  | nil => simp [takeFit]
  | cons a l ih =>
    unfold takeFit
    split
    · have := ih (c - size a)
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp

theorem takeFit_length (c : Nat) (l : List α) : (takeFit size c l).2.length ≤ l.length := by
  have := congrArg List.length (takeFit_append size c l)
  rw [List.length_append] at this
  omega

/-- Greedy segmentation: each segment starts with the next character and takes as many
further characters as fit in `cap`. A character is never cut, so an escape sequence or a
UCS2 character is never split in the middle. -/
@[req "REQ-23040-9.2.3.24.1-001" "REQ-23040-9.2.3.24.8-001"]
def split (cap : Nat) : List α → List (List α)
  | [] => []
  | a :: l =>
    (a :: (takeFit size (cap - size a) l).1) :: split cap (takeFit size (cap - size a) l).2
  termination_by l => l.length
  decreasing_by
    have := takeFit_length size (cap - size a) l
    simp only [List.length_cons]
    omega

/-- Nothing is lost or reordered by segmentation. -/
theorem flatten_split (cap : Nat) (l : List α) : (split size cap l).flatten = l := by
  induction l using split.induct size cap with
  | case1 => simp [split]
  | case2 a l ih =>
    rw [split, List.flatten_cons, ih, List.cons_append, takeFit_append]

/-- Every segment fits, provided that every character does. -/
theorem sum_le_of_mem_split (cap : Nat) (l : List α) (h : ∀ a ∈ l, size a ≤ cap) :
    ∀ s ∈ split size cap l, (s.map size).sum ≤ cap := by
  induction l using split.induct size cap with
  | case1 => simp [split]
  | case2 a l ih =>
    intro s hs
    rw [split, List.mem_cons] at hs
    rcases hs with rfl | hs
    · have h1 := h a (List.mem_cons_self ..)
      have h2 := takeFit_sum size (cap - size a) l
      simp only [List.map_cons, List.sum_cons]
      omega
    · refine ih (fun b hb => h b (List.mem_cons_of_mem _ ?_)) s hs
      have := takeFit_append size (cap - size a) l
      exact this ▸ List.mem_append_right _ hb

theorem split_ne_nil (cap : Nat) {l : List α} (h : l ≠ []) : split size cap l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp [split]

end Split

/-! ## Capacities -/

/-- Number of characters of one segment (septets, octets or UCS2 characters) after a user
data header of `h` octets, the UDHL octet included: with an odd UCS2 header the TP-UD
field is at most 139 octets, and compressed data take the 8 bit capacity (134 or 133
octets for concatenated messages). -/
@[req "REQ-23040-9.2.3.24.1-002" "REQ-23040-9.2.3.24.1-003" "REQ-23040-9.2.3.24.8-002"
  "REQ-23040-9.2.3.24.8-003"]
def capacity : Alphabet → Nat → Nat
  | .gsm7, h => 160 - headerSeptets h
  | .data8, h => 140 - h
  | .ucs2, h => (140 - h) / 2

/-- Header octets of a concatenated segment, UDHL included. -/
def concatHeaderLength (wide : Bool) : Nat := if wide then 7 else 6

theorem capacity_single :
    capacity .gsm7 0 = 160 ∧ capacity .data8 0 = 140 ∧ capacity .ucs2 0 = 70 := by decide

theorem capacity_concat8 :
    capacity .gsm7 (concatHeaderLength false) = 153
      ∧ capacity .data8 (concatHeaderLength false) = 134
      ∧ capacity .ucs2 (concatHeaderLength false) = 67 := by decide

theorem capacity_concat16 :
    capacity .gsm7 (concatHeaderLength true) = 152
      ∧ capacity .data8 (concatHeaderLength true) = 133
      ∧ capacity .ucs2 (concatHeaderLength true) = 66 := by decide

/-- The largest messages of 255 segments. -/
theorem capacity_total :
    255 * capacity .gsm7 (concatHeaderLength false) = 39015
      ∧ 255 * capacity .data8 (concatHeaderLength false) = 34170
      ∧ 255 * capacity .ucs2 (concatHeaderLength false) = 17085 := by decide

/-- The UCS2 text of a segment ends at octet 140, or at octet 139 after an odd header. -/
theorem capacity_ucs2_end {h : Nat} (hh : h ≤ 140) :
    h + 2 * capacity .ucs2 h = if h % 2 = 1 then 139 else 140 := by
  simp only [capacity]
  split <;> omega

/-- A compressed message of more than 140 octets, headers included, is concatenated. -/
@[req "REQ-23040-3.9-005"]
def needsConcatenation (headerOctets compressedOctets : Nat) : Bool :=
  140 < headerOctets + compressedOctets

/-! ## Numbering the segments -/

section Number

variable {α : Type}

/-- Adds the concatenation data to the segments of one message: the reference number and
the total are the same in all of them, and the sequence numbers run from 1. -/
@[req "REQ-23040-9.2.3.24.1-009" "REQ-23040-9.2.3.24.1-011" "REQ-23040-9.2.3.24.1-014"
  "REQ-23040-9.2.3.24.1-016"]
def number (wide : Bool) (ref : Nat) (parts : List (List α)) : List (ConcatInfo × List α) :=
  parts.zipIdx.map fun p =>
    (⟨wide, ref, UInt8.ofNat parts.length, UInt8.ofNat (p.2 + 1)⟩, p.1)

theorem mem_number {wide : Bool} {ref : Nat} {parts : List (List α)}
    {x : ConcatInfo × List α} :
    x ∈ number wide ref parts ↔ ∃ i, ∃ h : i < parts.length,
      x = (⟨wide, ref, UInt8.ofNat parts.length, UInt8.ofNat (i + 1)⟩, parts[i]) := by
  simp only [number, List.mem_map, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨s, i, hs, rfl⟩
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hs
    exact ⟨i, hi, by rw [he]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨parts[i], i, List.getElem?_eq_getElem hi, rfl⟩

/-- Constant reference and total, sequence number from 1 to the total: every element is
valid, and the sequence numbers are `1, 2, …, n` in the order of the segments. -/
@[req "REQ-23040-9.2.3.24.8-009" "REQ-23040-9.2.3.24.8-011" "REQ-23040-9.2.3.24.8-014"
  "REQ-23040-9.2.3.24.8-016"]
theorem number_fields {wide : Bool} {ref : Nat} {parts : List (List α)}
    (hn : parts.length ≤ 255) :
    (∀ x ∈ number wide ref parts, x.1.wide = wide ∧ x.1.ref = ref
        ∧ x.1.total.toNat = parts.length ∧ x.1.valid = true)
      ∧ (number wide ref parts).map (fun x => x.1.seq.toNat) = List.range' 1 parts.length := by
  have byte : ∀ n, n ≤ 255 → (UInt8.ofNat n).toNat = n := by
    intro n h; rw [UInt8.toNat_ofNat']; omega
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_number.mp hx
    refine ⟨rfl, rfl, byte _ hn, ?_⟩
    simp only [ConcatInfo.valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    have h1 := byte _ hn
    have h2 := byte (i + 1) (by omega)
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · rw [e] at h1; simp at h1; omega
    · rw [e] at h2; simp at h2
    · rw [UInt8.le_iff_toNat_le, h1, h2]; omega
  · apply List.ext_getElem
    · simp [number]
    · intro i h1 h2
      have hi : i < parts.length := by simpa [number] using h1
      simp [number, Nat.add_comm]
      omega

theorem number_payload (wide : Bool) (ref : Nat) (parts : List (List α)) :
    (number wide ref parts).map (·.2) = parts := by
  apply List.ext_getElem
  · simp [number]
  · intro i h1 h2
    simp [number]

/-! ## Reassembly -/

/-- Rebuilds a message from the segments received for one reference number: the total is
read from any of them, and the segments are taken in sequence order. `none` while one is
missing. -/
def reassemble (received : List (ConcatInfo × List α)) : Option (List α) :=
  match received.head? with
  | none => none
  | some r =>
    ((List.range r.1.total.toNat).mapM fun i =>
      (received.find? fun x => x.1.seq.toNat == i + 1).map (·.2)).map List.flatten

theorem mapM_eq_map {β γ : Type} {l : List β} {f : β → Option γ} {g : β → γ}
    (h : ∀ x ∈ l, f x = some (g x)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.mapM_cons, h a (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rfl

/-- **Reassembly.** Whatever the order of arrival and however often a segment is
repeated, a receiver holding all the segments of a message rebuilds it. -/
theorem reassemble_number {wide : Bool} {ref : Nat} {parts : List (List α)}
    (hn : parts.length ≤ 255) (h0 : parts ≠ []) {received : List (ConcatInfo × List α)}
    (h1 : ∀ x ∈ received, x ∈ number wide ref parts)
    (h2 : ∀ x ∈ number wide ref parts, x ∈ received) :
    reassemble received = some parts.flatten := by
  have byte : ∀ n, n ≤ 255 → (UInt8.ofNat n).toNat = n := by
    intro n h; rw [UInt8.toNat_ofNat']; omega
  have hl : 0 < parts.length := List.length_pos_iff.mpr h0
  have hfirst := h2 _ (mem_number.mpr ⟨0, hl, rfl⟩)
  obtain ⟨r, hr⟩ : ∃ r, received.head? = some r := by
    cases received with
    | nil => simp at hfirst
    | cons r _ => exact ⟨r, rfl⟩
  have ht : r.1.total.toNat = parts.length :=
    ((number_fields hn).1 r (h1 r (List.mem_of_head? hr))).2.2.1
  have hm : (List.range parts.length).mapM
      (fun i => (received.find? fun x => x.1.seq.toNat == i + 1).map (·.2))
      = some ((List.range parts.length).map fun i => parts[i]?.getD []) := by
    refine mapM_eq_map fun i hi => ?_
    have hi : i < parts.length := List.mem_range.mp hi
    have hmem := h2 _ ((mem_number (wide := wide) (ref := ref)).mpr ⟨i, hi, rfl⟩)
    cases hf : received.find? fun x => x.1.seq.toNat == i + 1 with
    | none =>
      refine (List.find?_eq_none.mp hf _ hmem ?_).elim
      exact beq_iff_eq.mpr (byte (i + 1) (by omega))
    | some y =>
      have hseq := List.find?_some hf
      obtain ⟨j, hj, rfl⟩ := mem_number.mp (h1 y (List.mem_of_find?_eq_some hf))
      simp only [byte (j + 1) (by omega), beq_iff_eq] at hseq
      have : j = i := by omega
      subst this
      simp [hi]
  have hp : ((List.range parts.length).map fun i => parts[i]?.getD []) = parts := by
    apply List.ext_getElem
    · simp
    · intro i h3 h4
      simp [h4]
  simp only [reassemble, hr, ht, hm, hp, Option.map_some]

end Number

/-! ## Segments received from one originator -/

/-- A received segment. The service centre address is not part of what identifies a
message: segments may arrive through different service centres. -/
structure Received (α : Type) where
  originator : Address
  info : ConcatInfo
  payload : List α

/-- The segments of one message among everything received: same originator, same form
and value of the reference number. -/
@[req "REQ-23040-9.2.3.24.1-004" "REQ-23040-9.2.3.24.8-004"]
def select {α : Type} (originator : Address) (wide : Bool) (ref : Nat)
    (received : List (Received α)) : List (ConcatInfo × List α) :=
  (received.filter fun x =>
    x.originator == originator && x.info.wide == wide && x.info.ref == ref).map
    fun x => (x.info, x.payload)

/-! ## Segmentation of a message -/

/-- The segments of a message, at most 255 of them. -/
def segments {α : Type} (size : α → Nat) (cap : Nat) (wide : Bool) (ref : Nat)
    (message : List α) : Option (List (ConcatInfo × List α)) :=
  if (split size cap message).length ≤ 255 then
    some (number wide ref (split size cap message))
  else none

/-- **Segmentation and reassembly.** For every message cut into at most 255 segments,
the receiver rebuilds exactly the message from the segments in any order and with any
repetitions. -/
theorem reassemble_segments {α : Type} {size : α → Nat} {cap : Nat} {wide : Bool}
    {ref : Nat} {message : List α} {segs received : List (ConcatInfo × List α)}
    (hs : segments size cap wide ref message = some segs) (h0 : message ≠ [])
    (h1 : ∀ x ∈ received, x ∈ segs) (h2 : ∀ x ∈ segs, x ∈ received) :
    reassemble received = some message := by
  unfold segments at hs
  split at hs
  · rename_i hn
    cases hs
    rw [reassemble_number hn (split_ne_nil size cap h0) h1 h2, flatten_split]
  · cases hs

/-! ## Characters of the three codings -/

/-- A character of the GSM 7 bit default alphabet: one septet, or an escape to the
extension table. -/
inductive GsmChar where
  | basic (s : Septet)
  | escaped (s : Septet)
  deriving DecidableEq, Repr

/-- The escape septet `0x1B`. -/
def escapeSeptet : Septet := ⟨0x1B, by decide⟩

def GsmChar.septets : GsmChar → List Septet
  | .basic s => [s]
  | .escaped s => [escapeSeptet, s]

/-- With the extension table in use, the message has fewer characters than the septets
that TP-UDL counts. -/
@[req "REQ-23040-9.2.3.16-001"]
theorem length_le_septets (l : List GsmChar) : l.length ≤ (l.flatMap GsmChar.septets).length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have : 1 ≤ c.septets.length := by cases c <;> simp [GsmChar.septets]
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- A UCS2 character: two octets, most significant first. -/
def ucs2Octets (c : UInt8 × UInt8) : Bytes := [c.1, c.2]

/-! ## The user data of the segments -/

/-- The user data of a segment of 8 bit data or UCS2 text. -/
def octetSegment (s : ConcatInfo × Bytes) : Ud := octetsWithHeader [s.1.toIE] s.2

/-- The user data of a segment of GSM 7 bit text. -/
def gsmSegment (s : ConcatInfo × List Septet) : Ud := gsmWithHeader [s.1.toIE] s.2

theorem ofHeader_single {c : ConcatInfo} (h : c.wf) (hv : c.valid = true) :
    ConcatInfo.ofHeader [c.toIE] = some c := by
  have hr : replaced c.toIE [] = false := by
    unfold replaced; cases group c.toIE.iei <;> rfl
  simp [ConcatInfo.ofHeader, effective, hr, ConcatInfo.ofIE_toIE h hv]

theorem size_toIE (c : ConcatInfo) : c.toIE.size + 1 = concatHeaderLength c.wide := by
  unfold ConcatInfo.toIE concatHeaderLength
  split <;> simp [IE.size, intEncode, beEncode]

theorem headerWf_toIE (c : ConcatInfo) : headerWf [c.toIE] := by
  have := size_toIE c
  unfold headerWf ieSize
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  unfold concatHeaderLength at this
  split at this <;> omega

theorem length_encodeHeader_toIE (c : ConcatInfo) :
    (encodeHeader [c.toIE]).length = concatHeaderLength c.wide := by
  have := size_toIE c
  rw [length_encodeHeader]
  simp only [ieSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- What a receiver reads in the user data of 8 bit or UCS2 segments. -/
def openOctetSegment (u : Ud) : Option (ConcatInfo × Bytes) :=
  match decodeHeader u.data with
  | .ok (ies, text) => (ConcatInfo.ofHeader ies).map (·, text)
  | .error _ => none

/-- What a receiver reads in the user data of GSM 7 bit segments. -/
def openGsmSegment (u : Ud) : Option (ConcatInfo × List Septet) :=
  match decodeHeader u.data with
  | .ok (ies, _) =>
    (ConcatInfo.ofHeader ies).map
      (·, (unpackSeptets u.udl u.data).drop (headerSeptets (encodeHeader ies).length))
  | .error _ => none

theorem openOctetSegment_octetSegment {s : ConcatInfo × Bytes} (h : s.1.wf)
    (hv : s.1.valid = true) : openOctetSegment (octetSegment s) = some s := by
  simp only [openOctetSegment, octetSegment, decodeHeader_octets (headerWf_toIE s.1),
    ofHeader_single h hv, Option.map_some]

theorem openGsmSegment_gsmSegment {s : ConcatInfo × List Septet} (h : s.1.wf)
    (hv : s.1.valid = true) : openGsmSegment (gsmSegment s) = some s := by
  obtain ⟨rest, e⟩ := decodeHeader_gsm (headerWf_toIE s.1) s.2
  simp only [openGsmSegment, gsmSegment, e, ofHeader_single h hv, Option.map_some,
    (gsmWithHeader_split [s.1.toIE] s.2).2]

/-- A segment of 8 bit or UCS2 text within capacity fits in the TP-User-Data field, and
TP-UDL counts its header and text octets. -/
theorem octetSegment_length (s : ConcatInfo × Bytes)
    (h : s.2.length ≤ 140 - concatHeaderLength s.1.wide) :
    (octetSegment s).data.length ≤ 140 ∧ (octetSegment s).udl = (octetSegment s).data.length := by
  refine ⟨?_, rfl⟩
  have h6 : concatHeaderLength s.1.wide ≤ 140 := by
    unfold concatHeaderLength; split <;> omega
  simp only [octetSegment, octetsWithHeader, List.length_append, length_encodeHeader_toIE]
  omega

/-- A GSM 7 bit segment within capacity has at most 160 septets. -/
theorem gsmSegment_udl (s : ConcatInfo × List Septet)
    (h : s.2.length ≤ capacity .gsm7 (concatHeaderLength s.1.wide)) :
    (gsmSegment s).udl ≤ 160 := by
  have h7 : headerSeptets (concatHeaderLength s.1.wide) ≤ 160 := by
    unfold headerSeptets concatHeaderLength; split <;> omega
  simp only [capacity] at h
  simp only [gsmSegment, gsmWithHeader, List.length_append, length_septetsOf,
    length_encodeHeader_toIE]
  omega

/-! ## The SMS-SUBMIT TPDUs of a concatenated message -/

/-- One SMS-SUBMIT per segment: only TP-MR, TP-SRR, TP-UDL and TP-UD differ from one
segment to the next, TP-MR being incremented. -/
@[req "REQ-23040-9.2.3.24.1-005" "REQ-23040-9.2.3.24.8-005"]
def submitSegments (base : Submit) (firstMr : UInt8) (report : Nat → Bool)
    (uds : List Ud) : List Submit :=
  uds.zipIdx.map fun p =>
    { base with
      mr := firstMr + UInt8.ofNat p.2
      statusReportRequest := report p.2
      ud := p.1 }

theorem submitSegments_unchanged {base s : Submit} {firstMr : UInt8} {report : Nat → Bool}
    {uds : List Ud} (h : s ∈ submitSegments base firstMr report uds) :
    s = { base with mr := s.mr, statusReportRequest := s.statusReportRequest, ud := s.ud } := by
  simp only [submitSegments, List.mem_map] at h
  obtain ⟨p, _, rfl⟩ := h
  rfl

end FiveGLean.TS23040
