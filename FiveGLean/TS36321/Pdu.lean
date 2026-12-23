/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Bytes
import FiveGLean.Core.Spec

/-!
# TS 36.321 clauses 6.1.2 and 6.2.1: the DL-SCH and UL-SCH MAC PDU

In plain words: an LTE MAC PDU (the block handed to the physical layer) is a
header followed by a payload. The header is a list of subheaders, one for
each element of the payload, in the same order. A subheader says which kind of
element it describes (a logical channel number, LCID, or a control element
code) and, unless the element has a fixed size or is the last one, how many
bytes it takes.

Octet layout of one subheader (figures 6.1.2-1, 6.1.2-1a and 6.1.2-2, checked
against the rendered document):

* `R F2 E LCID(5)`,
* `R R eLCID(6)` when LCID is `10000`,
* then, when a length field is present: 16 bits if `F2 = 1`, otherwise
  `F L` with a 7-bit (`F = 0`) or 15-bit (`F = 1`) length.

`E = 1` means another subheader follows. For the UL CCCH subheaders the `R`
and `F2` bits carry a short downlink channel quality report instead (table
6.2.1-5). Padding subheaders never have a length field; the last one absorbs
the rest of the PDU.

The main theorem is `decodePdu_encodePdu`: decoding an encoded well-formed PDU
gives the PDU back.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- Direction of a DL-SCH or UL-SCH MAC PDU. -/
inductive Dir where
  | dl
  | ul
  deriving Repr, DecidableEq

/-- The logical channel field: a 5-bit LCID, or the extended 6-bit eLCID that
follows the LCID value `10000`. -/
inductive LcidField where
  | lcid (n : Fin 32)
  | elcid (e : Fin 64)
  deriving Repr, DecidableEq

/-- How the length of the element of a subheader is known. -/
inductive LenKind where
  | fixed (n : Nat)
  | var
  | padding
  deriving Repr, DecidableEq

/-- Fixed sizes of the DL-SCH control elements (tables 6.2.1-1 and 6.1.3). -/
def dlLenKind (n : Nat) : LenKind :=
  if n = 13 then .fixed 0 else if n = 14 then .fixed 1 else if n = 15 then .fixed 1
  else if n = 17 then .fixed 0 else if n = 18 then .fixed 1 else if n = 19 then .fixed 1
  else if n = 20 then .fixed 4 else if n = 22 then .fixed 2 else if n = 23 then .fixed 0
  else if n = 24 then .fixed 4 else if n = 26 then .fixed 0 else if n = 27 then .fixed 1
  else if n = 28 then .fixed 6 else if n = 29 then .fixed 1 else if n = 30 then .fixed 0
  else if n = 31 then .padding else .var

/-- Fixed sizes of the UL-SCH control elements (tables 6.2.1-2 and 6.1.3). -/
def ulLenKind (n : Nat) : LenKind :=
  if n = 14 then .fixed 1 else if n = 15 then .fixed 2 else if n = 17 then .fixed 1
  else if n = 18 then .fixed 4 else if n = 19 then .fixed 1 else if n = 20 then .fixed 2
  else if n = 21 then .fixed 0 else if n = 26 then .fixed 1 else if n = 27 then .fixed 2
  else if n = 28 then .fixed 1 else if n = 29 then .fixed 1 else if n = 30 then .fixed 3
  else if n = 31 then .padding else .var

/-- Whether an element has a length field. Elements identified by an eLCID are
logical channels and have one. -/
def lenKind (d : Dir) : LcidField → LenKind
  | .lcid n => match d with | .dl => dlLenKind n.val | .ul => ulLenKind n.val
  | .elcid _ => .var

/-- The four UL LCID values that carry CCCH (`00000`, `01011`, `01100`,
`01101`): their `R`/`F2` bits hold the short DCQR. -/
def isUlCcch (d : Dir) (f : LcidField) : Bool :=
  match d, f with
  | .ul, .lcid n => n.val == 0 || n.val == 11 || n.val == 12 || n.val == 13
  | _, _ => false

/-- The CCCH LCID a UE uses (6.2.1): category 0 outside CE in the cell with
`unicastFreqHoppingInd` and frequency hopping support uses `01011`; a BL or CE
UE with that support uses `01100`; otherwise `00000`. -/
@[req "REQ-36321-6.2.1-001"]
def ccchLcid (category0 inCe blUe fhSupported fhIndicated : Bool) : Fin 32 :=
  if category0 && !inCe && fhIndicated && fhSupported then 11
  else if (blUe || inCe) && fhSupported && fhIndicated then 12
  else 0

theorem ccchLcid_isUlCcch (a b c d e : Bool) :
    isUlCcch .ul (.lcid (ccchLcid a b c d e)) = true := by
  revert a b c d e; decide

/-- One element of a MAC PDU: its subheader information and its bytes. `dcqr`
is the short DCQR value (0 means none), only on UL CCCH. -/
structure SubPdu where
  lcid : LcidField
  dcqr : Fin 4 := 0
  payload : Bytes
  deriving Repr, DecidableEq

/-- What the header parser learns from one subheader. -/
structure Subheader where
  lcid : LcidField
  dcqr : Fin 4
  /-- The `E` bit: another subheader follows. -/
  more : Bool
  /-- The `L` field, when present. -/
  len : Option Nat
  deriving Repr, DecidableEq

/-- LCID code written in the first octet. -/
def LcidField.code : LcidField → Nat
  | .lcid n => n.val
  | .elcid _ => 16

/-- Extension octet. -/
def LcidField.ext : LcidField → Bytes
  | .lcid _ => []
  | .elcid e => [octet e.val]

/-- A field is writable: the value `10000` is reserved for the extension. -/
def LcidField.Wf : LcidField → Prop
  | .lcid n => n.val ≠ 16
  | .elcid _ => True

/-- `F`/`L` or 16-bit `L` field. -/
def encodeLength (wide : Bool) (n : Nat) : Bytes :=
  if wide then [octet (n / 256), octet (n % 256)]
  else if n < 128 then [octet n]
  else [octet (128 + n / 256), octet (n % 256)]

/-- Parse a length field, given the `F2` bit. -/
def readLength (wide : Bool) : Bytes → Option (Nat × Bytes)
  | [] => none
  | a :: t =>
    if wide then
      match t with
      | b :: t' => some (a.toNat * 256 + b.toNat, t')
      | [] => none
    else if a.toNat < 128 then some (a.toNat, t)
    else
      match t with
      | b :: t' => some ((a.toNat - 128) * 256 + b.toNat, t')
      | [] => none

/-- Parse the eLCID octet when the LCID code asks for it; the two reserved
bits are ignored (6.1.1). -/
@[req "REQ-36321-6.1.1-001"]
def readLcid (code : Nat) (rest : Bytes) : Option (LcidField × Bytes) :=
  if code = 16 then
    match rest with
    | c :: t => some (.elcid ⟨c.toNat % 64, Nat.mod_lt _ (by decide)⟩, t)
    | [] => none
  else some (.lcid ⟨code % 32, Nat.mod_lt _ (by decide)⟩, rest)

/-- The short DCQR bits `R F2` of a UL CCCH subheader (table 6.2.1-5). -/
@[req "REQ-36321-6.2.1-002"]
def readDcqr (d : Dir) (f : LcidField) (r f2 : Nat) : Fin 4 :=
  if isUlCcch d f then ⟨(2 * r + f2) % 4, Nat.mod_lt _ (by decide)⟩ else 0

/-- Parse one subheader. -/
def decodeSubheader (d : Dir) : Bytes → Option (Subheader × Bytes)
  | [] => none
  | b :: rest =>
    let more := b.toNat / 32 % 2 == 1
    let f2 := b.toNat / 64 % 2
    match readLcid (b.toNat % 32) rest with
    | none => none
    | some (f, rest') =>
      let dcqr := readDcqr d f (b.toNat / 128) f2
      if more && lenKind d f == .var then
        match readLength (f2 == 1 && !isUlCcch d f) rest' with
        | some (n, rest'') => some (⟨f, dcqr, more, some n⟩, rest'')
        | none => none
      else some (⟨f, dcqr, more, none⟩, rest')

/-- Whether the 16-bit length format is used for this element. -/
def wideLength (d : Dir) (s : SubPdu) : Bool :=
  !isUlCcch d s.lcid && decide (32768 ≤ s.payload.length)

/-- First octet of a subheader. -/
def firstOctet (d : Dir) (s : SubPdu) (more : Bool) : UInt8 :=
  let r := if isUlCcch d s.lcid then s.dcqr.val / 2 else 0
  let f2 := if isUlCcch d s.lcid then s.dcqr.val % 2
    else if more && lenKind d s.lcid == .var && wideLength d s then 1 else 0
  octet (128 * r + 64 * f2 + 32 * (if more then 1 else 0) + s.lcid.code)

/-- Encode the subheader of an element; `more` is false for the last one. -/
def encodeSubheader (d : Dir) (s : SubPdu) (more : Bool) : Bytes :=
  firstOctet d s more :: s.lcid.ext ++
    (if more && lenKind d s.lcid == .var then
      encodeLength (wideLength d s) s.payload.length else [])

/-- The information a correct parse of `encodeSubheader` returns. -/
def headerOf (d : Dir) (s : SubPdu) (more : Bool) : Subheader :=
  ⟨s.lcid, s.dcqr, more,
    if more && lenKind d s.lcid == .var then some s.payload.length else none⟩

/-- Padding may have any value and the receiver ignores it: a padding element
decodes whatever bytes it carries. -/
def SubPdu.isPadding (d : Dir) (s : SubPdu) : Bool := lenKind d s.lcid == .padding

/-- The element is consistent with its subheader when it is not the last one. -/
def InnerWf (d : Dir) (s : SubPdu) : Prop :=
  s.lcid.Wf ∧ (isUlCcch d s.lcid = false → s.dcqr = 0) ∧
  match lenKind d s.lcid with
  | .fixed n => s.payload.length = n
  | .padding => s.payload = []
  | .var => s.payload.length < if isUlCcch d s.lcid then 32768 else 65536

/-- The last element: no length field, so only fixed sizes constrain it. -/
def LastWf (d : Dir) (s : SubPdu) : Prop :=
  s.lcid.Wf ∧ (isUlCcch d s.lcid = false → s.dcqr = 0) ∧
  match lenKind d s.lcid with
  | .fixed n => s.payload.length = n
  | _ => True

/-- A well-formed PDU: at least one element, every one consistent. -/
def PduWf (d : Dir) : List SubPdu → Prop
  | [] => False
  | [s] => LastWf d s
  | s :: t :: l => InnerWf d s ∧ PduWf d (t :: l)

/-- The header: all subheaders, in the order of the elements (6.1.2). -/
def encodeHeader (d : Dir) : List SubPdu → Bytes
  | [] => []
  | [s] => encodeSubheader d s false
  | s :: t :: l => encodeSubheader d s true ++ encodeHeader d (t :: l)

/-- The payload: the elements in the same order. -/
def encodeBody : List SubPdu → Bytes
  | [] => []
  | s :: l => s.payload ++ encodeBody l

/-- A MAC PDU: header then payload. -/
def encodePdu (d : Dir) (l : List SubPdu) : Bytes := encodeHeader d l ++ encodeBody l

/-- Parse subheaders until one has `E = 0`. `fuel` bounds the number of
subheaders. -/
def decodeHeader (d : Dir) : Nat → Bytes → Option (List Subheader × Bytes)
  | 0, _ => none
  | fuel + 1, bs =>
    match decodeSubheader d bs with
    | none => none
    | some (h, rest) =>
      if h.more then
        match decodeHeader d fuel rest with
        | some (hs, rest') => some (h :: hs, rest')
        | none => none
      else some ([h], rest)

/-- Number of bytes of a non-last element. -/
def elementLength (d : Dir) (h : Subheader) : Nat :=
  match lenKind d h.lcid with
  | .fixed n => n
  | .padding => 0
  | .var => h.len.getD 0

/-- Cut the payload according to the subheaders. -/
def splitBody (d : Dir) : List Subheader → Bytes → Option (List SubPdu)
  | [], _ => none
  | [h], bs =>
    match lenKind d h.lcid with
    | .fixed n => if bs.length = n then some [⟨h.lcid, h.dcqr, bs⟩] else none
    | _ => some [⟨h.lcid, h.dcqr, bs⟩]
  | h :: k :: hs, bs =>
    let n := elementLength d h
    if n ≤ bs.length then
      match splitBody d (k :: hs) (bs.drop n) with
      | some l => some (⟨h.lcid, h.dcqr, bs.take n⟩ :: l)
      | none => none
    else none

/-- Decode a MAC PDU. -/
def decodePdu (d : Dir) (bs : Bytes) : Option (List SubPdu) :=
  match decodeHeader d (bs.length + 1) bs with
  | some (hs, body) => splitBody d hs body
  | none => none

/-! ## Round trip -/

theorem readLength_encodeLength (w : Bool) (n : Nat) (rest : Bytes)
    (h : n < if w then 65536 else 32768) :
    readLength w (encodeLength w n ++ rest) = some (n, rest) := by
  cases w
  · simp only [Bool.false_eq_true, ite_false] at h
    by_cases hn : n < 128
    · have h1 : (octet n).toNat = n := toNat_octet (by omega)
      simp [encodeLength, readLength, hn, h1]
    · have h1 : (octet (128 + n / 256)).toNat = 128 + n / 256 := toNat_octet (by omega)
      have h2 : (octet (n % 256)).toNat = n % 256 := toNat_octet (by omega)
      simp only [encodeLength, Bool.false_eq_true, ite_false, ite_eq_right hn, List.cons_append,
        List.nil_append, readLength, h1, h2]
      rw [ite_eq_right (by omega : ¬ 128 + n / 256 < 128)]
      congr 2; omega
  · simp only [ite_true] at h
    have h1 : (octet (n / 256)).toNat = n / 256 := toNat_octet (by omega)
    have h2 : (octet (n % 256)).toNat = n % 256 := toNat_octet (by omega)
    simp only [encodeLength, ite_true, List.cons_append, List.nil_append, readLength, h1, h2]
    congr 2; omega

theorem readLcid_ext (f : LcidField) (hf : f.Wf) (rest : Bytes) :
    readLcid f.code (f.ext ++ rest) = some (f, rest) := by
  cases f with
  | lcid n =>
    have : n.val ≠ 16 := hf
    simp [readLcid, LcidField.code, LcidField.ext, this, Nat.mod_eq_of_lt n.isLt]
  | elcid e =>
    have h1 : (octet e.val).toNat = e.val := toNat_octet (by omega)
    simp [readLcid, LcidField.code, LcidField.ext, h1, Nat.mod_eq_of_lt e.isLt]

theorem LcidField.code_lt (f : LcidField) : f.code < 32 := by
  cases f with
  | lcid n => exact n.isLt
  | elcid _ => show 16 < 32; omega

theorem decodeSubheader_encodeSubheader (d : Dir) (s : SubPdu) (more : Bool) (rest : Bytes)
    (hf : s.lcid.Wf) (hq : isUlCcch d s.lcid = false → s.dcqr = 0)
    (hl : more = true → lenKind d s.lcid = .var →
      s.payload.length < if isUlCcch d s.lcid then 32768 else 65536) :
    decodeSubheader d (encodeSubheader d s more ++ rest) = some (headerOf d s more, rest) := by
  have hc := LcidField.code_lt s.lcid
  have hq4 := s.dcqr.isLt
  obtain ⟨r, hr⟩ : ∃ r, r = (if isUlCcch d s.lcid then s.dcqr.val / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2, f2 = (if isUlCcch d s.lcid then s.dcqr.val % 2
      else if more && lenKind d s.lcid == .var && wideLength d s then 1 else 0) := ⟨_, rfl⟩
  have hr2 : r < 2 := by rw [hr]; split <;> omega
  have hf22 : f2 < 2 := by rw [hf2]; split; omega; split <;> omega
  have hm : (if more then 1 else 0 : Nat) < 2 := by split <;> omega
  have hfo : (firstOctet d s more).toNat =
      128 * r + 64 * f2 + 32 * (if more then 1 else 0) + s.lcid.code := by
    unfold firstOctet
    rw [← hr, ← hf2]
    exact toNat_octet (by omega)
  have e1 : (firstOctet d s more).toNat % 32 = s.lcid.code := by rw [hfo]; omega
  have e2 : (firstOctet d s more).toNat / 32 % 2 = if more then 1 else 0 := by rw [hfo]; omega
  have e3 : (firstOctet d s more).toNat / 64 % 2 = f2 := by rw [hfo]; omega
  have e4 : (firstOctet d s more).toNat / 128 = r := by rw [hfo]; omega
  have hmore : ((if more then 1 else 0 : Nat) == 1) = more := by cases more <;> rfl
  have hdcqr : readDcqr d s.lcid r f2 = s.dcqr := by
    unfold readDcqr
    cases hcc : isUlCcch d s.lcid with
    | false => simp [hq hcc]
    | true =>
      ext
      simp only [ite_true]
      rw [hr, hf2]
      simp only [hcc, ite_true]
      omega
  simp only [encodeSubheader, List.cons_append, List.append_assoc, decodeSubheader, e1, e2, e3,
    e4, hmore, readLcid_ext s.lcid hf, hdcqr]
  unfold headerOf
  by_cases hv : (more && lenKind d s.lcid == .var) = true
  · simp only [hv, ite_true]
    rw [Bool.and_eq_true, beq_iff_eq] at hv
    have hlen := hl hv.1 hv.2
    have hw : (f2 == 1 && !isUlCcch d s.lcid) = wideLength d s := by
      cases hcc : isUlCcch d s.lcid with
      | true => simp [wideLength, hcc]
      | false =>
        rw [hf2]
        simp only [hcc, Bool.false_eq_true, ite_false, hv.1, hv.2, Bool.not_false, Bool.and_true,
          Bool.true_and, beq_self_eq_true]
        cases wideLength d s <;> rfl
    have hbound : s.payload.length < if wideLength d s then 65536 else 32768 := by
      cases hcc : isUlCcch d s.lcid with
      | true => simpa [wideLength, hcc] using hlen
      | false =>
        simp only [wideLength, hcc, Bool.not_false, Bool.true_and, decide_eq_true_eq]
        simp only [hcc, Bool.false_eq_true, ite_false] at hlen
        split <;> omega
    rw [hw, readLength_encodeLength _ _ _ hbound]
  · simp only [hv, Bool.false_eq_true, ite_false, List.nil_append]

theorem encodeSubheader_length_pos (d : Dir) (s : SubPdu) (more : Bool) :
    1 ≤ (encodeSubheader d s more).length := by
  simp [encodeSubheader]

theorem decodeHeader_encodeHeader (d : Dir) :
    ∀ (l : List SubPdu) (fuel : Nat) (rest : Bytes), PduWf d l → l.length ≤ fuel →
      decodeHeader d fuel (encodeHeader d l ++ rest) =
        some (l.mapIdx (fun i s => headerOf d s (decide (i + 1 < l.length))), rest)
  | [], _, _, h, _ => absurd h (by simp [PduWf])
  | [s], fuel, rest, h, hf => by
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hw : LastWf d s := h
    rw [encodeHeader, decodeHeader,
      decodeSubheader_encodeSubheader d s false rest hw.1 hw.2.1 (by simp)]
    simp [headerOf]
  | s :: t :: l, fuel, rest, h, hf => by
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hw : InnerWf d s ∧ PduWf d (t :: l) := h
    have hl : true = true → lenKind d s.lcid = .var →
        s.payload.length < if isUlCcch d s.lcid then 32768 else 65536 := by
      intro _ hv
      have := hw.1.2.2
      rw [hv] at this
      exact this
    have ih := decodeHeader_encodeHeader d (t :: l) n rest hw.2 (by simp at hf ⊢; omega)
    rw [encodeHeader, List.append_assoc, decodeHeader,
      decodeSubheader_encodeSubheader d s true _ hw.1.1 hw.1.2.1 hl]
    simp only [headerOf, ite_true, ih]
    simp [List.mapIdx_cons]

theorem splitBody_headers (d : Dir) :
    ∀ l : List SubPdu, PduWf d l →
      splitBody d (l.mapIdx (fun i s => headerOf d s (decide (i + 1 < l.length)))) (encodeBody l)
        = some l
  | [], h => absurd h (by simp [PduWf])
  | [s], h => by
    have hw : LastWf d s := h
    have hp := hw.2.2
    cases s with
    | mk f q p =>
      simp only [List.mapIdx_cons, List.mapIdx_nil, encodeBody, List.append_nil, headerOf,
        splitBody]
      split
      · next n hk =>
        rw [hk] at hp
        simp [hp]
      · rfl
  | s :: t :: l, h => by
    have hw : InnerWf d s ∧ PduWf d (t :: l) := h
    have ih := splitBody_headers d (t :: l) hw.2
    have hlen : elementLength d (headerOf d s true) = s.payload.length := by
      have := hw.1.2.2
      cases hk : lenKind d s.lcid with
      | fixed n => rw [hk] at this; simp [elementLength, headerOf, hk, this]
      | padding => rw [hk] at this; simp [elementLength, headerOf, hk, this]
      | var => simp [elementLength, headerOf, hk]
    have hm : (s :: t :: l).mapIdx (fun i x => headerOf d x (decide (i + 1 < (s :: t :: l).length)))
        = headerOf d s true ::
          (t :: l).mapIdx (fun i x => headerOf d x (decide (i + 1 < (t :: l).length))) := by
      rw [List.mapIdx_cons]
      simp
    obtain ⟨k, hs, hk⟩ : ∃ k hs,
        (t :: l).mapIdx (fun i x => headerOf d x (decide (i + 1 < (t :: l).length))) = k :: hs :=
      ⟨_, _, List.mapIdx_cons⟩
    rw [hm, hk, splitBody]
    have hb : encodeBody (s :: t :: l) = s.payload ++ encodeBody (t :: l) := rfl
    rw [← hk]
    simp only [hlen, hb, List.length_append, Nat.le_add_right, ite_true, List.drop_left,
      List.take_left, ih]
    cases s
    rfl

theorem length_le_encodeHeader (d : Dir) :
    ∀ l : List SubPdu, l.length ≤ (encodeHeader d l).length
  | [] => by simp
  | [s] => encodeSubheader_length_pos d s false
  | s :: t :: l => by
    have h1 := encodeSubheader_length_pos d s true
    have h2 := length_le_encodeHeader d (t :: l)
    rw [encodeHeader, List.length_append]
    simp only [List.length_cons] at h2 ⊢
    omega

/-- Decoding an encoded well-formed MAC PDU returns its elements: header and
payload order agree (6.1.2) and padding of any value is accepted. -/
@[req "REQ-36321-6.1.2-001"]
theorem decodePdu_encodePdu (d : Dir) (l : List SubPdu) (h : PduWf d l) :
    decodePdu d (encodePdu d l) = some l := by
  have hfuel : l.length ≤ (encodePdu d l).length + 1 := by
    have := length_le_encodeHeader d l
    rw [encodePdu, List.length_append]
    omega
  unfold decodePdu
  rw [show decodeHeader d ((encodePdu d l).length + 1) (encodePdu d l)
      = decodeHeader d ((encodePdu d l).length + 1) (encodeHeader d l ++ encodeBody l) from rfl,
    decodeHeader_encodeHeader d l _ _ h hfuel]
  exact splitBody_headers d l h

end FiveGLean.TS36321
