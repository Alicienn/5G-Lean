/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38415.Common

/-!
# TS 38.415 clause 5.5.2.1: DL PDU SESSION INFORMATION frame (PDU type 0)

Octets (figure 5.5.2.1-1):

1. PDU type (=0, bits 8-5), QMP (bit 4), SNP (bit 3), MSNP (bit 2), spare (bit 1)
2. PPP (bit 8), RQI (bit 7), QFI (bits 6-1)
3. (present when PPP = 1) PPI (bits 8-6), spare (bits 5-3), BSSI (bit 2), TTNBI (bit 1)
4. DL Sending Time Stamp (8 octets, when QMP = 1)
5. DL QFI Sequence Number (3 octets, when SNP = 1)
6. DL MBS QFI Sequence Number (4 octets, when MSNP = 1)
7. BSSize (3 octets, when BSSI = 1)
8. TTNB (2 octets, when TTNBI = 1)
9. padding (0-3 octets)

Fields are `Nat` bounded by `DlInfo.wf` (the value ranges of clause 5.5.3). The
flag bits QMP, SNP, MSNP and PPP are not stored: they are the presence of the
corresponding `Option` field.
-/

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Third octet of the frame: the Paging Policy Indicator, and the Burst Size
and Time To Next Burst fields whose presence it flags (BSSI, TTNBI). -/
structure DlPaging where
  /-- Paging Policy Indicator (3 bits, clause 5.5.3.7). -/
  ppi : Nat
  /-- Burst Size, 3 octets (clause 5.5.3.31), present when BSSI = 1. -/
  bssize : Option Nat
  /-- Time To Next Burst in tenths of milliseconds, 2 octets (clause 5.5.3.32),
  present when TTNBI = 1. -/
  ttnb : Option Nat
  deriving Repr, DecidableEq

/-- A DL PDU SESSION INFORMATION frame. -/
structure DlInfo where
  /-- RQI, bit 7 of octet 2 (clause 5.5.3.4). Always present in the frame. -/
  rqi : Bool
  /-- QoS Flow Identifier, 6 bits (clause 5.5.3.3). -/
  qfi : Nat
  /-- DL Sending Time Stamp (64 bits, clause 5.5.3.9), present iff QMP = 1. -/
  qmp : Option Nat
  /-- DL QFI Sequence Number (24 bits, clause 5.5.3.18), present iff SNP = 1. -/
  snp : Option Nat
  /-- DL MBS QFI Sequence Number (32 bits, clause 5.5.3.24), present iff MSNP = 1. -/
  msnp : Option Nat
  /-- Octet 3, present iff PPP = 1 (clause 5.5.3.6). -/
  paging : Option DlPaging
  deriving Repr, DecidableEq

namespace DlInfo

/-- The value ranges of clause 5.5.3. -/
def wf (x : DlInfo) : Prop :=
  x.qfi < 64 ∧ wfOpt 8 x.qmp ∧ wfOpt 3 x.snp ∧ wfOpt 4 x.msnp ∧
  (match x.paging with
    | none => True
    | some p => p.ppi < 8 ∧ wfOpt 3 p.bssize ∧ wfOpt 2 p.ttnb)

/-- First octet: PDU type 0, QMP, SNP, MSNP, spare = 0. -/
def oct1 (x : DlInfo) : UInt8 :=
  octet (8 * bnat x.qmp.isSome + 4 * bnat x.snp.isSome + 2 * bnat x.msnp.isSome)

/-- Second octet: PPP, RQI, QFI. -/
def oct2 (x : DlInfo) : UInt8 :=
  octet (128 * bnat x.paging.isSome + 64 * bnat x.rqi + x.qfi)

/-- Optional third octet: PPI, spare = 0, BSSI, TTNBI. -/
def oct3 : Option DlPaging → Bytes
  | none => []
  | some p => [octet (32 * p.ppi + 2 * bnat p.bssize.isSome + bnat p.ttnb.isSome)]

/-- The frame without padding. -/
def body (x : DlInfo) : Bytes :=
  [x.oct1, x.oct2] ++ oct3 x.paging ++ encOpt 8 x.qmp ++ encOpt 3 x.snp ++ encOpt 4 x.msnp ++
    encOpt 3 (x.paging.bind (·.bssize)) ++ encOpt 2 (x.paging.bind (·.ttnb))

/-- Wire encoding of the frame with a future extension (octets after the last
defined field, clause 5.5.1) and the padding that follows it (clause 5.5.3.5). -/
@[req "REQ-38415-5.5.1-003" "REQ-38415-5.5.3.5-001" "REQ-38415-5.5.1-002"]
def encodeExt (x : DlInfo) (ext : Bytes) : Bytes :=
  x.body ++ ext ++ padding (x.body.length + ext.length)

/-- Wire encoding with no future extension; spare bits are set to 0
(clause 5.5.1 and 5.5.3.2). -/
@[req "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
def encode (x : DlInfo) : Bytes := encodeExt x []

end DlInfo

/-- Reads the defined fields of a DL PDU SESSION INFORMATION frame (no
padding). Spare bits are not checked (clause 5.5.1). A frame whose PDU type is
not 0 is rejected. -/
def dlBody : Decoder DlInfo := do
  let b1 ← Decoder.byte
  if field b1 5 4 ≠ 0 then Decoder.fail (.invalid "PDU type is not 0 (DL PDU SESSION INFORMATION)")
  else
  let b2 ← Decoder.byte
  let hasPaging := bit b2 8
  let b3 ← (if hasPaging then do
      let b ← Decoder.byte
      pure (some b)
    else pure none)
  let qmp ← optNat (bit b1 4) 8
  let snp ← optNat (bit b1 3) 3
  let msnp ← optNat (bit b1 2) 4
  let paging ← (match b3 with
    | none => pure none
    | some b => do
      let bssize ← optNat (bit b 2) 3
      let ttnb ← optNat (bit b 1) 2
      pure (some (DlPaging.mk (field b 6 3) bssize ttnb)))
  pure ⟨bit b2 7, field b2 1 6, qmp, snp, msnp, paging⟩

/-- Decoder of one DL PDU SESSION INFORMATION frame that is followed by other
data: consumes the defined fields and the padding. -/
def DlInfo.decode : Decoder DlInfo := padded dlBody

/-- Decoder of a complete frame: the defined fields are read, any future
extension and padding that follow are removed and returned (clause 5.5.1:
"the receiver should be able to remove an additional Future Extension field").
-/
@[req "REQ-38415-5.5.1-002" "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
def DlInfo.decodeFrame (bs : Bytes) : Except DecodeError (DlInfo × Bytes) :=
  dlBody bs

end FiveGLean.TS38415

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

theorem dl_oct1 (a b c : Bool) :
    field (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 5 4 = 0 ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 4 = a ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 3 = b ∧
    bit (octet (8 * bnat a + 4 * bnat b + 2 * bnat c)) 2 = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem dl_oct2 (p r : Bool) : ∀ q, q < 64 →
    bit (octet (128 * bnat p + 64 * bnat r + q)) 8 = p ∧
    bit (octet (128 * bnat p + 64 * bnat r + q)) 7 = r ∧
    field (octet (128 * bnat p + 64 * bnat r + q)) 1 6 = q := by
  cases p <;> cases r <;> decide

theorem dl_oct3 (a b : Bool) : ∀ q, q < 8 →
    field (octet (32 * q + 2 * bnat a + bnat b)) 6 3 = q ∧
    bit (octet (32 * q + 2 * bnat a + bnat b)) 2 = a ∧
    bit (octet (32 * q + 2 * bnat a + bnat b)) 1 = b := by
  cases a <;> cases b <;> decide

/-- Reading the third octet and its fields back. -/
theorem dlBody_none (x : DlInfo) (hx : x.wf) (hp : x.paging = none) (r : Bytes) :
    dlBody (x.body ++ r) = .ok (x, r) := by
  obtain ⟨hq, h1, h2, h3, -⟩ := hx
  obtain ⟨a1, a2, a3, a4⟩ := dl_oct1 x.qmp.isSome x.snp.isSome x.msnp.isSome
  obtain ⟨c1, c2, c3⟩ := dl_oct2 x.paging.isSome x.rqi x.qfi hq
  have e1 : x.oct1 = octet (8 * bnat x.qmp.isSome + 4 * bnat x.snp.isSome + 2 * bnat x.msnp.isSome) := rfl
  have e2 : x.oct2 = octet (128 * bnat x.paging.isSome + 64 * bnat x.rqi + x.qfi) := rfl
  rw [← e1] at a1 a2 a3 a4
  rw [← e2] at c1 c2 c3
  rw [hp] at c1
  simp only [Option.isSome_none] at c1
  simp only [DlInfo.body, hp, DlInfo.oct3, Option.bind_none, List.cons_append,
    List.nil_append, List.append_nil, List.append_assoc]
  unfold dlBody
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a1, ne_eq, not_true_eq_false, ite_false]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [c1, Bool.false_eq_true, ite_false]
  rw [Decoder.bind_ok (Decoder.pure_apply _ _)]
  simp only [a2, a3, a4]
  rw [Decoder.bind_ok (optNat_append 8 _ h1 _), Decoder.bind_ok (optNat_append 3 _ h2 _),
    Decoder.bind_ok (optNat_append 4 _ h3 _)]
  simp only [c2, c3, encOpt, List.nil_append]
  rw [Decoder.bind_ok (Decoder.pure_apply _ _)]
  cases x
  simp only at hp
  subst hp
  rfl


theorem dl_some_byte (o : UInt8) (r : Bytes) :
    ((do let b ← Decoder.byte; pure (some b)) : Decoder (Option UInt8)) (o :: r) =
      .ok (some o, r) := by
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]; rfl

theorem dl_paging_fields (b : UInt8) (p : DlPaging) (hb : wfOpt 3 p.bssize) (ht : wfOpt 2 p.ttnb)
    (h2 : bit b 2 = p.bssize.isSome) (h1 : bit b 1 = p.ttnb.isSome) (hp : field b 6 3 = p.ppi)
    (r : Bytes) :
    ((do
      let bssize ← optNat (bit b 2) 3
      let ttnb ← optNat (bit b 1) 2
      pure (some (DlPaging.mk (field b 6 3) bssize ttnb))) : Decoder (Option DlPaging))
      (encOpt 3 p.bssize ++ (encOpt 2 p.ttnb ++ r)) = .ok (some p, r) := by
  rw [h2, h1, hp]
  rw [Decoder.bind_ok (optNat_append 3 _ hb _), Decoder.bind_ok (optNat_append 2 _ ht _)]
  rfl

theorem dlBody_some (x : DlInfo) (hx : x.wf) (p : DlPaging) (hp : x.paging = some p) (r : Bytes) :
    dlBody (x.body ++ r) = .ok (x, r) := by
  obtain ⟨hq, h1, h2, h3, h4⟩ := hx
  rw [hp] at h4
  obtain ⟨hppi, hb, ht⟩ := h4
  obtain ⟨a1, a2, a3, a4⟩ := dl_oct1 x.qmp.isSome x.snp.isSome x.msnp.isSome
  obtain ⟨c1, c2, c3⟩ := dl_oct2 x.paging.isSome x.rqi x.qfi hq
  obtain ⟨d1, d2, d3⟩ := dl_oct3 p.bssize.isSome p.ttnb.isSome p.ppi hppi
  have e1 : x.oct1 = octet (8 * bnat x.qmp.isSome + 4 * bnat x.snp.isSome + 2 * bnat x.msnp.isSome) := rfl
  have e2 : x.oct2 = octet (128 * bnat x.paging.isSome + 64 * bnat x.rqi + x.qfi) := rfl
  rw [← e1] at a1 a2 a3 a4
  rw [← e2] at c1 c2 c3
  rw [hp] at c1
  simp only [Option.isSome_some] at c1
  simp only [DlInfo.body, hp, DlInfo.oct3, Option.bind_some, List.cons_append,
    List.nil_append, List.append_assoc]
  unfold dlBody
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a1, ne_eq, not_true_eq_false, ite_false]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [c1, ite_true]
  rw [Decoder.bind_ok (dl_some_byte _ _)]
  simp only [a2, a3, a4]
  rw [Decoder.bind_ok (optNat_append 8 _ h1 _), Decoder.bind_ok (optNat_append 3 _ h2 _),
    Decoder.bind_ok (optNat_append 4 _ h3 _)]
  rw [Decoder.bind_ok (dl_paging_fields _ p hb ht d2 d3 d1 _)]
  simp only [c2, c3]
  cases x
  simp only at hp
  subst hp
  rfl

/-- Defined fields of a well-formed frame decode back, whatever follows. -/
theorem dlBody_append (x : DlInfo) (hx : x.wf) (r : Bytes) :
    dlBody (x.body ++ r) = .ok (x, r) := by
  cases hp : x.paging with
  | none => exact dlBody_none x hx hp r
  | some p => exact dlBody_some x hx p hp r

/-- Round trip of the DL PDU SESSION INFORMATION codec (frame followed by any bytes). -/
@[req "REQ-38415-5.5.3.5-001" "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
theorem DlInfo.decode_encode (x : DlInfo) (hx : x.wf) (rest : Bytes) :
    DlInfo.decode (x.encode ++ rest) = .ok (x, rest) := by
  have e : x.encode ++ rest = x.body ++ padding x.body.length ++ rest := by
    simp [DlInfo.encode, DlInfo.encodeExt]
  rw [e]
  exact padded_append (fun r => dlBody_append x hx r) rest

/-- A receiver that removes a future extension (and the padding after it)
decodes the defined fields unchanged (clause 5.5.1). -/
@[req "REQ-38415-5.5.1-002" "REQ-38415-5.5.3.5-001"]
theorem DlInfo.decodeFrame_encodeExt (x : DlInfo) (hx : x.wf) (ext : Bytes) :
    DlInfo.decodeFrame (x.encodeExt ext) =
      .ok (x, ext ++ padding (x.body.length + ext.length)) := by
  simp only [DlInfo.decodeFrame, DlInfo.encodeExt, List.append_assoc]
  exact dlBody_append x hx _

/-- The total length of an encoded frame is `n * 4 - 2`. -/
@[req "REQ-38415-5.5.3.5-001"]
theorem DlInfo.length_encodeExt (x : DlInfo) (ext : Bytes) :
    (x.encodeExt ext).length % 4 = 2 := by
  have := padLen_total (x.body.length + ext.length)
  simp only [DlInfo.encodeExt, List.length_append, length_padding]
  omega

/-- Spare bit of the first octet (bit 1) is not interpreted by the receiver
(clause 5.5.1, 5.5.3.2). -/
@[req "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
theorem dlBody_spare_ignored {b b' : UInt8} (h : b.toNat / 2 = b'.toNat / 2) (r : Bytes) :
    dlBody (b :: r) = dlBody (b' :: r) := by
  have f := fun lo (hl : 2 ≤ lo) len => field_of_div2 h hl len
  have e : ∀ i, 2 ≤ i → bit b i = bit b' i := fun i hi => by
    simp only [bit, f i hi 1]
  unfold dlBody
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), Decoder.bind_ok (Decoder.byte_cons _ _)]
  rw [f 5 (by omega) 4, e 4 (by omega), e 3 (by omega), e 2 (by omega)]

end FiveGLean.TS38415
