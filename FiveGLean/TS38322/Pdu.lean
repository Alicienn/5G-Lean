/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Codec
import FiveGLean.TS38322.Basic

/-!
# TS 38.322 clause 6: RLC PDU formats and codecs

Formats (figures 6.2.2.2-1 to 6.2.2.5-2, bit layout recovered with `tools/emf_text.py`;
bits are numbered as in `FiveGLean.Core.Bytes`: bit 8 is the most significant bit of an
octet):

* TMD PDU: the Data field only (clause 6.2.2.2).
* UMD PDU (clause 6.2.2.3): `SI(2) R(6)` for a complete SDU; `SI(2) SN(6)` (6 bit SN);
  `SI(2) R R SN(4) | SN(8)` (12 bit SN); a 16 bit `SO` follows the SN for a middle or last
  segment; then the Data field.
* AMD PDU (clause 6.2.2.4): `D/C P SI(2) SN(4) | SN(8)` (12 bit SN) or
  `D/C P SI(2) R R SN(2) | SN(8) | SN(8)` (18 bit SN), a 16 bit `SO` for a middle or last
  segment, then the Data field.
* STATUS PDU (clause 6.2.2.5): `D/C CPT(3) ACK_SN` followed by `E1` and reserved bits, then
  zero or more sets `NACK_SN E1 E2 E3 [SOstart SOend] [NACK range]` (see `Status.encode`).

A PDU is delimited by the MAC layer (one RLC PDU per MAC subPDU), so a decoder parses a
whole PDU: the Data field of a data PDU is everything after the header. For a STATUS PDU the
decoder stops after the last NACK set (`E1 = 0`) and returns the remaining octets, which are
ignored by `decodeAmPdu` (the figure of a STATUS PDU has no padding of its own).

Reserved or invalid values (reserved `CPT`, truncated headers, an empty Data field, a NACK range
of zero) make the decoder fail, which the entities turn into "discard the PDU" (clause 5.6.1).
The `R` field is ignored on reception and set to zero on transmission (clause 6.2.3.8).
-/

namespace FiveGLean.TS38322

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Segmentation information -/

/-- The SI field (table 6.2.3.4-1). -/
inductive SI where
  /-- `00`: all bytes of an RLC SDU. -/
  | full
  /-- `01`: the first segment. -/
  | first
  /-- `10`: the last segment. -/
  | last
  /-- `11`: neither the first nor the last segment. -/
  | middle
  deriving Repr, DecidableEq, Inhabited

namespace SI

/-- The two bits of the SI field. -/
@[req "REQ-38322-6.2.3.4-001"]
def code : SI → Nat
  | full => 0
  | first => 1
  | last => 2
  | middle => 3

/-- Table 6.2.3.4-1 read backwards (only the two low bits of `n` are used). -/
def ofCode (n : Nat) : SI :=
  match n % 4 with
  | 0 => full
  | 1 => first
  | 2 => last
  | _ => middle

theorem ofCode_code (s : SI) : ofCode s.code = s := by cases s <;> rfl

theorem code_lt (s : SI) : s.code < 4 := by cases s <;> decide

/-- The SO field is present for a segment that is not the first one. -/
def hasSo : SI → Bool
  | last => true
  | middle => true
  | _ => false

/-- Whether the segment is the one ending at the last byte of the SDU. -/
def isLastSeg : SI → Bool
  | full => true
  | last => true
  | _ => false

/-- Whether the segment starts at the first byte of the SDU. -/
def isFirstSeg : SI → Bool
  | full => true
  | first => true
  | _ => false

/-- The SI of the segment `[a, e)` of an SDU of length `len`. -/
def ofRange (len a e : Nat) : SI :=
  match a == 0, e == len with
  | true, true => full
  | true, false => first
  | false, true => last
  | false, false => middle

end SI

/-- The SO field, 16 bits, when present. -/
def soBytes (si : SI) (so : Nat) : Bytes :=
  if si.hasSo then [octet (so / 256), octet (so % 256)] else []

/-- Reads the SO field when `si` says it is present. -/
def readSo (si : SI) (bs : Bytes) : Except DecodeError (Nat × Bytes) :=
  if si.hasSo then
    match bs with
    | s1 :: s2 :: r => .ok (s1.toNat * 256 + s2.toNat, r)
    | _ => .error (.truncated 2 bs.length)
  else .ok (0, bs)

theorem readSo_soBytes (si : SI) (so : Nat) (r : Bytes) (h : so < 65536)
    (h0 : si.hasSo = false → so = 0) :
    readSo si (soBytes si so ++ r) = .ok (so, r) := by
  unfold readSo soBytes
  by_cases hs : si.hasSo
  · simp only [hs, if_true, List.cons_append, List.nil_append]
    rw [toNat_octet (by omega), toNat_octet (by omega)]
    simp only [Except.ok.injEq, Prod.mk.injEq, and_true]
    omega
  · simp only [Bool.not_eq_true] at hs
    simp [hs, h0 hs]

/-- Returns `x` unless its Data field is empty (invalid, see the module comment). -/
def nonEmpty {α : Type} (data : Bytes) (x : α) : Except DecodeError α :=
  if data = [] then .error (.invalid "empty Data field") else .ok x

theorem nonEmpty_of_ne {α : Type} {data : Bytes} (x : α) (h : data ≠ []) :
    nonEmpty data x = .ok x := by simp [nonEmpty, h]

/-! ## TMD PDU -/

/-- A TMD PDU is its Data field. -/
@[req "REQ-38322-4.2.1.1.2-003"]
def encodeTmd (data : Bytes) : Bytes := data

/-- Decodes a TMD PDU (no header, clause 6.2.2.2). -/
def decodeTmd (bs : Bytes) : Bytes := bs

theorem decodeTmd_encodeTmd (data : Bytes) : decodeTmd (encodeTmd data) = data := rfl

/-! ## UMD PDU -/

/-- A UMD PDU: SI, SN (meaningful when the SDU is segmented), SO (meaningful for a middle
or last segment) and the Data field. -/
structure Umd where
  si : SI
  sn : Nat
  so : Nat
  data : Bytes
  deriving Repr, DecidableEq

/-- A well-formed UMD PDU for SN length `l`: non-empty Data field, no SN for a complete SDU,
SN and SO in range, no SO for a complete SDU or a first segment (the unused fields are
normalised to zero so that the encoding is canonical). -/
def Umd.wf (l : UmSn) (x : Umd) : Prop :=
  x.data ≠ [] ∧ (x.si = .full → x.sn = 0) ∧ x.sn < l.modulus ∧ x.so < 65536 ∧
    (x.si.hasSo = false → x.so = 0)

/-- Encodes a UMD PDU (figures 6.2.2.3-1 to 6.2.2.3-5). The R bits are zero. -/
@[req "REQ-38322-4.2.1.2.2-001" "REQ-38322-6.2.3.8-001"]
def Umd.encode (l : UmSn) (x : Umd) : Bytes :=
  if x.si = .full then octet 0 :: x.data
  else
    match l with
    | .six => octet (x.si.code * 64 + x.sn) :: (soBytes x.si x.so ++ x.data)
    | .twelve =>
      octet (x.si.code * 64 + x.sn / 256) :: octet (x.sn % 256) :: (soBytes x.si x.so ++ x.data)

/-- Decodes a whole UMD PDU. The R bits are ignored. -/
@[req "REQ-38322-6.2.3.8-002" "REQ-38322-5.6.1-001" "REQ-38322-5.6.1-002"]
def decodeUmd (l : UmSn) : Bytes → Except DecodeError Umd
  | [] => .error (.truncated 1 0)
  | b1 :: r =>
    let si := SI.ofCode (field b1 7 2)
    if si = .full then nonEmpty r ⟨.full, 0, 0, r⟩
    else
      match l with
      | .six => do
        let (so, d) ← readSo si r
        nonEmpty d ⟨si, field b1 1 6, so, d⟩
      | .twelve =>
        match r with
        | [] => .error (.truncated 1 0)
        | b2 :: r2 => do
          let (so, d) ← readSo si r2
          nonEmpty d ⟨si, field b1 1 4 * 256 + b2.toNat, so, d⟩

/-! Bit-field lemmas used by the round-trip proofs. -/

theorem field_hi2 {a b : Nat} (ha : a < 4) (hb : b < 64) : field (octet (a * 64 + b)) 7 2 = a := by
  simp only [field, toNat_octet (by omega : a * 64 + b < 256)]; omega

theorem field_lo6 {a b : Nat} (ha : a < 4) (hb : b < 64) : field (octet (a * 64 + b)) 1 6 = b := by
  simp only [field, toNat_octet (by omega : a * 64 + b < 256)]; omega

theorem field_lo4 {a b : Nat} (ha : a < 4) (hb : b < 16) : field (octet (a * 64 + b)) 1 4 = b := by
  simp only [field, toNat_octet (by omega : a * 64 + b < 256)]; omega

theorem decodeUmd_encodeUmd (l : UmSn) (x : Umd) (h : x.wf l) :
    decodeUmd l (x.encode l) = .ok x := by
  obtain ⟨hd, hf, hsn, hso, hso0⟩ := h
  obtain ⟨si, sn, so, data⟩ := x
  simp only at hd hf hsn hso hso0
  have hc := SI.code_lt si
  by_cases hfull : si = .full
  · subst hfull
    have : sn = 0 := hf rfl
    have : so = 0 := hso0 rfl
    subst sn; subst so
    simp [Umd.encode, decodeUmd, field, toNat_octet, SI.ofCode, nonEmpty_of_ne _ hd]
  · cases l <;> simp only [Umd.encode, decodeUmd, UmSn.modulus, UmSn.bits] at hsn ⊢ <;>
    simp (disch := first | omega | assumption) [hfull, field_hi2, field_lo6, field_lo4,
      SI.ofCode_code, readSo_soBytes, nonEmpty_of_ne, Nat.div_add_mod', toNat_octet, bind,
      Except.bind]

/-! ## AMD PDU -/

/-- An AMD PDU: the P bit, SI, SN, SO (meaningful for a middle or last segment) and the
Data field. -/
structure Amd where
  p : Bool
  si : SI
  sn : Nat
  so : Nat
  data : Bytes
  deriving Repr, DecidableEq

/-- A well-formed AMD PDU for SN length `l`. -/
def Amd.wf (l : AmSn) (x : Amd) : Prop :=
  x.data ≠ [] ∧ x.sn < l.modulus ∧ x.so < 65536 ∧ (x.si.hasSo = false → x.so = 0)

/-- `1` for `true`, `0` for `false`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

/-- Encodes an AMD PDU (figures 6.2.2.4-1 to 6.2.2.4-4): `D/C = 1`, the header is two or
three octets plus the optional SO. The R bits of the 18 bit format are zero. -/
@[req "REQ-38322-4.2.1.3.2-003" "REQ-38322-6.2.3.8-001"]
def Amd.encode (l : AmSn) (x : Amd) : Bytes :=
  let d := 128 + b2n x.p * 64 + x.si.code * 16
  match l with
  | .twelve => octet (d + x.sn / 256) :: octet (x.sn % 256) :: (soBytes x.si x.so ++ x.data)
  | .eighteen =>
    octet (d + x.sn / 65536) :: octet (x.sn / 256 % 256) :: octet (x.sn % 256) ::
      (soBytes x.si x.so ++ x.data)

/-- Decodes a whole AMD PDU; fails on a control PDU (`D/C = 0`). The R bits are ignored. -/
@[req "REQ-38322-6.2.3.8-002" "REQ-38322-5.6.1-001" "REQ-38322-5.6.1-002"]
def decodeAmd (l : AmSn) : Bytes → Except DecodeError Amd
  | [] => .error (.truncated 1 0)
  | b1 :: r =>
    if bit b1 8 = false then .error (.invalid "control PDU is not an AMD PDU")
    else
      let p := bit b1 7
      let si := SI.ofCode (field b1 5 2)
      match l with
      | .twelve =>
        match r with
        | [] => .error (.truncated 1 0)
        | b2 :: r2 => do
          let (so, d) ← readSo si r2
          nonEmpty d ⟨p, si, field b1 1 4 * 256 + b2.toNat, so, d⟩
      | .eighteen =>
        match r with
        | b2 :: b3 :: r3 => do
          let (so, d) ← readSo si r3
          nonEmpty d ⟨p, si, field b1 1 2 * 65536 + b2.toNat * 256 + b3.toNat, so, d⟩
        | _ => .error (.truncated 2 r.length)

theorem bit_amd {p si a : Nat} (hp : p < 2) (hsi : si < 4) (ha : a < 16) :
    bit (octet (128 + p * 64 + si * 16 + a)) 8 = true ∧
    bit (octet (128 + p * 64 + si * 16 + a)) 7 = decide (p = 1) ∧
    field (octet (128 + p * 64 + si * 16 + a)) 5 2 = si ∧
    field (octet (128 + p * 64 + si * 16 + a)) 1 4 = a := by
  have h : 128 + p * 64 + si * 16 + a < 256 := by omega
  simp only [bit, field, toNat_octet h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp; omega
  · by_cases h1 : p = 1 <;> simp [h1] <;> omega
  · omega
  · omega

theorem decodeAmd_encodeAmd (l : AmSn) (x : Amd) (h : x.wf l) :
    decodeAmd l (x.encode l) = .ok x := by
  obtain ⟨hd, hsn, hso, hso0⟩ := h
  obtain ⟨p, si, sn, so, data⟩ := x
  simp only at hd hsn hso hso0
  have hc := SI.code_lt si
  have hp := b2n_le p
  cases l
  · simp only [Amd.encode, decodeAmd, AmSn.modulus, AmSn.bits] at hsn ⊢
    have hb := bit_amd (p := b2n p) (si := si.code) (a := sn / 256) (by omega) hc (by omega)
    simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, SI.ofCode_code]
    simp (disch := first | omega | assumption) [readSo_soBytes, nonEmpty_of_ne, Nat.div_add_mod',
      toNat_octet, bind, Except.bind]
    cases p <;> simp [b2n]
  · simp only [Amd.encode, decodeAmd, AmSn.modulus, AmSn.bits] at hsn ⊢
    have hb := bit_amd (p := b2n p) (si := si.code) (a := sn / 65536) (by omega) hc (by omega)
    simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, SI.ofCode_code]
    simp (disch := first | omega | assumption) [readSo_soBytes, nonEmpty_of_ne, toNat_octet,
      bind, Except.bind]
    have hf : field (octet (128 + b2n p * 64 + si.code * 16 + sn / 65536)) 1 2 = sn / 65536 := by
      simp only [field, toNat_octet (by omega : 128 + b2n p * 64 + si.code * 16 + sn / 65536 < 256)]
      omega
    refine ⟨by cases p <;> simp [b2n], ?_⟩
    rw [hf]; omega

/-! ## STATUS PDU -/

/-- One set `NACK_SN, E1, E2, E3, [SOstart, SOend], [NACK range]` of a STATUS PDU (the `E1`
bit is derived from the position in the list). `so = some (start, end)` is present when
`E2 = 1`, `range = some r` when `E3 = 1`. `SOend = 0xFFFF` means "up to the last byte of the
RLC SDU" (clause 6.2.3.15). -/
structure Nack where
  sn : Nat
  so : Option (Nat × Nat) := none
  range : Option Nat := none
  deriving Repr, DecidableEq

/-- A STATUS PDU: `ACK_SN` and the NACK sets in the order of the PDU. -/
structure Status where
  ackSn : Nat
  nacks : List Nack := []
  deriving Repr, DecidableEq

/-- Well-formed NACK set: SN in range, 16 bit offsets, a NACK range between 1 and 255. -/
def Nack.wf (l : AmSn) (n : Nack) : Prop :=
  n.sn < l.modulus ∧ (∀ a b, n.so = some (a, b) → a < 65536 ∧ b < 65536) ∧
    (∀ r, n.range = some r → 1 ≤ r ∧ r < 256)

/-- Well-formed STATUS PDU. -/
def Status.wf (l : AmSn) (s : Status) : Prop :=
  s.ackSn < l.modulus ∧ ∀ n ∈ s.nacks, n.wf l

/-- The octets of the optional `SOstart SOend` pair and `NACK range` of a set. -/
def Nack.tail (n : Nack) : Bytes :=
  (match n.so with
    | some (a, b) => [octet (a / 256), octet (a % 256), octet (b / 256), octet (b % 256)]
    | none => []) ++
  (match n.range with
    | some r => [octet r]
    | none => [])

/-- Encodes one NACK set; `more` is the value of its `E1` bit (another set follows). -/
def Nack.encode (l : AmSn) (more : Bool) (n : Nack) : Bytes :=
  let e := b2n more * 8 + b2n n.so.isSome * 4 + b2n n.range.isSome * 2
  match l with
  | .twelve => octet (n.sn / 16) :: octet (n.sn % 16 * 16 + e) :: n.tail
  | .eighteen =>
    octet (n.sn / 1024) :: octet (n.sn / 4 % 256) :: octet (n.sn % 4 * 64 + e * 4) :: n.tail

/-- Encodes the NACK sets; the `E1` bit of a set tells whether another one follows. -/
def encodeNacks (l : AmSn) : List Nack → Bytes
  | [] => []
  | n :: ns => n.encode l (!ns.isEmpty) ++ encodeNacks l ns

/-- Encodes a STATUS PDU (figures 6.2.2.5-1 and 6.2.2.5-2): `D/C = 0`, `CPT = 000`, `ACK_SN`,
`E1`, reserved bits at zero, then the NACK sets. -/
@[req "REQ-38322-6.2.3.8-001"]
def Status.encode (l : AmSn) (s : Status) : Bytes :=
  let e1 := b2n (!s.nacks.isEmpty)
  match l with
  | .twelve => octet (s.ackSn / 256) :: octet (s.ackSn % 256) :: octet (e1 * 128) ::
      encodeNacks l s.nacks
  | .eighteen =>
    octet (s.ackSn / 16384) :: octet (s.ackSn / 64 % 256) :: octet (s.ackSn % 64 * 4 + e1 * 2) ::
      encodeNacks l s.nacks

/-- Decodes the optional `SOstart SOend` pair and `NACK range` of a NACK set. -/
def decodeNackTail (e2 e3 : Bool) (bs : Bytes) :
    Except DecodeError (Option (Nat × Nat) × Option Nat × Bytes) :=
  let so : Except DecodeError (Option (Nat × Nat) × Bytes) :=
    if e2 then
      match bs with
      | a1 :: a2 :: b1 :: b2 :: r =>
        .ok (some (a1.toNat * 256 + a2.toNat, b1.toNat * 256 + b2.toNat), r)
      | _ => .error (.truncated 4 bs.length)
    else .ok (none, bs)
  match so with
  | .error e => .error e
  | .ok (so, r) =>
    if e3 then
      match r with
      | rg :: r2 =>
        if rg.toNat = 0 then .error (.invalid "NACK range of zero") else .ok (so, some rg.toNat, r2)
      | [] => .error (.truncated 1 0)
    else .ok (so, none, r)

/-- Decodes one NACK set; also returns its `E1` bit. -/
def decodeNack (l : AmSn) (bs : Bytes) : Except DecodeError (Nack × Bool × Bytes) :=
  match l, bs with
  | .twelve, b1 :: b2 :: r =>
    match decodeNackTail (bit b2 3) (bit b2 2) r with
    | .error e => .error e
    | .ok (so, rg, r') => .ok (⟨b1.toNat * 16 + field b2 5 4, so, rg⟩, bit b2 4, r')
  | .eighteen, b1 :: b2 :: b3 :: r =>
    match decodeNackTail (bit b3 5) (bit b3 4) r with
    | .error e => .error e
    | .ok (so, rg, r') =>
      .ok (⟨b1.toNat * 1024 + b2.toNat * 4 + field b3 7 2, so, rg⟩, bit b3 6, r')
  | _, _ => .error (.truncated 2 bs.length)

/-- Decodes NACK sets while `E1` says that one follows; `fuel` bounds the number of sets. -/
def decodeNacks (l : AmSn) : Nat → Bool → Bytes → Except DecodeError (List Nack × Bytes)
  | _, false, bs => .ok ([], bs)
  | 0, true, _ => .error (.invalid "too many NACK sets")
  | f + 1, true, bs =>
    match decodeNack l bs with
    | .error e => .error e
    | .ok (n, more, r) =>
      match decodeNacks l f more r with
      | .error e => .error e
      | .ok (ns, r') => .ok (n :: ns, r')

/-- Decodes a STATUS PDU and returns the octets left after the last NACK set. A reserved
`CPT` value or `D/C = 1` is rejected (clauses 6.2.3.9 and 5.6.1). -/
@[req "REQ-38322-5.6.1-001" "REQ-38322-5.6.1-002"]
def decodeStatus (l : AmSn) (bs : Bytes) : Except DecodeError (Status × Bytes) :=
  match l, bs with
  | .twelve, b1 :: b2 :: b3 :: r =>
    if bit b1 8 = true then .error (.invalid "data PDU is not a STATUS PDU")
    else if field b1 5 3 ≠ 0 then .error (.invalid "reserved CPT")
    else
      match decodeNacks l r.length (bit b3 8) r with
      | .error e => .error e
      | .ok (ns, r') => .ok (⟨field b1 1 4 * 256 + b2.toNat, ns⟩, r')
  | .eighteen, b1 :: b2 :: b3 :: r =>
    if bit b1 8 = true then .error (.invalid "data PDU is not a STATUS PDU")
    else if field b1 5 3 ≠ 0 then .error (.invalid "reserved CPT")
    else
      match decodeNacks l r.length (bit b3 2) r with
      | .error e => .error e
      | .ok (ns, r') =>
        .ok (⟨field b1 1 4 * 16384 + b2.toNat * 64 + field b3 3 6, ns⟩, r')
  | _, _ => .error (.truncated 3 bs.length)

/-! ### Round trip of the STATUS PDU -/

theorem decodeNackTail_tail (n : Nack) (r : Bytes) (hw : ∀ a b, n.so = some (a, b) → a < 65536 ∧ b < 65536)
    (hr : ∀ rg, n.range = some rg → 1 ≤ rg ∧ rg < 256) :
    decodeNackTail n.so.isSome n.range.isSome (n.tail ++ r) = .ok (n.so, n.range, r) := by
  obtain ⟨sn, so, range⟩ := n
  cases so with
  | none =>
    cases range with
    | none => simp [Nack.tail, decodeNackTail]
    | some rg =>
      have := hr rg rfl
      simp (disch := omega) [Nack.tail, decodeNackTail, toNat_octet]
      omega
  | some ab =>
    obtain ⟨a, b⟩ := ab
    have h1 := hw a b rfl
    cases range with
    | none =>
      simp (disch := omega) [Nack.tail, decodeNackTail, toNat_octet]
      omega
    | some rg =>
      have := hr rg rfl
      simp (disch := omega) [Nack.tail, decodeNackTail, toNat_octet]
      have e3 : rg ≠ 0 := by have := this.1; omega
      simp [Nat.div_add_mod', e3]

theorem nackBits12 {x : Nat} (hx : x < 16) (m a c : Bool) :
    field (octet (x * 16 + (b2n m * 8 + b2n a * 4 + b2n c * 2))) 5 4 = x ∧
    bit (octet (x * 16 + (b2n m * 8 + b2n a * 4 + b2n c * 2))) 4 = m ∧
    bit (octet (x * 16 + (b2n m * 8 + b2n a * 4 + b2n c * 2))) 3 = a ∧
    bit (octet (x * 16 + (b2n m * 8 + b2n a * 4 + b2n c * 2))) 2 = c := by
  cases m <;> cases a <;> cases c <;>
    simp (disch := omega) [b2n, bit, field, toNat_octet] <;> omega

theorem nackBits18 {x : Nat} (hx : x < 4) (m a c : Bool) :
    field (octet (x * 64 + (b2n m * 8 + b2n a * 4 + b2n c * 2) * 4)) 7 2 = x ∧
    bit (octet (x * 64 + (b2n m * 8 + b2n a * 4 + b2n c * 2) * 4)) 6 = m ∧
    bit (octet (x * 64 + (b2n m * 8 + b2n a * 4 + b2n c * 2) * 4)) 5 = a ∧
    bit (octet (x * 64 + (b2n m * 8 + b2n a * 4 + b2n c * 2) * 4)) 4 = c := by
  cases m <;> cases a <;> cases c <;>
    simp (disch := omega) [b2n, bit, field, toNat_octet] <;> omega

theorem decodeNack_encode (l : AmSn) (more : Bool) (n : Nack) (r : Bytes) (h : n.wf l) :
    decodeNack l (n.encode l more ++ r) = .ok (n, more, r) := by
  obtain ⟨hsn, hso, hrg⟩ := h
  have ht := decodeNackTail_tail n r hso hrg
  cases l
  · simp only [AmSn.modulus, AmSn.bits] at hsn
    have hb := nackBits12 (x := n.sn % 16) (by omega) more n.so.isSome n.range.isSome
    simp only [Nack.encode, decodeNack, List.cons_append, List.append_assoc]
    have hb1 : (octet (n.sn / 16)).toNat = n.sn / 16 := toNat_octet (by omega)
    simp only [hb.2.2.1, hb.2.2.2, ht, hb.2.1, hb.1, hb1]
    have : n.sn / 16 * 16 + n.sn % 16 = n.sn := by omega
    simp [this]
  · simp only [AmSn.modulus, AmSn.bits] at hsn
    have hb := nackBits18 (x := n.sn % 4) (by omega) more n.so.isSome n.range.isSome
    simp only [Nack.encode, decodeNack, List.cons_append, List.append_assoc]
    have hb1 : (octet (n.sn / 1024)).toNat = n.sn / 1024 := toNat_octet (by omega)
    have hb2 : (octet (n.sn / 4 % 256)).toNat = n.sn / 4 % 256 := toNat_octet (by omega)
    simp only [hb.2.2.1, hb.2.2.2, ht, hb.2.1, hb.1, hb1, hb2]
    have : n.sn / 1024 * 1024 + n.sn / 4 % 256 * 4 + n.sn % 4 = n.sn := by omega
    simp [this]

theorem decodeNacks_encode (l : AmSn) (ns : List Nack) (hw : ∀ n ∈ ns, n.wf l) :
    ∀ (f : Nat) (r : Bytes), ns.length ≤ f →
      decodeNacks l f (!ns.isEmpty) (encodeNacks l ns ++ r) = .ok (ns, r) := by
  induction ns with
  | nil => intro f r _; simp [decodeNacks, encodeNacks]
  | cons n ns ih =>
    intro f r hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have h1 := decodeNack_encode l (!ns.isEmpty) n (encodeNacks l ns ++ r)
      (hw n (List.mem_cons_self))
    have h2 := ih (fun m hm => hw m (List.mem_cons_of_mem _ hm)) f' r (by simpa using hf)
    have hm : (!(n :: ns).isEmpty) = true := rfl
    rw [hm]
    simp only [encodeNacks, List.append_assoc, decodeNacks, h1]
    rw [h2]

theorem length_le_encodeNacks (l : AmSn) (ns : List Nack) : ns.length ≤ (encodeNacks l ns).length := by
  induction ns with
  | nil => simp [encodeNacks]
  | cons n ns ih =>
    simp only [encodeNacks, List.length_append, List.length_cons]
    have : 2 ≤ (n.encode l (!ns.isEmpty)).length := by
      cases l <;> simp [Nack.encode]
    omega

/-- Round trip of the STATUS PDU codec: the decoder returns the PDU and the octets that
follow it. -/
theorem decodeStatus_encode (l : AmSn) (s : Status) (rest : Bytes) (h : s.wf l) :
    decodeStatus l (s.encode l ++ rest) = .ok (s, rest) := by
  obtain ⟨hack, hw⟩ := h
  have hlen := length_le_encodeNacks l s.nacks
  have key := decodeNacks_encode l s.nacks hw
  obtain ⟨ack, ns⟩ := s
  simp only at hack hw hlen key
  cases l
  · simp only [AmSn.modulus, AmSn.bits] at hack
    have hb1 : (octet (ack / 256)).toNat = ack / 256 := toNat_octet (by omega)
    have h3 : bit (octet (b2n (!ns.isEmpty) * 128)) 8 = !ns.isEmpty ∧ True := by
      cases ns <;> simp [b2n, bit, field, toNat_octet]
    have hf : field (octet (ack / 256)) 5 3 = 0 ∧ bit (octet (ack / 256)) 8 = false ∧
        field (octet (ack / 256)) 1 4 = ack / 256 := by
      simp only [bit, field, toNat_octet (by omega : ack / 256 < 256)]
      refine ⟨by omega, ?_, by omega⟩
      simp; omega
    simp only [Status.encode, decodeStatus, List.cons_append, hf.2.1, h3.1, hf.1, hb1]
    simp only [List.length_append]
    rw [key (List.length (encodeNacks AmSn.twelve ns) + List.length rest) rest (by omega)]
    have hb2 : (octet (ack % 256)).toNat = ack % 256 := toNat_octet (by omega)
    simp [hf.2.2, hb2]
    omega
  · simp only [AmSn.modulus, AmSn.bits] at hack
    have hb1 : (octet (ack / 64 % 256)).toNat = ack / 64 % 256 := toNat_octet (by omega)
    have hf : field (octet (ack / 16384)) 5 3 = 0 ∧ bit (octet (ack / 16384)) 8 = false ∧
        field (octet (ack / 16384)) 1 4 = ack / 16384 := by
      simp only [bit, field, toNat_octet (by omega : ack / 16384 < 256)]
      refine ⟨by omega, ?_, by omega⟩
      simp; omega
    have h3 : ∀ e : Bool, bit (octet (ack % 64 * 4 + b2n e * 2)) 2 = e ∧
        field (octet (ack % 64 * 4 + b2n e * 2)) 3 6 = ack % 64 := by
      intro e
      cases e <;> simp (disch := omega) [b2n, bit, field, toNat_octet] <;> omega
    simp only [Status.encode, decodeStatus, List.cons_append, hf.2.1, (h3 _).1, hf.1, hb1,
      (h3 _).2]
    simp only [List.length_append]
    rw [key (List.length (encodeNacks AmSn.eighteen ns) + List.length rest) rest (by omega)]
    simp [hf.2.2]
    omega

/-! ## AM PDUs (data or control) -/

/-- An RLC PDU of an AM entity: an AMD PDU or a STATUS PDU, told apart by the D/C field
(table 6.2.3.6-1). -/
inductive AmPdu where
  | data (x : Amd)
  | status (s : Status)
  deriving Repr, DecidableEq

/-- Encodes an AM PDU. -/
def AmPdu.encode (l : AmSn) : AmPdu → Bytes
  | .data x => x.encode l
  | .status s => s.encode l

/-- Well-formed AM PDU. -/
def AmPdu.wf (l : AmSn) : AmPdu → Prop
  | .data x => x.wf l
  | .status s => s.wf l

/-- Decodes an AM PDU delimited by MAC. The octets after the last NACK set of a STATUS PDU
are ignored. Reserved or invalid values make the decoder fail, and the PDU is discarded by
the entity (clause 5.6.1). -/
@[req "REQ-38322-5.6.1-001" "REQ-38322-5.6.1-002"]
def decodeAmPdu (l : AmSn) (bs : Bytes) : Except DecodeError AmPdu :=
  match bs with
  | [] => .error (.truncated 1 0)
  | b1 :: _ =>
    if bit b1 8 = true then (decodeAmd l bs).map .data
    else (decodeStatus l bs).map (fun p => .status p.1)

theorem amd_encode_dc (l : AmSn) (x : Amd) (h : x.wf l) :
    ∃ b r, x.encode l = b :: r ∧ bit b 8 = true := by
  obtain ⟨hd, hsn, hso, hso0⟩ := h
  have hc := SI.code_lt x.si
  have hp := b2n_le x.p
  cases l
  · simp only [AmSn.modulus, AmSn.bits] at hsn
    exact ⟨_, _, rfl, (bit_amd (p := b2n x.p) (si := x.si.code) (a := x.sn / 256)
      (by omega) hc (by omega)).1⟩
  · simp only [AmSn.modulus, AmSn.bits] at hsn
    exact ⟨_, _, rfl, (bit_amd (p := b2n x.p) (si := x.si.code) (a := x.sn / 65536)
      (by omega) hc (by omega)).1⟩

theorem status_encode_dc (l : AmSn) (s : Status) (h : s.wf l) :
    ∃ b r, s.encode l = b :: r ∧ bit b 8 = false := by
  obtain ⟨hack, _⟩ := h
  cases l
  · simp only [AmSn.modulus, AmSn.bits] at hack
    refine ⟨_, _, rfl, ?_⟩
    simp only [bit, field, toNat_octet (by omega : s.ackSn / 256 < 256)]
    simp; omega
  · simp only [AmSn.modulus, AmSn.bits] at hack
    refine ⟨_, _, rfl, ?_⟩
    simp only [bit, field, toNat_octet (by omega : s.ackSn / 16384 < 256)]
    simp; omega

/-- Round trip of the AM PDU codec on a whole PDU. -/
theorem decodeAmPdu_encode (l : AmSn) (x : AmPdu) (h : x.wf l) :
    decodeAmPdu l (x.encode l) = .ok x := by
  cases x with
  | data d =>
    obtain ⟨b, r, he, hb⟩ := amd_encode_dc l d h
    simp only [AmPdu.encode, he, decodeAmPdu, hb, if_true]
    rw [← he, decodeAmd_encodeAmd l d h]; rfl
  | status s =>
    obtain ⟨b, r, he, hb⟩ := status_encode_dc l s h
    simp only [AmPdu.encode, he, decodeAmPdu, hb]
    have := decodeStatus_encode l s [] h
    rw [List.append_nil, he] at this
    simp only [this]; rfl

end FiveGLean.TS38322
