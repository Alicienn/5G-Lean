/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38415.Common

/-!
# TS 38.415 clause 5.5.2.2: UL PDU SESSION INFORMATION frame (PDU type 1)

Octets (figure 5.5.2.2-1):

1. PDU type (=1, bits 8-5), QMP (bit 4), DL Delay Ind. (bit 3), UL Delay Ind. (bit 2),
   SNP (bit 1)
2. N3/N9 Delay Ind. (bit 8), New IE Flag (bit 7), QFI (bits 6-1)
3. DL Sending Time Stamp Repeated, DL Received Time Stamp, UL Sending Time Stamp
   (8 octets each, all three present iff QMP = 1)
4. DL Delay Result (4 octets, iff DL Delay Ind. = 1), UL Delay Result (4 octets, iff
   UL Delay Ind. = 1)
5. UL QFI Sequence Number (3 octets, iff SNP = 1)
6. N3/N9 Delay Result (4 octets, iff N3/N9 Delay Ind. = 1)
7. New IE Flags octet (iff New IE Flag = 1), possibly followed by its extension octets,
   then the new IEs the flags announce: D1 UL PDCP Delay Result Ind (1 octet),
   UL Congestion Information (2), DL Congestion Information (2), UL Available
   Bitrate (4), DL Available Bitrate (4)
8. padding (0-3 octets)
-/

namespace FiveGLean.TS38415

open FiveGLean.Core FiveGLean.Core.Bytes

/-- The three time stamps announced by QMP = 1, 64 bits each (clauses 5.5.3.10-12). -/
structure UlQmp where
  /-- DL Sending Time Stamp Repeated. -/
  dlSendingRepeated : Nat
  /-- DL Received Time Stamp. -/
  dlReceived : Nat
  /-- UL Sending Time Stamp. -/
  ulSending : Nat
  deriving Repr, DecidableEq

/-- The New IE Flags octet (clause 5.5.2.2, appendix A.1) and the new IEs it announces. -/
structure UlNewIe where
  /-- Extension octets of the flags (7 flag bits each; the Extension Flag of each octet is
  implied by whether another extension octet follows, appendix A.1). -/
  extFlags : List Nat
  /-- D1 UL PDCP Delay Result Ind (flag bit 0), present iff announced. -/
  d1 : Option Bool
  /-- UL Congestion Information, 0..10000 (flag bit 1). -/
  ulCong : Option Nat
  /-- DL Congestion Information, 0..10000 (flag bit 2). -/
  dlCong : Option Nat
  /-- UL Available Bitrate in kbps, 0..4 000 000 000 (flag bit 3). -/
  ulAbr : Option Nat
  /-- DL Available Bitrate in kbps, 0..4 000 000 000 (flag bit 4). -/
  dlAbr : Option Nat
  deriving Repr, DecidableEq

/-- A UL PDU SESSION INFORMATION frame. -/
structure UlInfo where
  /-- QoS Flow Identifier, 6 bits. -/
  qfi : Nat
  /-- Time stamps, present iff QMP = 1. -/
  qmp : Option UlQmp
  /-- DL Delay Result (32 bits), present iff DL Delay Ind. = 1. -/
  dlDelay : Option Nat
  /-- UL Delay Result (32 bits), present iff UL Delay Ind. = 1. -/
  ulDelay : Option Nat
  /-- UL QFI Sequence Number (24 bits), present iff SNP = 1. -/
  ulSn : Option Nat
  /-- N3/N9 Delay Result (32 bits), present iff N3/N9 Delay Ind. = 1. -/
  n3n9 : Option Nat
  /-- New IE Flags octet and new IEs, present iff New IE Flag = 1. -/
  newIe : Option UlNewIe
  deriving Repr, DecidableEq

/-! ## Encoding -/

/-- Octets encoding the extension flags: every octet but the last has its Extension Flag
(bit 8) set. -/
def encChain : List Nat → Bytes
  | [] => []
  | [v] => [octet v]
  | v :: w :: ws => octet (128 + v) :: encChain (w :: ws)

/-- Encoding of the optional `UlQmp`. -/
def encQmp : Option UlQmp → Bytes
  | none => []
  | some q => beEncode 8 q.dlSendingRepeated ++ beEncode 8 q.dlReceived ++ beEncode 8 q.ulSending

/-- Range of a congestion information field. -/
def wfCong : Option Nat → Prop
  | none => True
  | some n => n ≤ 10000

/-- Range of an available bitrate field. -/
def wfAbr : Option Nat → Prop
  | none => True
  | some n => n ≤ 4000000000

namespace UlNewIe

/-- Value ranges (clauses 5.5.3.25-28). -/
def wf (n : UlNewIe) : Prop :=
  (∀ v ∈ n.extFlags, v < 128) ∧ wfCong n.ulCong ∧ wfCong n.dlCong ∧ wfAbr n.ulAbr ∧
    wfAbr n.dlAbr

/-- The New IE Flags octet: bit 8 is the Extension Flag, bits 5..1 announce the new IEs. -/
def flagsOctet (n : UlNewIe) : UInt8 :=
  octet (128 * bnat (!n.extFlags.isEmpty) + 16 * bnat n.dlAbr.isSome + 8 * bnat n.ulAbr.isSome +
    4 * bnat n.dlCong.isSome + 2 * bnat n.ulCong.isSome + bnat n.d1.isSome)

/-- Octet carrying D1 UL PDCP Delay Result Ind in bit 1, spare bits 0. -/
def d1Octet : Option Bool → Bytes
  | none => []
  | some d => [octet (bnat d)]

/-- Encoding. -/
def encode (n : UlNewIe) : Bytes :=
  flagsOctet n :: encChain n.extFlags ++ d1Octet n.d1 ++ encOpt 2 n.ulCong ++ encOpt 2 n.dlCong ++
    encOpt 4 n.ulAbr ++ encOpt 4 n.dlAbr

end UlNewIe

/-- Encoding of the optional new IE part. -/
def encNewIe : Option UlNewIe → Bytes
  | none => []
  | some n => n.encode

namespace UlInfo

/-- Value ranges of clause 5.5.3. -/
def wf (x : UlInfo) : Prop :=
  x.qfi < 64 ∧
  (match x.qmp with
    | none => True
    | some q => q.dlSendingRepeated < 2 ^ 64 ∧ q.dlReceived < 2 ^ 64 ∧ q.ulSending < 2 ^ 64) ∧
  wfOpt 4 x.dlDelay ∧ wfOpt 4 x.ulDelay ∧ wfOpt 3 x.ulSn ∧ wfOpt 4 x.n3n9 ∧
  (match x.newIe with
    | none => True
    | some n => n.wf)

/-- First octet: PDU type 1, QMP, DL Delay Ind., UL Delay Ind., SNP. -/
def oct1 (x : UlInfo) : UInt8 :=
  octet (16 + 8 * bnat x.qmp.isSome + 4 * bnat x.dlDelay.isSome + 2 * bnat x.ulDelay.isSome +
    bnat x.ulSn.isSome)

/-- Second octet: N3/N9 Delay Ind., New IE Flag, QFI. -/
def oct2 (x : UlInfo) : UInt8 :=
  octet (128 * bnat x.n3n9.isSome + 64 * bnat x.newIe.isSome + x.qfi)

/-- The frame without padding. -/
def body (x : UlInfo) : Bytes :=
  [x.oct1, x.oct2] ++ encQmp x.qmp ++ encOpt 4 x.dlDelay ++ encOpt 4 x.ulDelay ++
    encOpt 3 x.ulSn ++ encOpt 4 x.n3n9 ++ encNewIe x.newIe

/-- Wire encoding with a future extension and the padding after it. -/
@[req "REQ-38415-5.5.1-003" "REQ-38415-5.5.3.5-001" "REQ-38415-5.5.1-002"]
def encodeExt (x : UlInfo) (ext : Bytes) : Bytes :=
  x.body ++ ext ++ padding (x.body.length + ext.length)

/-- Wire encoding with no future extension; spare bits are 0 (clause 5.5.1, 5.5.3.2). -/
@[req "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
def encode (x : UlInfo) : Bytes := encodeExt x []

end UlInfo

/-! ## Decoding -/

/-- Reads the extension octets of the New IE Flags octet. `fuel` bounds the number of octets. -/
def extChain : Nat → Decoder (List Nat)
  | 0 => Decoder.fail (.invalid "New IE Flags extension too long")
  | n + 1 => do
    let b ← Decoder.byte
    if bit b 8 then do
      let rest ← extChain n
      pure (field b 1 7 :: rest)
    else pure [field b 1 7]

/-- Reads extension octets until one has its Extension Flag clear. -/
def extChainAll : Decoder (List Nat) := fun bs => extChain bs.length bs

/-- Reads the time stamps when QMP = 1. -/
def qmpDec (flag : Bool) : Decoder (Option UlQmp) :=
  if flag then do
    let a ← Decoder.beNat 8
    let b ← Decoder.beNat 8
    let c ← Decoder.beNat 8
    pure (some ⟨a, b, c⟩)
  else pure none

/-- Reads the New IE Flags octet and the new IEs it announces. -/
def newIeDec : Decoder UlNewIe := do
  let f ← Decoder.byte
  let ext ← (if bit f 8 then extChainAll else pure [])
  let d1 ← (if bit f 1 then do
      let b ← Decoder.byte
      pure (some (bit b 1))
    else pure none)
  let ulCong ← optNat (bit f 2) 2
  let dlCong ← optNat (bit f 3) 2
  let ulAbr ← optNat (bit f 4) 4
  let dlAbr ← optNat (bit f 5) 4
  pure ⟨ext, d1, ulCong, dlCong, ulAbr, dlAbr⟩

/-- Reads the New IE part when the New IE Flag is set. -/
def newIeOpt (flag : Bool) : Decoder (Option UlNewIe) :=
  if flag then do
    let n ← newIeDec
    pure (some n)
  else pure none

/-- Reads the defined fields of a UL PDU SESSION INFORMATION frame (no padding). Spare
bits are not checked. A frame whose PDU type is not 1 is rejected. -/
def ulBody : Decoder UlInfo := do
  let b1 ← Decoder.byte
  if field b1 5 4 ≠ 1 then Decoder.fail (.invalid "PDU type is not 1 (UL PDU SESSION INFORMATION)")
  else
  let b2 ← Decoder.byte
  let qmp ← qmpDec (bit b1 4)
  let dlDelay ← optNat (bit b1 3) 4
  let ulDelay ← optNat (bit b1 2) 4
  let ulSn ← optNat (bit b1 1) 3
  let n3n9 ← optNat (bit b2 8) 4
  let newIe ← newIeOpt (bit b2 7)
  pure ⟨field b2 1 6, qmp, dlDelay, ulDelay, ulSn, n3n9, newIe⟩

/-- Decoder of one UL PDU SESSION INFORMATION frame followed by other data. -/
def UlInfo.decode : Decoder UlInfo := padded ulBody

/-- Decoder of a complete frame: the defined fields are read, any future extension and
padding are removed and returned (clause 5.5.1). -/
@[req "REQ-38415-5.5.1-002" "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
def UlInfo.decodeFrame (bs : Bytes) : Except DecodeError (UlInfo × Bytes) :=
  ulBody bs

/-! ## Round trip -/

theorem oct_low7 : ∀ v, v < 128 → bit (octet v) 8 = false ∧ field (octet v) 1 7 = v := by decide

theorem oct_ext7 : ∀ v, v < 128 → bit (octet (128 + v)) 8 = true ∧ field (octet (128 + v)) 1 7 = v := by
  decide

theorem extChain_append : ∀ (xs : List Nat), xs ≠ [] → (∀ v ∈ xs, v < 128) → ∀ (n : Nat) (rest : Bytes),
    xs.length ≤ n → extChain n (encChain xs ++ rest) = .ok (xs, rest) := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons v ws ih =>
    intro _ hv n rest hn
    have hv0 := hv v (by simp)
    cases ws with
    | nil =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨a, b⟩ := oct_low7 v hv0
      simp only [encChain, List.singleton_append, extChain]
      rw [Decoder.bind_ok (Decoder.byte_cons _ _), a, b]
      simp
    | cons w ws' =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      obtain ⟨a, b⟩ := oct_ext7 v hv0
      simp only [encChain, List.cons_append, extChain]
      rw [Decoder.bind_ok (Decoder.byte_cons _ _), a, b]
      simp only [ite_true]
      have := ih (by simp) (fun u hu => hv u (by simp_all)) m rest (by simp at hn ⊢; omega)
      rw [Decoder.bind_ok this]
      rfl

theorem extChainAll_append (xs : List Nat) (h0 : xs ≠ []) (hv : ∀ v ∈ xs, v < 128) (rest : Bytes) :
    extChainAll (encChain xs ++ rest) = .ok (xs, rest) := by
  unfold extChainAll
  apply extChain_append xs h0 hv _ rest
  have : xs.length ≤ (encChain xs).length := by
    clear h0 hv
    induction xs with
    | nil => simp [encChain]
    | cons v ws ih =>
      cases ws with
      | nil => simp [encChain]
      | cons w ws' => simp only [encChain, List.length_cons] at ih ⊢; omega
  simp; omega

theorem qmp_append (o : Option UlQmp)
    (h : match o with | none => True | some q => q.dlSendingRepeated < 2 ^ 64 ∧ q.dlReceived < 2 ^ 64 ∧ q.ulSending < 2 ^ 64)
    (rest : Bytes) : qmpDec o.isSome (encQmp o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some q =>
    obtain ⟨h1, h2, h3⟩ := h
    have e : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
    simp only [qmpDec, encQmp, Option.isSome_some, ite_true, List.append_assoc]
    rw [Decoder.bind_ok (Decoder.beNat_append 8 _ _ (by rw [e]; exact h1)),
      Decoder.bind_ok (Decoder.beNat_append 8 _ _ (by rw [e]; exact h2)),
      Decoder.bind_ok (Decoder.beNat_append 8 _ _ (by rw [e]; exact h3))]
    rfl

theorem flags_bits (e a b c d f : Bool) :
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 8 = e ∧
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 5 = a ∧
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 4 = b ∧
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 3 = c ∧
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 2 = d ∧
    bit (octet (128 * bnat e + 16 * bnat a + 8 * bnat b + 4 * bnat c + 2 * bnat d + bnat f)) 1 = f := by
  cases e <;> cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide

theorem d1_bit (d : Bool) : bit (octet (bnat d)) 1 = d := by cases d <;> decide

theorem wfCong_opt {o : Option Nat} (h : wfCong o) : wfOpt 2 o := by
  cases o with
  | none => trivial
  | some n => simp only [wfCong, wfOpt] at *; omega

theorem wfAbr_opt {o : Option Nat} (h : wfAbr o) : wfOpt 4 o := by
  cases o with
  | none => trivial
  | some n => simp only [wfAbr, wfOpt] at *; omega

theorem d1_dec (o : Option Bool) (rest : Bytes) :
    ((if o.isSome then do
        let b ← Decoder.byte
        pure (some (bit b 1))
      else pure none) : Decoder (Option Bool)) (UlNewIe.d1Octet o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some d =>
    simp only [UlNewIe.d1Octet, Option.isSome_some, ite_true, List.singleton_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _), d1_bit]
    rfl

theorem newIeDec_append (n : UlNewIe) (h : n.wf) (rest : Bytes) :
    newIeDec (n.encode ++ rest) = .ok (n, rest) := by
  obtain ⟨hx, hc1, hc2, ha1, ha2⟩ := h
  obtain ⟨b8, b5, b4, b3, b2, b1⟩ := flags_bits (!n.extFlags.isEmpty) n.dlAbr.isSome n.ulAbr.isSome
    n.dlCong.isSome n.ulCong.isSome n.d1.isSome
  have e : n.flagsOctet = octet (128 * bnat (!n.extFlags.isEmpty) + 16 * bnat n.dlAbr.isSome +
      8 * bnat n.ulAbr.isSome + 4 * bnat n.dlCong.isSome + 2 * bnat n.ulCong.isSome +
      bnat n.d1.isSome) := rfl
  rw [← e] at b8 b5 b4 b3 b2 b1
  simp only [UlNewIe.encode, List.cons_append, List.append_assoc]
  unfold newIeDec
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [b8, b5, b4, b3, b2, b1]
  have hext : ((if (!n.extFlags.isEmpty) = true then extChainAll else pure []) : Decoder (List Nat))
      (encChain n.extFlags ++ (UlNewIe.d1Octet n.d1 ++ (encOpt 2 n.ulCong ++ (encOpt 2 n.dlCong ++
        (encOpt 4 n.ulAbr ++ (encOpt 4 n.dlAbr ++ rest)))))) =
      .ok (n.extFlags, UlNewIe.d1Octet n.d1 ++ (encOpt 2 n.ulCong ++ (encOpt 2 n.dlCong ++
        (encOpt 4 n.ulAbr ++ (encOpt 4 n.dlAbr ++ rest))))) := by
    cases hw : n.extFlags with
    | nil => simp [encChain]
    | cons v vs =>
      simp only [List.isEmpty_cons, Bool.not_false, ite_true]
      rw [← hw]
      exact extChainAll_append _ (by simp [hw]) hx _
  rw [Decoder.bind_ok hext, Decoder.bind_ok (d1_dec _ _),
    Decoder.bind_ok (optNat_append 2 _ (wfCong_opt hc1) _),
    Decoder.bind_ok (optNat_append 2 _ (wfCong_opt hc2) _),
    Decoder.bind_ok (optNat_append 4 _ (wfAbr_opt ha1) _),
    Decoder.bind_ok (optNat_append 4 _ (wfAbr_opt ha2) _)]
  rfl

theorem ul_oct1 (a b c d : Bool) :
    field (octet (16 + 8 * bnat a + 4 * bnat b + 2 * bnat c + bnat d)) 5 4 = 1 ∧
    bit (octet (16 + 8 * bnat a + 4 * bnat b + 2 * bnat c + bnat d)) 4 = a ∧
    bit (octet (16 + 8 * bnat a + 4 * bnat b + 2 * bnat c + bnat d)) 3 = b ∧
    bit (octet (16 + 8 * bnat a + 4 * bnat b + 2 * bnat c + bnat d)) 2 = c ∧
    bit (octet (16 + 8 * bnat a + 4 * bnat b + 2 * bnat c + bnat d)) 1 = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem ul_oct2 (p r : Bool) : ∀ q, q < 64 →
    bit (octet (128 * bnat p + 64 * bnat r + q)) 8 = p ∧
    bit (octet (128 * bnat p + 64 * bnat r + q)) 7 = r ∧
    field (octet (128 * bnat p + 64 * bnat r + q)) 1 6 = q := by
  cases p <;> cases r <;> decide

theorem newIeOpt_append (o : Option UlNewIe) (h : match o with | none => True | some n => n.wf)
    (rest : Bytes) : newIeOpt o.isSome (encNewIe o ++ rest) = .ok (o, rest) := by
  cases o with
  | none => rfl
  | some n =>
    simp only [newIeOpt, encNewIe, Option.isSome_some, ite_true]
    rw [Decoder.bind_ok (newIeDec_append n h rest)]
    rfl

/-- Defined fields of a well-formed frame decode back, whatever follows. -/
theorem ulBody_append (x : UlInfo) (hx : x.wf) (r : Bytes) :
    ulBody (x.body ++ r) = .ok (x, r) := by
  obtain ⟨hq, hqmp, hd, hu, hs, hn, hnew⟩ := hx
  obtain ⟨a1, a2, a3, a4, a5⟩ := ul_oct1 x.qmp.isSome x.dlDelay.isSome x.ulDelay.isSome x.ulSn.isSome
  obtain ⟨c1, c2, c3⟩ := ul_oct2 x.n3n9.isSome x.newIe.isSome x.qfi hq
  have e1 : x.oct1 = octet (16 + 8 * bnat x.qmp.isSome + 4 * bnat x.dlDelay.isSome +
      2 * bnat x.ulDelay.isSome + bnat x.ulSn.isSome) := rfl
  have e2 : x.oct2 = octet (128 * bnat x.n3n9.isSome + 64 * bnat x.newIe.isSome + x.qfi) := rfl
  rw [← e1] at a1 a2 a3 a4 a5
  rw [← e2] at c1 c2 c3
  simp only [UlInfo.body, List.cons_append, List.nil_append, List.append_assoc]
  unfold ulBody
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a1, ne_eq, not_true_eq_false, ite_false]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
  simp only [a2, a3, a4, a5, c1, c2, c3]
  rw [Decoder.bind_ok (qmp_append _ hqmp _), Decoder.bind_ok (optNat_append 4 _ hd _),
    Decoder.bind_ok (optNat_append 4 _ hu _), Decoder.bind_ok (optNat_append 3 _ hs _),
    Decoder.bind_ok (optNat_append 4 _ hn _), Decoder.bind_ok (newIeOpt_append _ hnew _)]
  cases x
  rfl

/-- Round trip of the UL PDU SESSION INFORMATION codec (frame followed by any bytes). -/
@[req "REQ-38415-5.5.3.5-001" "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
theorem UlInfo.decode_encode (x : UlInfo) (hx : x.wf) (rest : Bytes) :
    UlInfo.decode (x.encode ++ rest) = .ok (x, rest) := by
  have e : x.encode ++ rest = x.body ++ padding x.body.length ++ rest := by
    simp [UlInfo.encode, UlInfo.encodeExt]
  rw [e]
  exact padded_append (fun r => ulBody_append x hx r) rest

/-- A receiver that removes a future extension (and the padding after it) decodes the
defined fields unchanged (clause 5.5.1). -/
@[req "REQ-38415-5.5.1-002" "REQ-38415-5.5.3.5-001"]
theorem UlInfo.decodeFrame_encodeExt (x : UlInfo) (hx : x.wf) (ext : Bytes) :
    UlInfo.decodeFrame (x.encodeExt ext) =
      .ok (x, ext ++ padding (x.body.length + ext.length)) := by
  simp only [UlInfo.decodeFrame, UlInfo.encodeExt, List.append_assoc]
  exact ulBody_append x hx _

/-- The total length of an encoded frame is `n * 4 - 2`. -/
@[req "REQ-38415-5.5.3.5-001"]
theorem UlInfo.length_encodeExt (x : UlInfo) (ext : Bytes) :
    (x.encodeExt ext).length % 4 = 2 := by
  have := padLen_total (x.body.length + ext.length)
  simp only [UlInfo.encodeExt, List.length_append, length_padding]
  omega

/-- The spare bits of the D1 octet (bits 8 to 2) are not interpreted by the receiver. -/
@[req "REQ-38415-5.5.1-001" "REQ-38415-5.5.3.2-001"]
theorem d1_spare_ignored {b b' : UInt8} (h : b.toNat % 2 = b'.toNat % 2) :
    bit b 1 = bit b' 1 := by
  simp [bit, field, h]

end FiveGLean.TS38415
