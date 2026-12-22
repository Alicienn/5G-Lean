/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38425.Bits

/-!
# NR user plane protocol frames (TS 38.425 clause 5.5)

Typed frames for PDU type 0 (DL USER DATA), 1 (DL DATA DELIVERY STATUS) and
2 (ASSISTANCE INFORMATION DATA), with encoders, decoders and round-trip proofs.

Conventions (clause 5.5.1): bit 7 is sent first, multi-octet fields are
big-endian, spare bits are sent as 0 and not checked by the receiver, and the
frame carries 0 to 3 padding octets so that its length is `4n - 2` (clause
5.5.3.24). An optional field is present exactly when its flag is set, so a
frame is a record of `Option`s and the flags are derived by the encoder.
Everything after the last known field (padding, Future Extension) is ignored by
the decoder (clause 5.5.1, Annex A.1).
-/

namespace FiveGLean.TS38425

open FiveGLean.Core FiveGLean.Core.Bytes Decoder

/-! ## Optional fields and counted lists -/

/-- Encode an optional field. -/
def optEnc {α : Type} (o : Option α) (f : α → Bytes) : Bytes :=
  match o with
  | none => []
  | some a => f a

/-- Decode a field whose presence is given by a flag. -/
def optDec {α : Type} (p : Bool) (d : Decoder α) : Decoder (Option α) :=
  if p then do let a ← d; pure (some a) else pure none

theorem optDec_enc {α : Type} {d : Decoder α} {f : α → Bytes} {o : Option α} {p : Bool}
    (hp : o.isSome = p) (rest : Bytes)
    (h : ∀ a, o = some a → d (f a ++ rest) = .ok (a, rest)) :
    optDec p d (optEnc o f ++ rest) = .ok (o, rest) := by
  cases o with
  | none => subst hp; simp [optDec, optEnc]
  | some a =>
    subst hp
    simp only [optDec, optEnc, Option.isSome_some, ite_true]
    rw [bind_ok (h a rfl)]; rfl

/-- A list of pairs of `k1`-octet and `k2`-octet integers. -/
def pairsEnc (k1 k2 : Nat) (l : List (Nat × Nat)) : Bytes :=
  l.flatMap (fun p => beEncode k1 p.1 ++ beEncode k2 p.2)

/-- Decode `n` pairs. -/
def pairsDec (k1 k2 : Nat) : Nat → Decoder (List (Nat × Nat))
  | 0 => pure []
  | n + 1 => do
    let a ← Decoder.beNat k1
    let b ← Decoder.beNat k2
    let r ← pairsDec k1 k2 n
    pure ((a, b) :: r)

theorem pairsDec_enc (k1 k2 : Nat) :
    ∀ (l : List (Nat × Nat)) (rest : Bytes), (∀ p ∈ l, p.1 < 256 ^ k1 ∧ p.2 < 256 ^ k2) →
      pairsDec k1 k2 l.length (pairsEnc k1 k2 l ++ rest) = .ok (l, rest)
  | [], rest, _ => by simp [pairsDec, pairsEnc]
  | (a, b) :: t, rest, h => by
    have ha := (h (a, b) (by simp)).1
    have hb := (h (a, b) (by simp)).2
    have ht := pairsDec_enc k1 k2 t rest (fun p hp => h p (by simp [hp]))
    simp only [pairsEnc, List.flatMap_cons, List.length_cons, pairsDec] at *
    rw [List.append_assoc, List.append_assoc]
    rw [bind_ok (beNat_append k1 a _ ha), bind_ok (beNat_append k2 b _ hb),
        bind_ok ht]
    rfl

/-- Count (one octet) followed by the pairs. -/
def countedEnc (k1 k2 : Nat) (l : List (Nat × Nat)) : Bytes :=
  beEncode 1 l.length ++ pairsEnc k1 k2 l

/-- Decode a counted list. -/
def countedDec (k1 k2 : Nat) : Decoder (List (Nat × Nat)) := do
  let n ← Decoder.beNat 1
  pairsDec k1 k2 n

theorem countedDec_enc (k1 k2 : Nat) (l : List (Nat × Nat)) (rest : Bytes)
    (hn : l.length < 256) (h : ∀ p ∈ l, p.1 < 256 ^ k1 ∧ p.2 < 256 ^ k2) :
    countedDec k1 k2 (countedEnc k1 k2 l ++ rest) = .ok (l, rest) := by
  unfold countedDec countedEnc
  rw [List.append_assoc, bind_ok (beNat_append 1 l.length _ (by simpa using hn))]
  exact pairsDec_enc k1 k2 l rest h


/-- Value ranges of clause 5.5.3: NR PDCP sequence numbers have 18 bits, NR-U
sequence numbers 24 bits. -/
def sn18 : Nat := 2 ^ 18

/-- Value range of an NR-U sequence number. -/
def sn24 : Nat := 2 ^ 24

/-- Counted list well-formedness: number of entries within `[1, maxN]`. -/
def countOk {α : Type} (maxN : Nat) (l : List α) : Prop := 1 ≤ l.length ∧ l.length ≤ maxN

/-! ## DL USER DATA (PDU type 0, clause 5.5.2.1) -/

/-- DL USER DATA frame. The flags of the figure are derived from the `Option`
fields: `DL Flush` from `discardSn`, `DL Discard Blocks` from `discardBlocks`,
`Report Delivered` from `reportSn`, `BSSI` from `bssize`, `TTNBI` from `ttnb`,
the bits of the New IE Flags octet from `retransSn`, `retransBlocks` and
`rtPolling`, and the octet itself (and the New IE Flag of octet 2) is present
exactly when one of them is. -/
structure DlUserData where
  reportPolling : Bool
  discardSn : Option Nat
  /-- (start SN, block size) pairs. -/
  discardBlocks : Option (List (Nat × Nat))
  reqOutOfSeq : Bool
  reportSn : Option Nat
  userDataExists : Bool
  assistPolling : Bool
  retransFlag : Bool
  nruSn : Nat
  bssize : Option Nat
  ttnb : Option Nat
  retransSn : Option Nat
  retransBlocks : Option (List (Nat × Nat))
  /-- DL Remaining Time based Polling Indicator. -/
  rtPolling : Option Bool
  deriving DecidableEq, Repr

namespace DlUserData

/-- Whether the New IE Flags octet is present. -/
def newIe (f : DlUserData) : Bool :=
  f.retransSn.isSome || f.retransBlocks.isSome || f.rtPolling.isSome

/-- Well-formed values: the value ranges of clause 5.5.3. -/
def wf (f : DlUserData) : Prop :=
  f.nruSn < sn24 ∧
  (∀ n, f.discardSn = some n → n < sn18) ∧
  (∀ l, f.discardBlocks = some l →
    countOk 244 l ∧ ∀ p ∈ l, p.1 < sn18 ∧ 1 ≤ p.2 ∧ p.2 < 256) ∧
  (∀ n, f.reportSn = some n → n < sn24) ∧
  (∀ n, f.bssize = some n → n < sn24) ∧
  (∀ n, f.ttnb = some n → n < 65536) ∧
  (∀ n, f.retransSn = some n → n < sn18) ∧
  (∀ l, f.retransBlocks = some l →
    countOk 244 l ∧ ∀ p ∈ l, p.1 < sn18 ∧ 1 ≤ p.2 ∧ p.2 < 256)

/-- Encoder (without padding). -/
def encode (f : DlUserData) : Bytes :=
  mk4 0 false f.discardBlocks.isSome f.discardSn.isSome f.reportPolling ::
  mk8 f.newIe f.bssize.isSome f.ttnb.isSome f.reqOutOfSeq f.reportSn.isSome f.userDataExists
      f.assistPolling f.retransFlag ::
  (beEncode 3 f.nruSn ++ optEnc f.discardSn (beEncode 3) ++
   optEnc f.discardBlocks (countedEnc 3 1) ++ optEnc f.reportSn (beEncode 3) ++
   optEnc f.bssize (beEncode 3) ++ optEnc f.ttnb (beEncode 2) ++
   optEnc (if f.newIe then some (mk8 false false false false false f.rtPolling.isSome
      f.retransBlocks.isSome f.retransSn.isSome) else none) (fun b => [b]) ++
   optEnc f.retransSn (beEncode 3) ++ optEnc f.retransBlocks (countedEnc 3 1) ++
   optEnc f.rtPolling (fun b => [mk8 false false false false false false false b]))

/-- Decoder (reads the frame, leaves padding and Future Extension). -/
def decode : Decoder DlUserData := do
  let b1 ← Decoder.byte
  let b2 ← Decoder.byte
  let nruSn ← Decoder.beNat 3
  let discardSn ← optDec (bitAt b1 1) (Decoder.beNat 3)
  let discardBlocks ← optDec (bitAt b1 2) (countedDec 3 1)
  let reportSn ← optDec (bitAt b2 3) (Decoder.beNat 3)
  let bssize ← optDec (bitAt b2 6) (Decoder.beNat 3)
  let ttnb ← optDec (bitAt b2 5) (Decoder.beNat 2)
  let fl ← optDec (bitAt b2 7) Decoder.byte
  let fb := fl.getD 0
  let retransSn ← optDec (bitAt fb 0) (Decoder.beNat 3)
  let retransBlocks ← optDec (bitAt fb 1) (countedDec 3 1)
  let rtPolling ← optDec (bitAt fb 2) (do let x ← Decoder.byte; pure (bitAt x 0))
  pure { reportPolling := bitAt b1 0, discardSn, discardBlocks, reqOutOfSeq := bitAt b2 4,
         reportSn, userDataExists := bitAt b2 2, assistPolling := bitAt b2 1,
         retransFlag := bitAt b2 0, nruSn, bssize, ttnb, retransSn, retransBlocks, rtPolling }

theorem decode_encode (f : DlUserData) (rest : Bytes) (h : f.wf) :
    decode (encode f ++ rest) = .ok (f, rest) := by
  obtain ⟨hsn, hds, hdb, hrs, hbs, htt, hrt, hrb⟩ := h
  have e1 := mk4_bits 0 false f.discardBlocks.isSome f.discardSn.isSome f.reportPolling
  have e2 := mk8_bits f.newIe f.bssize.isSome f.ttnb.isSome f.reqOutOfSeq f.reportSn.isSome
    f.userDataExists f.assistPolling f.retransFlag
  have e3 := mk8_bits false false false false false f.rtPolling.isSome f.retransBlocks.isSome
    f.retransSn.isSome
  obtain ⟨_, a3, a2, a1, a0⟩ := e1
  obtain ⟨c7, c6, c5, c4, c3, c2, c1, c0⟩ := e2
  obtain ⟨d7, d6, d5, d4, d3, d2, d1, d0⟩ := e3
  simp only [encode, decode, List.cons_append, List.append_assoc]
  rw [bind_ok (byte_cons _ _), bind_ok (byte_cons _ _)]
  rw [bind_ok (beNat_append 3 f.nruSn _ (by unfold sn24 at hsn; omega))]
  rw [a1, a2, c3, c6, c5, c7]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hds a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun l hl => countedDec_enc 3 1 l _ (by have := (hdb l hl).1; unfold countOk at this; omega) (fun p hp => by have := (hdb l hl).2 p hp; unfold sn18 at this; simp; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hrs a ha; unfold sn24 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hbs a ha; unfold sn24 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 2 a _ (by have := htt a ha; show a < 256 ^ 2; omega)))]
  have hfl : ∀ b : Option UInt8, b = (if f.newIe then some (mk8 false false false false false
      f.rtPolling.isSome f.retransBlocks.isSome f.retransSn.isSome) else none) →
      b.isSome = f.newIe := by
    intro b hb; subst hb; cases f.newIe <;> rfl
  rw [bind_ok (optDec_enc (by cases f.newIe <;> rfl) _
    (fun a ha => by simp [Decoder.byte]))]
  have hn0 : f.newIe = false → f.retransSn.isSome = false ∧ f.retransBlocks.isSome = false ∧
      f.rtPolling.isSome = false := by
    intro h; unfold newIe at h; simp only [Bool.or_eq_false_iff] at h; exact ⟨h.1.1, h.1.2, h.2⟩
  have gk0 : bitAt ((if f.newIe = true then some (mk8 false false false false false f.rtPolling.isSome f.retransBlocks.isSome f.retransSn.isSome) else none).getD 0) 0 = f.retransSn.isSome := by
    by_cases hn : f.newIe = true
    · rw [ite_eq_left hn]; simpa using d0
    · have hn' : f.newIe = false := by simpa using hn
      obtain ⟨h0, h1, h2⟩ := hn0 hn'
      rw [ite_eq_right hn]; simp [h0, bitAt]
  have gk1 : bitAt ((if f.newIe = true then some (mk8 false false false false false f.rtPolling.isSome f.retransBlocks.isSome f.retransSn.isSome) else none).getD 0) 1 = f.retransBlocks.isSome := by
    by_cases hn : f.newIe = true
    · rw [ite_eq_left hn]; simpa using d1
    · have hn' : f.newIe = false := by simpa using hn
      obtain ⟨h0, h1, h2⟩ := hn0 hn'
      rw [ite_eq_right hn]; simp [h1, bitAt]
  have gk2 : bitAt ((if f.newIe = true then some (mk8 false false false false false f.rtPolling.isSome f.retransBlocks.isSome f.retransSn.isSome) else none).getD 0) 2 = f.rtPolling.isSome := by
    by_cases hn : f.newIe = true
    · rw [ite_eq_left hn]; simpa using d2
    · have hn' : f.newIe = false := by simpa using hn
      obtain ⟨h0, h1, h2⟩ := hn0 hn'
      rw [ite_eq_right hn]; simp [h2, bitAt]
  rw [gk0, gk1, gk2]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hrt a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun l hl => countedDec_enc 3 1 l _ (by have := (hrb l hl).1; unfold countOk at this; omega) (fun p hp => by have := (hrb l hl).2 p hp; unfold sn18 at this; simp; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => by
    show (do let x ← Decoder.byte; pure (bitAt x 0) : Decoder Bool) _ = _
    rw [List.singleton_append, bind_ok (byte_cons _ _)]
    have := (mk8_bits false false false false false false false a).2.2.2.2.2.2.2
    rw [this]; rfl))]
  rw [a0, c4, c2, c1, c0]
  rfl

end DlUserData

/-! ## DL DATA DELIVERY STATUS (PDU type 1, clause 5.5.2.2) -/

/-- DL DATA DELIVERY STATUS frame. Flags are derived from the `Option` fields
(`Highest Transmitted/Delivered NR PDCP SN Ind`, `Lost Packet Report`,
`Feedback Delay Ind.`, `NR-U SN Ind.`, `Delivered NR PDCP SN Range Ind`,
`Data rate Ind.`, `Retransmitted NR PDCP SN Ind`,
`Delivered Retransmitted NR PDCP SN Ind`, `Cause Report`). -/
structure DlDataDeliveryStatus where
  highestTransmitted : Option Nat
  highestDelivered : Option Nat
  finalFrame : Bool
  /-- Lost NR-U sequence number ranges (start, end). -/
  lostRanges : Option (List (Nat × Nat))
  feedbackDelay : Option Nat
  pollingFrameSn : Option Nat
  /-- Successfully delivered out of sequence PDCP SN ranges (start, end). -/
  deliveredRanges : Option (List (Nat × Nat))
  desiredRate : Option Nat
  retransmittedSn : Option Nat
  deliveredRetransSn : Option Nat
  cause : Option Nat
  desiredBuffer : Nat
  deriving DecidableEq, Repr

namespace DlDataDeliveryStatus

/-- Well-formed values (value ranges of clause 5.5.3). -/
def wf (f : DlDataDeliveryStatus) : Prop :=
  f.desiredBuffer < 2 ^ 32 ∧
  (∀ n, f.highestTransmitted = some n → n < sn18) ∧
  (∀ n, f.highestDelivered = some n → n < sn18) ∧
  (∀ l, f.lostRanges = some l → countOk 161 l ∧ ∀ p ∈ l, p.1 < sn24 ∧ p.2 < sn24) ∧
  (∀ n, f.feedbackDelay = some n → n < 2 ^ 32) ∧
  (∀ n, f.pollingFrameSn = some n → n < sn24) ∧
  (∀ l, f.deliveredRanges = some l → countOk 255 l ∧ ∀ p ∈ l, p.1 < sn18 ∧ p.2 < sn18) ∧
  (∀ n, f.desiredRate = some n → n < 2 ^ 32) ∧
  (∀ n, f.retransmittedSn = some n → n < sn18) ∧
  (∀ n, f.deliveredRetransSn = some n → n < sn18) ∧
  (∀ n, f.cause = some n → n < 256)

/-- Encoder (without padding). -/
def encode (f : DlDataDeliveryStatus) : Bytes :=
  mk4 1 f.highestTransmitted.isSome f.highestDelivered.isSome f.finalFrame f.lostRanges.isSome ::
  mk8 false f.feedbackDelay.isSome f.pollingFrameSn.isSome f.deliveredRanges.isSome
      f.desiredRate.isSome f.retransmittedSn.isSome f.deliveredRetransSn.isSome f.cause.isSome ::
  (beEncode 4 f.desiredBuffer ++ optEnc f.desiredRate (beEncode 4) ++
   optEnc f.lostRanges (countedEnc 3 3) ++ optEnc f.highestDelivered (beEncode 3) ++
   optEnc f.highestTransmitted (beEncode 3) ++ optEnc f.cause (beEncode 1) ++
   optEnc f.deliveredRetransSn (beEncode 3) ++ optEnc f.retransmittedSn (beEncode 3) ++
   optEnc f.deliveredRanges (countedEnc 3 3) ++ optEnc f.pollingFrameSn (beEncode 3) ++
   optEnc f.feedbackDelay (beEncode 4))

/-- Decoder. -/
def decode : Decoder DlDataDeliveryStatus := do
  let b1 ← Decoder.byte
  let b2 ← Decoder.byte
  let desiredBuffer ← Decoder.beNat 4
  let desiredRate ← optDec (bitAt b2 3) (Decoder.beNat 4)
  let lostRanges ← optDec (bitAt b1 0) (countedDec 3 3)
  let highestDelivered ← optDec (bitAt b1 2) (Decoder.beNat 3)
  let highestTransmitted ← optDec (bitAt b1 3) (Decoder.beNat 3)
  let cause ← optDec (bitAt b2 0) (Decoder.beNat 1)
  let deliveredRetransSn ← optDec (bitAt b2 1) (Decoder.beNat 3)
  let retransmittedSn ← optDec (bitAt b2 2) (Decoder.beNat 3)
  let deliveredRanges ← optDec (bitAt b2 4) (countedDec 3 3)
  let pollingFrameSn ← optDec (bitAt b2 5) (Decoder.beNat 3)
  let feedbackDelay ← optDec (bitAt b2 6) (Decoder.beNat 4)
  pure { highestTransmitted, highestDelivered, finalFrame := bitAt b1 1, lostRanges, feedbackDelay,
         pollingFrameSn, deliveredRanges, desiredRate, retransmittedSn, deliveredRetransSn, cause,
         desiredBuffer }

theorem decode_encode (f : DlDataDeliveryStatus) (rest : Bytes) (h : f.wf) :
    decode (encode f ++ rest) = .ok (f, rest) := by
  obtain ⟨hb, hht, hhd, hlr, hfd, hps, hdr, hrate, hrt, hdt, hc⟩ := h
  have e1 := mk4_bits 1 f.highestTransmitted.isSome f.highestDelivered.isSome f.finalFrame
    f.lostRanges.isSome
  have e2 := mk8_bits false f.feedbackDelay.isSome f.pollingFrameSn.isSome
    f.deliveredRanges.isSome f.desiredRate.isSome f.retransmittedSn.isSome
    f.deliveredRetransSn.isSome f.cause.isSome
  obtain ⟨_, a3, a2, a1, a0⟩ := e1
  obtain ⟨_, c6, c5, c4, c3, c2, c1, c0⟩ := e2
  simp only [encode, decode, List.cons_append, List.append_assoc]
  rw [bind_ok (byte_cons _ _), bind_ok (byte_cons _ _)]
  rw [bind_ok (beNat_append 4 f.desiredBuffer _ (by show _ < 256 ^ 4; omega))]
  rw [c3, a0, a2, a3, c0, c1, c2, c4, c5, c6]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hrate a ha; show _ < 256 ^ 4; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun l hl => countedDec_enc 3 3 l _ (by have := (hlr l hl).1; unfold countOk at this; omega) (fun p hp => by have := (hlr l hl).2 p hp; unfold sn24 at this; simp; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hhd a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hht a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 1 a _ (by have := hc a ha; show _ < 256 ^ 1; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hdt a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hrt a ha; unfold sn18 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun l hl => countedDec_enc 3 3 l _ (by have := (hdr l hl).1; unfold countOk at this; omega) (fun p hp => by have := (hdr l hl).2 p hp; unfold sn18 at this; simp; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 3 a _ (by have := hps a ha; unfold sn24 at this; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hfd a ha; show _ < 256 ^ 4; omega)))]
  rw [a1]
  rfl

end DlDataDeliveryStatus

/-! ## ASSISTANCE INFORMATION DATA (PDU type 2, clause 5.5.2.3) -/

/-- Entries of Assistance Information Type with their Radio Quality Assistance
Information octets. -/
def entriesEnc (l : List (Nat × Bytes)) : Bytes :=
  l.flatMap (fun e => beEncode 1 e.1 ++ beEncode 1 e.2.length ++ e.2)

/-- Decode `n` entries. -/
def entriesDec : Nat → Decoder (List (Nat × Bytes))
  | 0 => pure []
  | n + 1 => do
    let t ← Decoder.beNat 1
    let k ← Decoder.beNat 1
    let info ← Decoder.take k
    let r ← entriesDec n
    pure ((t, info) :: r)

theorem entriesDec_enc :
    ∀ (l : List (Nat × Bytes)) (rest : Bytes), (∀ e ∈ l, e.1 < 256 ∧ e.2.length < 256) →
      entriesDec l.length (entriesEnc l ++ rest) = .ok (l, rest)
  | [], rest, _ => by simp [entriesDec, entriesEnc]
  | (t, info) :: l, rest, h => by
    have h1 := (h (t, info) (by simp)).1
    have h2 := (h (t, info) (by simp)).2
    have ht := entriesDec_enc l rest (fun e he => h e (by simp [he]))
    simp only [entriesEnc, List.flatMap_cons, List.length_cons, entriesDec] at *
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    rw [bind_ok (beNat_append 1 t _ (by show _ < 256 ^ 1; omega)),
        bind_ok (beNat_append 1 info.length _ (by show _ < 256 ^ 1; omega)),
        bind_ok (take_append_of_length rfl _), bind_ok ht]
    rfl

theorem entriesBlock_enc (l : List (Nat × Bytes)) (r : Bytes) (hlen : l.length < 256)
    (h : ∀ e ∈ l, e.1 < 256 ∧ e.2.length < 256) :
    (do let n ← Decoder.beNat 1; entriesDec n : Decoder (List (Nat × Bytes)))
      ((beEncode 1 l.length ++ entriesEnc l) ++ r) = .ok (l, r) := by
  rw [List.append_assoc, bind_ok (beNat_append 1 l.length _ (by show _ < 256 ^ 1; omega))]
  exact entriesDec_enc l r h

/-- Radio Quality Assistance Information length rule of clause 5.5.3.44: one
octet for the types 1 to 5, four octets for type 7. -/
@[req "REQ-38425-5.5.3.44-001"]
def rqaiLenOk (e : Nat × Bytes) : Prop :=
  (1 ≤ e.1 ∧ e.1 ≤ 5 → e.2.length = 1) ∧ (e.1 = 7 → e.2.length = 4)

/-- ASSISTANCE INFORMATION DATA frame. `pdcpDuplSuggestion` and `psiDiscard`
carry the value bit of the suggestion when the matching indication bit is set. -/
structure AssistanceInfo where
  pdcpDuplSuggestion : Option Bool
  entries : Option (List (Nat × Bytes))
  ulDelay : Option Nat
  dlDelay : Option Nat
  ulCongestion : Option Nat
  dlCongestion : Option Nat
  ulBitrate : Option Nat
  dlBitrate : Option Nat
  psiDiscard : Option Bool
  deriving DecidableEq, Repr

namespace AssistanceInfo

/-- Well-formed values (value ranges of clause 5.5.3). -/
def wf (f : AssistanceInfo) : Prop :=
  (∀ l, f.entries = some l → countOk 255 l ∧ ∀ e ∈ l, e.1 < 256 ∧ e.2.length < 256 ∧ rqaiLenOk e) ∧
  (∀ n, f.ulDelay = some n → n < 2 ^ 32) ∧ (∀ n, f.dlDelay = some n → n < 2 ^ 32) ∧
  (∀ n, f.ulCongestion = some n → n ≤ 10000) ∧ (∀ n, f.dlCongestion = some n → n ≤ 10000) ∧
  (∀ n, f.ulBitrate = some n → n ≤ 4000000000) ∧ (∀ n, f.dlBitrate = some n → n ≤ 4000000000)

/-- Encoder (without padding). -/
def encode (f : AssistanceInfo) : Bytes :=
  mk4 2 f.pdcpDuplSuggestion.isSome f.entries.isSome f.ulDelay.isSome f.dlDelay.isSome ::
  mk8 false f.ulBitrate.isSome f.dlBitrate.isSome f.psiDiscard.isSome (f.psiDiscard.getD false)
      f.ulCongestion.isSome f.dlCongestion.isSome (f.pdcpDuplSuggestion.getD false) ::
  (optEnc f.entries (fun l => beEncode 1 l.length ++ entriesEnc l) ++
   optEnc f.ulDelay (beEncode 4) ++ optEnc f.dlDelay (beEncode 4) ++
   optEnc f.ulCongestion (beEncode 2) ++ optEnc f.dlCongestion (beEncode 2) ++
   optEnc f.ulBitrate (beEncode 4) ++ optEnc f.dlBitrate (beEncode 4))

/-- Decoder. -/
def decode : Decoder AssistanceInfo := do
  let b1 ← Decoder.byte
  let b2 ← Decoder.byte
  let entries ← optDec (bitAt b1 2) (do let n ← Decoder.beNat 1; entriesDec n)
  let ulDelay ← optDec (bitAt b1 1) (Decoder.beNat 4)
  let dlDelay ← optDec (bitAt b1 0) (Decoder.beNat 4)
  let ulCongestion ← optDec (bitAt b2 2) (Decoder.beNat 2)
  let dlCongestion ← optDec (bitAt b2 1) (Decoder.beNat 2)
  let ulBitrate ← optDec (bitAt b2 6) (Decoder.beNat 4)
  let dlBitrate ← optDec (bitAt b2 5) (Decoder.beNat 4)
  pure { pdcpDuplSuggestion := if bitAt b1 3 then some (bitAt b2 0) else none, entries,
         ulDelay, dlDelay, ulCongestion, dlCongestion, ulBitrate, dlBitrate,
         psiDiscard := if bitAt b2 4 then some (bitAt b2 3) else none }

theorem decode_encode (f : AssistanceInfo) (rest : Bytes) (h : f.wf) :
    decode (encode f ++ rest) = .ok (f, rest) := by
  obtain ⟨hen, hud, hdd, huc, hdc, hub, hdb⟩ := h
  have e1 := mk4_bits 2 f.pdcpDuplSuggestion.isSome f.entries.isSome f.ulDelay.isSome
    f.dlDelay.isSome
  have e2 := mk8_bits false f.ulBitrate.isSome f.dlBitrate.isSome f.psiDiscard.isSome
    (f.psiDiscard.getD false) f.ulCongestion.isSome f.dlCongestion.isSome
    (f.pdcpDuplSuggestion.getD false)
  obtain ⟨_, a3, a2, a1, a0⟩ := e1
  obtain ⟨_, c6, c5, c4, c3, c2, c1, c0⟩ := e2
  simp only [encode, decode, List.cons_append, List.append_assoc]
  rw [bind_ok (byte_cons _ _), bind_ok (byte_cons _ _)]
  rw [a2, a1, a0, c2, c1, c6, c5, a3, c4, c3, c0]
  rw [bind_ok (optDec_enc rfl _ (fun l hl => by
    have h := hen l hl
    have hlen : l.length < 256 := by have := h.1; unfold countOk at this; omega
    exact entriesBlock_enc l _ hlen (fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1⟩)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hud a ha; show _ < 256 ^ 4; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hdd a ha; show _ < 256 ^ 4; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 2 a _ (by have := huc a ha; show _ < 256 ^ 2; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 2 a _ (by have := hdc a ha; show _ < 256 ^ 2; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hub a ha; show _ < 256 ^ 4; omega)))]
  rw [bind_ok (optDec_enc rfl _ (fun a ha => beNat_append 4 a _ (by have := hdb a ha; show _ < 256 ^ 4; omega)))]
  have hb : ∀ o : Option Bool, (if o.isSome = true then some (o.getD false) else none) = o := by
    intro o; cases o <;> rfl
  rw [hb, hb]
  rfl

end AssistanceInfo

/-! ## Frames, padding and length (clauses 5.5.1, 5.5.3.24) -/

/-- An NR user plane protocol frame (header part). -/
inductive Frame where
  | dlUserData (f : DlUserData)
  | dlDataDeliveryStatus (f : DlDataDeliveryStatus)
  | assistanceInfo (f : AssistanceInfo)
  deriving DecidableEq, Repr

namespace Frame

/-- Frame body without padding. -/
def body : Frame → Bytes
  | .dlUserData f => f.encode
  | .dlDataDeliveryStatus f => f.encode
  | .assistanceInfo f => f.encode

/-- Number of padding octets: the frame length must be `4n - 2` (clause
5.5.3.24), that is congruent to 2 modulo 4. -/
def padLen (n : Nat) : Nat := (6 - n % 4) % 4

/-- Encoded frame: body then zero padding. -/
def encode (f : Frame) : Bytes := f.body ++ List.replicate (padLen f.body.length) 0

/-- Well-formedness: value ranges of the fields. -/
def wf : Frame → Prop
  | .dlUserData f => f.wf
  | .dlDataDeliveryStatus f => f.wf
  | .assistanceInfo f => f.wf

/-- PDU type nibble of the first octet (99 for an empty input). -/
def typeOf : Bytes → Nat
  | [] => 99
  | b :: _ => nibbleHi b

/-- Decoder: dispatch on the PDU type (clause 5.5.3.1); types 3 to 15 are
reserved. Octets after the known fields (padding, Future Extension) are
ignored, spare bits are not checked. -/
def decode (bs : Bytes) : Except DecodeError Frame :=
  match typeOf bs with
  | 0 => (DlUserData.decode bs).map (fun r => .dlUserData r.1)
  | 1 => (DlDataDeliveryStatus.decode bs).map (fun r => .dlDataDeliveryStatus r.1)
  | 2 => (AssistanceInfo.decode bs).map (fun r => .assistanceInfo r.1)
  | 99 => .error (.truncated 1 0)
  | _ => .error (.invalid "reserved PDU type")

/-- The receiver removes any octets that follow the known fields (Future
Extension, padding): decoding a well-formed frame body followed by any octets
gives the frame. -/
@[req "REQ-38425-5.5.1-003" "REQ-38425-5.5.3.24-001"]
theorem decode_body (f : Frame) (h : f.wf) (ext : Bytes) : decode (f.body ++ ext) = .ok f := by
  cases f with
  | dlUserData f =>
    have := DlUserData.decode_encode f ext h
    have ht : typeOf (f.encode ++ ext) = 0 := by
      unfold DlUserData.encode; exact (mk4_bits 0 _ _ _ _).1
    unfold body decode
    rw [ht, this]; rfl
  | dlDataDeliveryStatus f =>
    have := DlDataDeliveryStatus.decode_encode f ext h
    have ht : typeOf (f.encode ++ ext) = 1 := by
      unfold DlDataDeliveryStatus.encode; exact (mk4_bits 1 _ _ _ _).1
    unfold body decode
    rw [ht, this]; rfl
  | assistanceInfo f =>
    have := AssistanceInfo.decode_encode f ext h
    have ht : typeOf (f.encode ++ ext) = 2 := by
      unfold AssistanceInfo.encode; exact (mk4_bits 2 _ _ _ _).1
    unfold body decode
    rw [ht, this]; rfl

/-- Round trip: decoding the encoding of a well-formed frame gives the frame. -/
theorem decode_encode (f : Frame) (h : f.wf) : decode f.encode = .ok f :=
  decode_body f h _

/-- Size rule of clause 5.5.1: the frame, including a payload of `payload`
octets after the header part, does not exceed 1018 octets. -/
@[req "REQ-38425-5.5.1-002"]
def sizeOk (f : Frame) (payload : Nat) : Prop := f.encode.length + payload ≤ 1018

/-- A frame that can be sent: value ranges respected and size rule met. -/
def sendable (f : Frame) (payload : Nat) : Prop := f.wf ∧ f.sizeOk payload

/-- Sendable frames are decoded back. -/
theorem decode_sendable (f : Frame) (payload : Nat) (h : f.sendable payload) :
    decode f.encode = .ok f := decode_encode f h.1

/-- Every encoded frame has length `4n - 2`: padding octets are appended at the
end of the frame so that the length is congruent to 2 modulo 4. -/
@[req "REQ-38425-5.5.1-004"]
theorem encode_length (f : Frame) : f.encode.length % 4 = 2 := by
  simp only [encode, List.length_append, List.length_replicate, padLen]
  omega

/-- Spare bits are sent as 0 (clause 5.5.1): the spare bit of octet 1 of DL USER
DATA and of octet 2 of the two other frames. -/
@[req "REQ-38425-5.5.1-001" "REQ-38425-5.5.3.2-001"]
theorem spare_zero (f : Frame) :
    match f with
    | .dlUserData _ => bitAt (f.body.getD 0 0) 3 = false
    | .dlDataDeliveryStatus _ => bitAt (f.body.getD 1 0) 7 = false
    | .assistanceInfo _ => bitAt (f.body.getD 1 0) 7 = false := by
  cases f with
  | dlUserData f => exact (mk4_bits 0 _ _ _ _).2.1
  | dlDataDeliveryStatus f => exact (mk8_bits false _ _ _ _ _ _ _).1
  | assistanceInfo f => exact (mk8_bits false _ _ _ _ _ _ _).1

end Frame

end FiveGLean.TS38425
