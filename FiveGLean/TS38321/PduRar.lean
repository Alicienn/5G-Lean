/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.Pdu

/-!
# TS 38.321 clauses 6.1.5, 6.1.5a, 6.2.2, 6.2.2a, 6.2.3, 6.2.3a: Random Access Response PDUs

In plain words: during random access the network answers a preamble with a MAC
PDU made of subPDUs. A subheader is one octet: `E/T/R/R/BI` (a backoff
indicator), `E/T/RAPID` (the answered preamble). A subheader with a RAPID is
followed by a fixed 7-octet MAC RAR (timing advance, UL grant, temporary
C-RNTI), except when the preamble was a request for system information (the
RAPID alone is then the acknowledgement). The MSGB PDU of the two-step random
access adds a successRAR (with the contention resolution identity and the
PUCCH parameters for the HARQ feedback) and MAC SDUs.

The E bit is 1 when another subPDU follows (6.2.2). Padding follows the last
subPDU and its length is implicit in the transport block size (6.1.5), so it is
a number of zero octets here and decoding ignores its content.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Fixed payloads -/

/-- The MAC RAR of figure 6.2.3-1 and the fallbackRAR of figure 6.2.3a-1 (same
layout): TI or R, Timing Advance Command (12 bits), UL Grant (27 bits),
Temporary C-RNTI (16 bits). -/
structure MacRar where
  ti : Nat
  timingAdvance : Nat
  ulGrant : Nat
  tempCRnti : Nat
  deriving Repr, DecidableEq, Inhabited

namespace MacRar

def fmt : Fmt := { hdr := [.v 1, .v 12, .v 27, .v 16] }
def toVal (x : MacRar) : Val := { hdr := [x.ti, x.timingAdvance, x.ulGrant, x.tempCRnti] }
def ofVal (v : Val) : MacRar :=
  { ti := v.hdr.getD 0 0, timingAdvance := v.hdr.getD 1 0, ulGrant := v.hdr.getD 2 0,
    tempCRnti := v.hdr.getD 3 0 }
theorem ofVal_toVal (x : MacRar) : ofVal (toVal x) = x := by cases x; simp [ofVal, toVal]
/-- Encoder (7 octets). -/
def encode (x : MacRar) : Bytes := fmt.encode x.toVal
/-- Decoder of exactly 7 octets. -/
def decode (bs : Bytes) : Except DecodeError MacRar := (fmt.decode bs).map ofVal
def Wf (x : MacRar) : Prop := fmt.Wf x.toVal
theorem fmt_valid : fmt.Valid := by simp [Fmt.Valid, fmt, Layout.width, Layout.Fld.width]
theorem decode_encode (x : MacRar) (h : x.Wf) : decode (encode x) = .ok x := by
  unfold decode encode
  rw [Fmt.decode_encode fmt fmt_valid _ h]
  exact congrArg Except.ok (ofVal_toVal x)

end MacRar

/-- The successRAR of figure 6.2.3a-2 (11 octets). -/
structure SuccessRar where
  ueContentionResolutionIdentity : Nat
  channelAccessCpExt : Nat
  tpc : Nat
  harqFeedbackTimingIndicator : Nat
  pucchResourceIndicator : Nat
  timingAdvance : Nat
  cRnti : Nat
  deriving Repr, DecidableEq, Inhabited

namespace SuccessRar

def fmt : Fmt := { hdr := [.v 48, .r 1, .v 2, .v 2, .v 3, .v 4, .v 12, .v 16] }
def toVal (x : SuccessRar) : Val :=
  { hdr := [x.ueContentionResolutionIdentity, x.channelAccessCpExt, x.tpc,
      x.harqFeedbackTimingIndicator, x.pucchResourceIndicator, x.timingAdvance, x.cRnti] }
def ofVal (v : Val) : SuccessRar :=
  { ueContentionResolutionIdentity := v.hdr.getD 0 0, channelAccessCpExt := v.hdr.getD 1 0,
    tpc := v.hdr.getD 2 0, harqFeedbackTimingIndicator := v.hdr.getD 3 0,
    pucchResourceIndicator := v.hdr.getD 4 0, timingAdvance := v.hdr.getD 5 0,
    cRnti := v.hdr.getD 6 0 }
theorem ofVal_toVal (x : SuccessRar) : ofVal (toVal x) = x := by cases x; simp [ofVal, toVal]
def encode (x : SuccessRar) : Bytes := fmt.encode x.toVal
def decode (bs : Bytes) : Except DecodeError SuccessRar := (fmt.decode bs).map ofVal
def Wf (x : SuccessRar) : Prop := fmt.Wf x.toVal
theorem fmt_valid : fmt.Valid := by simp [Fmt.Valid, fmt, Layout.width, Layout.Fld.width]
theorem decode_encode (x : SuccessRar) (h : x.Wf) : decode (encode x) = .ok x := by
  unfold decode encode
  rw [Fmt.decode_encode fmt fmt_valid _ h]
  exact congrArg Except.ok (ofVal_toVal x)

end SuccessRar

/-! ## RAR PDU (clause 6.1.5) -/

/-- A subPDU of a RAR PDU: a backoff indicator only, a RAPID only (the
acknowledgement of an SI or SIB1 request), or a RAPID with its MAC RAR. -/
inductive RarSub where
  | backoff (bi : Nat)
  | rapidOnly (rapid : Nat)
  | rapidRar (rapid : Nat) (rar : MacRar)
  deriving Repr, DecidableEq

/-- A RAR PDU: subPDUs and `padding` trailing zero octets. -/
structure RarPdu where
  subs : List RarSub
  padding : Nat := 0
  deriving Repr, DecidableEq

/-- First octet of a subheader: `E/T/R/R/BI` (T = 0) or `E/T/RAPID` (T = 1),
reserved bits 0 (6.2.2). -/
def RarSub.header (e : Bool) : RarSub → UInt8
  | .backoff bi => octet ((if e then 128 else 0) + bi)
  | .rapidOnly r => octet ((if e then 128 else 0) + 64 + r)
  | .rapidRar r _ => octet ((if e then 128 else 0) + 64 + r)

def RarSub.body : RarSub → Bytes
  | .rapidRar _ rar => rar.encode
  | _ => []

/-- Encoding of the subPDUs: E = 1 on all but the last. -/
def encodeRarSubs : List RarSub → Bytes
  | [] => []
  | [s] => s.header false :: s.body
  | s :: ss => s.header true :: s.body ++ encodeRarSubs ss

/-- Encoding of a RAR PDU (figure 6.1.5-3). -/
def encodeRar (p : RarPdu) : Bytes :=
  encodeRarSubs p.subs ++ List.replicate p.padding 0

/-- Reads the subPDU whose first octet is `a`; `noRar` tells which RAPIDs are
acknowledgements without MAC RAR (the preambles configured for SI or SIB1
request, 6.2.2). Reserved bits are ignored. -/
def decodeRarOne (noRar : Nat → Bool) (a : UInt8) (r : Bytes) : Except DecodeError (RarSub × Bytes) :=
  if a.toNat / 64 % 2 = 0 then .ok (.backoff (a.toNat % 16), r)
  else
    let rapid := a.toNat % 64
    if noRar rapid then .ok (.rapidOnly rapid, r)
    else if 7 ≤ r.length then
      match MacRar.decode (r.take 7) with
      | .ok rar => .ok (.rapidRar rapid rar, r.drop 7)
      | .error er => .error er
    else .error (.truncated 7 r.length)

/-- The MAC entity ignores the value of the Reserved bits of a Backoff Indicator subheader
`E/T/R/R/BI` of a RAR PDU (clause 6.1.1): two such first octets with the same `E`, `T` and `BI`
are read in the same way, whatever their two `R` bits. -/
@[req "REQ-38321-6.1.1-001"]
theorem decodeRarOne_bi_reserved (noRar : Nat → Bool) (a b : UInt8) (r : Bytes)
    (hT : a.toNat / 64 % 2 = 0) (hET : a.toNat / 64 = b.toNat / 64)
    (hBI : a.toNat % 16 = b.toNat % 16) :
    decodeRarOne noRar a r = decodeRarOne noRar b r := by
  have hT' : b.toNat / 64 % 2 = 0 := by omega
  simp [decodeRarOne, hT, hT', hBI]

/-- Reads subPDUs until one has E = 0. Returns the subPDUs and the remaining
(padding) octets. -/
def decodeRarSubs (noRar : Nat → Bool) : Nat → Bytes → Except DecodeError (List RarSub × Bytes)
  | _, [] => .error (.truncated 1 0)
  | 0, _ => .error (.invalid "too many subPDUs")
  | n + 1, a :: r =>
    match decodeRarOne noRar a r with
    | .error er => .error er
    | .ok (s, r') =>
      if a.toNat / 128 = 1 then
        match decodeRarSubs noRar n r' with
        | .ok (ss, rest) => .ok (s :: ss, rest)
        | .error er => .error er
      else .ok ([s], r')

/-- Decoder of a whole RAR PDU. -/
def decodeRar (noRar : Nat → Bool) (bs : Bytes) : Except DecodeError RarPdu :=
  match decodeRarSubs noRar bs.length bs with
  | .ok (ss, rest) => .ok { subs := ss, padding := rest.length }
  | .error e => .error e

/-- Well-formed subPDU: field widths, RAR present exactly for the preambles that
get one. -/
def RarSub.Wf (noRar : Nat → Bool) : RarSub → Prop
  | .backoff bi => bi < 16
  | .rapidOnly r => r < 64 ∧ noRar r = true
  | .rapidRar r rar => r < 64 ∧ noRar r = false ∧ rar.Wf

/-- Well-formed RAR PDU: one or more subPDUs, a Backoff Indicator subPDU only at
the beginning (6.1.5). -/
def RarPdu.Wf (noRar : Nat → Bool) (p : RarPdu) : Prop :=
  p.subs ≠ [] ∧ (∀ s ∈ p.subs, s.Wf noRar) ∧
  (∀ s ∈ p.subs.tail, ∀ bi, s ≠ .backoff bi)

theorem length_macRar_encode (rar : MacRar) : rar.encode.length = 7 := by
  simp [MacRar.encode, Fmt.encode, Fmt.encodeTail, MacRar.toVal, MacRar.fmt, length_encodeFixed, Layout.width,
    Layout.Fld.width]

theorem RarSub.header_div (e : Bool) (s : RarSub) (hs : ∀ bi, s = .backoff bi → bi < 16)
    (hr : ∀ r rar, s = .rapidRar r rar → r < 64) (hr2 : ∀ r, s = .rapidOnly r → r < 64) :
    (s.header e).toNat / 128 = (if e then 1 else 0) ∧
    (s.header e).toNat / 64 % 2 = (match s with | .backoff _ => 0 | _ => 1) ∧
    (s.header e).toNat % 64 = (match s with | .backoff bi => bi | .rapidOnly r => r | .rapidRar r _ => r) := by
  cases s with
  | backoff bi =>
    have := hs bi rfl
    cases e <;> simp [RarSub.header, toNat_octet, show bi < 256 by omega, show 128 + bi < 256 by omega] <;> omega
  | rapidOnly r =>
    have := hr2 r rfl
    cases e <;> simp [RarSub.header, toNat_octet, show 64 + r < 256 by omega, show 128 + 64 + r < 256 by omega] <;> omega
  | rapidRar r rar =>
    have := hr r rar rfl
    cases e <;> simp [RarSub.header, toNat_octet, show 64 + r < 256 by omega, show 128 + 64 + r < 256 by omega] <;> omega

theorem decodeRarOne_encode (noRar : Nat → Bool) (e : Bool) (s : RarSub) (hw : s.Wf noRar) (rest : Bytes) :
    decodeRarOne noRar (s.header e) (s.body ++ rest) = .ok (s, rest) := by
  have hd := RarSub.header_div e s (fun bi h => by subst h; exact hw)
    (fun r rar h => by subst h; exact hw.1) (fun r h => by subst h; exact hw.1)
  obtain ⟨h1, h2, h3⟩ := hd
  cases s with
  | backoff bi =>
    have : bi < 16 := hw
    simp only [] at h2 h3
    simp [decodeRarOne, h2, RarSub.body]
    omega
  | rapidOnly r =>
    obtain ⟨hr, hn⟩ := hw
    simp only [] at h2 h3
    simp [decodeRarOne, h2, h3, RarSub.body, hn]
  | rapidRar r rar =>
    obtain ⟨hr, hn, hrw⟩ := hw
    simp only [] at h2 h3
    have hl := length_macRar_encode rar
    have e1 : (rar.encode ++ rest).take 7 = rar.encode := by
      rw [← hl]; exact List.take_left' rfl
    have e2 : (rar.encode ++ rest).drop 7 = rest := by
      rw [← hl]; exact List.drop_left' rfl
    simp [decodeRarOne, h2, h3, RarSub.body, hn, hl, e1, e2, MacRar.decode_encode rar hrw]

theorem RarSub.header_div_wf (noRar : Nat → Bool) (e : Bool) (s : RarSub) (hw : s.Wf noRar) :
    (s.header e).toNat / 128 = (if e then 1 else 0) :=
  (RarSub.header_div e s (fun bi h => by subst h; exact hw)
    (fun r rar h => by subst h; exact hw.1) (fun r h => by subst h; exact hw.1)).1

theorem decodeRarSubs_encode (noRar : Nat → Bool) (pad : Bytes) :
    ∀ (ss : List RarSub), ss ≠ [] → (∀ s ∈ ss, s.Wf noRar) →
    ∀ n, ss.length ≤ n →
      decodeRarSubs noRar n (encodeRarSubs ss ++ pad) = .ok (ss, pad) := by
  intro ss
  induction ss with
  | nil => intro h; exact absurd rfl h
  | cons s ss ih =>
    intro _ hw n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hs := hw s (by simp)
    cases ss with
    | nil =>
      have h1 := RarSub.header_div_wf noRar false s hs
      have h := decodeRarOne_encode noRar false s hs pad
      simp only [encodeRarSubs, List.cons_append, decodeRarSubs, h, h1]
      simp
    | cons s2 ss2 =>
      have h1 := RarSub.header_div_wf noRar true s hs
      have h := decodeRarOne_encode noRar true s hs (encodeRarSubs (s2 :: ss2) ++ pad)
      have hrec := ih (by simp) (fun x hx => hw x (by simp_all)) n' (by simpa using hn)
      simp only [encodeRarSubs, List.cons_append, List.append_assoc, decodeRarSubs, h, h1, hrec]
      simp

theorem length_le_encodeRarSubs : ∀ ss : List RarSub, ss.length ≤ (encodeRarSubs ss).length
  | [] => by simp [encodeRarSubs]
  | [s] => by simp [encodeRarSubs]
  | s :: s2 :: ss => by
    have := length_le_encodeRarSubs (s2 :: ss)
    simp only [encodeRarSubs, List.length_cons, List.length_append] at this ⊢
    omega

/-- Round trip of the RAR PDU codec. -/
theorem decodeRar_encodeRar (noRar : Nat → Bool) (p : RarPdu) (h : p.Wf noRar) :
    decodeRar noRar (encodeRar p) = .ok p := by
  obtain ⟨hne, hw, _⟩ := h
  have hlen : p.subs.length ≤ (encodeRar p).length := by
    have := length_le_encodeRarSubs p.subs
    simp [encodeRar]
    omega
  unfold decodeRar
  rw [show encodeRar p = encodeRarSubs p.subs ++ List.replicate p.padding 0 from rfl] at *
  rw [decodeRarSubs_encode noRar _ p.subs hne hw _ hlen]
  cases p; simp

/-! ## MSGB PDU (clause 6.1.5a) -/

/-- A subPDU of an MSGB PDU that precedes the MAC SDUs: a backoff indicator
(`E/T1/T2/R/BI`), a fallbackRAR (`E/T1/RAPID`) or a successRAR
(`E/T1/T2/S/R/R/R/R`); `s` is the S bit announcing MAC SDU subPDUs (6.2.2a). -/
inductive MsgbSub where
  | backoff (bi : Nat)
  | fallback (rapid : Nat) (rar : MacRar)
  | success (s : Bool) (rar : SuccessRar)
  deriving Repr, DecidableEq

/-- An MSGB PDU: the subPDUs for backoff / fallbackRAR / successRAR, then
(when the last one is a successRAR with S = 1) the subPDUs for MAC SDUs and the
optional padding subPDU, which form a DL-style MAC PDU (R/F/LCID/L subheaders,
figure 6.1.2-1, and the R/R/LCID padding subPDU). -/
structure MsgbPdu where
  subs : List MsgbSub
  tail : List SubPdu := []
  deriving Repr, DecidableEq

def MsgbSub.header (e : Bool) : MsgbSub → UInt8
  | .backoff bi => octet ((if e then 128 else 0) + bi)
  | .fallback r _ => octet ((if e then 128 else 0) + 64 + r)
  | .success s _ => octet ((if e then 128 else 0) + 32 + (if s then 16 else 0))

def MsgbSub.body : MsgbSub → Bytes
  | .backoff _ => []
  | .fallback _ rar => rar.encode
  | .success _ rar => rar.encode

def encodeMsgbSubs : List MsgbSub → Bytes
  | [] => []
  | [s] => s.header false :: s.body
  | s :: ss => s.header true :: s.body ++ encodeMsgbSubs ss

/-- Encoding of an MSGB PDU (figures 6.1.5a-4 and 6.1.5a-5). -/
def encodeMsgb (p : MsgbPdu) : Bytes := encodeMsgbSubs p.subs ++ encodePdu .dl p.tail

def decodeMsgbOne (a : UInt8) (r : Bytes) : Except DecodeError (MsgbSub × Bytes) :=
  if a.toNat / 64 % 2 = 1 then
    if 7 ≤ r.length then
      match MacRar.decode (r.take 7) with
      | .ok rar => .ok (.fallback (a.toNat % 64) rar, r.drop 7)
      | .error er => .error er
    else .error (.truncated 7 r.length)
  else if a.toNat / 32 % 2 = 0 then .ok (.backoff (a.toNat % 16), r)
  else if 11 ≤ r.length then
    match SuccessRar.decode (r.take 11) with
    | .ok rar => .ok (.success (a.toNat / 16 % 2 = 1) rar, r.drop 11)
    | .error er => .error er
  else .error (.truncated 11 r.length)

def decodeMsgbSubs : Nat → Bytes → Except DecodeError (List MsgbSub × Bytes)
  | _, [] => .error (.truncated 1 0)
  | 0, _ => .error (.invalid "too many subPDUs")
  | n + 1, a :: r =>
    match decodeMsgbOne a r with
    | .error er => .error er
    | .ok (s, r') =>
      if a.toNat / 128 = 1 then
        match decodeMsgbSubs n r' with
        | .ok (ss, rest) => .ok (s :: ss, rest)
        | .error er => .error er
      else .ok ([s], r')

/-- Decoder of a whole MSGB PDU. -/
def decodeMsgb (bs : Bytes) : Except DecodeError MsgbPdu :=
  match decodeMsgbSubs bs.length bs with
  | .error e => .error e
  | .ok (ss, rest) =>
    match decodePdu .dl rest with
    | .ok t => .ok { subs := ss, tail := t }
    | .error e => .error e

def MsgbSub.Wf : MsgbSub → Prop
  | .backoff bi => bi < 16
  | .fallback r rar => r < 64 ∧ rar.Wf
  | .success _ rar => rar.Wf

/-- Well-formed MSGB PDU (6.1.5a): a backoff subPDU only at the beginning; the
MAC SDU subPDUs exist exactly when the last subPDU is a successRAR with S = 1,
and no other subPDU has S = 1 (at most one successRAR announces them). -/
def MsgbPdu.Wf (p : MsgbPdu) : Prop :=
  p.subs ≠ [] ∧ (∀ s ∈ p.subs, s.Wf) ∧
  (∀ s ∈ p.subs.tail, ∀ bi, s ≠ .backoff bi) ∧
  (∀ s ∈ p.subs.dropLast, ∀ rar, s ≠ .success true rar) ∧
  PduWf .dl p.tail ∧
  ((∃ t ∈ p.tail, t.lcid ≠ .lcid 63) ↔ ∃ rar, p.subs.getLast? = some (.success true rar))

theorem MsgbSub.header_facts (e : Bool) (s : MsgbSub) (hw : s.Wf) :
    (s.header e).toNat / 128 = (if e then 1 else 0) ∧
    (∀ r rar, s = .fallback r rar → (s.header e).toNat / 64 % 2 = 1 ∧ (s.header e).toNat % 64 = r) ∧
    (∀ bi, s = .backoff bi →
      (s.header e).toNat / 64 % 2 = 0 ∧ (s.header e).toNat / 32 % 2 = 0 ∧ (s.header e).toNat % 16 = bi) ∧
    (∀ b rar, s = .success b rar →
      (s.header e).toNat / 64 % 2 = 0 ∧ (s.header e).toNat / 32 % 2 = 1 ∧
      (s.header e).toNat / 16 % 2 = (if b then 1 else 0)) := by
  cases s with
  | backoff bi =>
    have : bi < 16 := hw
    cases e <;> simp [MsgbSub.header, toNat_octet, show bi < 256 by omega,
      show 128 + bi < 256 by omega] <;> omega
  | fallback r rar =>
    have : r < 64 := hw.1
    cases e <;> simp [MsgbSub.header, toNat_octet, show 64 + r < 256 by omega,
      show 128 + 64 + r < 256 by omega] <;> omega
  | success sb rar =>
    cases sb <;> cases e <;> simp [MsgbSub.header, toNat_octet] <;> omega

theorem length_successRar_encode (rar : SuccessRar) : rar.encode.length = 11 := by
  simp [SuccessRar.encode, Fmt.encode, Fmt.encodeTail, SuccessRar.toVal, SuccessRar.fmt, length_encodeFixed,
    Layout.width, Layout.Fld.width]

theorem decodeMsgbOne_encode (e : Bool) (s : MsgbSub) (hw : s.Wf) (rest : Bytes) :
    decodeMsgbOne (s.header e) (s.body ++ rest) = .ok (s, rest) := by
  obtain ⟨h1, hf, hb, hs⟩ := MsgbSub.header_facts e s hw
  cases s with
  | backoff bi =>
    have : bi < 16 := hw
    obtain ⟨h2, h3, h6⟩ := hb bi rfl
    simp [decodeMsgbOne, h2, h3, h6, MsgbSub.body]
  | fallback r rar =>
    obtain ⟨hr, hrw⟩ := hw
    obtain ⟨h2, h5⟩ := hf r rar rfl
    have hl := length_macRar_encode rar
    have e1 : (rar.encode ++ rest).take 7 = rar.encode := by
      rw [← hl]; exact List.take_left' rfl
    have e2 : (rar.encode ++ rest).drop 7 = rest := by
      rw [← hl]; exact List.drop_left' rfl
    simp [decodeMsgbOne, h2, h5, MsgbSub.body, hl, e1, e2, MacRar.decode_encode rar hrw]
  | success sb rar =>
    obtain ⟨h2, h3, h4⟩ := hs sb rar rfl
    have hl := length_successRar_encode rar
    have e1 : (rar.encode ++ rest).take 11 = rar.encode := by
      rw [← hl]; exact List.take_left' rfl
    have e2 : (rar.encode ++ rest).drop 11 = rest := by
      rw [← hl]; exact List.drop_left' rfl
    cases sb <;> simp [decodeMsgbOne, h2, h3, h4, MsgbSub.body, hl, e1, e2,
      SuccessRar.decode_encode rar hw]

theorem length_le_encodeMsgbSubs : ∀ ss : List MsgbSub, ss.length ≤ (encodeMsgbSubs ss).length
  | [] => by simp [encodeMsgbSubs]
  | [s] => by simp [encodeMsgbSubs]
  | s :: s2 :: ss => by
    have := length_le_encodeMsgbSubs (s2 :: ss)
    simp only [encodeMsgbSubs, List.length_cons, List.length_append] at this ⊢
    omega

theorem decodeMsgbSubs_encode (pad : Bytes) :
    ∀ (ss : List MsgbSub), ss ≠ [] → (∀ s ∈ ss, s.Wf) →
    ∀ n, ss.length ≤ n →
      decodeMsgbSubs n (encodeMsgbSubs ss ++ pad) = .ok (ss, pad) := by
  intro ss
  induction ss with
  | nil => intro h; exact absurd rfl h
  | cons s ss ih =>
    intro _ hw n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hs := hw s (by simp)
    cases ss with
    | nil =>
      have h1 := (MsgbSub.header_facts false s hs).1
      have h := decodeMsgbOne_encode false s hs pad
      simp only [encodeMsgbSubs, List.cons_append, decodeMsgbSubs, h, h1]
      simp
    | cons s2 ss2 =>
      have h1 := (MsgbSub.header_facts true s hs).1
      have h := decodeMsgbOne_encode true s hs (encodeMsgbSubs (s2 :: ss2) ++ pad)
      have hrec := ih (by simp) (fun x hx => hw x (by simp_all)) n' (by simpa using hn)
      simp only [encodeMsgbSubs, List.cons_append, List.append_assoc, decodeMsgbSubs, h, h1, hrec]
      simp

/-- Round trip of the MSGB PDU codec. -/
theorem decodeMsgb_encodeMsgb (p : MsgbPdu) (h : p.Wf) : decodeMsgb (encodeMsgb p) = .ok p := by
  obtain ⟨hne, hw, _, _, htail, _⟩ := h
  have hlen : p.subs.length ≤ (encodeMsgb p).length := by
    have := length_le_encodeMsgbSubs p.subs
    simp [encodeMsgb]
    omega
  unfold decodeMsgb
  rw [show encodeMsgb p = encodeMsgbSubs p.subs ++ encodePdu .dl p.tail from rfl] at *
  rw [decodeMsgbSubs_encode _ p.subs hne hw _ hlen]
  simp only [decodePdu_encodePdu .dl p.tail htail]

end FiveGLean.TS38321
