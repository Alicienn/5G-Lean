/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clauses 9.11.4.39 and 9.11.4.40

* 9.11.4.39 Protocol description
* 9.11.4.40 ECN marking for L4S indication
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Protocol description (9.11.4.39), type 6 -/

/-- One RTP payload information entry (figure 9.11.4.39.4): the RTP payload format (octet 12:
01H for H.264/AVC, 02H for H.265/HEVC, other values spare), the number of RTP payload types and
the payload types (0 to 127, other values spare). -/
structure RtpPayloadInfo where
  format : UInt8
  types : List UInt8
  deriving Repr, DecidableEq

namespace RtpPayloadInfo

def enc (p : RtpPayloadInfo) : Bytes := p.format :: octet p.types.length :: p.types

def dec : Bytes → Option (RtpPayloadInfo × Bytes)
  | f :: n :: r =>
    match split? n.toNat r with
    | Option.none => Option.none
    | some (l, r') => some (⟨f, l⟩, r')
  | _ => Option.none

def wf (p : RtpPayloadInfo) : Prop := p.types.length < 256

/-- "If the RTP payload format indicates a spare value, the corresponding entry for the RTP
payload information shall be ignored." -/
@[req "REQ-24501-9.11.4.39-002"]
def formatKnown (p : RtpPayloadInfo) : Bool := p.format == 1 || p.format == 2

/-- "The other values are spare. If spare value is used, the UE shall ignore the value." The
payload types above 127 are dropped. -/
@[req "REQ-24501-9.11.4.39-003"]
def usableTypes (p : RtpPayloadInfo) : List UInt8 := p.types.filter (·.toNat < 128)

theorem dec_enc (p : RtpPayloadInfo) (rest : Bytes) (h : p.wf) :
    dec (enc p ++ rest) = some (p, rest) := by
  obtain ⟨f, l⟩ := p
  have hm : l.length % 256 = l.length := Nat.mod_eq_of_lt h
  simp [enc, dec, toNat_octet_mod, hm, split?_append' _ _ _ rfl]

end RtpPayloadInfo

/-- "Optional pair of octets", used for the RTP header extension type and id. -/
def optPair (present : Bool) : Bytes → Option (Option (UInt8 × UInt8) × Bytes)
  | a :: b :: r => if present then some (some (a, b), r) else some (none, a :: b :: r)
  | bs => if present then Option.none else some (Option.none, bs)

theorem optPair_enc (o : Option (UInt8 × UInt8)) (rest : Bytes) :
    optPair o.isSome ((o.map (fun p => [p.1, p.2])).getD [] ++ rest) = some (o, rest) := by
  cases o with
  | none => cases rest with
    | nil => simp [optPair]
    | cons a r => cases r <;> simp [optPair]
  | some p => simp [optPair]

/-- Decodes the optional RTP payload information list, which has to end the entry. -/
def decPayloads (present : Bool) (bs : Bytes) : Option (Option (List RtpPayloadInfo)) :=
  if present then
    match unlp16 bs with
    | some (pl, []) => (decodeAll RtpPayloadInfo.dec pl).map some
    | _ => Option.none
  else if bs = [] then some Option.none else Option.none

theorem decPayloads_enc (o : Option (List RtpPayloadInfo))
    (h : ∀ l, o = some l → (∀ p ∈ l, p.wf) ∧ (encodeItems RtpPayloadInfo.enc l).length < 65536) :
    decPayloads o.isSome ((o.map (fun l => lp16 (encodeItems RtpPayloadInfo.enc l))).getD []) =
      some o := by
  cases o with
  | none => simp [decPayloads]
  | some l =>
    obtain ⟨h1, h2⟩ := h l rfl
    have := decodeAll_encodeItems RtpPayloadInfo.enc RtpPayloadInfo.dec RtpPayloadInfo.wf
      (fun p _ => by simp [RtpPayloadInfo.enc]) RtpPayloadInfo.dec_enc l h1
    simp [decPayloads, unlp16_lp16' _ h2, this]

/-- The part of a protocol description entry that follows the QRI when the entry is added or
replaced (octets 7 to u): transport protocol (bits 1 to 4 of octet 7), the HEIPI and PILPI
indicators (bits 5 and 6, derived from the presence of the optional fields), the RTP header
extension type and id, and the RTP payload information list. -/
structure PdBody where
  transport : Nat
  ext : Option (UInt8 × UInt8)
  payloads : Option (List RtpPayloadInfo)
  deriving Repr, DecidableEq

namespace PdBody

def flags (b : PdBody) : UInt8 :=
  octet (b.transport + 16 * bn b.ext.isSome + 32 * bn b.payloads.isSome)

def enc (b : PdBody) : Bytes :=
  b.flags :: ((b.ext.map (fun p => [p.1, p.2])).getD [] ++
    (b.payloads.map (fun l => lp16 (encodeItems RtpPayloadInfo.enc l))).getD [])

def dec : Bytes → Option PdBody
  | fl :: r =>
    if flag fl 6 || flag fl 7 then Option.none
    else
      match optPair (flag fl 4) r with
      | Option.none => Option.none
      | some (e, r1) =>
        match decPayloads (flag fl 5) r1 with
        | Option.none => Option.none
        | some pl => some ⟨fld fl 0 4, e, pl⟩
  | [] => Option.none

/-- Field ranges and the clause's constraints: "the RTP header extension id [...] coded as binary
representation of an integer between 1 (inclusive) and 255 (inclusive)" and "In this release of the
specification, the RTP payload information list shall contain only one RTP payload information
entry" (note 2). -/
def wf (b : PdBody) : Prop :=
  b.transport < 16 ∧
  (∀ l, b.payloads = some l → (∀ p ∈ l, p.wf) ∧ (encodeItems RtpPayloadInfo.enc l).length < 65536) ∧
  (∀ x, b.ext = some x → x.2 ≠ 0) ∧ (∀ l, b.payloads = some l → l.length = 1)

theorem dec_enc (b : PdBody) (h : b.wf) : dec b.enc = some b := by
  obtain ⟨t, e, pl⟩ := b
  obtain ⟨h1, h2, _, _⟩ := h
  dsimp only at h1 h2
  have hb1 := bn_le e.isSome
  have hb2 := bn_le pl.isSome
  have f4 : flag (octet (t + 16 * bn e.isSome + 32 * bn pl.isSome)) 4 = e.isSome := by
    rw [flag_octet_iff]; omega
  have f5 : flag (octet (t + 16 * bn e.isSome + 32 * bn pl.isSome)) 5 = pl.isSome := by
    rw [flag_octet_iff]; omega
  have f6 : flag (octet (t + 16 * bn e.isSome + 32 * bn pl.isSome)) 6 = false := by
    rw [flag_octet_iff]; have : bn false = 0 := rfl; omega
  have f7 : flag (octet (t + 16 * bn e.isSome + 32 * bn pl.isSome)) 7 = false := by
    rw [flag_octet_iff]; have : bn false = 0 := rfl; omega
  have ft : fld (octet (t + 16 * bn e.isSome + 32 * bn pl.isSome)) 0 4 = t := by
    rw [fld_octet]; omega
  have hp := decPayloads_enc pl h2
  have ho := optPair_enc e ((pl.map (fun l => lp16 (encodeItems RtpPayloadInfo.enc l))).getD [])
  simp only [enc, flags, dec, f4, f5, f6, f7, ft, ho, hp, Bool.or_self, ite_false]
  simp [hp, ho]

end PdBody

/-- A protocol description entry (figure 9.11.4.39.2): the two-octet length, the QRI and, when
the length is greater than 1, the body. A length of 1 deletes the entry for the QoS rule (note 1
of table 9.11.4.39.1), which is the `body = none` case. -/
structure ProtocolDescription where
  qri : UInt8
  body : Option PdBody
  deriving Repr, DecidableEq

namespace ProtocolDescription

def inner (p : ProtocolDescription) : Bytes := p.qri :: (p.body.map PdBody.enc).getD []

def enc (p : ProtocolDescription) : Bytes := lp16 p.inner

def dec (bs : Bytes) : Option (ProtocolDescription × Bytes) :=
  match unlp16 bs with
  | some (q :: r, rest) =>
    if r = [] then some (⟨q, Option.none⟩, rest)
    else (PdBody.dec r).map (fun b => (⟨q, some b⟩, rest))
  | _ => Option.none

def wf (p : ProtocolDescription) : Prop :=
  p.inner.length < 65536 ∧ ∀ b, p.body = some b → b.wf

theorem dec_enc (p : ProtocolDescription) (rest : Bytes) (h : p.wf) :
    dec (enc p ++ rest) = some (p, rest) := by
  obtain ⟨q, bd⟩ := p
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  cases bd with
  | none =>
    have h1' : [q].length < 65536 := by simp
    simp [enc, inner, dec, unlp16_lp16 _ _ h1']
  | some b =>
    have hd := PdBody.dec_enc b (h2 b rfl)
    have hne : PdBody.enc b ≠ [] := by simp [PdBody.enc]
    have h1' : (q :: b.enc).length < 65536 := by simpa [inner] using h1
    simp [enc, inner, dec, unlp16_lp16 _ _ h1', hne, hd]

/-- "If Transport Protocol field indicates a spare value, the corresponding entry for the
protocol description shall be ignored." Transport protocol values are 1 (RTP) and 2 (SRTP). -/
@[req "REQ-24501-9.11.4.39-001"]
def transportKnown (p : ProtocolDescription) : Bool :=
  match p.body with
  | Option.none => true
  | some b => b.transport == 1 || b.transport == 2

end ProtocolDescription

/-- The Protocol description IE (value part): one or more entries. -/
structure ProtocolDescriptions where
  items : List ProtocolDescription
  deriving Repr, DecidableEq

namespace ProtocolDescriptions

def encode (u : ProtocolDescriptions) : Bytes := encodeItems ProtocolDescription.enc u.items

def decode (b : Bytes) : Option ProtocolDescriptions :=
  (decodeAll ProtocolDescription.dec b).map (⟨·⟩)

def wf (u : ProtocolDescriptions) : Prop :=
  u.items ≠ [] ∧ (∀ r ∈ u.items, r.wf) ∧ u.encode.length < 65536

theorem decode_encode (u : ProtocolDescriptions) (h : u.wf) : decode (encode u) = some u := by
  obtain ⟨is⟩ := u
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems ProtocolDescription.enc ProtocolDescription.dec
    ProtocolDescription.wf
    (fun i _ => by simp [ProtocolDescription.enc, lp16_ne]) ProtocolDescription.dec_enc is h2
  simp [decode, encode, this]

end ProtocolDescriptions

-- Delete the entry of QRI 5: length 0001, QRI 05.
#guard ProtocolDescription.enc ⟨5, Option.none⟩ = [0, 1, 5]
-- RTP, header extension type 1 with id 3, one H.264 payload information with payload type 96:
-- length 0010, QRI 02, flags 31, ext 01 03, list length 0004, format 01, count 01, type 60.
#guard ProtocolDescription.enc
    ⟨2, some ⟨1, some (1, 3), some [⟨1, [96]⟩]⟩⟩ =
  [0, 9, 2, 0x31, 1, 3, 0, 3, 1, 1, 96]
#guard ProtocolDescriptions.decode
    [0, 9, 2, 0x31, 1, 3, 0, 3, 1, 1, 96, 0, 1, 5] =
  some ⟨[⟨2, some ⟨1, some (1, 3), some [⟨1, [96]⟩]⟩⟩, ⟨5, Option.none⟩]⟩
-- SRTP without optional fields.
#guard ProtocolDescription.enc ⟨3, some ⟨2, Option.none, Option.none⟩⟩ = [0, 2, 3, 0x02]
-- Spare bits set in octet 7 are rejected.
#guard ProtocolDescriptions.decode [0, 2, 3, 0x42] = Option.none
#guard ProtocolDescription.transportKnown ⟨3, some ⟨7, Option.none, Option.none⟩⟩ = false
#guard (RtpPayloadInfo.usableTypes ⟨1, [96, 200]⟩) = [96]

/-! ## ECN marking for L4S indication (9.11.4.40), type 4 -/

/-- The ECN marking for L4S indication IE (value part): a list of QRIs (clause 9.11.4.13), one
octet each. The clause requires at least one entry (minimum length 2 octets). -/
structure EcnMarkingL4s where
  qris : List UInt8
  deriving Repr, DecidableEq

namespace EcnMarkingL4s

def encode (e : EcnMarkingL4s) : Bytes := e.qris

def decode (b : Bytes) : Option EcnMarkingL4s := if b = [] then Option.none else some ⟨b⟩

def wf (e : EcnMarkingL4s) : Prop := e.qris ≠ [] ∧ e.qris.length < 256

theorem decode_encode (e : EcnMarkingL4s) (h : e.wf) : decode (encode e) = some e := by
  obtain ⟨q⟩ := e
  obtain ⟨h1, _⟩ := h
  simp [decode, encode, h1]

end EcnMarkingL4s

#guard EcnMarkingL4s.decode [1, 2, 7] = some ⟨[1, 2, 7]⟩
#guard EcnMarkingL4s.decode [] = Option.none

end FiveGLean.TS24501.IE.Sm
