/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clauses 9.11.4.29, 9.11.4.30, 9.11.4.32 and 9.11.4.33

* 9.11.4.29 Remote UE context list
* 9.11.4.30 Requested MBS container
* 9.11.4.32 PDU session pair ID
* 9.11.4.33 RSN
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Remote UE context list (9.11.4.29) -/

/-- Remote UE ID type (octet 6, bits 3 to 1); other values are reserved. -/
inductive RemoteUeIdType where
  | upPruk | cpPruk | imei | imeisv
  deriving Repr, DecidableEq

namespace RemoteUeIdType

def bits : RemoteUeIdType → Nat
  | upPruk => 1 | cpPruk => 2 | imei => 3 | imeisv => 4

def ofBits : Nat → Option RemoteUeIdType
  | 1 => some upPruk | 2 => some cpPruk | 3 => some imei | 4 => some imeisv | _ => none

theorem ofBits_bits (t : RemoteUeIdType) : ofBits t.bits = some t := by cases t <;> rfl

theorem bits_lt (t : RemoteUeIdType) : t.bits < 8 := by cases t <;> decide

end RemoteUeIdType

/-- Remote UE ID format (octet 6, bit 4): network access identifier or 64-bit string. -/
inductive RemoteUeIdFormat where
  | nai | bits64
  deriving Repr, DecidableEq

/-- Protocol used by the remote UE with the address information (octet j+1 and following).
For IPv4 the UDP and TCP port ranges are present according to UPRI4I (bit 5) and TPRI4I (bit 4),
the UDP range first. The IPv6 information is a /64 prefix, the Ethernet one a MAC address. -/
inductive RemoteAddr where
  | noIp
  | ipv4 (addr : Bytes) (udp tcp : Option (Nat × Nat))
  | ipv6 (prefix64 : Bytes)
  | unstructured
  | ethernet (mac : Bytes)
  deriving Repr, DecidableEq

namespace RemoteAddr

def wf : RemoteAddr → Prop
  | noIp | unstructured => True
  | ipv4 a u t => a.length = 4 ∧ (∀ r, u = some r → r.1 < 65536 ∧ r.2 < 65536) ∧
      (∀ r, t = some r → r.1 < 65536 ∧ r.2 < 65536)
  | ipv6 p => p.length = 8
  | ethernet m => m.length = 6

/-- Octet j+1: protocol in bits 3 to 1, TPRI4I bit 4, UPRI4I bit 5 (only for IPv4; the other bits
are spare and zero). -/
def enc : RemoteAddr → Bytes
  | noIp => [octet 0]
  | ipv4 a u t =>
    octet (16 * bn u.isSome + 8 * bn t.isSome + 1) ::
      (a ++ ((u.map portRangeBytes).getD [] ++ (t.map portRangeBytes).getD []))
  | ipv6 p => octet 2 :: p
  | unstructured => [octet 4]
  | ethernet m => octet 5 :: m

def dec : Bytes → Option (RemoteAddr × Bytes)
  | [] => none
  | b :: r =>
    match fld b 0 3 with
    | 0 => some (noIp, r)
    | 1 => do
      let (a, r) ← split? 4 r
      let (u, r) ← optPortRange (flag b 4) r
      let (t, r) ← optPortRange (flag b 3) r
      some (ipv4 a u t, r)
    | 2 => do
      let (p, r) ← split? 8 r
      some (ipv6 p, r)
    | 4 => some (unstructured, r)
    | 5 => do
      let (m, r) ← split? 6 r
      some (ethernet m, r)
    | _ => none

theorem dec_enc (a : RemoteAddr) (rest : Bytes) (h : a.wf) : dec (enc a ++ rest) = some (a, rest) := by
  cases a with
  | noIp => simp [enc, dec, toNat_octet_mod, fld_octet]
  | unstructured => simp [enc, dec, fld_octet]
  | ipv6 p =>
    have : p.length = 8 := h
    simp [enc, dec, fld_octet, split?_append' _ _ _ this]
  | ethernet m =>
    have : m.length = 6 := h
    simp [enc, dec, fld_octet, split?_append' _ _ _ this]
  | ipv4 a u t =>
    obtain ⟨h1, h2, h3⟩ := h
    have hu := bn_le u.isSome; have ht := bn_le t.isSome
    have e0 : fld (octet (16 * bn u.isSome + 8 * bn t.isSome + 1)) 0 3 = 1 := by
      rw [fld_octet]; omega
    have e4 : flag (octet (16 * bn u.isSome + 8 * bn t.isSome + 1)) 4 = u.isSome := by
      rw [flag_octet_iff]; omega
    have e3 : flag (octet (16 * bn u.isSome + 8 * bn t.isSome + 1)) 3 = t.isSome := by
      rw [flag_octet_iff]; omega
    simp only [enc, dec, List.cons_append, List.append_assoc, e0, e4, e3]
    rw [split?_append' _ _ _ h1]
    simp [optPortRange_enc u _ h2, optPortRange_enc t _ h3]

theorem enc_ne_nil (a : RemoteAddr) : enc a ≠ [] := by cases a <;> simp [enc]

end RemoteAddr


/-- One remote UE context (figure 9.11.4.29.2). `hplmn` (3 octets, coded as the value part of the
PLMN ID IE of TS 24.554) is present iff the ID type is a PRUK ID and the format is the 64-bit
string. -/
structure RemoteUeContext where
  idType : RemoteUeIdType
  idFormat : RemoteUeIdFormat
  id : Bytes
  addr : Option RemoteAddr
  hplmn : Option Bytes
  deriving Repr, DecidableEq

namespace RemoteUeContext

/-- "If the Remote UE ID type field indicates 'PRUK ID' and the Remote UE ID format field
indicates '64-bit string', then the HPLMN ID field is present otherwise the HPLMN ID field is
absent." -/
def needsHplmn (t : RemoteUeIdType) (f : RemoteUeIdFormat) : Bool :=
  (t == .upPruk || t == .cpPruk) && f == .bits64

def fmtBits : RemoteUeIdFormat → Nat
  | .nai => 0 | .bits64 => 1

/-- Octet 6: bits 8 to 5 spare (zero), format in bit 4, type in bits 3 to 1. -/
@[req "REQ-24501-9.11.4.29-001"]
def oct6 (t : RemoteUeIdType) (f : RemoteUeIdFormat) : UInt8 := octet (8 * fmtBits f + t.bits)

theorem fld_oct6 (t : RemoteUeIdType) (f : RemoteUeIdFormat) : fld (oct6 t f) 0 3 = t.bits := by
  have := t.bits_lt; have : fmtBits f < 2 := by cases f <;> decide
  rw [oct6, fld_octet]; omega

theorem flag_oct6 (t : RemoteUeIdType) (f : RemoteUeIdFormat) :
    flag (oct6 t f) 3 = (f == .bits64) := by
  have := t.bits_lt
  cases f <;> (rw [oct6, flag_octet_iff]; simp [fmtBits, bn]; omega)

def body (c : RemoteUeContext) : Bytes :=
  oct6 c.idType c.idFormat :: (lp8 c.id ++ (c.addr.map RemoteAddr.enc).getD [] ++ c.hplmn.getD [])

def wf (c : RemoteUeContext) : Prop :=
  c.id.length < 256 ∧ (∀ a, c.addr = some a → a.wf) ∧
  c.hplmn.isSome = needsHplmn c.idType c.idFormat ∧ (∀ h, c.hplmn = some h → h.length = 3) ∧
  (c.hplmn.isSome → c.addr.isSome) ∧ c.body.length < 256

/-- The context with its one-octet length (octet 5). -/
def enc (c : RemoteUeContext) : Bytes := lp8 c.body

def decRest (t : RemoteUeIdType) (f : RemoteUeIdFormat) (r : Bytes) :
    Option (Option RemoteAddr × Option Bytes) :=
  let addrPart : Option (Option RemoteAddr × Bytes) :=
    match r with
    | [] => some (none, [])
    | _ => (RemoteAddr.dec r).map (fun (a, r') => (some a, r'))
  match addrPart with
  | none => none
  | some (a, r') =>
    if needsHplmn t f then
      match split? 3 r' with
      | some (h, []) => some (a, some h)
      | _ => none
    else if r' = [] then some (a, none) else none

def dec (bs : Bytes) : Option (RemoteUeContext × Bytes) :=
  match unlp8 bs with
  | none => none
  | some ([], _) => none
  | some (b6 :: rest, r) =>
    match RemoteUeIdType.ofBits (fld b6 0 3) with
    | none => none
    | some t =>
      let f := if flag b6 3 then RemoteUeIdFormat.bits64 else .nai
      match unlp8 rest with
      | none => none
      | some (id, rest') =>
        match decRest t f rest' with
        | none => none
        | some (a, h) => some (⟨t, f, id, a, h⟩, r)

theorem fmt_beq (f : RemoteUeIdFormat) :
    (if (f == RemoteUeIdFormat.bits64) = true then RemoteUeIdFormat.bits64 else .nai) = f := by
  cases f <;> rfl

theorem decRest_enc (t : RemoteUeIdType) (f : RemoteUeIdFormat) (a : Option RemoteAddr)
    (h : Option Bytes) (hw : ∀ x, a = some x → x.wf) (hn : h.isSome = needsHplmn t f)
    (hl : ∀ x, h = some x → x.length = 3) (ha : h.isSome → a.isSome) :
    decRest t f ((a.map RemoteAddr.enc).getD [] ++ h.getD []) = some (a, h) := by
  rcases a with _ | a
  · have : h = none := by
      cases h with
      | none => rfl
      | some _ => exact absurd (ha rfl) (by simp)
    subst this
    have hn' : needsHplmn t f = false := by simpa using hn.symm
    simp [decRest, hn']
  · have hw' := hw a rfl
    rcases h with _ | h
    · have hn' : needsHplmn t f = false := by simpa using hn.symm
      have hd := RemoteAddr.dec_enc a [] hw'
      rw [List.append_nil] at hd
      simp [decRest, RemoteAddr.enc_ne_nil a, hd, hn']
    · have hn' : needsHplmn t f = true := by simpa using hn.symm
      have hl' := hl h rfl
      simp [decRest, RemoteAddr.enc_ne_nil a, RemoteAddr.dec_enc a h hw', hn', split?_self _ _ hl']

theorem dec_enc (c : RemoteUeContext) (rest : Bytes) (h : c.wf) : dec (enc c ++ rest) = some (c, rest) := by
  obtain ⟨t, f, id, a, hp⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  simp only [enc, dec]
  rw [unlp8_lp8 _ _ h6]
  simp only [body, List.append_assoc, fld_oct6, RemoteUeIdType.ofBits_bits, flag_oct6, fmt_beq]
  rw [unlp8_lp8 _ _ h1]
  simp only []
  rw [decRest_enc t f a hp h2 h3 h4 h5]

end RemoteUeContext


/-- The Remote UE context list: number of contexts (octet 4, one octet) and the contexts. -/
structure RemoteUeContextList where
  contexts : List RemoteUeContext
  deriving Repr, DecidableEq

namespace RemoteUeContextList

def encode (l : RemoteUeContextList) : Bytes :=
  octet l.contexts.length :: encodeItems RemoteUeContext.enc l.contexts

def decode : Bytes → Option RemoteUeContextList
  | [] => none
  | n :: r =>
    match decodeN RemoteUeContext.dec n.toNat r with
    | some (cs, []) => some ⟨cs⟩
    | _ => none

/-- At least one context (the IE has at least 16 octets), at most 255, the value part fits the
two-octet length indicator. -/
def wf (l : RemoteUeContextList) : Prop :=
  1 ≤ l.contexts.length ∧ l.contexts.length < 256 ∧ (∀ c ∈ l.contexts, c.wf) ∧
    l.encode.length < 65536

theorem decode_encode (l : RemoteUeContextList) (h : l.wf) : decode (encode l) = some l := by
  obtain ⟨cs⟩ := l
  obtain ⟨_, h2, h3, _⟩ := h
  dsimp only at h2 h3
  simp only [encode, decode, toNat_octet_mod, Nat.mod_eq_of_lt h2]
  have := decodeN_encodeItems RemoteUeContext.enc RemoteUeContext.dec RemoteUeContext.wf
    RemoteUeContext.dec_enc cs [] h3
  rw [List.append_nil] at this
  rw [this]

end RemoteUeContextList

-- One remote UE context: IMEI (type 3, NAI format bit 0), 8-octet ID, IPv4 address, no ports.
-- Context length: 1 + 9 + 5 = 15.
#guard RemoteUeContext.enc
    ⟨.imei, .nai, [1, 2, 3, 4, 5, 6, 7, 8], some (.ipv4 [10, 0, 0, 1] none none), none⟩ =
  [15, 0x03, 8, 1, 2, 3, 4, 5, 6, 7, 8, 0x01, 10, 0, 0, 1]
#guard RemoteUeContextList.decode
    ([1] ++ [15, 0x03, 8, 1, 2, 3, 4, 5, 6, 7, 8, 0x01, 10, 0, 0, 1]) =
  some ⟨[⟨.imei, .nai, [1, 2, 3, 4, 5, 6, 7, 8], some (.ipv4 [10, 0, 0, 1] none none), none⟩]⟩

/-! ## Requested MBS container (9.11.4.30) -/

/-- MBS operation (bits 4 and 3 of octet 4); other values are reserved. -/
inductive MbsOperation where
  | join | leave
  deriving Repr, DecidableEq

namespace MbsOperation

def bits : MbsOperation → Nat
  | join => 1 | leave => 2

def ofBits : Nat → Option MbsOperation
  | 1 => some join | 2 => some leave | _ => none

theorem bits_lt (o : MbsOperation) : o.bits < 4 := by cases o <;> simp [bits]

theorem ofBits_bits (o : MbsOperation) : ofBits o.bits = some o := by cases o <;> rfl

end MbsOperation

/-- Multicast MBS session ID: a TMGI (coded as in clause 10.5.6.13 of TS 24.008 from octet 2,
that is with its one-octet length; `contents` are the octets after the length), or the source
specific IP multicast address (source and destination addresses) for IPv4 or IPv6. -/
inductive MbsSessionId where
  | tmgi (contents : Bytes)
  | ssmIpv4 (src dst : Bytes)
  | ssmIpv6 (src dst : Bytes)
  deriving Repr, DecidableEq

namespace MbsSessionId

def typeBits : MbsSessionId → Nat
  | tmgi _ => 1 | ssmIpv4 _ _ => 2 | ssmIpv6 _ _ => 3

theorem typeBits_lt (s : MbsSessionId) : s.typeBits < 4 := by cases s <;> simp [typeBits]

def wf : MbsSessionId → Prop
  | tmgi c => c.length < 256
  | ssmIpv4 s d => s.length = 4 ∧ d.length = 4
  | ssmIpv6 s d => s.length = 16 ∧ d.length = 16

def enc : MbsSessionId → Bytes
  | tmgi c => lp8 c
  | ssmIpv4 s d => s ++ d
  | ssmIpv6 s d => s ++ d

end MbsSessionId

/-- A multicast MBS session information: operation and session ID. -/
structure MbsRequest where
  op : MbsOperation
  sid : MbsSessionId
  deriving Repr, DecidableEq

namespace MbsRequest

def oct4 (r : MbsRequest) : UInt8 := octet (4 * r.op.bits + r.sid.typeBits)

theorem fld_oct4_type (r : MbsRequest) : fld r.oct4 0 2 = r.sid.typeBits := by
  have := r.sid.typeBits_lt
  have := r.op.bits_lt
  rw [oct4, fld_octet]; omega

theorem fld_oct4_op (r : MbsRequest) : fld r.oct4 2 2 = r.op.bits := by
  have := r.sid.typeBits_lt
  have := r.op.bits_lt
  rw [oct4, fld_octet]; omega

/-- "Bits 5 to 8 of octet 4 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.30-001"]
def enc (r : MbsRequest) : Bytes := r.oct4 :: r.sid.enc

def dec : Bytes → Option (MbsRequest × Bytes)
  | [] => none
  | b :: rest =>
    match MbsOperation.ofBits (fld b 2 2) with
    | none => none
    | some op =>
      match fld b 0 2 with
      | 1 => (unlp8 rest).map (fun (c, r) => (⟨op, .tmgi c⟩, r))
      | 2 => do
        let (s, r) ← split? 4 rest
        let (d, r) ← split? 4 r
        some (⟨op, .ssmIpv4 s d⟩, r)
      | 3 => do
        let (s, r) ← split? 16 rest
        let (d, r) ← split? 16 r
        some (⟨op, .ssmIpv6 s d⟩, r)
      | _ => none

theorem dec_enc (r : MbsRequest) (rest : Bytes) (h : r.sid.wf) : dec (enc r ++ rest) = some (r, rest) := by
  obtain ⟨op, sid⟩ := r
  have h2 := fld_oct4_type ⟨op, sid⟩
  have h3 := fld_oct4_op ⟨op, sid⟩
  simp only [enc, dec, List.cons_append]
  simp only [] at h2 h3
  rw [h3, MbsOperation.ofBits_bits]
  cases sid with
  | tmgi c =>
    simp only [MbsSessionId.typeBits] at h2
    simp only [h2, MbsSessionId.enc]
    simp [unlp8_lp8 c rest h]
  | ssmIpv4 s d =>
    obtain ⟨h4, h5⟩ := h
    simp only [MbsSessionId.typeBits] at h2
    simp only [h2, MbsSessionId.enc, List.append_assoc]
    simp [split?_append' _ _ _ h4, split?_append' _ _ _ h5]
  | ssmIpv6 s d =>
    obtain ⟨h4, h5⟩ := h
    simp only [MbsSessionId.typeBits] at h2
    simp only [h2, MbsSessionId.enc, List.append_assoc]
    simp [split?_append' _ _ _ h4, split?_append' _ _ _ h5]

end MbsRequest

/-- The Requested MBS container: one or more session informations. -/
structure RequestedMbsContainer where
  sessions : List MbsRequest
  deriving Repr, DecidableEq

namespace RequestedMbsContainer

def encode (c : RequestedMbsContainer) : Bytes := encodeItems MbsRequest.enc c.sessions

def decode (b : Bytes) : Option RequestedMbsContainer :=
  (decodeAll MbsRequest.dec b).map (⟨·⟩)

def wf (c : RequestedMbsContainer) : Prop :=
  c.sessions ≠ [] ∧ (∀ s ∈ c.sessions, s.sid.wf) ∧ c.encode.length < 65536

theorem decode_encode (c : RequestedMbsContainer) (h : c.wf) : decode (encode c) = some c := by
  obtain ⟨ss⟩ := c
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems MbsRequest.enc MbsRequest.dec (fun r => r.sid.wf)
    (fun r _ => by simp [MbsRequest.enc]) MbsRequest.dec_enc ss h2
  simp [decode, encode, this]

end RequestedMbsContainer

-- Join the multicast MBS session with TMGI contents 06 11 22 33 44 55 66 (7 octets after the length):
-- octet 4 = 0000 01 01.
#guard MbsRequest.enc ⟨.join, .tmgi [0x11, 0x22, 0x33, 0x44, 0x55, 0x66]⟩ =
  [0x05, 0x06, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66]
-- Leave an IPv4 source specific multicast session: 0000 10 10.
#guard MbsRequest.enc ⟨.leave, .ssmIpv4 [10, 0, 0, 1] [232, 1, 1, 1]⟩ =
  [0x0A, 10, 0, 0, 1, 232, 1, 1, 1]
#guard RequestedMbsContainer.decode [0x0A, 10, 0, 0, 1, 232, 1, 1, 1] =
  some ⟨[⟨.leave, .ssmIpv4 [10, 0, 0, 1] [232, 1, 1, 1]⟩]⟩

/-! ## PDU session pair ID (9.11.4.32), one octet -/

/-- The PDU session pair ID, 0 to 6; the other values are reserved. -/
structure PduSessionPairId where
  value : Nat
  deriving Repr, DecidableEq

namespace PduSessionPairId

def wf (p : PduSessionPairId) : Prop := p.value ≤ 6
def encode (p : PduSessionPairId) : Bytes := [octet p.value]
def decode : Bytes → Option PduSessionPairId
  | [b] => if b.toNat ≤ 6 then some ⟨b.toNat⟩ else none
  | _ => none

theorem decode_encode (p : PduSessionPairId) (h : p.wf) : decode (encode p) = some p := by
  obtain ⟨v⟩ := p
  simp only [wf] at h
  simp only [encode, decode, toNat_octet_mod, Nat.mod_eq_of_lt (show v < 256 by omega), h, ite_true]

end PduSessionPairId

#guard PduSessionPairId.decode [0x06] = some ⟨6⟩
#guard PduSessionPairId.decode [0x07] = none

/-! ## RSN (9.11.4.33), one octet -/

/-- The redundancy sequence number: v1 (0) or v2 (1). -/
inductive Rsn where
  | v1 | v2
  deriving Repr, DecidableEq

namespace Rsn

/-- "All other values are spare and shall not be used by a UE compliant to the present version
of this specification": only the two defined values are produced. -/
@[req "REQ-24501-9.11.4.33-001"]
def encode : Rsn → Bytes
  | v1 => [0]
  | v2 => [1]

def decode : Bytes → Option Rsn
  | [0] => some v1
  | [1] => some v2
  | _ => none

theorem decode_encode (r : Rsn) : decode (encode r) = some r := by cases r <;> rfl

end Rsn

#guard Rsn.encode .v2 = [1]

end FiveGLean.TS24501.IE.Sm
-- waived: REQ-24501-9.11.4.29-002 sender-side sentence contradicting its own figure (bits 5 and 4 of octet j+1 carry UPRI4I and TPRI4I, see the ambiguity list); the encoder follows the figure and zeroes bits 8 to 6
