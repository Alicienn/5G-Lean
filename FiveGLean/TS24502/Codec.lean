/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes
import FiveGLean.TS23003.Plmn
import FiveGLean.TS24501.IE.Mm1B
import FiveGLean.TS24501.IE.Mm2D
import FiveGLean.TS24501.IE.Common2A

/-!
# TS 24.502 clauses 9.2 and 9.4: information elements and the NAS message envelope

Value parts of the information elements used over non-3GPP access (GUAMI, establishment
cause, PLMN ID, NID, TNGF contact information), the Private Notify Message type ranges, the
IKEv2 Notify payloads of clause 9.3.1 (except 5G_QOS_INFO, see `QosInfo.lean`), the GRE
header of clause 9.3.3 and the NAS message envelope of clause 9.4. The PLMN ID, NSSAI and
5GS mobile identity value parts are the ones of TS 24.501.
-/

namespace FiveGLean.TS24502

open FiveGLean.Spec FiveGLean.Core FiveGLean.Core.Bytes
open FiveGLean.TS23003 (Nid)

/-! ## GUAMI (9.2.1) -/

/-- The PLMN identity as coded in TS 24.502 (same layout as TS 24.501). -/
abbrev PlmnIdIe := FiveGLean.TS24501.IE.Mm2.PlmnId

/-- Globally unique AMF identifier. -/
structure Guami where
  plmn : PlmnIdIe
  regionId : UInt8
  setId : Fin 1024
  pointer : Fin 64
  deriving DecidableEq, Repr

namespace Guami

/-- Value part, octets 2 to 7. The most significant bit of each field is the highest bit of
its first octet; the MNC is BCD coded with digit 3 `1111` when it has two digits. -/
@[req "REQ-24502-9.2.1-001" "REQ-24502-9.2.1-002" "REQ-24502-9.2.1-003"]
def encode (g : Guami) : Bytes :=
  g.plmn.encode ++ [g.regionId, octet (g.setId.val / 4), octet (g.setId.val % 4 * 64 + g.pointer.val)]

def decode : Bytes → Option Guami
  | [a, b, c, r, s, p] =>
    (FiveGLean.TS24501.IE.Mm2.PlmnId.decode [a, b, c]).map fun plmn =>
      ⟨plmn, r, ⟨s.toNat * 4 + p.toNat / 64, by have := s.toNat_lt; have := p.toNat_lt; omega⟩,
        ⟨p.toNat % 64, Nat.mod_lt _ (by decide)⟩⟩
  | _ => none

theorem length_encode (g : Guami) : g.encode.length = 6 := by
  obtain ⟨a, b, c, h, _⟩ := g.plmn.encode_eq
  simp [encode, h]

theorem decode_encode (g : Guami) : decode g.encode = some g := by
  obtain ⟨plmn, r, ⟨s, hs⟩, ⟨p, hp⟩⟩ := g
  obtain ⟨a, b, c, h, hd⟩ := plmn.encode_eq
  have h1 : (octet (s / 4)).toNat = s / 4 := toNat_octet (by omega)
  have h2 : (octet (s % 4 * 64 + p)).toNat = s % 4 * 64 + p := toNat_octet (by omega)
  simp only [encode, h, List.cons_append, List.nil_append, decode, hd, Option.map_some,
    Option.some.injEq, Guami.mk.injEq, true_and, Fin.mk.injEq, h1, h2]
  omega

end Guami

/-! ## Establishment cause for non-3GPP access (9.2.2) -/

inductive EstablishmentCause where
  | emergency | highPriorityAccess | moSignalling | moData | mpsPriorityAccess
  | mcsPriorityAccess | moSms | moVoiceCall | moVideoCall
  deriving DecidableEq, Repr

namespace EstablishmentCause

/-- The N3AEC code, bits 4 to 1 of octet 2. -/
def code : EstablishmentCause → Fin 16
  | emergency => 0 | highPriorityAccess => 1 | moSignalling => 3 | moData => 4
  | mpsPriorityAccess => 8 | mcsPriorityAccess => 9 | moSms => 10 | moVoiceCall => 11
  | moVideoCall => 12

/-- A spare value is treated as `mo-Data`. -/
@[req "REQ-24502-9.2.2-001"]
def ofCode (n : Fin 16) : EstablishmentCause :=
  match n.val with
  | 0 => emergency | 1 => highPriorityAccess | 3 => moSignalling | 4 => moData
  | 8 => mpsPriorityAccess | 9 => mcsPriorityAccess | 10 => moSms | 11 => moVoiceCall
  | 12 => moVideoCall | _ => moData

def encode (c : EstablishmentCause) : Bytes := [ofNibbles 0 c.code]

def decode : Bytes → Option EstablishmentCause
  | [b] => some (ofCode (lo b))
  | _ => none

theorem ofCode_code (c : EstablishmentCause) : ofCode c.code = c := by cases c <;> rfl

theorem decode_encode (c : EstablishmentCause) : decode c.encode = some c := by
  simp [decode, encode, ofCode_code]

theorem spare_is_moData :
    ∀ n : Fin 16, (∀ c : EstablishmentCause, c.code ≠ n) → ofCode n = moData := by
  intro n h
  have key : ∀ n : Fin 16, (ofCode n).code = n ∨ ofCode n = moData := by decide
  rcases key n with h' | h'
  · exact absurd h' (h _)
  · exact h'

end EstablishmentCause

/-! ## PLMN ID (9.2.3) -/

/-- Value part of the PLMN ID IE: BCD digits, MNC digit 3 `1111` when the MNC has two
digits, and receivers accept that coding. -/
@[req "REQ-24502-9.2.3-001" "REQ-24502-9.2.3-002" "REQ-24502-9.2.3-003" "REQ-24502-9.2.3-004"]
theorem plmnId_two_digit_mnc_accepted (p : PlmnIdIe) (_h : p.mnc3 = none) :
    FiveGLean.TS24501.IE.Mm2.PlmnId.decode p.encode = some p :=
  FiveGLean.TS24501.IE.Mm2.PlmnId.decode_encode p

/-! ## NID (9.2.7) -/

/-- Hexadecimal digit `i` (1 based, 1 most significant) of the ten digit NID value. -/
def nidDigit (v : Fin (2 ^ 40)) (i : Nat) : Fin 16 :=
  ⟨v.val / 16 ^ (10 - i) % 16, Nat.mod_lt _ (by decide)⟩

namespace NidIe

/-- Value part, octets 3 to 8. Bits 8 to 5 of octet 8 are spare and coded as zero. -/
@[req "REQ-24502-9.2.7-001"]
def encode (n : Nid) : Bytes :=
  [ofNibbles (nidDigit n.value 1) n.mode,
   ofNibbles (nidDigit n.value 3) (nidDigit n.value 2),
   ofNibbles (nidDigit n.value 5) (nidDigit n.value 4),
   ofNibbles (nidDigit n.value 7) (nidDigit n.value 6),
   ofNibbles (nidDigit n.value 9) (nidDigit n.value 8),
   ofNibbles 0 (nidDigit n.value 10)]

def valueOf (ds : List (Fin 16)) : Nat := ds.foldl (fun a d => a * 16 + d.val) 0

def decode : Bytes → Option Nid
  | [a, b, c, d, e, f] =>
    let v := valueOf [hi a, lo b, hi b, lo c, hi c, lo d, hi d, lo e, hi e, lo f]
    if h : v < 2 ^ 40 then some ⟨lo a, ⟨v, h⟩⟩ else none
  | _ => none

theorem valueOf_range (k n : Nat) :
    valueOf ((List.range k).map fun i => ⟨n / 16 ^ (k - 1 - i) % 16, Nat.mod_lt _ (by decide)⟩) =
      n % 16 ^ k := by
  induction k generalizing n with
  | zero => simp [valueOf, Nat.mod_one]
  | succ k ih =>
    have hd : ∀ i, i < k → n / 16 ^ (k + 1 - 1 - i) % 16 = n / 16 / 16 ^ (k - 1 - i) % 16 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      congr 3; omega
    have hl : ((List.range k).map fun i =>
          (⟨n / 16 ^ (k + 1 - 1 - i) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16)) =
        (List.range k).map fun i =>
          ⟨n / 16 / 16 ^ (k - 1 - i) % 16, Nat.mod_lt _ (by decide)⟩ := by
      apply List.map_congr_left
      intro i hi
      exact Fin.ext (hd i (List.mem_range.mp hi))
    have he : k + 1 - 1 - k = 0 := by omega
    have := ih (n / 16)
    unfold valueOf at this ⊢
    rw [List.range_succ, List.map_append, List.foldl_append, hl, this]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, he, Nat.pow_zero,
      Nat.div_one]
    rw [Nat.pow_succ', Nat.mod_mul]
    omega

theorem decode_encode (n : Nid) : decode (encode n) = some n := by
  obtain ⟨m, v⟩ := n
  have h := valueOf_range 10 v.val
  rw [Nat.mod_eq_of_lt (show v.val < 16 ^ 10 from v.isLt)] at h
  have h' : valueOf [nidDigit v 1, nidDigit v 2, nidDigit v 3, nidDigit v 4, nidDigit v 5,
      nidDigit v 6, nidDigit v 7, nidDigit v 8, nidDigit v 9, nidDigit v 10] = v.val := h
  simp [encode, decode, h']

theorem spare_bits_zero (n : Nid) : (encode n)[5]?.map hi = some 0 := by
  simp [encode]

end NidIe

/-! ## TNGF contact information (9.2.5, 9.2.6) -/

/-- An IPv4 (4 octets) or IPv6 (16 octets) address. -/
inductive IpAddr where
  | v4 (octets : Vector UInt8 4)
  | v6 (octets : Vector UInt8 16)
  deriving DecidableEq, Repr

namespace IpAddr

def bytes : IpAddr → Bytes
  | v4 a => a.toList
  | v6 a => a.toList

def isV4 : IpAddr → Bool
  | v4 _ => true
  | v6 _ => false

def ofBytes (b : Bytes) : Option IpAddr :=
  if h : b.length = 4 then some (v4 ⟨⟨b⟩, by simpa using h⟩)
  else if h : b.length = 16 then some (v6 ⟨⟨b⟩, by simpa using h⟩)
  else none

theorem ofBytes_bytes (a : IpAddr) : ofBytes a.bytes = some a := by
  cases a with
  | v4 a => obtain ⟨⟨l⟩, h⟩ := a; simp at h; simp [ofBytes, bytes, h, Vector.toList]
  | v6 a => obtain ⟨⟨l⟩, h⟩ := a; simp at h; simp [ofBytes, bytes, h, Vector.toList]

end IpAddr

/-! ## Private Notify Message types (9.2.4) -/

/-- The private error types defined by TS 24.502. -/
def congestionType : Nat := 15500
def noResourcesOverN3gppType : Nat := 15501

/-- The private status types. -/
inductive StatusType where
  | qosInfo | nasIp4 | nasIp6 | upIp4 | upIp6 | nasTcpPort | backoffTimer | upSaInfo
  deriving DecidableEq, Repr

def StatusType.code : StatusType → Nat
  | .qosInfo => 55501 | .nasIp4 => 55502 | .nasIp6 => 55503 | .upIp4 => 55504
  | .upIp6 => 55505 | .nasTcpPort => 55506 | .backoffTimer => 55507 | .upSaInfo => 55508

/-- Error types that this specification may allocate. -/
@[req "REQ-24502-9.2.4.2-001"]
def errorTypeAllocatable (n : Nat) : Bool := decide (15500 ≤ n ∧ n ≤ 15599)

/-- Error types reserved for other specifications, never allocated here. -/
@[req "REQ-24502-9.2.4.2-002"]
def errorTypeForbidden (n : Nat) : Bool :=
  [9950, 10950, 11950, 12950, 13950, 14950].any fun a => decide (a ≤ n ∧ n ≤ a + 49)

/-- Status types that this specification may allocate. -/
@[req "REQ-24502-9.2.4.3-002"]
def statusTypeAllocatable (n : Nat) : Bool := decide (55500 ≤ n ∧ n ≤ 55599)

@[req "REQ-24502-9.2.4.3-003"]
def statusTypeForbidden (n : Nat) : Bool :=
  [49950, 50950, 51950, 52950, 53950, 54950].any fun a => decide (a ≤ n ∧ n ≤ a + 49)

theorem errorTypes_conform :
    ∀ n ∈ [congestionType, noResourcesOverN3gppType],
      errorTypeAllocatable n ∧ ¬ errorTypeForbidden n := by decide

/-- The status types defined are allocatable and never in the excluded ranges. -/
@[req "REQ-24502-9.2.4.3-001"]
theorem statusTypes_conform (t : StatusType) :
    statusTypeAllocatable t.code ∧ ¬ statusTypeForbidden t.code := by
  cases t <;> decide

/-! ## Notify payloads (9.3.1) -/

/-- The content of an IKEv2 Notify payload as drawn in clause 9.3.1: protocol ID,
SPI size, SPI, message type and data. -/
structure Notify where
  protocolId : UInt8 := 0
  spi : Bytes := []
  type : Nat
  data : Bytes := []
  deriving DecidableEq, Repr

namespace Notify

def Wf (n : Notify) : Prop := n.spi.length < 256 ∧ n.type < 65536

def encode (n : Notify) : Bytes :=
  n.protocolId :: octet n.spi.length :: beEncode 2 n.type ++ n.spi ++ n.data

def decode : Bytes → Option Notify
  | p :: s :: t1 :: t2 :: rest =>
    if s.toNat ≤ rest.length then
      some ⟨p, rest.take s.toNat, beDecode [t1, t2], rest.drop s.toNat⟩
    else none
  | _ => none

theorem decode_encode (n : Notify) (h : n.Wf) : decode n.encode = some n := by
  obtain ⟨p, spi, t, d⟩ := n
  obtain ⟨hs, ht⟩ := h
  have hs' : (octet spi.length).toNat = spi.length := toNat_octet hs
  have ht' : beDecode [octet (t / 256 % 256), octet (t % 256)] = t := by
    have := beDecode_beEncode_of_lt (k := 2) (n := t) (by simpa using ht)
    simpa [beEncode] using this
  simp [encode, decode, beEncode, hs', ht']

end Notify

/-- A status Notify payload with SPI size 0. -/
def statusNotify (t : StatusType) (data : Bytes) : Notify := ⟨0, [], t.code, data⟩

/-- NAS_IP4/6_ADDRESS and UP_IP4/6_ADDRESS notify payloads. -/
def nasAddressNotify (a : IpAddr) : Notify :=
  statusNotify (if a.isV4 then .nasIp4 else .nasIp6) a.bytes
def upAddressNotify (a : IpAddr) : Notify :=
  statusNotify (if a.isV4 then .upIp4 else .upIp6) a.bytes
def nasTcpPortNotify (port : Nat) : Notify := statusNotify .nasTcpPort (beEncode 2 port)
def backoffTimerNotify (t : FiveGLean.TS24501.IE.Common2.GprsTimer3) : Notify :=
  statusNotify .backoffTimer t.encode
/-- UP_SA_INFO: the SPI field carries the SPI of the inbound ESP packets. -/
def upSaInfoNotify (espSpi : Nat) : Notify :=
  ⟨0, beEncode 4 espSpi, StatusType.upSaInfo.code, []⟩

theorem statusNotify_wf (t : StatusType) (d : Bytes) : (statusNotify t d).Wf := by
  refine ⟨by simp [statusNotify], ?_⟩
  cases t <;> simp [statusNotify, StatusType.code]

theorem upSaInfoNotify_wf (s : Nat) : (upSaInfoNotify s).Wf := by
  simp [Notify.Wf, upSaInfoNotify, StatusType.code]

/-! ## GRE encapsulated user data packet (9.3.3) -/

/-- GRE header with key field, plus one user data packet. -/
structure GrePacket where
  qfi : Fin 64
  rqi : Bool
  payload : Bytes
  deriving DecidableEq, Repr

namespace GrePacket

/-- C = 0, K = 1, S = 0, version 0, protocol type 0, QFI in octet 5, RQI in bit 7 of
octet 8. -/
def encode (p : GrePacket) : Bytes :=
  [0x20, 0, 0, 0, octet p.qfi.val, 0, 0, if p.rqi then 0x80 else 0] ++ p.payload

/-- Reserved and spare bits are ignored on reception; the key bit must be set. -/
def decode : Bytes → Option GrePacket
  | f :: _ :: _ :: _ :: q :: _ :: _ :: r :: payload =>
    if bit f 6 then
      some ⟨⟨q.toNat % 64, Nat.mod_lt _ (by decide)⟩, bit r 8, payload⟩
    else none
  | _ => none

theorem decode_encode (p : GrePacket) : decode p.encode = some p := by
  obtain ⟨⟨q, hq⟩, r, pl⟩ := p
  have h : (octet q).toNat % 64 = q := by rw [toNat_octet (by omega)]; omega
  have hk : bit 0x20 6 = true := by decide
  cases r <;>
    simp only [encode, List.cons_append, List.nil_append, decode, hk, ite_true, h,
      Bool.false_eq_true, ite_false] <;> rfl

end GrePacket

/-! ## NAS message envelope (9.4) -/

/-- Two octet length followed by the NAS message. -/
def envelope (nas : Bytes) : Bytes := beEncode 2 nas.length ++ nas

/-- Reads one envelope from a TCP byte stream; `none` until it is complete. -/
def deframe : Bytes → Option (Bytes × Bytes)
  | a :: b :: rest =>
    let n := beDecode [a, b]
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none
  | _ => none

theorem deframe_envelope (nas rest : Bytes) (h : nas.length < 65536) :
    deframe (envelope nas ++ rest) = some (nas, rest) := by
  have hn : beDecode [octet (nas.length / 256 % 256), octet (nas.length % 256)] = nas.length := by
    have := beDecode_beEncode_of_lt (k := 2) (n := nas.length) (by simpa using h)
    simpa [beEncode] using this
  simp [envelope, deframe, beEncode, hn]

end FiveGLean.TS24502
