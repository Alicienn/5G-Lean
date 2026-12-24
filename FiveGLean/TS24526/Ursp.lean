/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Wire
import FiveGLean.TS24501.IE.Basic
import FiveGLean.TS24501.IE.Common2A
import FiveGLean.TS24501.IE.Mm1D
import FiveGLean.TS24501.IE.SmA
import FiveGLean.TS24501.IE.SmE
import FiveGLean.TS24501.IE.SmF

/-!
# TS 24.526 clause 5.2: encoding of the URSP

Traffic descriptor components, route selection descriptor components, location criteria,
URSP rules and the URSP part contents, as typed values with encoders, decoders and
round-trip theorems.

Spare bits are written as zero and ignored by the decoders. Values that the clause leaves
to the receiver (unknown connection capabilities, operator specific values) are kept as raw
octets.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec
open FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm FiveGLean.TS24501.IE.Mm1
open FiveGLean.TS24501.IE.Common2 (AccessType)

/-! ## Field codecs -/

/-- One-octet length followed by the value (OS App Id, DNN, FQDN, regular expression,
PIN ID, connectivity group ID). -/
abbrev lp1 : Codec Bytes := lp 1

/-- Two-octet length followed by the value (URSP rules and descriptors). -/
abbrev lp2 : Codec Bytes := lp 2

/-- OS Id (a UUID, 16 octets, sent first) and OS App Id with its length octet. -/
@[req "REQ-24526-5.2-009" "REQ-24526-5.2-010"]
def osIdApp : Codec (Bytes × Bytes) := (Codec.fixed 16).seq lp1

theorem osIdApp_roundTrip : osIdApp.RoundTrip :=
  Codec.seq_roundTrip (Codec.fixed_roundTrip 16) (lp_roundTrip 1)

/-- IPv4 remote address then its mask, four octets each. -/
@[req "REQ-24526-5.2-011" "REQ-24526-5.2-012"]
def ipv4Addr : Codec (Bytes × Bytes) := (Codec.fixed 4).seq (Codec.fixed 4)

theorem ipv4Addr_roundTrip : ipv4Addr.RoundTrip :=
  Codec.seq_roundTrip (Codec.fixed_roundTrip 4) (Codec.fixed_roundTrip 4)

/-- IPv6 remote address then a one-octet prefix length. -/
@[req "REQ-24526-5.2-013" "REQ-24526-5.2-014"]
def ipv6Prefix : Codec (Bytes × UInt8) := (Codec.fixed 16).seq Codec.octet

theorem ipv6Prefix_roundTrip : ipv6Prefix.RoundTrip :=
  Codec.seq_roundTrip (Codec.fixed_roundTrip 16) Codec.octet_roundTrip

/-- Protocol identifier (IPv4) or next header (IPv6), one octet. -/
@[req "REQ-24526-5.2-015"]
def protocolId : Codec UInt8 := Codec.octet

/-- A port number, two octets. -/
@[req "REQ-24526-5.2-016"]
def port : Codec Nat := Codec.beNat 2

/-- A port range: low limit then high limit. -/
@[req "REQ-24526-5.2-017" "REQ-24526-5.2-018"]
def portRange : Codec (Nat × Nat) := port.seq port

theorem port_roundTrip : port.RoundTrip := Codec.beNat_roundTrip 2

theorem portRange_roundTrip : portRange.RoundTrip :=
  Codec.seq_roundTrip port_roundTrip port_roundTrip

/-- IPsec security parameter index, four octets. -/
@[req "REQ-24526-5.2-026"]
def spi : Codec Bytes := Codec.fixed 4

/-- Type of service or traffic class, then its mask. -/
@[req "REQ-24526-5.2-027" "REQ-24526-5.2-028"]
def tosClass : Codec (UInt8 × UInt8) := Codec.octet.seq Codec.octet

theorem tosClass_roundTrip : tosClass.RoundTrip :=
  Codec.seq_roundTrip Codec.octet_roundTrip Codec.octet_roundTrip

/-- An unsigned value of `bits` bits on `k` octets; the other bits are spare. -/
def masked (k bits : Nat) : Codec Nat where
  encode n := beEncode k n
  decode := do
    let n ← Decoder.beNat k
    pure (n % 2 ^ bits)
  wf n := n < 2 ^ bits ∧ n < 256 ^ k

theorem masked_roundTrip (k bits : Nat) : (masked k bits).RoundTrip := by
  intro n rest h
  simp only [masked]
  rw [Decoder.bind_ok (Decoder.beNat_append k n rest h.2)]
  simp [Nat.mod_eq_of_lt h.1]

/-- IPv6 flow label: 20 bits on three octets, bits 8 to 5 of the first octet spare. -/
@[req "REQ-24526-5.2-029" "REQ-24526-5.2-030"]
def flowLabel : Codec Nat := masked 3 20

/-- A MAC address, six octets. -/
@[req "REQ-24526-5.2-031"]
def macAddr : Codec Bytes := Codec.fixed 6

/-- C-TAG VID: 12 bits on two octets. -/
@[req "REQ-24526-5.2-032" "REQ-24526-5.2-033"]
def cTagVid : Codec Nat := masked 2 12

/-- S-TAG VID: 12 bits on two octets, bits 8 to 5 of the first octet spare. -/
@[req "REQ-24526-5.2-034" "REQ-24526-5.2-035"]
def sTagVid : Codec Nat := masked 2 12

/-- PCP (3 bits) and DEI (1 bit) of a tag. -/
structure PcpDei where
  pcp : Fin 8
  dei : Bool
  deriving Repr, DecidableEq

/-- The octet of the basic PCP/DEI types: PCP in bits 4 to 2, DEI in bit 1. -/
def PcpDei.toByte (x : PcpDei) : UInt8 := UInt8.ofNat (2 * x.pcp.val + x.dei.toNat)

/-- Bits 8 to 5 are spare. -/
def PcpDei.ofByte (b : UInt8) : PcpDei :=
  ⟨⟨b.toNat / 2 % 8, Nat.mod_lt _ (by decide)⟩, b.toNat % 2 == 1⟩

theorem PcpDei.ofByte_toByte (x : PcpDei) : PcpDei.ofByte x.toByte = x := by
  obtain ⟨p, d⟩ := x
  revert p d; decide

/-- The basic PCP/DEI codec. -/
def pcpDeiCodec : Codec PcpDei where
  encode x := [x.toByte]
  decode := do
    let b ← Decoder.byte
    pure (PcpDei.ofByte b)
  wf _ := True

theorem pcpDei_roundTrip : pcpDeiCodec.RoundTrip := by
  intro x rest _
  show Except.ok (PcpDei.ofByte x.toByte, rest) = _
  rw [PcpDei.ofByte_toByte]

/-- 802.1Q C-TAG PCP/DEI. -/
@[req "REQ-24526-5.2-036" "REQ-24526-5.2-037"]
def cTagPcpDei : Codec PcpDei := pcpDeiCodec

/-- 802.1Q S-TAG PCP/DEI. -/
@[req "REQ-24526-5.2-040" "REQ-24526-5.2-041"]
def sTagPcpDei : Codec PcpDei := pcpDeiCodec

/-- Extended PCP/DEI (figures 5.2.4B and 5.2.4C): presence bits 6 (PCP) and 5 (DEI). -/
structure ExtPcpDei where
  pcp : Option (Fin 8)
  dei : Option Bool
  deriving Repr, DecidableEq

/-- The octet: absent fields are spare and written as zero, as are bits 8 and 7. -/
def ExtPcpDei.toByte (x : ExtPcpDei) : UInt8 :=
  UInt8.ofNat ((if x.pcp.isSome then 32 else 0) + (if x.dei.isSome then 16 else 0)
    + 2 * (x.pcp.getD 0).val + (x.dei.getD false).toNat)

/-- Fields whose presence bit is zero are ignored. -/
def ExtPcpDei.ofByte (b : UInt8) : ExtPcpDei :=
  ⟨if b.toNat / 32 % 2 == 1 then some ⟨b.toNat / 2 % 8, Nat.mod_lt _ (by decide)⟩ else none,
   if b.toNat / 16 % 2 == 1 then some (b.toNat % 2 == 1) else none⟩

theorem ExtPcpDei.ofByte_toByte (x : ExtPcpDei) : ExtPcpDei.ofByte x.toByte = x := by
  obtain ⟨p, d⟩ := x
  cases p with
  | none => cases d with
    | none => decide
    | some d => cases d <;> decide
  | some p => cases d with
    | none => revert p; decide
    | some d => cases d <;> (revert p; decide)

/-- The extended PCP/DEI codec. -/
def extPcpDeiCodec : Codec ExtPcpDei where
  encode x := [x.toByte]
  decode := do
    let b ← Decoder.byte
    pure (ExtPcpDei.ofByte b)
  wf _ := True

theorem extPcpDei_roundTrip : extPcpDeiCodec.RoundTrip := by
  intro x rest _
  show Except.ok (ExtPcpDei.ofByte x.toByte, rest) = _
  rw [ExtPcpDei.ofByte_toByte]

/-- Extended 802.1Q C-TAG PCP/DEI. -/
@[req "REQ-24526-5.2-038" "REQ-24526-5.2-039"]
def extCTag : Codec ExtPcpDei := extPcpDeiCodec

/-- Extended 802.1Q S-TAG PCP/DEI; bits 8 and 7 are spare and zero. -/
@[req "REQ-24526-5.2-042" "REQ-24526-5.2-043"]
def extSTag : Codec ExtPcpDei := extPcpDeiCodec

/-- Ethertype, two octets. -/
@[req "REQ-24526-5.2-044"]
def etherType : Codec Nat := Codec.beNat 2

/-- DNN: one-octet length and an APN (TS 23.003). -/
@[req "REQ-24526-5.2-045"]
def dnnField : Codec Bytes := lp1

/-- Connection capabilities: the number of capabilities, then one identifier octet each.
Spare identifiers are kept (they are "unknown", not an error). -/
@[req "REQ-24526-5.2-046" "REQ-24526-5.2-047"]
def connCapsField : Codec Bytes := lp1

/-- Destination FQDN: one-octet length and the FQDN as encoded in TS 23.003 28.3.2.1. -/
@[req "REQ-24526-5.2-048" "REQ-24526-5.2-049"]
def fqdnField : Codec Bytes := lp1

/-- Regular expression: one-octet length and a POSIX extended regular expression. -/
@[req "REQ-24526-5.2-050" "REQ-24526-5.2-051"]
def regexField : Codec Bytes := lp1

/-- OS App Id with its length octet. -/
@[req "REQ-24526-5.2-052"]
def osAppField : Codec Bytes := lp1

/-- Destination MAC address range: low limit then high limit. -/
@[req "REQ-24526-5.2-053" "REQ-24526-5.2-054"]
def macRange : Codec (Bytes × Bytes) := (Codec.fixed 6).seq (Codec.fixed 6)

theorem macRange_roundTrip : macRange.RoundTrip :=
  Codec.seq_roundTrip (Codec.fixed_roundTrip 6) (Codec.fixed_roundTrip 6)

/-- PIN ID. -/
@[req "REQ-24526-5.2-055"]
def pinField : Codec Bytes := lp1

/-- Connectivity group ID. -/
@[req "REQ-24526-5.2-056"]
def groupField : Codec Bytes := lp1

/-! ## IP 3 tuple -/

/-- The IP 3 tuple component: every field is optional. -/
structure IpTuple where
  v4 : Option (Bytes × Bytes)
  v6 : Option (Bytes × UInt8)
  proto : Option UInt8
  port : Option Nat
  range : Option (Nat × Nat)
  deriving Repr, DecidableEq

/-- The information bitmap: bit 1 IPv4, 2 IPv6, 3 protocol, 4 single port, 5 port range. -/
def IpTuple.bitmap (t : IpTuple) : UInt8 :=
  UInt8.ofNat (t.v4.isSome.toNat + 2 * t.v6.isSome.toNat + 4 * t.proto.isSome.toNat
    + 8 * t.port.isSome.toNat + 16 * t.range.isSome.toNat)

/-- Bit `i` (0-based) of an octet. -/
def bitOf (b : UInt8) (i : Nat) : Bool := b.toNat / 2 ^ i % 2 == 1

theorem IpTuple.bits (t : IpTuple) :
    bitOf t.bitmap 0 = t.v4.isSome ∧ bitOf t.bitmap 1 = t.v6.isSome ∧
    bitOf t.bitmap 2 = t.proto.isSome ∧ bitOf t.bitmap 3 = t.port.isSome ∧
    bitOf t.bitmap 4 = t.range.isSome := by
  unfold IpTuple.bitmap
  generalize t.v4.isSome = a
  generalize t.v6.isSome = b
  generalize t.proto.isSome = c
  generalize t.port.isSome = d
  generalize t.range.isSome = e
  revert a b c d e; decide

/-- IP 3 tuple: the bitmap is sent first, then the fields it announces in order. -/
@[req "REQ-24526-5.2-019" "REQ-24526-5.2-020"]
def ipTupleCodec : Codec IpTuple where
  encode t := t.bitmap :: (optEncode ipv4Addr t.v4 ++ optEncode ipv6Prefix t.v6
    ++ optEncode protocolId t.proto ++ optEncode port t.port ++ optEncode portRange t.range)
  decode := do
    let b ← Decoder.byte
    let v4 ← optDecode ipv4Addr (bitOf b 0)
    let v6 ← optDecode ipv6Prefix (bitOf b 1)
    let proto ← optDecode protocolId (bitOf b 2)
    let p ← optDecode port (bitOf b 3)
    let r ← optDecode portRange (bitOf b 4)
    pure ⟨v4, v6, proto, p, r⟩
  wf t := optWf ipv4Addr t.v4 ∧ optWf ipv6Prefix t.v6 ∧ optWf protocolId t.proto ∧
    optWf port t.port ∧ optWf portRange t.range

theorem ipTuple_roundTrip : ipTupleCodec.RoundTrip := by
  intro t rest ⟨h4, h6, hp, hs, hr⟩
  obtain ⟨b0, b1, b2, b3, b4⟩ := t.bits
  simp only [ipTupleCodec, List.cons_append, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), b0, b1, b2, b3, b4,
    Decoder.bind_ok (optDecode_encode ipv4Addr_roundTrip _ _ h4),
    Decoder.bind_ok (optDecode_encode ipv6Prefix_roundTrip _ _ h6),
    Decoder.bind_ok (optDecode_encode (c := protocolId) Codec.octet_roundTrip _ _ hp),
    Decoder.bind_ok (optDecode_encode port_roundTrip _ _ hs),
    Decoder.bind_ok (optDecode_encode portRange_roundTrip _ _ hr)]
  rfl

/-! ## Traffic descriptor components -/

/-- One traffic descriptor component (table 5.2.1). -/
inductive TdComp where
  | matchAll
  | osIdApp (osId appId : Bytes)
  | ipv4 (addr mask : Bytes)
  | ipv6 (addr : Bytes) (prefixLen : UInt8)
  | protocol (p : UInt8)
  | port (p : Nat)
  | portRange (low high : Nat)
  | ipTuple (t : IpTuple)
  | spi (v : Bytes)
  | tos (value mask : UInt8)
  | flowLabel (v : Nat)
  | mac (a : Bytes)
  | cVid (v : Nat)
  | sVid (v : Nat)
  | cPcp (v : PcpDei)
  | sPcp (v : PcpDei)
  | etherType (v : Nat)
  | dnn (d : Bytes)
  | extCPcp (v : ExtPcpDei)
  | extSPcp (v : ExtPcpDei)
  | connCaps (ids : Bytes)
  | fqdn (name : Bytes)
  | regex (re : Bytes)
  | osApp (appId : Bytes)
  | macRange (low high : Bytes)
  | pinId (id : Bytes)
  | groupId (id : Bytes)
  deriving Repr, DecidableEq

namespace TdComp

/-- The traffic descriptor component type identifier. -/
def typ : TdComp → UInt8
  | matchAll => 0x01 | .osIdApp .. => 0x08 | .ipv4 .. => 0x10 | .ipv6 .. => 0x21
  | .protocol .. => 0x30 | .port .. => 0x50 | .portRange .. => 0x51 | .ipTuple .. => 0x52
  | .spi .. => 0x60 | .tos .. => 0x70 | .flowLabel .. => 0x80 | .mac .. => 0x81
  | .cVid .. => 0x83 | .sVid .. => 0x84 | .cPcp .. => 0x85 | .sPcp .. => 0x86
  | .etherType .. => 0x87 | .dnn .. => 0x88 | .extCPcp .. => 0x89 | .extSPcp .. => 0x8A
  | .connCaps .. => 0x90 | .fqdn .. => 0x91 | .regex .. => 0x92 | .osApp .. => 0xA0
  | .macRange .. => 0xA1 | .pinId .. => 0xA2 | .groupId .. => 0xA3

/-- The assigned identifiers; all others are spare and read as unknown. -/
@[req "REQ-24526-5.2-005"]
def knownType (t : UInt8) : Bool :=
  [0x01, 0x08, 0x10, 0x21, 0x30, 0x50, 0x51, 0x52, 0x60, 0x70, 0x80, 0x81, 0x83, 0x84,
    0x85, 0x86, 0x87, 0x88, 0x89, 0x8A, 0x90, 0x91, 0x92, 0xA0, 0xA1, 0xA2, 0xA3].contains t

/-- The value field. "match-all" has none. -/
@[req "REQ-24526-5.2-006"]
def value : TdComp → Bytes
  | matchAll => []
  | .osIdApp o a => TS24526.osIdApp.encode (o, a)
  | .ipv4 a m => ipv4Addr.encode (a, m)
  | .ipv6 a p => ipv6Prefix.encode (a, p)
  | .protocol p => protocolId.encode p
  | .port p => TS24526.port.encode p
  | .portRange l h => TS24526.portRange.encode (l, h)
  | .ipTuple t => ipTupleCodec.encode t
  | .spi v => TS24526.spi.encode v
  | .tos v m => tosClass.encode (v, m)
  | .flowLabel v => TS24526.flowLabel.encode v
  | .mac a => macAddr.encode a
  | .cVid v => cTagVid.encode v
  | .sVid v => sTagVid.encode v
  | .cPcp v => cTagPcpDei.encode v
  | .sPcp v => sTagPcpDei.encode v
  | .etherType v => TS24526.etherType.encode v
  | .dnn d => dnnField.encode d
  | .extCPcp v => extCTag.encode v
  | .extSPcp v => extSTag.encode v
  | .connCaps l => connCapsField.encode l
  | .fqdn n => fqdnField.encode n
  | .regex r => regexField.encode r
  | .osApp a => osAppField.encode a
  | .macRange l h => TS24526.macRange.encode (l, h)
  | .pinId i => pinField.encode i
  | .groupId i => groupField.encode i

/-- A component is its type identifier, sent first, then its value field. -/
@[req "REQ-24526-5.2-003" "REQ-24526-5.2-004"]
def encode (c : TdComp) : Bytes := c.typ :: c.value

/-- The field-size constraints. -/
def wf : TdComp → Prop
  | matchAll => True
  | .osIdApp o a => TS24526.osIdApp.wf (o, a)
  | .ipv4 a m => ipv4Addr.wf (a, m)
  | .ipv6 a p => ipv6Prefix.wf (a, p)
  | .protocol p => protocolId.wf p
  | .port p => TS24526.port.wf p
  | .portRange l h => TS24526.portRange.wf (l, h)
  | .ipTuple t => ipTupleCodec.wf t
  | .spi v => TS24526.spi.wf v
  | .tos v m => tosClass.wf (v, m)
  | .flowLabel v => TS24526.flowLabel.wf v
  | .mac a => macAddr.wf a
  | .cVid v => cTagVid.wf v
  | .sVid v => sTagVid.wf v
  | .cPcp v => cTagPcpDei.wf v
  | .sPcp v => sTagPcpDei.wf v
  | .etherType v => TS24526.etherType.wf v
  | .dnn d => dnnField.wf d
  | .extCPcp v => extCTag.wf v
  | .extSPcp v => extSTag.wf v
  | .connCaps l => connCapsField.wf l
  | .fqdn n => fqdnField.wf n
  | .regex r => regexField.wf r
  | .osApp a => osAppField.wf a
  | .macRange l h => TS24526.macRange.wf (l, h)
  | .pinId i => pinField.wf i
  | .groupId i => groupField.wf i

/-- Reads one value field with a codec and wraps it. -/
def rd {α : Type} (c : Codec α) (f : α → TdComp) : Decoder TdComp := do
  let x ← c.decode
  pure (f x)

theorem rd_ok {α : Type} {c : Codec α} (h : c.RoundTrip) (f : α → TdComp) (x : α) (rest : Bytes)
    (w : c.wf x) : rd c f (c.encode x ++ rest) = .ok (f x, rest) := by
  unfold rd
  rw [Decoder.bind_ok (h x rest w)]
  rfl

/-- The decoder of the value field of a given type. -/
def decodeValue (t : UInt8) : Decoder TdComp :=
  match t.toNat with
  | 0x01 => pure matchAll
  | 0x08 => rd TS24526.osIdApp fun x => .osIdApp x.1 x.2
  | 0x10 => rd ipv4Addr fun x => .ipv4 x.1 x.2
  | 0x21 => rd ipv6Prefix fun x => .ipv6 x.1 x.2
  | 0x30 => rd protocolId .protocol
  | 0x50 => rd TS24526.port .port
  | 0x51 => rd TS24526.portRange fun x => .portRange x.1 x.2
  | 0x52 => rd ipTupleCodec .ipTuple
  | 0x60 => rd TS24526.spi .spi
  | 0x70 => rd tosClass fun x => .tos x.1 x.2
  | 0x80 => rd TS24526.flowLabel .flowLabel
  | 0x81 => rd macAddr .mac
  | 0x83 => rd cTagVid .cVid
  | 0x84 => rd sTagVid .sVid
  | 0x85 => rd cTagPcpDei .cPcp
  | 0x86 => rd sTagPcpDei .sPcp
  | 0x87 => rd TS24526.etherType .etherType
  | 0x88 => rd dnnField .dnn
  | 0x89 => rd extCTag .extCPcp
  | 0x8A => rd extSTag .extSPcp
  | 0x90 => rd connCapsField .connCaps
  | 0x91 => rd fqdnField .fqdn
  | 0x92 => rd regexField .regex
  | 0xA0 => rd osAppField .osApp
  | 0xA1 => rd TS24526.macRange fun x => .macRange x.1 x.2
  | 0xA2 => rd pinField .pinId
  | 0xA3 => rd groupField .groupId
  | _ => Decoder.fail (.invalid "unknown traffic descriptor component type")

/-- One component. -/
def decode : Decoder TdComp := do
  let t ← Decoder.byte
  decodeValue t

theorem decodeValue_value (c : TdComp) (h : c.wf) (rest : Bytes) :
    decodeValue c.typ (c.value ++ rest) = .ok (c, rest) := by
  cases c with
  | matchAll => rfl
  | osIdApp o a => exact rd_ok osIdApp_roundTrip _ (o, a) rest h
  | ipv4 a m => exact rd_ok ipv4Addr_roundTrip _ (a, m) rest h
  | ipv6 a p => exact rd_ok ipv6Prefix_roundTrip _ (a, p) rest h
  | protocol p => exact rd_ok (c := protocolId) Codec.octet_roundTrip _ p rest h
  | port p => exact rd_ok port_roundTrip _ p rest h
  | portRange l u => exact rd_ok portRange_roundTrip _ (l, u) rest h
  | ipTuple t => exact rd_ok ipTuple_roundTrip _ t rest h
  | spi v => exact rd_ok (c := TS24526.spi) (Codec.fixed_roundTrip 4) _ v rest h
  | tos v m => exact rd_ok tosClass_roundTrip _ (v, m) rest h
  | flowLabel v => exact rd_ok (c := TS24526.flowLabel) (masked_roundTrip 3 20) _ v rest h
  | mac a => exact rd_ok (c := macAddr) (Codec.fixed_roundTrip 6) _ a rest h
  | cVid v => exact rd_ok (c := cTagVid) (masked_roundTrip 2 12) _ v rest h
  | sVid v => exact rd_ok (c := sTagVid) (masked_roundTrip 2 12) _ v rest h
  | cPcp v => exact rd_ok (c := cTagPcpDei) pcpDei_roundTrip _ v rest h
  | sPcp v => exact rd_ok (c := sTagPcpDei) pcpDei_roundTrip _ v rest h
  | etherType v => exact rd_ok (c := TS24526.etherType) (Codec.beNat_roundTrip 2) _ v rest h
  | dnn d => exact rd_ok (c := dnnField) (lp_roundTrip 1) _ d rest h
  | extCPcp v => exact rd_ok (c := extCTag) extPcpDei_roundTrip _ v rest h
  | extSPcp v => exact rd_ok (c := extSTag) extPcpDei_roundTrip _ v rest h
  | connCaps l => exact rd_ok (c := connCapsField) (lp_roundTrip 1) _ l rest h
  | fqdn n => exact rd_ok (c := fqdnField) (lp_roundTrip 1) _ n rest h
  | regex r => exact rd_ok (c := regexField) (lp_roundTrip 1) _ r rest h
  | osApp a => exact rd_ok (c := osAppField) (lp_roundTrip 1) _ a rest h
  | macRange l u => exact rd_ok macRange_roundTrip _ (l, u) rest h
  | pinId i => exact rd_ok (c := pinField) (lp_roundTrip 1) _ i rest h
  | groupId i => exact rd_ok (c := groupField) (lp_roundTrip 1) _ i rest h

theorem known_typ (c : TdComp) : knownType c.typ = true := by
  cases c <;> simp only [typ] <;> decide

theorem itemOk (c : TdComp) (h : c.wf) : ItemOk knownType decode encode c where
  head := ⟨c.typ, c.value, rfl, c.known_typ⟩
  read rest := by
    simp only [decode, encode, List.cons_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
    exact decodeValue_value c h rest

end TdComp

/-! ## Location criteria -/

/-- One location area of the location criteria (table 5.2.2). -/
inductive LocationArea where
  /-- E-UTRA cell identities, 7 octets each (TS 38.413 9.3.1.9). -/
  | eutraCells (cells : List Bytes)
  /-- NR cell identities, 8 octets each (TS 38.413 9.3.1.7). -/
  | nrCells (cells : List Bytes)
  /-- Global gNB identities, 7 octets each (TS 38.413 9.3.1.6). -/
  | ranNodes (ids : List Bytes)
  /-- A 5GS tracking area identity list (TS 24.501 9.11.3.9), from its length octet. -/
  | taiList (l : TaiList)
  deriving Repr, DecidableEq

/-- `n` fields of `k` octets. -/
def takeFields (k : Nat) : Nat → Decoder (List Bytes)
  | 0 => pure []
  | n + 1 => do
    let c ← Decoder.take k
    let r ← takeFields k n
    pure (c :: r)

theorem takeFields_encode (k : Nat) (rest : Bytes) :
    ∀ l : List Bytes, (∀ c ∈ l, c.length = k) →
      takeFields k l.length (l.flatMap id ++ rest) = .ok (l, rest) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro h
    simp only [List.length_cons, takeFields, List.flatMap_cons, id_eq, List.append_assoc]
    rw [Decoder.bind_ok (Decoder.take_append_of_length (h c (by simp)) _),
      Decoder.bind_ok (ih fun x hx => h x (by simp [hx]))]
    rfl

/-- A count octet followed by that many fields of `k` octets. -/
def cellList (k : Nat) : Codec (List Bytes) where
  encode l := UInt8.ofNat l.length :: l.flatMap id
  decode := do
    let n ← Decoder.byte
    takeFields k n.toNat
  wf l := l.length < 256 ∧ ∀ c ∈ l, c.length = k

theorem cellList_roundTrip (k : Nat) : (cellList k).RoundTrip := by
  intro l rest h
  simp only [cellList, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), UInt8.toNat_ofNat_of_lt' h.1]
  exact takeFields_encode k rest l h.2

/-- The E-UTRA cell identities list contents. -/
@[req "REQ-24526-5.2-093" "REQ-24526-5.2-094"]
def eutraList : Codec (List Bytes) := cellList 7

/-- The NR cell identities list contents. -/
@[req "REQ-24526-5.2-095" "REQ-24526-5.2-096"]
def nrList : Codec (List Bytes) := cellList 8

/-- The global RAN node identities list contents. -/
@[req "REQ-24526-5.2-097" "REQ-24526-5.2-098"]
def gnbList : Codec (List Bytes) := cellList 7

/-- The TAI list contents: the 5GS tracking area identity list from its length octet. -/
@[req "REQ-24526-5.2-099"]
def taiField : Codec TaiList where
  encode l := l.encodeLv
  decode := do
    let bs ← lp1.decode
    match TaiList.decode bs with
    | some l => pure l
    | none => Decoder.fail (.invalid "TAI list")
  wf l := l.wfLv ∧ TaiList.decode l.encode = some l

theorem taiField_roundTrip : taiField.RoundTrip := by
  intro l rest ⟨h, hd⟩
  have hlen : l.encode.length < 256 := h.2.2
  have he : l.encodeLv = lp1.encode l.encode := by
    simp only [TaiList.encodeLv, TS24501.IE.Mm1.lv, Bytes.octet, lp, beEncode]
    simp [Nat.mod_eq_of_lt hlen]
  simp only [taiField, he]
  rw [Decoder.bind_ok (lp_roundTrip 1 l.encode rest (by simpa [lp] using hlen))]
  simp [hd]

namespace LocationArea

/-- The type of location area. -/
def typ : LocationArea → UInt8
  | eutraCells .. => 1 | nrCells .. => 2 | ranNodes .. => 3 | .taiList .. => 4

/-- The assigned types; all others are spare. -/
def knownType (t : UInt8) : Bool := [1, 2, 3, 4].contains t

/-- The contents of a location area. -/
def value : LocationArea → Bytes
  | eutraCells l => eutraList.encode l
  | nrCells l => nrList.encode l
  | ranNodes l => gnbList.encode l
  | .taiList l => taiField.encode l

/-- Type octet then contents. -/
def encode (a : LocationArea) : Bytes := a.typ :: a.value

/-- Size constraints. -/
def wf : LocationArea → Prop
  | eutraCells l => eutraList.wf l
  | nrCells l => nrList.wf l
  | ranNodes l => gnbList.wf l
  | .taiList l => taiField.wf l

/-- The decoder of one location area. -/
def decode : Decoder LocationArea := do
  let t ← Decoder.byte
  match t.toNat with
  | 1 => return eutraCells (← eutraList.decode)
  | 2 => return nrCells (← nrList.decode)
  | 3 => return ranNodes (← gnbList.decode)
  | 4 => return .taiList (← taiField.decode)
  | _ => Decoder.fail (.invalid "spare type of location area")

theorem itemOk (a : LocationArea) (h : a.wf) : ItemOk knownType decode encode a where
  head := ⟨a.typ, a.value, rfl, by cases a <;> simp only [typ] <;> decide⟩
  read rest := by
    simp only [decode, encode, List.cons_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
    cases a with
    | eutraCells l =>
      simp only [typ, value]
      exact Decoder.bind_ok (cellList_roundTrip 7 l rest h)
    | nrCells l =>
      simp only [typ, value]
      exact Decoder.bind_ok (cellList_roundTrip 8 l rest h)
    | ranNodes l =>
      simp only [typ, value]
      exact Decoder.bind_ok (cellList_roundTrip 7 l rest h)
    | taiList l =>
      simp only [typ, value]
      exact Decoder.bind_ok (taiField_roundTrip l rest h)

end LocationArea

/-- The location criteria: a length octet, then one or more location areas; an area of a
spare type ends the recognised part. -/
structure Location where
  areas : List LocationArea
  unknown : Unknown
  deriving Repr, DecidableEq

/-- The octets covered by the length of location criteria. -/
def Location.body (l : Location) : Bytes :=
  encodeItems LocationArea.encode l.areas ++ l.unknown.encode

/-- Location criteria value field. -/
@[req "REQ-24526-5.2-077"]
def locationCodec : Codec Location where
  encode l := lp1.encode l.body
  decode := do
    let bs ← lp1.decode
    match parseList LocationArea.knownType LocationArea.decode bs with
    | .ok (a, u) => pure ⟨a, u⟩
    | .error e => Decoder.fail e
  wf l := (∀ a ∈ l.areas, a.wf) ∧ l.unknown.Wf LocationArea.knownType ∧ l.body.length < 256

theorem location_roundTrip : locationCodec.RoundTrip := by
  intro l rest ⟨ha, hu, hlen⟩
  simp only [locationCodec]
  rw [Decoder.bind_ok (lp_roundTrip 1 l.body rest (by simpa [lp] using hlen))]
  simp only [Location.body,
    parseList_encode l.areas l.unknown (fun a h => LocationArea.itemOk a (ha a h)) hu]
  rfl

/-! ## Route selection descriptor components -/

/-- A time window: start and stop as 64-bit NTP timestamps. -/
structure TimeWindow where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

/-- Starttime then Stoptime, each in the 64-bit NTP format (RFC 5905). -/
@[req "REQ-24526-5.2-078"]
def timeWindowCodec : Codec TimeWindow where
  encode w := beEncode 8 w.start ++ beEncode 8 w.stop
  decode := do
    let a ← Decoder.beNat 8
    let b ← Decoder.beNat 8
    pure ⟨a, b⟩
  wf w := w.start < 256 ^ 8 ∧ w.stop < 256 ^ 8

theorem timeWindow_roundTrip : timeWindowCodec.RoundTrip := by
  intro w rest ⟨h1, h2⟩
  simp only [timeWindowCodec, List.append_assoc]
  rw [Decoder.bind_ok (Decoder.beNat_append 8 _ _ h1),
    Decoder.bind_ok (Decoder.beNat_append 8 _ _ h2)]
  rfl

/-- One octet holding a value of another TS, with a decoder that may reject it. -/
def nibbleField {α : Type} (toN : α → Nat) (ofN : Nat → Option α) (what : String) : Codec α where
  encode x := [UInt8.ofNat (toN x)]
  decode := do
    let b ← Decoder.byte
    match ofN b.toNat with
    | some x => pure x
    | none => Decoder.fail (.invalid what)
  wf x := toN x < 256 ∧ ofN (toN x) = some x

theorem nibbleField_roundTrip {α : Type} (toN : α → Nat) (ofN : Nat → Option α)
    (what : String) : (nibbleField toN ofN what).RoundTrip := by
  intro x rest ⟨h, ho⟩
  simp only [nibbleField, List.cons_append, List.nil_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), UInt8.toNat_ofNat_of_lt' h, ho]
  rfl

/-- SSC mode: bits 3 to 1 as in TS 24.501 9.11.4.16, bits 8 to 4 spare. -/
@[req "REQ-24526-5.2-060" "REQ-24526-5.2-061"]
def sscField : Codec SscMode :=
  nibbleField SscMode.toBits (fun n => SscMode.ofBits (n % 8)) "SSC mode"

/-- PDU session type: bits 3 to 1 as in TS 24.501 9.11.4.11, bits 8 to 4 spare. -/
@[req "REQ-24526-5.2-066" "REQ-24526-5.2-067"]
def pduTypeField : Codec PduSessionType :=
  nibbleField PduSessionType.toBits (fun n => some (PduSessionType.ofBits n)) "PDU session type"

/-- Preferred access type: bits 2 and 1 as in TS 24.501 9.11.2.1A, bits 8 to 3 spare. -/
@[req "REQ-24526-5.2-069" "REQ-24526-5.2-070"]
def accessField : Codec AccessType :=
  nibbleField (fun a => a.toNibble.val)
    (fun n => AccessType.ofNibble ⟨n % 4, by omega⟩) "access type"

/-- S-NSSAI: a length octet and the S-NSSAI value without the mapped HPLMN fields. -/
@[req "REQ-24526-5.2-063" "REQ-24526-5.2-064"]
def snssaiField : Codec SNssai where
  encode s := lp1.encode s.encode
  decode := do
    let bs ← lp1.decode
    match SNssai.decode bs with
    | some (.sst s) => pure (.sst s)
    | some (.sstSd s d) => pure (.sstSd s d)
    | _ => Decoder.fail (.invalid "S-NSSAI with mapped fields or bad length")
  wf s := match s with
    | .sst _ => True
    | .sstSd .. => True
    | _ => False

theorem snssai_roundTrip : snssaiField.RoundTrip := by
  intro s rest h
  have hl : s.encode.length < 256 ^ 1 := by
    match s, h with
    | .sst _, _ => simp [SNssai.encode]
    | .sstSd _ (_, _, _), _ => simp [SNssai.encode]
  simp only [snssaiField]
  rw [Decoder.bind_ok (lp_roundTrip 1 s.encode rest hl)]
  simp only [SNssai.decode_encode]
  match s, h with
  | .sst _, _ => rfl
  | .sstSd _ _, _ => rfl

/-- PDU session pair ID (TS 24.501 9.11.4.32). -/
@[req "REQ-24526-5.2-083" "REQ-24526-5.2-084"]
def pairIdField : Codec Nat :=
  nibbleField id (fun n => if n ≤ 6 then some n else none) "PDU session pair ID"

/-- RSN (TS 24.501 9.11.4.33). -/
@[req "REQ-24526-5.2-085" "REQ-24526-5.2-086"]
def rsnField : Codec Rsn :=
  nibbleField (fun r => match r with | .v1 => 0 | .v2 => 1)
    (fun n => match n with | 0 => some .v1 | 1 => some .v2 | _ => none) "RSN"

/-- One route selection descriptor component. -/
inductive RsdComp where
  | sscMode (m : SscMode)
  | snssai (s : SNssai)
  | dnn (d : Bytes)
  | pduType (t : PduSessionType)
  | accessType (a : AccessType)
  | multiAccess
  | nonSeamlessOffload
  | location (l : Location)
  | timeWindow (w : TimeWindow)
  | proseRelayOffload
  | pairId (p : Nat)
  | rsn (r : Rsn)
  | proseMultiPath
  deriving Repr, DecidableEq

namespace RsdComp

/-- The route selection descriptor component type identifier. -/
def typ : RsdComp → UInt8
  | .sscMode .. => 0x01 | .snssai .. => 0x02 | .dnn .. => 0x04 | .pduType .. => 0x08
  | .accessType .. => 0x10 | multiAccess => 0x11 | nonSeamlessOffload => 0x20
  | .location .. => 0x40 | .timeWindow .. => 0x80 | proseRelayOffload => 0x81
  | .pairId .. => 0x82 | .rsn .. => 0x83 | proseMultiPath => 0x84

/-- The assigned identifiers; all others are spare and read as unknown. -/
@[req "REQ-24526-5.2-059"]
def knownType (t : UInt8) : Bool :=
  [0x01, 0x02, 0x04, 0x08, 0x10, 0x11, 0x20, 0x40, 0x80, 0x81, 0x82, 0x83, 0x84].contains t

/-- The value field; the indications and the preferences without parameter have none. -/
@[req "REQ-24526-5.2-072" "REQ-24526-5.2-074" "REQ-24526-5.2-079" "REQ-24526-5.2-087"]
def value : RsdComp → Bytes
  | .sscMode m => sscField.encode m
  | .snssai s => snssaiField.encode s
  | .dnn d => dnnField.encode d
  | .pduType t => pduTypeField.encode t
  | .accessType a => accessField.encode a
  | multiAccess => []
  | nonSeamlessOffload => []
  | .location l => locationCodec.encode l
  | .timeWindow w => timeWindowCodec.encode w
  | proseRelayOffload => []
  | .pairId p => pairIdField.encode p
  | .rsn r => rsnField.encode r
  | proseMultiPath => []

/-- A component is its type identifier, sent first, then its value field. -/
@[req "REQ-24526-5.2-057" "REQ-24526-5.2-058" "REQ-24526-5.2-065"]
def encode (c : RsdComp) : Bytes := c.typ :: c.value

/-- Size and value constraints. -/
def wf : RsdComp → Prop
  | .sscMode m => sscField.wf m
  | .snssai s => snssaiField.wf s
  | .dnn d => dnnField.wf d
  | .pduType t => pduTypeField.wf t
  | .accessType a => accessField.wf a
  | .location l => locationCodec.wf l
  | .timeWindow w => timeWindowCodec.wf w
  | .pairId p => pairIdField.wf p
  | .rsn r => rsnField.wf r
  | _ => True

/-- Reads one value field with a codec and wraps it. -/
def rd {α : Type} (c : Codec α) (f : α → RsdComp) : Decoder RsdComp := do
  let x ← c.decode
  pure (f x)

theorem rd_ok {α : Type} {c : Codec α} (h : c.RoundTrip) (f : α → RsdComp) (x : α) (rest : Bytes)
    (w : c.wf x) : rd c f (c.encode x ++ rest) = .ok (f x, rest) := by
  unfold rd
  rw [Decoder.bind_ok (h x rest w)]
  rfl

/-- The decoder of the value field of a given type. -/
def decodeValue (t : UInt8) : Decoder RsdComp :=
  match t.toNat with
  | 0x01 => rd sscField .sscMode
  | 0x02 => rd snssaiField .snssai
  | 0x04 => rd dnnField .dnn
  | 0x08 => rd pduTypeField .pduType
  | 0x10 => rd accessField .accessType
  | 0x11 => pure multiAccess
  | 0x20 => pure nonSeamlessOffload
  | 0x40 => rd locationCodec .location
  | 0x80 => rd timeWindowCodec .timeWindow
  | 0x81 => pure proseRelayOffload
  | 0x82 => rd pairIdField .pairId
  | 0x83 => rd rsnField .rsn
  | 0x84 => pure proseMultiPath
  | _ => Decoder.fail (.invalid "unknown route selection descriptor component type")

/-- One component. -/
def decode : Decoder RsdComp := do
  let t ← Decoder.byte
  decodeValue t

theorem decodeValue_value (c : RsdComp) (h : c.wf) (rest : Bytes) :
    decodeValue c.typ (c.value ++ rest) = .ok (c, rest) := by
  cases c with
  | sscMode m => exact rd_ok (c := sscField) (nibbleField_roundTrip _ _ _) _ m rest h
  | snssai s => exact rd_ok snssai_roundTrip _ s rest h
  | dnn d => exact rd_ok (c := dnnField) (lp_roundTrip 1) _ d rest h
  | pduType t => exact rd_ok (c := pduTypeField) (nibbleField_roundTrip _ _ _) _ t rest h
  | accessType a => exact rd_ok (c := accessField) (nibbleField_roundTrip _ _ _) _ a rest h
  | multiAccess => rfl
  | nonSeamlessOffload => rfl
  | location l => exact rd_ok location_roundTrip _ l rest h
  | timeWindow w => exact rd_ok timeWindow_roundTrip _ w rest h
  | proseRelayOffload => rfl
  | pairId p => exact rd_ok (c := pairIdField) (nibbleField_roundTrip _ _ _) _ p rest h
  | rsn r => exact rd_ok (c := rsnField) (nibbleField_roundTrip _ _ _) _ r rest h
  | proseMultiPath => rfl

theorem itemOk (c : RsdComp) (h : c.wf) : ItemOk knownType decode encode c where
  head := ⟨c.typ, c.value, rfl, by cases c <;> simp only [typ] <;> decide⟩
  read rest := by
    simp only [decode, encode, List.cons_append]
    rw [Decoder.bind_ok (Decoder.byte_cons _ _)]
    exact decodeValue_value c h rest

end RsdComp

/-! ## Route selection descriptors and URSP rules -/

/-- A route selection descriptor: precedence, the recognised components and the
unrecognised tail. -/
structure Rsd where
  precedence : UInt8
  comps : List RsdComp
  unknown : Unknown
  deriving Repr, DecidableEq

/-- Route selection descriptor contents. -/
def Rsd.contents (r : Rsd) : Bytes := encodeItems RsdComp.encode r.comps ++ r.unknown.encode

/-- The octets covered by the length of the route selection descriptor. -/
def Rsd.body (r : Rsd) : Bytes := r.precedence :: lp2.encode r.contents

/-- One route selection descriptor (figure 5.2.4). -/
def rsdCodec : Codec Rsd where
  encode r := lp2.encode r.body
  decode := do
    let bs ← lp2.decode
    match bs with
    | p :: r =>
      match lp2.decode r with
      | .ok (c, []) =>
        match parseList RsdComp.knownType RsdComp.decode c with
        | .ok (comps, u) => pure ⟨p, comps, u⟩
        | .error e => Decoder.fail e
      | _ => Decoder.fail (.invalid "route selection descriptor length")
    | [] => Decoder.fail (.invalid "empty route selection descriptor")
  wf r := (∀ c ∈ r.comps, c.wf) ∧ r.unknown.Wf RsdComp.knownType ∧ r.body.length < 65536

theorem lp2_roundTrip_nil (v : Bytes) (h : v.length < 65536) :
    lp2.decode (lp2.encode v) = .ok (v, []) := by
  have := lp_roundTrip 2 v [] (by simpa [lp] using h)
  simpa using this

theorem rsd_roundTrip : rsdCodec.RoundTrip := by
  intro r rest ⟨hc, hu, hlen⟩
  simp only [rsdCodec]
  rw [Decoder.bind_ok (lp_roundTrip 2 r.body rest (by simpa [lp] using hlen))]
  have hcl : r.contents.length < 65536 := by
    have : r.contents.length ≤ r.body.length := by
      simp only [Rsd.body, lp, List.length_cons, List.length_append]; omega
    omega
  simp only [Rsd.body, lp2_roundTrip_nil r.contents hcl]
  simp only [Rsd.contents,
    parseList_encode r.comps r.unknown (fun c h => RsdComp.itemOk c (hc c h)) hu]
  rfl

theorem lp2_head (v : Bytes) : ∃ t r, lp2.encode v = t :: r := by
  simp [lp, beEncode]

theorem rsd_itemOk (r : Rsd) (h : rsdCodec.wf r) :
    ItemOk (fun _ => true) rsdCodec.decode rsdCodec.encode r where
  head := by
    obtain ⟨t, x, e⟩ := lp2_head r.body
    exact ⟨t, x, e, rfl⟩
  read rest := rsd_roundTrip r rest h

/-- A URSP rule (figure 5.2.2). `rsds` is the route selection descriptor list;
`report` is the URSP rule enforcement report indication of the additional indications
octet, absent when that octet is not included. -/
structure Rule where
  precedence : UInt8
  td : List TdComp
  tdUnknown : Unknown
  rsds : List Rsd
  report : Option Bool
  deriving Repr, DecidableEq

namespace Rule

/-- The traffic descriptor field. -/
def tdBytes (r : Rule) : Bytes := encodeItems TdComp.encode r.td ++ r.tdUnknown.encode

/-- The route selection descriptor list field. -/
def rsdBytes (r : Rule) : Bytes := encodeItems rsdCodec.encode r.rsds

/-- The additional indications octet: URERI in bit 1, bits 2 to 8 zero. -/
@[req "REQ-24526-5.2-091"]
def reportBytes : Option Bool → Bytes
  | none => []
  | some b => [UInt8.ofNat b.toNat]

/-- Bits 2 to 8 of the additional indications octet are unknown to the receiver. -/
@[req "REQ-24526-5.2-092"]
def reportOf : Bytes → Option (Option Bool)
  | [] => some none
  | b :: _ => some (some (b.toNat % 2 == 1))

/-- The octets covered by the length of the URSP rule. -/
def body (r : Rule) : Bytes :=
  r.precedence :: (lp2.encode r.tdBytes ++ (lp2.encode r.rsdBytes ++ reportBytes r.report))

/-- Size constraints of a rule. -/
def wf (r : Rule) : Prop :=
  (∀ c ∈ r.td, c.wf) ∧ r.tdUnknown.Wf TdComp.knownType ∧ (∀ d ∈ r.rsds, rsdCodec.wf d) ∧
    r.body.length < 65536

/-- Reads the octets covered by the length of the URSP rule. -/
def ofBody : Bytes → Except DecodeError Rule
  | [] => .error (.invalid "empty URSP rule")
  | p :: r =>
    match lp2.decode r with
    | .error e => .error e
    | .ok (td, r) =>
      match lp2.decode r with
      | .error e => .error e
      | .ok (rs, r) =>
        match parseList TdComp.knownType TdComp.decode td,
            parseList (fun _ => true) rsdCodec.decode rs, reportOf r with
        | .ok (tds, u), .ok (rsds, none), some rep => .ok ⟨p, tds, u, rsds, rep⟩
        | .error e, _, _ => .error e
        | _, .error e, _ => .error e
        | _, _, _ => .error (.invalid "URSP rule")

theorem reportOf_bytes (o : Option Bool) : reportOf (reportBytes o) = some o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem ofBody_body (r : Rule) (h : r.wf) : ofBody r.body = .ok r := by
  obtain ⟨hc, hu, hr, hlen⟩ := h
  have htl : r.tdBytes.length < 65536 := by
    have : r.tdBytes.length ≤ r.body.length := by
      simp only [body, lp, List.length_cons, List.length_append]; omega
    omega
  have hrl : r.rsdBytes.length < 65536 := by
    have : r.rsdBytes.length ≤ r.body.length := by
      simp only [body, lp, List.length_cons, List.length_append]; omega
    omega
  have h1 := lp_roundTrip 2 r.tdBytes (lp2.encode r.rsdBytes ++ reportBytes r.report)
    (by simpa [lp] using htl)
  have h2 := lp_roundTrip 2 r.rsdBytes (reportBytes r.report) (by simpa [lp] using hrl)
  have h3 : parseList TdComp.knownType TdComp.decode r.tdBytes = .ok (r.td, r.tdUnknown) :=
    parseList_encode r.td r.tdUnknown (fun c h => TdComp.itemOk c (hc c h)) hu
  have h4 : parseList (fun _ => true) rsdCodec.decode r.rsdBytes = .ok (r.rsds, none) := by
    have := parseList_encode (known := fun _ => true) (d := rsdCodec.decode)
      (enc := rsdCodec.encode) r.rsds none (fun d h => rsd_itemOk d (hr d h)) trivial
    simpa [rsdBytes, Unknown.encode] using this
  simp only [body, ofBody, h1, h2, h3, h4, reportOf_bytes]

end Rule

/-- One URSP rule with its two-octet length. -/
def ruleCodec : Codec Rule where
  encode r := lp2.encode r.body
  decode := do
    let bs ← lp2.decode
    match Rule.ofBody bs with
    | .ok r => pure r
    | .error e => Decoder.fail e
  wf := Rule.wf

theorem rule_roundTrip : ruleCodec.RoundTrip := by
  intro r rest h
  simp only [ruleCodec]
  rw [Decoder.bind_ok (lp_roundTrip 2 r.body rest (by simpa [lp] using h.2.2.2))]
  simp only [Rule.ofBody_body r h]
  rfl

/-- UE policy part contents of type URSP: the rules one after the other. -/
@[req "REQ-24526-5.2-001"]
def encodeUrsp (rules : List Rule) : Bytes := encodeItems ruleCodec.encode rules

/-- Decodes URSP contents. -/
def decodeUrsp (bs : Bytes) : Except DecodeError (List Rule) :=
  (parseList (fun _ => true) ruleCodec.decode bs).map Prod.fst

theorem ursp_roundTrip (rules : List Rule) (h : ∀ r ∈ rules, r.wf) :
    decodeUrsp (encodeUrsp rules) = .ok rules := by
  have := parseList_encode (known := fun _ => true) (d := ruleCodec.decode)
    (enc := ruleCodec.encode) rules none
    (fun r hr => ⟨by
        obtain ⟨t, x, e⟩ := lp2_head r.body
        exact ⟨t, x, e, rfl⟩,
      fun rest => rule_roundTrip r rest (h r hr)⟩) trivial
  simp only [Unknown.encode, List.append_nil] at this
  simp only [decodeUrsp, encodeUrsp, this]
  rfl

end FiveGLean.TS24526
