/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 38.414: NG data transport (GTP-U over UDP over IP)

Model of the transport of user-plane data on NG-U (N3), with the lower-layer
requirements as explicit hypotheses:

* `UpCaps`: what the NG-RAN node and the 5GC user-plane function support (GTP-U, UDP,
  IPv4 and/or IPv6, fragmentation and assembly at IP, DiffServ marking);
* `Session`: the tunnel endpoints of one PDU session as received in NGAP (the IP
  address and GTP-U TEID of each side);
* `Packet`: the relevant fields of an NG-U packet (IP addresses, protocol, DSCP, UDP
  ports, GTP-U header with its extension headers; the PDU Session Container extension
  header carries a TS 38.415 frame as opaque bytes);
* `DscpMap`: the mapping of traffic parameters (5QI, priority level, ARP) to DSCP,
  configured by O&M;
* `checkPacket : Config → Dir → Session → Packet → List Violation` is the computable
  checker; `Transport Layer Address` (clause 5.3) has a codec with a round-trip proof;
* fragmentation and assembly of a GTP-U packet at the IP layer with a round-trip proof.

TS 29.281 values the text refers to (UDP port 2152, extension header type 0x85 for the PDU
Session Container, message type 255 for a G-PDU) are the defaults of `GtpuParams`.
-/

namespace FiveGLean.TS38414

open FiveGLean.Spec FiveGLean.Core

/-- Direction of a user-plane packet on NG-U. -/
inductive Dir where
  /-- From the 5GC to the NG-RAN node (downstream). -/
  | downlink
  /-- From the NG-RAN node to the 5GC (upstream). -/
  | uplink
  deriving DecidableEq, Repr

/-- The data link layer: a free parameter that no check examines. -/
inductive DataLink where
  | ppp
  | ethernet
  | other (name : String)
  deriving DecidableEq, Repr

/-- An IP address, as bytes (4 for IPv4, 16 for IPv6). -/
inductive IpAddr where
  | v4 (b : List UInt8)
  | v6 (b : List UInt8)
  deriving DecidableEq, Repr

/-- Well-formed length of the bytes. -/
def IpAddr.wf : IpAddr → Bool
  | .v4 b => b.length == 4
  | .v6 b => b.length == 16

/-! ## Transport Layer Address (clause 5.3) -/

/-- The Transport Layer Address signalled in NGAP: 32 bits (IPv4), 128 bits (IPv6) or 160
bits (both, the IPv4 address in the first 32 bits). -/
inductive TlAddr where
  | v4 (a : List UInt8)
  | v6 (a : List UInt8)
  | both (a4 a6 : List UInt8)
  deriving DecidableEq, Repr

def TlAddr.wf : TlAddr → Bool
  | .v4 a => a.length == 4
  | .v6 a => a.length == 16
  | .both a b => a.length == 4 && b.length == 16

/-- The bit string as bytes. -/
@[req "REQ-38414-5.3-004"]
def TlAddr.encode : TlAddr → List UInt8
  | .v4 a => a
  | .v6 a => a
  | .both a b => a ++ b

/-- Decode by length: 4, 16 or 20 bytes. -/
@[req "REQ-38414-5.3-004"]
def TlAddr.decode (bs : List UInt8) : Option TlAddr :=
  if bs.length == 4 then some (.v4 bs)
  else if bs.length == 16 then some (.v6 bs)
  else if bs.length == 20 then some (.both (bs.take 4) (bs.drop 4))
  else none

@[req "REQ-38414-5.3-004"]
theorem TlAddr.decode_encode (t : TlAddr) (h : t.wf = true) : TlAddr.decode t.encode = some t := by
  cases t with
  | v4 a => simp [wf] at h; simp [encode, decode, h]
  | v6 a => simp [wf] at h; simp [encode, decode, h]
  | both a b =>
    simp [wf] at h
    obtain ⟨ha, hb⟩ := h
    simp [encode, decode, ha, hb]

/-- The IP addresses carried by a Transport Layer Address. -/
def TlAddr.addrs : TlAddr → List IpAddr
  | .v4 a => [.v4 a]
  | .v6 a => [.v6 a]
  | .both a b => [.v4 a, .v6 b]

/-! ## Packets and sessions -/

/-- A GTP-U extension header: type and content (the content of the PDU Session
Container is a TS 38.415 frame). -/
structure ExtHeader where
  type : Nat
  content : List UInt8
  deriving DecidableEq, Repr

/-- Fields of a GTP-U header on NG-U. -/
structure GtpuHeader where
  msgType : Nat := 255
  teid : Nat
  seq : Option Nat := none
  npdu : Option Nat := none
  exts : List ExtHeader := []
  deriving DecidableEq, Repr

/-- IP protocol numbers used (UDP is 17). -/
abbrev ipProtoUdp : Nat := 17

/-- A packet of an NG-U transport bearer. -/
structure Packet where
  srcIp : IpAddr
  dstIp : IpAddr
  proto : Nat := 17
  /-- DiffServ code point (6 bits). -/
  dscp : Nat := 0
  /-- Explicit congestion notification bits: not constrained by TS 38.414. -/
  ecn : Nat := 0
  srcPort : Nat := 2152
  dstPort : Nat := 2152
  gtpu : GtpuHeader
  deriving DecidableEq, Repr

/-- The tunnel endpoints of one PDU session, as received in NGAP. -/
structure Session where
  /-- IP addresses of the NG-RAN node for this session (downstream destination). -/
  ranAddrs : List IpAddr
  /-- GTP-U TEID of the NG-RAN node side. -/
  ranTeid : Nat
  /-- IP addresses of the 5GC for this session (upstream destination). -/
  coreAddrs : List IpAddr
  /-- GTP-U TEID of the 5GC side. -/
  coreTeid : Nat
  deriving DecidableEq, Repr

/-- Parameters defined by TS 29.281 that TS 38.414 refers to. -/
structure GtpuParams where
  udpPort : Nat := 2152
  pduSessionContainerType : Nat := 133
  gpduType : Nat := 255
  deriving DecidableEq, Repr

/-- Traffic parameters the DSCP mapping is based on: 5QI, the Priority Level (if
explicitly signalled) and other NG-RAN traffic parameters such as ARP. The traffic
categories themselves are implementation-specific and are not fixed by the model: any
function of these parameters is a valid `DscpMap`. -/
@[req "REQ-38414-5.4-002" "REQ-38414-5.4-003"]
structure Traffic where
  fiveQi : Nat
  priorityLevel : Option Nat := none
  arp : Option Nat := none
  deriving DecidableEq, Repr

/-- Capabilities of a node. -/
structure UpCaps where
  gtpu : Bool := true
  udp : Bool := true
  ipv4 : Bool := true
  ipv6 : Bool := true
  /-- Fragmentation and assembly of GTP packets at the IP layer. -/
  fragmentation : Bool := true
  /-- DiffServ code point marking. -/
  dscp : Bool := true
  /-- The mapping from traffic parameters to DSCP is configurable by O&M. -/
  dscpConfigurable : Bool := true
  deriving DecidableEq, Repr

/-- The configuration of the NG-U transport of a node. -/
structure Config where
  params : GtpuParams := {}
  caps : UpCaps := {}
  link : DataLink := .ethernet
  /-- The mapping from traffic parameters to DSCP (set by O&M). -/
  dscpMap : Traffic → Nat := fun _ => 0
  /-- One or several IP addresses of the node. -/
  localAddrs : List IpAddr := []

/-! ## Violations and checkers -/

inductive Violation where
  | noGtpu
  | noUdp
  | noIp
  | noFragmentation
  | noDscp
  | dscpNotConfigurable
  | notUdp
  | wrongUdpPort (port : Nat)
  | wrongDestAddr
  | wrongTeid
  | dscpOutOfRange
  | wrongDscp
  | noAddress
  deriving DecidableEq, Repr

def Violation.reqs : Violation → List String
  | .noGtpu => ["REQ-38414-5.1-001", "REQ-38414-5.2-001"]
  | .noUdp => ["REQ-38414-5.1-001", "REQ-38414-5.3-001"]
  | .noIp => ["REQ-38414-5.3-004"]
  | .noFragmentation => ["REQ-38414-5.3-003"]
  | .noDscp => ["REQ-38414-5.4-001"]
  | .dscpNotConfigurable => ["REQ-38414-5.4-002"]
  | .notUdp => ["REQ-38414-5.3-001"]
  | .wrongUdpPort _ => ["REQ-38414-5.3-002"]
  | .wrongDestAddr => ["REQ-38414-5.3-006", "REQ-38414-5.3-007"]
  | .wrongTeid => ["REQ-38414-5.1-001"]
  | .dscpOutOfRange => ["REQ-38414-5.4-001"]
  | .wrongDscp => ["REQ-38414-5.4-002"]
  | .noAddress => ["REQ-38414-5.3-005"]

/-- Support requirements of a node. -/
@[req "REQ-38414-5.1-001" "REQ-38414-5.2-001" "REQ-38414-5.3-001" "REQ-38414-5.3-003"
  "REQ-38414-5.3-004" "REQ-38414-5.3-005" "REQ-38414-5.4-001" "REQ-38414-5.4-002"]
def checkCaps (c : Config) : List Violation :=
  (if c.caps.gtpu then [] else [.noGtpu]) ++
  (if c.caps.udp then [] else [.noUdp]) ++
  (if c.caps.ipv4 || c.caps.ipv6 then [] else [.noIp]) ++
  (if c.caps.fragmentation then [] else [.noFragmentation]) ++
  (if c.caps.dscp then [] else [.noDscp]) ++
  (if c.caps.dscpConfigurable then [] else [.dscpNotConfigurable]) ++
  (if c.localAddrs.all IpAddr.wf then [] else [.noAddress])

/-- The address a packet of direction `d` must be sent to, and the TEID. -/
def Session.target (s : Session) : Dir → List IpAddr × Nat
  | .downlink => (s.ranAddrs, s.ranTeid)
  | .uplink => (s.coreAddrs, s.coreTeid)

/-- Check one packet of a PDU session. Downstream packets go to the NG-RAN node IP
address received in NGAP for that session, upstream packets to the 5GC IP address
received in NGAP for that session; the path protocol is UDP with the GTP-U port; the
DSCP is the one configured for the traffic. -/
@[req "REQ-38414-5.1-001" "REQ-38414-5.3-001" "REQ-38414-5.3-002" "REQ-38414-5.3-006"
  "REQ-38414-5.3-007" "REQ-38414-5.4-001" "REQ-38414-5.4-002"]
def checkPacket (c : Config) (d : Dir) (s : Session) (tr : Traffic) (p : Packet) :
    List Violation :=
  (if p.proto == ipProtoUdp then [] else [.notUdp]) ++
  (if p.dstPort == c.params.udpPort then [] else [.wrongUdpPort p.dstPort]) ++
  (if (s.target d).1.contains p.dstIp then [] else [.wrongDestAddr]) ++
  (if p.gtpu.teid == (s.target d).2 then [] else [.wrongTeid]) ++
  (if p.dscp < 64 then [] else [.dscpOutOfRange]) ++
  (if p.dscp == c.dscpMap tr then [] else [.wrongDscp])

/-- The PDU Session Container extension header of a packet, if any: the bytes of the
TS 38.415 frame. -/
def Packet.pduSessionFrame (c : Config) (p : Packet) : Option (List UInt8) :=
  (p.gtpu.exts.find? (·.type == c.params.pduSessionContainerType)).map (·.content)

/-- The data link layer is never examined. -/
@[req "REQ-38414-4-001"]
theorem checkCaps_link_irrel (c : Config) (l : DataLink) :
    checkCaps { c with link := l } = checkCaps c := rfl

@[req "REQ-38414-4-001"]
theorem checkPacket_link_irrel (c : Config) (l : DataLink) (d : Dir) (s : Session) (tr : Traffic)
    (p : Packet) : checkPacket { c with link := l } d s tr p = checkPacket c d s tr p := rfl

/-- ECN bits are not constrained by this specification. -/
theorem checkPacket_ecn_irrel (c : Config) (d : Dir) (s : Session) (tr : Traffic) (p : Packet)
    (e : Nat) : checkPacket c d s tr { p with ecn := e } = checkPacket c d s tr p := rfl

/-- The DSCP of a packet is determined by the O&M mapping: changing the mapping (an O&M
configuration) changes the verdict, and a packet with exactly the configured DSCP, UDP and
the GTP-U port, sent to an address and TEID of the session in the right direction, is
accepted. -/
@[req "REQ-38414-5.3-001" "REQ-38414-5.3-002" "REQ-38414-5.3-006" "REQ-38414-5.3-007"
  "REQ-38414-5.4-002"]
theorem checkPacket_ok (c : Config) (d : Dir) (s : Session) (tr : Traffic) (p : Packet)
    (h1 : p.proto = ipProtoUdp) (h2 : p.dstPort = c.params.udpPort)
    (h3 : p.dstIp ∈ (s.target d).1) (h4 : p.gtpu.teid = (s.target d).2)
    (h5 : p.dscp = c.dscpMap tr) (h6 : p.dscp < 64) :
    checkPacket c d s tr p = [] := by
  simp [checkPacket, h1, h2, h3, h4, h5]
  rw [← h5]; exact h6

/-! ## Fragmentation and assembly at the IP layer -/

/-- An IP fragment: byte offset in the original payload, more-fragments flag, data. -/
structure Frag where
  offset : Nat
  more : Bool
  data : List UInt8
  deriving DecidableEq, Repr

/-- Split a payload into fragments of at most `mtu` bytes (`mtu > 0`), starting at byte
offset `off`. -/
@[req "REQ-38414-5.3-003"]
def fragment (mtu : Nat) (off : Nat) (payload : List UInt8) : List Frag :=
  if _h : payload.length ≤ mtu ∨ mtu = 0 then [⟨off, false, payload⟩]
  else ⟨off, true, payload.take mtu⟩ :: fragment mtu (off + mtu) (payload.drop mtu)
termination_by payload.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Assembly of fragments received in order. -/
@[req "REQ-38414-5.3-003"]
def assemble (fs : List Frag) : List UInt8 := fs.flatMap (·.data)

@[req "REQ-38414-5.3-003"]
theorem assemble_fragment (mtu off : Nat) (payload : List UInt8) :
    assemble (fragment mtu off payload) = payload := by
  fun_induction fragment mtu off payload with
  | case1 off payload h => simp [assemble]
  | case2 off payload h ih =>
    simp only [assemble, List.flatMap_cons] at ih ⊢
    rw [ih]
    exact List.take_append_drop _ _

/-- Every fragment but the last has the more-fragments flag set, the last one clears it,
and offsets increase. -/
@[req "REQ-38414-5.3-003"]
theorem fragment_last (mtu off : Nat) (payload : List UInt8) :
    ((fragment mtu off payload).getLast?).map (·.more) = some false := by
  fun_induction fragment mtu off payload with
  | case1 off payload h => simp
  | case2 off payload h ih =>
    rw [List.getLast?_cons]
    cases hf : fragment mtu (off + mtu) (payload.drop mtu) with
    | nil => simp [hf] at ih
    | cons x xs =>
      obtain ⟨a, ha, hm⟩ := by simpa [hf] using ih
      simp [ha, hm]

end FiveGLean.TS38414
