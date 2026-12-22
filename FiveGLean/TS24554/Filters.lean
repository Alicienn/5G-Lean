/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clause 11.3.29: packet filter components of the PC5 QoS rules

Each component is a type identifier octet followed by a value field of fixed length
(the ProSe identifier and the application layer ID carry their own length octet).
`Component.decode_encode` is the round trip.
-/

namespace FiveGLean.TS24554.Qos

/-- A fixed-length byte string. -/
abbrev Octets (n : Nat) := { l : List UInt8 // l.length = n }

def be16 (v : BitVec 16) : List UInt8 := [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)]

def be24 (v : BitVec 24) : List UInt8 :=
  [UInt8.ofNat (v.toNat / 65536), UInt8.ofNat (v.toNat / 256 % 256), UInt8.ofNat (v.toNat % 256)]

def takeN (n : Nat) (bs : List UInt8) : Option (Octets n × List UInt8) :=
  if h : n ≤ bs.length then
    some (⟨bs.take n, by simp [List.length_take, Nat.min_eq_left h]⟩, bs.drop n)
  else none

theorem takeN_append (n : Nat) (a : Octets n) (rest : List UInt8) :
    takeN n (a.val ++ rest) = some (a, rest) := by
  have h : n ≤ (a.val ++ rest).length := by simp [a.property]
  have ht : (a.val ++ rest).take n = a.val := by
    rw [List.take_append_of_le_length (by simp [a.property])]
    exact List.take_of_length_le (by simp [a.property])
  have hd : (a.val ++ rest).drop n = rest := by
    rw [List.drop_append_of_le_length (by simp [a.property])]
    simp [a.property]
  unfold takeN
  rw [dite_eq_left h]
  simp only [ht, hd]

/-- An octet string with a one-octet length. -/
structure Lv where
  body : List UInt8
  short : body.length < 256

def Lv.encode (v : Lv) : List UInt8 := UInt8.ofNat v.body.length :: v.body

def Lv.decode : List UInt8 → Option (Lv × List UInt8)
  | [] => none
  | n :: rest =>
    if h : n.toNat ≤ rest.length then
      some (⟨rest.take n.toNat, by
        have := n.toNat_lt
        simp [List.length_take]; omega⟩, rest.drop n.toNat)
    else none

theorem Lv.decode_encode (v : Lv) (rest : List UInt8) :
    Lv.decode (v.encode ++ rest) = some (v, rest) := by
  have hn : (UInt8.ofNat v.body.length).toNat = v.body.length := by
    simp [Nat.mod_eq_of_lt v.short]
  have hle : (UInt8.ofNat v.body.length).toNat ≤ (v.body ++ rest).length := by
    simp [Nat.mod_eq_of_lt v.short]
  simp only [Lv.encode, List.cons_append, Lv.decode]
  rw [dite_eq_left hle]
  simp [hn]

/-- The type identifier of a packet filter component. -/
inductive Kind where
  | matchAll | ipv4Remote | ipv4Local | ipv6Remote | ipv6Local | protocol
  | localPort | localPortRange | remotePort | remotePortRange | spi | tos | flowLabel
  | destMac | srcMac | cVid | sVid | cPcpDei | sPcpDei | ethertype
  | destMacRange | srcMacRange | proseIdentifier | srcLayer2Id | destLayer2Id
  | applicationLayerId
  deriving Repr, DecidableEq

def Kind.code : Kind → UInt8
  | .matchAll => 0x01 | .ipv4Remote => 0x10 | .ipv4Local => 0x11 | .ipv6Remote => 0x21
  | .ipv6Local => 0x23 | .protocol => 0x30 | .localPort => 0x40 | .localPortRange => 0x41
  | .remotePort => 0x50 | .remotePortRange => 0x51 | .spi => 0x60 | .tos => 0x70
  | .flowLabel => 0x80 | .destMac => 0x81 | .srcMac => 0x82 | .cVid => 0x83 | .sVid => 0x84
  | .cPcpDei => 0x85 | .sPcpDei => 0x86 | .ethertype => 0x87 | .destMacRange => 0x88
  | .srcMacRange => 0x89 | .proseIdentifier => 0x8A | .srcLayer2Id => 0x8B
  | .destLayer2Id => 0x8C | .applicationLayerId => 0x8D

/-- A packet filter component with its value field. -/
inductive Component where
  | matchAll
  | ipv4Remote (address mask : Octets 4)
  | ipv4Local (address mask : Octets 4)
  | ipv6Remote (address : Octets 16) (prefixLength : UInt8)
  | ipv6Local (address : Octets 16) (prefixLength : UInt8)
  | protocol (number : UInt8)
  | localPort (port : Octets 2)
  | localPortRange (low high : Octets 2)
  | remotePort (port : Octets 2)
  | remotePortRange (low high : Octets 2)
  | spi (index : Octets 4)
  | tos (value mask : UInt8)
  | flowLabel (label : BitVec 20)
  | destMac (mac : Octets 6)
  | srcMac (mac : Octets 6)
  | cVid (vid : BitVec 12)
  | sVid (vid : BitVec 12)
  | cPcpDei (pcp : BitVec 3) (dei : Bool)
  | sPcpDei (pcp : BitVec 3) (dei : Bool)
  | ethertype (value : BitVec 16)
  | destMacRange (low high : Octets 6)
  | srcMacRange (low high : Octets 6)
  | proseIdentifier (identifier : Lv)
  | srcLayer2Id (id : Octets 3)
  | destLayer2Id (id : Octets 3)
  | applicationLayerId (id : Lv)

namespace Component

def kind : Component → Kind
  | .matchAll => .matchAll
  | .ipv4Remote .. => .ipv4Remote | .ipv4Local .. => .ipv4Local
  | .ipv6Remote .. => .ipv6Remote | .ipv6Local .. => .ipv6Local
  | .protocol _ => .protocol
  | .localPort _ => .localPort | .localPortRange .. => .localPortRange
  | .remotePort _ => .remotePort | .remotePortRange .. => .remotePortRange
  | .spi _ => .spi | .tos .. => .tos | .flowLabel _ => .flowLabel
  | .destMac _ => .destMac | .srcMac _ => .srcMac | .cVid _ => .cVid | .sVid _ => .sVid
  | .cPcpDei .. => .cPcpDei | .sPcpDei .. => .sPcpDei | .ethertype _ => .ethertype
  | .destMacRange .. => .destMacRange | .srcMacRange .. => .srcMacRange
  | .proseIdentifier _ => .proseIdentifier | .srcLayer2Id _ => .srcLayer2Id
  | .destLayer2Id _ => .destLayer2Id | .applicationLayerId _ => .applicationLayerId

def pcpDeiOctet (p : BitVec 3) (d : Bool) : UInt8 :=
  UInt8.ofNat (p.toNat * 2 + if d then 1 else 0)

def vidOctets (v : BitVec 12) : List UInt8 :=
  [UInt8.ofNat (v.toNat / 256), UInt8.ofNat (v.toNat % 256)]

def flowLabelOctets (l : BitVec 20) : List UInt8 :=
  [UInt8.ofNat (l.toNat / 65536), UInt8.ofNat (l.toNat / 256 % 256), UInt8.ofNat (l.toNat % 256)]

/-- The value field; addresses, low limits and identifiers are sent first. -/
def value : Component → List UInt8
  | .matchAll => []
  | .ipv4Remote a m | .ipv4Local a m => a.val ++ m.val
  | .ipv6Remote a p | .ipv6Local a p => a.val ++ [p]
  | .protocol n => [n]
  | .localPort p | .remotePort p => p.val
  | .localPortRange l h | .remotePortRange l h => l.val ++ h.val
  | .spi i => i.val
  | .tos v m => [v, m]
  | .flowLabel l => flowLabelOctets l
  | .destMac m | .srcMac m => m.val
  | .cVid v | .sVid v => vidOctets v
  | .cPcpDei p d | .sPcpDei p d => [pcpDeiOctet p d]
  | .ethertype v => be16 v
  | .destMacRange l h | .srcMacRange l h => l.val ++ h.val
  | .proseIdentifier i => i.encode
  | .srcLayer2Id i | .destLayer2Id i => i.val
  | .applicationLayerId i => i.encode

/-- A component is its type identifier, transmitted first, then its value field. -/
@[req "REQ-24554-11.3.29-019" "REQ-24554-11.3.29-020"]
def encode (c : Component) : List UInt8 := c.kind.code :: c.value

def decodeFixed {n : Nat} (mk : Octets n → Component) (bs : List UInt8) :
    Option (Component × List UInt8) :=
  (takeN n bs).map fun (a, r) => (mk a, r)

def decodePairOf {n m : Nat} (mk : Octets n → Octets m → Component) (bs : List UInt8) :
    Option (Component × List UInt8) := do
  let (a, r) ← takeN n bs
  let (b, r') ← takeN m r
  pure (mk a b, r')

def decodeByte (mk : UInt8 → Component) : List UInt8 → Option (Component × List UInt8)
  | b :: r => some (mk b, r)
  | [] => none

def decodeNat (n : Nat) (mk : Nat → Component) : List UInt8 → Option (Component × List UInt8) :=
  fun bs => (takeN n bs).map fun (a, r) => (mk (a.val.foldl (fun acc b => acc * 256 + b.toNat) 0), r)

def decodeLv (mk : Lv → Component) (bs : List UInt8) : Option (Component × List UInt8) :=
  (Lv.decode bs).map fun (a, r) => (mk a, r)

def decodeValue : Kind → List UInt8 → Option (Component × List UInt8)
  | .matchAll => fun r => some (.matchAll, r)
  | .ipv4Remote => decodePairOf .ipv4Remote
  | .ipv4Local => decodePairOf .ipv4Local
  | .ipv6Remote => fun bs => do
      let (a, r) ← takeN 16 bs
      decodeByte (.ipv6Remote a) r
  | .ipv6Local => fun bs => do
      let (a, r) ← takeN 16 bs
      decodeByte (.ipv6Local a) r
  | .protocol => decodeByte .protocol
  | .localPort => decodeFixed .localPort
  | .localPortRange => decodePairOf .localPortRange
  | .remotePort => decodeFixed .remotePort
  | .remotePortRange => decodePairOf .remotePortRange
  | .spi => decodeFixed .spi
  | .tos => fun bs =>
      match bs with
      | v :: m :: r => some (.tos v m, r)
      | _ => none
  | .flowLabel => decodeNat 3 fun n => .flowLabel (BitVec.ofNat 20 n)
  | .destMac => decodeFixed .destMac
  | .srcMac => decodeFixed .srcMac
  | .cVid => decodeNat 2 fun n => .cVid (BitVec.ofNat 12 n)
  | .sVid => decodeNat 2 fun n => .sVid (BitVec.ofNat 12 n)
  | .cPcpDei => decodeByte fun o => .cPcpDei (BitVec.ofNat 3 (o.toNat / 2)) (o.toNat % 2 == 1)
  | .sPcpDei => decodeByte fun o => .sPcpDei (BitVec.ofNat 3 (o.toNat / 2)) (o.toNat % 2 == 1)
  | .ethertype => decodeNat 2 fun n => .ethertype (BitVec.ofNat 16 n)
  | .destMacRange => decodePairOf .destMacRange
  | .srcMacRange => decodePairOf .srcMacRange
  | .proseIdentifier => decodeLv .proseIdentifier
  | .srcLayer2Id => decodeFixed .srcLayer2Id
  | .destLayer2Id => decodeFixed .destLayer2Id
  | .applicationLayerId => decodeLv .applicationLayerId

def allKinds : List Kind :=
  [.matchAll, .ipv4Remote, .ipv4Local, .ipv6Remote, .ipv6Local, .protocol, .localPort,
   .localPortRange, .remotePort, .remotePortRange, .spi, .tos, .flowLabel, .destMac, .srcMac,
   .cVid, .sVid, .cPcpDei, .sPcpDei, .ethertype, .destMacRange, .srcMacRange,
   .proseIdentifier, .srcLayer2Id, .destLayer2Id, .applicationLayerId]

def decode : List UInt8 → Option (Component × List UInt8)
  | [] => none
  | t :: r =>
    match allKinds.find? (fun k => k.code == t) with
    | some k => decodeValue k r
    | none => none

theorem find_code (k : Kind) : allKinds.find? (fun k' => k'.code == k.code) = some k := by
  cases k <;> decide

private theorem pair_ok {n m : Nat} (mk : Octets n → Octets m → Component) (a : Octets n)
    (b : Octets m) (rest : List UInt8) :
    decodePairOf mk (a.val ++ b.val ++ rest) = some (mk a b, rest) := by
  unfold decodePairOf
  rw [List.append_assoc, takeN_append]
  simp [takeN_append]

private theorem fixed_ok {n : Nat} (mk : Octets n → Component) (a : Octets n)
    (rest : List UInt8) : decodeFixed mk (a.val ++ rest) = some (mk a, rest) := by
  simp [decodeFixed, takeN_append]

private theorem nat_ok (n : Nat) (mk : Nat → Component) (l : List UInt8) (h : l.length = n)
    (rest : List UInt8) :
    decodeNat n mk (l ++ rest) = some (mk (l.foldl (fun acc b => acc * 256 + b.toNat) 0), rest) := by
  have := takeN_append n ⟨l, h⟩ rest
  simp only at this
  simp [decodeNat, this]

private theorem flowLabel_val (l : BitVec 20) :
    BitVec.ofNat 20 ((flowLabelOctets l).foldl (fun acc b => acc * 256 + b.toNat) 0) = l := by
  apply BitVec.eq_of_toNat_eq
  have := l.isLt
  simp [flowLabelOctets, List.foldl]
  omega

private theorem vid_val (v : BitVec 12) :
    BitVec.ofNat 12 ((vidOctets v).foldl (fun acc b => acc * 256 + b.toNat) 0) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [vidOctets, List.foldl]
  omega

private theorem be16_val (v : BitVec 16) :
    BitVec.ofNat 16 ((be16 v).foldl (fun acc b => acc * 256 + b.toNat) 0) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [be16, List.foldl]
  omega

private theorem pcp_val (p : BitVec 3) (d : Bool) :
    BitVec.ofNat 3 ((pcpDeiOctet p d).toNat / 2) = p ∧ ((pcpDeiOctet p d).toNat % 2 == 1) = d := by
  revert p d; decide

theorem decodeValue_value (c : Component) (rest : List UInt8) :
    decodeValue c.kind (c.value ++ rest) = some (c, rest) := by
  cases c with
  | matchAll => rfl
  | ipv4Remote a m => exact pair_ok _ a m rest
  | ipv4Local a m => exact pair_ok _ a m rest
  | ipv6Remote a p =>
    simp [decodeValue, kind, value, List.append_assoc, takeN_append, decodeByte]
  | ipv6Local a p =>
    simp [decodeValue, kind, value, List.append_assoc, takeN_append, decodeByte]
  | protocol n => rfl
  | localPort p => exact fixed_ok _ p rest
  | remotePort p => exact fixed_ok _ p rest
  | localPortRange l h => exact pair_ok _ l h rest
  | remotePortRange l h => exact pair_ok _ l h rest
  | spi i => exact fixed_ok _ i rest
  | tos v m => rfl
  | flowLabel l =>
    simp only [decodeValue, kind, value]
    rw [nat_ok 3 _ (flowLabelOctets l) rfl, flowLabel_val]
  | destMac m => exact fixed_ok _ m rest
  | srcMac m => exact fixed_ok _ m rest
  | cVid v =>
    simp only [decodeValue, kind, value]
    rw [nat_ok 2 _ (vidOctets v) rfl, vid_val]
  | sVid v =>
    simp only [decodeValue, kind, value]
    rw [nat_ok 2 _ (vidOctets v) rfl, vid_val]
  | cPcpDei p d =>
    simp only [decodeValue, kind, value, List.cons_append, List.nil_append, decodeByte]
    rw [(pcp_val p d).1, (pcp_val p d).2]
  | sPcpDei p d =>
    simp only [decodeValue, kind, value, List.cons_append, List.nil_append, decodeByte]
    rw [(pcp_val p d).1, (pcp_val p d).2]
  | ethertype v =>
    simp only [decodeValue, kind, value]
    rw [nat_ok 2 _ (be16 v) rfl, be16_val]
  | destMacRange l h => exact pair_ok _ l h rest
  | srcMacRange l h => exact pair_ok _ l h rest
  | proseIdentifier i => simp [decodeValue, kind, value, decodeLv, Lv.decode_encode]
  | srcLayer2Id i => exact fixed_ok _ i rest
  | destLayer2Id i => exact fixed_ok _ i rest
  | applicationLayerId i => simp [decodeValue, kind, value, decodeLv, Lv.decode_encode]

theorem decode_encode (c : Component) (rest : List UInt8) :
    decode (encode c ++ rest) = some (c, rest) := by
  simp only [encode, List.cons_append, decode, find_code]
  exact decodeValue_value c rest

/-! ## Value field layouts -/

/-- "match-all" has no value field. -/
@[req "REQ-24554-11.3.29-028"]
theorem matchAll_value : value .matchAll = [] := rfl

/-- IPv4: four address octets then four mask octets, local coded like remote. -/
@[req "REQ-24554-11.3.29-029" "REQ-24554-11.3.29-030" "REQ-24554-11.3.29-031"]
theorem ipv4_layout (a m : Octets 4) :
    (value (.ipv4Remote a m)).take 4 = a.val ∧ (value (.ipv4Remote a m)).length = 8 ∧
    value (.ipv4Local a m) = value (.ipv4Remote a m) := by
  simp [value, a.property, m.property]

/-- IPv6: sixteen address octets then the prefix length. -/
@[req "REQ-24554-11.3.29-032" "REQ-24554-11.3.29-033" "REQ-24554-11.3.29-034"]
theorem ipv6_layout (a : Octets 16) (p : UInt8) :
    (value (.ipv6Remote a p)).take 16 = a.val ∧ (value (.ipv6Remote a p)).length = 17 ∧
    value (.ipv6Local a p) = value (.ipv6Remote a p) := by
  simp [value, a.property]

@[req "REQ-24554-11.3.29-035" "REQ-24554-11.3.29-036"]
theorem protocol_port_length (n : UInt8) (p : Octets 2) :
    (value (.protocol n)).length = 1 ∧ (value (.localPort p)).length = 2 ∧
    (value (.remotePort p)).length = 2 := by simp [value, p.property]

@[req "REQ-24554-11.3.29-037" "REQ-24554-11.3.29-038"]
theorem portRange_layout (l h : Octets 2) :
    (value (.localPortRange l h)).take 2 = l.val ∧ (value (.localPortRange l h)).length = 4 ∧
    value (.remotePortRange l h) = value (.localPortRange l h) := by
  simp [value, l.property, h.property]

@[req "REQ-24554-11.3.29-039" "REQ-24554-11.3.29-040" "REQ-24554-11.3.29-041"]
theorem spi_tos_layout (i : Octets 4) (v m : UInt8) :
    (value (.spi i)).length = 4 ∧ value (.tos v m) = [v, m] := by simp [value, i.property]

/-- Flow label: three octets, the upper four bits of the first one spare. -/
@[req "REQ-24554-11.3.29-042" "REQ-24554-11.3.29-043"]
theorem flowLabel_layout (l : BitVec 20) :
    (value (.flowLabel l)).length = 3 ∧ ((value (.flowLabel l)).headD 0).toNat < 16 := by
  refine ⟨rfl, ?_⟩
  have := l.isLt
  simp [value, flowLabelOctets]
  omega

@[req "REQ-24554-11.3.29-044"]
theorem mac_length (m : Octets 6) :
    (value (.destMac m)).length = 6 ∧ (value (.srcMac m)).length = 6 := by
  simp [value, m.property]

/-- VLAN ids: two octets, the upper four bits spare. -/
@[req "REQ-24554-11.3.29-045" "REQ-24554-11.3.29-046" "REQ-24554-11.3.29-047"
  "REQ-24554-11.3.29-048"]
theorem vid_layout (v : BitVec 12) :
    (value (.cVid v)).length = 2 ∧ value (.sVid v) = value (.cVid v) ∧
    ((value (.cVid v)).headD 0).toNat < 16 := by
  refine ⟨rfl, rfl, ?_⟩
  have := v.isLt
  simp [value, vidOctets]
  omega

/-- PCP/DEI: one octet, bits 8 to 5 spare, PCP in bits 4 to 2, DEI in bit 1. -/
@[req "REQ-24554-11.3.29-049" "REQ-24554-11.3.29-050"]
theorem cPcpDei_layout (p : BitVec 3) (d : Bool) :
    (value (.cPcpDei p d)).length = 1 ∧ (pcpDeiOctet p d).toNat < 16 ∧
    (pcpDeiOctet p d).toNat / 2 = p.toNat := by
  refine ⟨rfl, ?_⟩
  revert p d; decide

@[req "REQ-24554-11.3.29-051" "REQ-24554-11.3.29-052"]
theorem sPcpDei_layout (p : BitVec 3) (d : Bool) :
    value (.sPcpDei p d) = value (.cPcpDei p d) := rfl

@[req "REQ-24554-11.3.29-053"]
theorem ethertype_length (v : BitVec 16) : (value (.ethertype v)).length = 2 := rfl

@[req "REQ-24554-11.3.29-054" "REQ-24554-11.3.29-055" "REQ-24554-11.3.29-056"
  "REQ-24554-11.3.29-057"]
theorem macRange_layout (l h : Octets 6) :
    (value (.destMacRange l h)).take 6 = l.val ∧ (value (.destMacRange l h)).length = 12 ∧
    value (.srcMacRange l h) = value (.destMacRange l h) := by
  simp [value, l.property, h.property]

@[req "REQ-24554-11.3.29-058" "REQ-24554-11.3.29-059" "REQ-24554-11.3.29-060"]
theorem identifiers_layout (i : Lv) (l2 : Octets 3) :
    value (.proseIdentifier i) = i.encode ∧ (value (.srcLayer2Id l2)).length = 3 ∧
    value (.applicationLayerId i) = i.encode := by simp [value, l2.property]

end Component

end FiveGLean.TS24554.Qos
