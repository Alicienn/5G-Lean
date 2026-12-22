/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.Codec

/-!
# TS 24.502 clause 8: transport of NAS messages and user data

Packet construction over NWu and NWt: the inner IP datagram (TCP for NAS, GRE for user
data), its ESP protection in tunnel mode on the right IPsec SA, the outer packet, the TCP
connection life cycle and the selection of the user plane IPsec SA.
The same model serves the N3IWF (untrusted access) and the TNGF (trusted access); "gateway"
means either of them.
-/

namespace FiveGLean.TS24502.Transport

open FiveGLean.Spec FiveGLean.Core FiveGLean.TS24502

/-- Who constructs a packet. -/
inductive Sender where
  | ue | gateway
  deriving DecidableEq, Repr

/-- IP version of an inner datagram. -/
inductive IpVersion where
  | v4 | v6
  deriving DecidableEq, Repr

def versionOf (a : IpAddr) : IpVersion := if a.isV4 then .v4 else .v6

/-- The ESP next header value for an inner datagram: `04H` (IPv4) or `29H` (IPv6). -/
def innerNextHeader : IpVersion → UInt8
  | .v4 => 0x04
  | .v6 => 0x29

/-- An inner IP datagram. -/
structure Inner (α : Type) where
  source : IpAddr
  destination : IpAddr
  /-- Protocol field (IPv4) or next header field (IPv6). -/
  protocol : UInt8
  payload : α
  deriving Repr

/-- An IP packet carrying an ESP protected inner datagram in tunnel mode. -/
structure Outer (α : Type) where
  spi : Nat
  nextHeader : UInt8
  dscp : Option UInt8 := none
  inner : Inner α
  deriving Repr

/-- ESP tunnel mode protection (RFC 4303). -/
def protect {α : Type} (spi : Nat) (dscp : Option UInt8) (d : Inner α) : Outer α :=
  ⟨spi, innerNextHeader (versionOf d.source), dscp, d⟩

/-! ## NAS over TCP (8.2) -/

/-- What the IKE_AUTH exchange assigned for NAS transport with one IP version: the UE's
inner address (INTERNAL_IPx_ADDRESS), the gateway's NAS address (NAS_IPx_ADDRESS), the NAS
TCP port and the UE's TCP port, plus the SPIs of the signalling IPsec SA. -/
structure NasPath where
  ueAddress : IpAddr
  nasAddress : IpAddr
  uePort : Nat
  nasPort : Nat
  /-- SPI of the signalling SA in the direction towards the UE. -/
  spiToUe : Nat
  /-- SPI of the signalling SA in the direction towards the gateway. -/
  spiToGateway : Nat
  deriving Repr

structure Tcp where
  sourcePort : Nat
  destinationPort : Nat
  data : Bytes
  deriving Repr, DecidableEq

/-- UE constructed: source = INTERNAL address and UE port, destination = NAS address and
NAS_TCP_PORT. -/
@[req "REQ-24502-8.2.2-003" "REQ-24502-8.2.2-004" "REQ-24502-8.2.2-005" "REQ-24502-8.2.2-006"]
def nasUplink (p : NasPath) (data : Bytes) : Inner Tcp :=
  ⟨p.ueAddress, p.nasAddress, 0x06, ⟨p.uePort, p.nasPort, data⟩⟩

/-- Gateway constructed: source = NAS address and NAS_TCP_PORT, destination = INTERNAL
address and UE port. -/
@[req "REQ-24502-8.2.2-007" "REQ-24502-8.2.2-008" "REQ-24502-8.2.2-009" "REQ-24502-8.2.2-010"]
def nasDownlink (p : NasPath) (data : Bytes) : Inner Tcp :=
  ⟨p.nasAddress, p.ueAddress, 0x06, ⟨p.nasPort, p.uePort, data⟩⟩

/-- A TCP segment over the signalling IPsec SA: inner datagram of the address's version with
protocol / next header `06H`, ESP tunnel mode with the SPI of the signalling SA, sent to the
peer. The IPv4 case (next header `04H`). -/
@[req "REQ-24502-8.2.2-001" "REQ-24502-8.2.2-002" "REQ-24502-8.2.2-011" "REQ-24502-8.2.2-012"]
def nasPacket (p : NasPath) (s : Sender) (data : Bytes) : Outer Tcp :=
  match s with
  | .ue => protect p.spiToGateway none (nasUplink p data)
  | .gateway => protect p.spiToUe none (nasDownlink p data)

@[req "REQ-24502-8.2.2-013" "REQ-24502-8.2.2-014" "REQ-24502-8.2.2-015"]
theorem nasPacket_v4 (p : NasPath) (data : Bytes) (h : p.ueAddress.isV4 = true) :
    (nasPacket p .ue data).spi = p.spiToGateway ∧ (nasPacket p .ue data).nextHeader = 0x04 := by
  simp [nasPacket, nasUplink, protect, versionOf, innerNextHeader, h]

/-- The IPv6 case: the same construction, next header `29H`. -/
@[req "REQ-24502-8.2.2-016" "REQ-24502-8.2.2-017" "REQ-24502-8.2.2-018" "REQ-24502-8.2.2-019"]
theorem nasPacket_v6 (p : NasPath) (data : Bytes) (h : p.ueAddress.isV4 = false) :
    (nasPacket p .ue data).nextHeader = 0x29 ∧ (nasPacket p .ue data).inner.protocol = 0x06 ∧
      (nasPacket p .ue data).inner.source = p.ueAddress ∧
      (nasPacket p .ue data).inner.payload.sourcePort = p.uePort := by
  simp [nasPacket, nasUplink, protect, versionOf, innerNextHeader, h]

@[req "REQ-24502-8.2.2-020" "REQ-24502-8.2.2-021" "REQ-24502-8.2.2-022" "REQ-24502-8.2.2-023"]
theorem nasUplink_destination_gateway_source (p : NasPath) (data : Bytes) :
    (nasUplink p data).destination = p.nasAddress ∧
      (nasUplink p data).payload.destinationPort = p.nasPort ∧
      (nasDownlink p data).source = p.nasAddress ∧
      (nasDownlink p data).payload.sourcePort = p.nasPort := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24502-8.2.2-024" "REQ-24502-8.2.2-025" "REQ-24502-8.2.2-026" "REQ-24502-8.2.2-027"]
theorem nasDownlink_destination (p : NasPath) (data : Bytes) :
    (nasDownlink p data).destination = p.ueAddress ∧
      (nasDownlink p data).payload.destinationPort = p.uePort ∧
      (nasDownlink p data).protocol = 0x06 := ⟨rfl, rfl, rfl⟩

/-- Both directions protected on the signalling SA with the SPI of the receiving side. -/
@[req "REQ-24502-8.2.2-028" "REQ-24502-8.2.2-029" "REQ-24502-8.2.2-030"]
theorem nasPacket_spi (p : NasPath) (data : Bytes) :
    (nasPacket p .ue data).spi = p.spiToGateway ∧ (nasPacket p .gateway data).spi = p.spiToUe :=
  ⟨rfl, rfl⟩

/-- When the IKE_AUTH response carries both NAS addresses the UE picks one (implementation
dependent) and keeps it for the whole IKE SA, rekeyings included. -/
structure NasChoice where
  selected : IpVersion
  deriving DecidableEq, Repr

@[req "REQ-24502-8.2.2-031"]
def selectNasAddress (ip4 ip6 : Option IpAddr) (preferV6 : Bool) : Option IpAddr :=
  match ip4, ip6 with
  | some a, some b => some (if preferV6 then b else a)
  | some a, none => some a
  | none, b => b

/-- Events during the life of an IKE SA that might tempt a switch. -/
inductive SaEvent where
  | rekeyChildSa | rekeyIkeSa | tcpReestablish
  deriving DecidableEq, Repr

/-- The choice is never changed by rekeying or by TCP re-establishment. -/
@[req "REQ-24502-8.2.2-032" "REQ-24502-8.2.2-033"]
def nasChoiceAfter (c : NasChoice) (_ : SaEvent) : NasChoice := c

theorem nasChoice_stable (c : NasChoice) (es : List SaEvent) :
    es.foldl nasChoiceAfter c = c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => simpa [nasChoiceAfter] using ih c

/-! ### The TCP connection (8.2.3 to 8.2.5) -/

/-- State of the TCP connection carrying NAS. -/
inductive TcpState where
  | closed | established | failed
  deriving DecidableEq, Repr

inductive TcpEvent where
  /-- NAS messages need to be transported. -/
  | nasTransportNeeded
  | transportFailure
  | releaseRequired
  deriving DecidableEq, Repr

/-- The action on the connection (RFC 793). -/
inductive TcpAction where
  | connect | release
  deriving DecidableEq, Repr

/-- The UE initiates establishment when NAS transport is needed; both peers re-establish a
failed connection and release it on demand. -/
@[req "REQ-24502-8.2.3-001" "REQ-24502-8.2.3A-001" "REQ-24502-8.2.5-001"]
def tcpStep (self : Sender) : TcpState → TcpEvent → TcpState × List TcpAction
  | .closed, .nasTransportNeeded =>
    match self with
    | .ue => (.established, [.connect])
    | .gateway => (.closed, [])
  | .established, .transportFailure => (.established, [.connect])
  | .failed, .nasTransportNeeded => (.established, [.connect])
  | .established, .releaseRequired => (.closed, [.release])
  | s, _ => (s, [])

theorem tcp_reestablished (self : Sender) :
    tcpStep self .established .transportFailure = (.established, [.connect]) := by
  cases self <;> rfl

/-- Every TCP segment of the connection, including those of establishment, re-establishment
and release, is transported as in clause 8.2.2. -/
@[req "REQ-24502-8.2.3-002" "REQ-24502-8.2.3A-002" "REQ-24502-8.2.5-002"]
def tcpSegment (p : NasPath) (s : Sender) (segment : Bytes) : Outer Tcp := nasPacket p s segment

/-- A NAS message is framed in the envelope, carried in one or more TCP segments, each
transported as in clause 8.2.2. -/
@[req "REQ-24502-8.2.4-001" "REQ-24502-8.2.4-002" "REQ-24502-8.2.4-003"]
def sendNas (p : NasPath) (s : Sender) (segment : Bytes → List Bytes) (nas : Bytes) :
    List (Outer Tcp) :=
  (segment (envelope nas)).map (tcpSegment p s)

/-- With a segmentation that preserves the byte stream, the receiver recovers the NAS
message. -/
theorem sendNas_recovers (p : NasPath) (s : Sender) (segment : Bytes → List Bytes) (nas : Bytes)
    (h : ∀ b, (segment b).flatten = b) (hl : nas.length < 65536) :
    deframe (((sendNas p s segment nas).map (·.inner.payload.data)).flatten) =
      some (nas, []) := by
  have : (sendNas p s segment nas).map (·.inner.payload.data) = segment (envelope nas) := by
    simp only [sendNas, List.map_map]
    conv => rhs; rw [← List.map_id (segment (envelope nas))]
    apply List.map_congr_left
    intro x _
    cases s <;> rfl
  rw [this, h]
  simpa using deframe_envelope nas [] hl

/-! ## User data (8.3) -/

/-- A user plane resource: an IPsec child SA or a W-UP resource. -/
structure UpResource where
  id : Nat
  pduSessionId : Nat
  qfis : List (Fin 64)
  isDefault : Bool
  dscp : Option UInt8 := none
  deriving DecidableEq, Repr

/-- The resource for an uplink packet: the one of the PDU session associated with its QFI,
otherwise the default one of the PDU session. -/
@[req "REQ-24502-8.3.1-001" "REQ-24502-8.3.1-002" "REQ-24502-8.3.1-003" "REQ-24502-8.3.1-004"]
def selectUplink (rs : List UpResource) (pdu : Nat) (qfi : Fin 64) : Option UpResource :=
  match rs.find? fun r => r.pduSessionId == pdu && r.qfis.contains qfi with
  | some r => some r
  | none => rs.find? fun r => r.pduSessionId == pdu && r.isDefault

theorem selectUplink_session {rs pdu qfi r} (h : selectUplink rs pdu qfi = some r) :
    r.pduSessionId = pdu ∧ r ∈ rs := by
  unfold selectUplink at h
  split at h
  · rename_i r' h'
    cases h
    have := List.find?_some h'
    simp at this
    exact ⟨this.1, List.mem_of_find?_eq_some h'⟩
  · have := List.find?_some h
    simp at this
    exact ⟨this.1, List.mem_of_find?_eq_some h⟩

/-- With a default resource for the session, every QFI of the session has a resource. -/
theorem selectUplink_total (rs : List UpResource) (pdu : Nat) (qfi : Fin 64)
    (h : ∃ r ∈ rs, r.pduSessionId = pdu ∧ r.isDefault) : (selectUplink rs pdu qfi).isSome := by
  unfold selectUplink
  split
  · rfl
  · obtain ⟨r, hr, h1, h2⟩ := h
    rw [List.find?_isSome]
    exact ⟨r, hr, by simp [h1, h2]⟩

/-- Addresses of one user plane IPsec SA: the UE's inner address, the gateway's
UP_IPx_ADDRESS and the SA's SPIs. -/
structure UpPath where
  ueAddress : IpAddr
  upAddress : IpAddr
  spiToUe : Nat
  spiToGateway : Nat
  dscp : Option UInt8
  deriving Repr

/-- The GRE packet of a user data packet: QFI in the key, RQI only set by the gateway when it
needs to send it, never by the UE. -/
@[req "REQ-24502-8.3.2-001"]
def greFor (s : Sender) (qfi : Fin 64) (needRqi : Bool) (data : Bytes) : GrePacket :=
  ⟨qfi, match s with | .ue => false | .gateway => needRqi, data⟩

theorem ue_never_sets_rqi (qfi : Fin 64) (r : Bool) (d : Bytes) : (greFor .ue qfi r d).rqi = false :=
  rfl

/-- The inner datagram of a GRE packet: protocol `2FH`, addresses by direction, matching the
UP_IPx_ADDRESS family. -/
@[req "REQ-24502-8.3.2-002" "REQ-24502-8.3.2-003" "REQ-24502-8.3.2-004" "REQ-24502-8.3.2-005"]
def userInner (p : UpPath) (s : Sender) (gre : GrePacket) : Inner GrePacket :=
  match s with
  | .ue => ⟨p.ueAddress, p.upAddress, 0x2F, gre⟩
  | .gateway => ⟨p.upAddress, p.ueAddress, 0x2F, gre⟩

/-- ESP protected with the SPI of the user plane SA, DSCP of the outer packet from the
5G_QOS_INFO DSCP value, sent to the peer. -/
@[req "REQ-24502-8.3.2-008" "REQ-24502-8.3.2-010" "REQ-24502-8.3.2-011"]
def userPacket (p : UpPath) (s : Sender) (gre : GrePacket) : Outer GrePacket :=
  protect (match s with | .ue => p.spiToGateway | .gateway => p.spiToUe) p.dscp (userInner p s gre)

/-- IPv4: protocol `2FH` and ESP next header `04H`. -/
@[req "REQ-24502-8.3.2-006" "REQ-24502-8.3.2-007" "REQ-24502-8.3.2-009"]
theorem userPacket_v4 (p : UpPath) (gre : GrePacket) (h : p.ueAddress.isV4 = true) :
    (userPacket p .ue gre).inner.protocol = 0x2F ∧ (userPacket p .ue gre).nextHeader = 0x04 := by
  simp [userPacket, userInner, protect, versionOf, innerNextHeader, h]

/-- IPv6: next header `2FH` in the inner header, ESP next header `29H`. -/
@[req "REQ-24502-8.3.2-012" "REQ-24502-8.3.2-013" "REQ-24502-8.3.2-016" "REQ-24502-8.3.2-019"]
theorem userPacket_v6 (p : UpPath) (gre : GrePacket) (h : p.ueAddress.isV4 = false) :
    (userPacket p .ue gre).inner.protocol = 0x2F ∧ (userPacket p .ue gre).nextHeader = 0x29 := by
  simp [userPacket, userInner, protect, versionOf, innerNextHeader, h]

@[req "REQ-24502-8.3.2-014" "REQ-24502-8.3.2-015" "REQ-24502-8.3.2-017" "REQ-24502-8.3.2-018"]
theorem userInner_addresses (p : UpPath) (gre : GrePacket) :
    (userInner p .ue gre).source = p.ueAddress ∧ (userInner p .ue gre).destination = p.upAddress ∧
    (userInner p .gateway gre).source = p.upAddress ∧
    (userInner p .gateway gre).destination = p.ueAddress := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24502-8.3.2-020" "REQ-24502-8.3.2-021" "REQ-24502-8.3.2-022"]
theorem userPacket_dscp_and_spi (p : UpPath) (s : Sender) (gre : GrePacket) :
    (userPacket p s gre).dscp = p.dscp ∧ (userPacket p s gre).inner = userInner p s gre := by
  cases s <;> exact ⟨rfl, rfl⟩

/-! ### Fragmentation -/

/-- The largest inner datagram such that the outer one fits the non-3GPP access MTU, given
the ESP tunnel overhead. -/
@[req "REQ-24502-8.3.2-023"]
def maxInnerLength (mtu overhead : Nat) : Nat := mtu - overhead

/-- When the user data exceeds the payload of a maximum inner datagram, the *inner*
datagram is fragmented into chunks of at most `room` octets. -/
@[req "REQ-24502-8.3.2-024"]
def fragment (room : Nat) (data : Bytes) : List Bytes :=
  if _h : 0 < room ∧ room < data.length then
    data.take room :: fragment room (data.drop room)
  else [data]
termination_by data.length
decreasing_by simp; omega

theorem fragment_flatten (room : Nat) (data : Bytes) : (fragment room data).flatten = data := by
  induction data using fragment.induct room with
  | case1 data h ih => rw [fragment, dite_eq_left h]; simp [ih]
  | case2 data h => rw [fragment, dite_eq_right h]; simp

/-- Every fragment fits, so no outer packet needs to be fragmented. -/
@[req "REQ-24502-8.3.2-025"]
theorem fragment_fits (room : Nat) (data : Bytes) (hr : 0 < room) :
    ∀ f ∈ fragment room data, f.length ≤ room := by
  induction data using fragment.induct room with
  | case1 data h ih =>
    rw [fragment, dite_eq_left h]
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.length_take_le _ _
    · exact ih f hf
  | case2 data h =>
    rw [fragment, dite_eq_right h]
    intro f hf
    simp at hf; subst hf; omega

end FiveGLean.TS24502.Transport
