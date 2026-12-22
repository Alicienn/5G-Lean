/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 29.281: GTP-U (GPRS Tunnelling Protocol User Plane)

Computable model and byte-level codecs for 3GPP TS 29.281 (Release 19),
clauses 4, 5, 6, 7, 8, 11, 12, 13 and Annex A:

* Big-endian GTP-U header codec with optional fields controlled by E, S and PN
  flags and round-trip proofs (clause 5.1).
* Variable-length GTP-U extension header chain codec (4-octet units) with
  round-trip proofs, comprehension rules (bits 8–7) and typed codecs for
  UDP Port, PDCP PDU Number, Long PDCP PDU Number and Service Class Indicator
  (clause 5.2).
* Complete GTP-U packet codec (header + extension header chain + payload) with
  round-trip proof.
* GTP-U information element codecs (Recovery, TEID Data I, GTP-U Peer Address,
  Extension Header Type List, GTP-U Tunnel Status Information, Recovery Time
  Stamp, Private Extension) with round-trip proofs (clause 8).
* Transport-layer rules for UDP ports, IP addresses, DSCP marking, IPv6 zero
  checksum, IP multicast and fragmentation/reassembly bounds (clauses 4.2, 4.4).
* Computable GTP-U protocol entity handling Echo Request/Response, Error
  Indication, Supported Extension Headers Notification, End Marker, Tunnel
  Status, G-PDU demultiplexing/relaying and reliable request delivery with
  `T3-RESPONSE` and `N3-REQUESTS` (clauses 4.3, 7, 11, 12), with proofs of the
  stated protocol properties.
-/

namespace FiveGLean.TS29281

open FiveGLean.Core FiveGLean.Spec

/-! ## Big-endian reader helpers (reusing `FiveGLean.Core.Bytes`) -/

/-- Read a fixed-width big-endian unsigned integer, returning the value and the
unconsumed trailing octets. -/
def gtpuReadNat (width : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  if bs.length < width then none
  else some (Bytes.beDecode (bs.take width), bs.drop width)

theorem gtpuReadNat_append_of_length {w : Nat} {xs rest : Bytes} (h : xs.length = w) :
    gtpuReadNat w (xs ++ rest) = some (Bytes.beDecode xs, rest) := by
  subst h
  simp [gtpuReadNat]

theorem gtpuReadNat_beEncode_append {w n : Nat} (rest : Bytes) (h : n < 256 ^ w) :
    gtpuReadNat w (Bytes.beEncode w n ++ rest) = some (n, rest) := by
  rw [gtpuReadNat_append_of_length (Bytes.length_beEncode w n),
    Bytes.beDecode_beEncode_of_lt h]

theorem gtpuReadNat_one_cons {n : Nat} (rest : Bytes) (h : n < 256) :
    gtpuReadNat 1 (Bytes.octet n :: rest) = some (n, rest) := by
  simp [gtpuReadNat, Bytes.beDecode, Bytes.toNat_octet h]

theorem gtpuReadNat_length_drop {w n : Nat} {bs rest : Bytes}
    (h : gtpuReadNat w bs = some (n, rest)) : w ≤ bs.length ∧ rest.length = bs.length - w := by
  unfold gtpuReadNat at h
  split at h
  · cases h
  · cases h
    exact ⟨by omega, List.length_drop⟩

/-! ## Protocol constants, parameters and basic types -/

/-- Standard GTP-U UDP destination port (clauses 4.4.2.3–4.4.2.7). -/
def gtpuPort : Nat := 2152

/-- GTPv1-U version number (clause 5.1). -/
def gtpuVersion : Nat := 1

/-- Minimum interval in seconds between consecutive Echo Requests on a path (clause 7.2.1). -/
def gtpuEchoMinIntervalSec : Nat := 60

/-- Recommended value of `N3-REQUESTS` (clause 12.3). -/
def gtpuDefaultN3Requests : Nat := 5

/-- Configurable GTP-U system parameters (clauses 12.1–12.3). -/
@[req "REQ-29281-12.1-001"]
structure GtpuParams where
  /-- Maximum wait time (ms) for a signalling response (`T3-RESPONSE`). -/
  t3ResponseMs : Nat := 2000
  /-- Maximum number of request transmission attempts (`N3-REQUESTS`). -/
  n3Requests : Nat := gtpuDefaultN3Requests
  /-- Configured Echo Request period (seconds); must be at least 60 s per path. -/
  echoIntervalSec : Nat := gtpuEchoMinIntervalSec
  /-- Configured outer UDP port for GTP-U (default 2152). -/
  udpPort : Nat := gtpuPort
  deriving DecidableEq, Repr

/-- Check that configured Echo Request interval respects the 60-second floor. -/
def GtpuParams.echoIntervalValid (p : GtpuParams) : Bool :=
  gtpuEchoMinIntervalSec ≤ p.echoIntervalSec

/-- IPv4 (4-octet) or IPv6 (16-octet) transport address. -/
inductive GtpuIpAddr where
  | v4 (octets : Bytes)
  | v6 (octets : Bytes)
  deriving DecidableEq, Repr

/-- Check that an IP address has the canonical octet length (4 for IPv4, 16 for IPv6). -/
def GtpuIpAddr.wf : GtpuIpAddr → Bool
  | .v4 bs => bs.length == 4
  | .v6 bs => bs.length == 16

/-- Raw octet representation of an IP address. -/
def GtpuIpAddr.bytes : GtpuIpAddr → Bytes
  | .v4 bs => bs
  | .v6 bs => bs

/-- True if the address lies in the IP multicast range (224.0.0.0/4 for IPv4,
ff00::/8 for IPv6, used for RFC 4607/4604 multicast distribution). -/
def GtpuIpAddr.isMulticast : GtpuIpAddr → Bool
  | .v4 (b0 :: _) => 224 ≤ b0.toNat && b0.toNat ≤ 239
  | .v6 (b0 :: _) => b0.toNat == 0xff
  | _ => false

/-- True if the address is an IPv4 address. -/
def GtpuIpAddr.isV4 : GtpuIpAddr → Bool
  | .v4 _ => true
  | .v6 _ => false

/-- User-plane interfaces referenced by TS 29.281. -/
inductive GtpuInterface where
  | iu | gn | gp | s1u | s11u | s12 | s2a | s2b | s4 | s5 | s8
  | x2u | xwu | f1u | xnu | n3 | n9 | n19 | n3mb | n19mb | m1 | sn
  | gi | sgi | n6
  deriving DecidableEq, Repr

/-- Roles of nodes hosting a GTP-U protocol entity. -/
inductive GtpuNodeRole where
  | rnc | sgsn | ggsn | enodeb | sgw | epdg | pgw | twan
  | mme | gnb | n3iwf | upf | psaUpf | mbUpf
  deriving DecidableEq, Repr

/-- Interfaces supporting the PDU session user plane protocol (Annex A, TS 38.415). -/
@[req "REQ-29281-A-001"]
def gtpuSupportsPduSessionUpProtocol : GtpuInterface → Bool
  | .n9 | .n3mb | .n19mb => true
  | _ => false

/-- GTP-U does not define tunnelling between PGWs (SGi) or between GGSNs (Gi). -/
@[req "REQ-29281-13.3-001" "REQ-29281-13.3-002" "REQ-29281-13.6-001" "REQ-29281-13.6-002"]
def gtpuInterPeerInterface (r1 r2 : GtpuNodeRole) : Option GtpuInterface :=
  match r1, r2 with
  | .pgw, .pgw => some .sgi
  | .ggsn, .ggsn => some .gi
  | _, _ => none

theorem gtpuInterPeerInterface_pgw : gtpuInterPeerInterface .pgw .pgw = some .sgi := rfl
theorem gtpuInterPeerInterface_ggsn : gtpuInterPeerInterface .ggsn .ggsn = some .gi := rfl

/-! ## GTP-U message types (clause 6.1, Table 6.1-1) -/

/-- Message types applicable to GTP-U (Table 6.1-1). -/
inductive GtpuMsgType where
  | echoRequest
  | echoResponse
  | errorIndication
  | supportedExtHeadersNotification
  | tunnelStatus
  | endMarker
  | gPdu
  deriving DecidableEq, Repr

/-- Wire value (octet 2) of a GTP-U message type. -/
def GtpuMsgType.toByte : GtpuMsgType → Nat
  | .echoRequest => 1
  | .echoResponse => 2
  | .errorIndication => 26
  | .supportedExtHeadersNotification => 31
  | .tunnelStatus => 253
  | .endMarker => 254
  | .gPdu => 255

/-- Decode a GTP-U message type from its wire octet value. -/
def GtpuMsgType.fromByte? : Nat → Option GtpuMsgType
  | 1 => some .echoRequest
  | 2 => some .echoResponse
  | 26 => some .errorIndication
  | 31 => some .supportedExtHeadersNotification
  | 253 => some .tunnelStatus
  | 254 => some .endMarker
  | 255 => some .gPdu
  | _ => none

@[simp] theorem GtpuMsgType.fromByte?_toByte (m : GtpuMsgType) :
    GtpuMsgType.fromByte? m.toByte = some m := by
  cases m <;> rfl

/-- True for GTP-U signalling messages (as opposed to G-PDU). -/
@[req "REQ-29281-6.1-001"]
def GtpuMsgType.isSignalling : GtpuMsgType → Bool
  | .gPdu => false
  | _ => true

/-- True if a signalling message has a defined request-response pair. -/
def GtpuMsgType.isRequestWithResponse : GtpuMsgType → Bool
  | .echoRequest => true
  | _ => false

/-- True if a signalling message is a response to a request. -/
def GtpuMsgType.isResponse : GtpuMsgType → Bool
  | .echoResponse => true
  | _ => false

/-- True if the S flag shall be set to 1 for this message type (clause 5.1). -/
@[req "REQ-29281-5.1-011"]
def GtpuMsgType.requiresSFlagOne : GtpuMsgType → Bool
  | .echoRequest | .echoResponse | .errorIndication | .supportedExtHeadersNotification => true
  | _ => false

/-- True if the S flag shall be set to 0 for this message type (clause 5.1). -/
@[req "REQ-29281-5.1-014"]
def GtpuMsgType.requiresSFlagZero : GtpuMsgType → Bool
  | .endMarker | .tunnelStatus => true
  | _ => false

/-- True if the header TEID shall be all zeros for this message type (clause 5.1). -/
@[req "REQ-29281-5.1-020" "REQ-29281-5.1-021"]
def GtpuMsgType.requiresTeidZero : GtpuMsgType → Bool
  | .echoRequest | .echoResponse | .errorIndication | .supportedExtHeadersNotification => true
  | _ => false

/-- True if the receiver shall ignore the Sequence Number despite S = 1 (clauses 4.3.1, 5.1). -/
@[req "REQ-29281-4.3.1-011" "REQ-29281-5.1-024"]
def GtpuMsgType.ignoresSequenceNumber : GtpuMsgType → Bool
  | .errorIndication | .supportedExtHeadersNotification => true
  | _ => false

/-- Path/tunnel management messages prohibited on IP multicast distribution (clause 7.1). -/
@[req "REQ-29281-7.1-004"]
def GtpuMsgType.allowedOnMulticast : GtpuMsgType → Bool
  | .gPdu | .tunnelStatus => true
  | .echoRequest | .echoResponse | .errorIndication
  | .supportedExtHeadersNotification | .endMarker => false

/-! ## GTP-U header byte codec (clause 5.1) -/

/-- GTP-U header fields. The optional fields `seqNum`, `nPduNum` and
`nextExtHdr` are present on the wire (as a 4-octet block) iff at least one of
them is `some`. -/
structure GtpuHeader where
  /-- Protocol Type bit (PT): `true` for GTP (1), `false` for GTP' (0). -/
  pt : Bool := true
  /-- Message Type (octet 2). -/
  msgType : Nat
  /-- Tunnel Endpoint Identifier (octets 5–8). -/
  teid : Nat
  /-- Optional 16-bit Sequence Number (octets 9–10, present when S = 1). -/
  seqNum : Option Nat := none
  /-- Optional 8-bit N-PDU Number (octet 11, present when PN = 1). -/
  nPduNum : Option Nat := none
  /-- Optional Next Extension Header Type (octet 12, present when E = 1). -/
  nextExtHdr : Option Nat := none
  deriving DecidableEq, Repr

/-- Well-formedness bounds matching the GTP-U header wire widths. -/
def GtpuHeader.wf (h : GtpuHeader) : Prop :=
  h.msgType < 256 ∧
  h.teid < 2 ^ 32 ∧
  (match h.seqNum with | none => True | some s => s < 2 ^ 16) ∧
  (match h.nPduNum with | none => True | some p => p < 256) ∧
  (match h.nextExtHdr with | none => True | some e => e < 256)

/-- True iff at least one of E, S or PN is set. -/
@[req "REQ-29281-5.1-001"]
def GtpuHeader.hasOptional (h : GtpuHeader) : Bool :=
  h.nextExtHdr.isSome || h.seqNum.isSome || h.nPduNum.isSome

/-- Number of header octets following the mandatory 8-octet prefix (0 or 4). -/
def GtpuHeader.optLength (h : GtpuHeader) : Nat :=
  if h.hasOptional then 4 else 0

/-- Octet 1 of the GTP-U header: Version = 1 (bits 8–6), PT (bit 5), spare = 0
(bit 4), E (bit 3), S (bit 2), PN (bit 1). -/
@[req "REQ-29281-5.1-005" "REQ-29281-5.1-008" "REQ-29281-5.1-010" "REQ-29281-5.1-016"]
def GtpuHeader.firstOctet (h : GtpuHeader) : Nat :=
  32 +
  (if h.pt then 16 else 0) +
  (if h.nextExtHdr.isSome then 4 else 0) +
  (if h.seqNum.isSome then 2 else 0) +
  (if h.nPduNum.isSome then 1 else 0)

theorem GtpuHeader.firstOctet_lt_256 (h : GtpuHeader) : h.firstOctet < 256 := by
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_version_bits (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 6 3 = gtpuVersion := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet gtpuVersion
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_spare_bit (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 4 1 = 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_pt_bit (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 5 1 = if h.pt then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_e_bit (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 3 1 = if h.nextExtHdr.isSome then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_s_bit (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 2 1 = if h.seqNum.isSome then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

theorem GtpuHeader.firstOctet_pn_bit (h : GtpuHeader) :
    Bytes.field (Bytes.octet h.firstOctet) 1 1 = if h.nPduNum.isSome then 1 else 0 := by
  rw [Bytes.field, Bytes.toNat_octet h.firstOctet_lt_256]
  unfold GtpuHeader.firstOctet
  cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp

/-- Encode a GTP-U header with an explicit wire Length field (counting all
octets after the mandatory 8-octet prefix). Unused optional fields are zeroed. -/
@[req "REQ-29281-5.1-001" "REQ-29281-5.1-002" "REQ-29281-5.1-004"]
def GtpuHeader.encodeWithLength (h : GtpuHeader) (wireLen : Nat) : Bytes :=
  [Bytes.octet h.firstOctet, Bytes.octet h.msgType] ++
  Bytes.beEncode 2 wireLen ++
  Bytes.beEncode 4 h.teid ++
  if h.hasOptional then
    Bytes.beEncode 2 (h.seqNum.getD 0) ++
    [Bytes.octet (h.nPduNum.getD 0), Bytes.octet (h.nextExtHdr.getD 0)]
  else []

/-- Encode a standalone GTP-U header whose Length field covers only the
optional header octets (0 or 4). -/
def GtpuHeader.encode (h : GtpuHeader) : Bytes :=
  h.encodeWithLength h.optLength

theorem GtpuHeader.encodeWithLength_length (h : GtpuHeader) (wireLen : Nat) :
    (h.encodeWithLength wireLen).length = 8 + h.optLength := by
  unfold GtpuHeader.encodeWithLength GtpuHeader.optLength
  by_cases ho : h.hasOptional = true <;> simp [ho]

theorem GtpuHeader.encode_length (h : GtpuHeader) :
    (h.encode).length = 8 + h.optLength :=
  h.encodeWithLength_length h.optLength

/-- Every encoded GTP-U header has length at least 8 octets (8 or 12). -/
theorem GtpuHeader.encode_min_length (h : GtpuHeader) : 8 ≤ h.encode.length := by
  rw [h.encode_length]; omega

/-- Unused Sequence Number bytes are zero when `S = 0` and `hasOptional = true`. -/
@[req "REQ-29281-5.1-002" "REQ-29281-5.1-004"]
theorem GtpuHeader.unused_seq_zero (h : GtpuHeader) (wireLen : Nat)
    (ho : h.hasOptional = true) (hs : h.seqNum = none) :
    (h.encodeWithLength wireLen).drop 8 =
      [0, 0, Bytes.octet (h.nPduNum.getD 0), Bytes.octet (h.nextExtHdr.getD 0)] := by
  unfold GtpuHeader.encodeWithLength
  simp [ho, hs, Bytes.beEncode, Bytes.octet]

/-- Decode a GTP-U header and return its wire Length field alongside the
unconsumed octets. Unused optional fields and the spare bit are not evaluated. -/
@[req "REQ-29281-5.1-003" "REQ-29281-5.1-007" "REQ-29281-5.1-008" "REQ-29281-5.1-009"]
def decodeGtpuHeaderWithLength (bs : Bytes) : Option (GtpuHeader × Nat × Bytes) := do
  let (flags, r1) ← gtpuReadNat 1 bs
  let (mt, r2) ← gtpuReadNat 1 r1
  let (wireLen, r3) ← gtpuReadNat 2 r2
  let (teid, r4) ← gtpuReadNat 4 r3
  if flags / 32 != gtpuVersion then none
  else
  let pnFlag := flags % 2 == 1
  let sFlag := flags / 2 % 2 == 1
  let eFlag := flags / 4 % 2 == 1
  let ptFlag := flags / 16 % 2 == 1
  if eFlag || sFlag || pnFlag then
    if wireLen < 4 then none
    else do
      let (seq, r5) ← gtpuReadNat 2 r4
      let (npdu, r6) ← gtpuReadNat 1 r5
      let (nextExt, r7) ← gtpuReadNat 1 r6
      let h : GtpuHeader := {
        pt := ptFlag
        msgType := mt
        teid := teid
        seqNum := if sFlag then some seq else none
        nPduNum := if pnFlag then some npdu else none
        nextExtHdr := if eFlag then some nextExt else none
      }
      pure (h, wireLen, r7)
  else
    let h : GtpuHeader := {
      pt := ptFlag
      msgType := mt
      teid := teid
      seqNum := none
      nPduNum := none
      nextExtHdr := none
    }
    pure (h, wireLen, r4)

/-- A header whose Version field is not 1 is not a GTPv1-U header and is rejected. -/
@[req "REQ-29281-5.1-005"]
theorem decodeGtpuHeaderWithLength_rejects_version (b0 : UInt8) (rest : Bytes)
    (h : b0.toNat / 32 ≠ gtpuVersion) : decodeGtpuHeaderWithLength (b0 :: rest) = none := by
  have hb : (b0.toNat / 32 != gtpuVersion) = true := by simpa using h
  have h1 : gtpuReadNat 1 (b0 :: rest) = some (b0.toNat, rest) := by
    simp [gtpuReadNat, Bytes.beDecode]
  unfold decodeGtpuHeaderWithLength
  rw [h1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases gtpuReadNat 1 rest with _ | ⟨_, r2⟩
  · rfl
  simp only [Option.bind_some]
  rcases gtpuReadNat 2 r2 with _ | ⟨_, r3⟩
  · rfl
  simp only [Option.bind_some]
  rcases gtpuReadNat 4 r3 with _ | ⟨_, r4⟩
  · rfl
  simp [hb]

/-- Decode a standalone GTP-U header whose Length field equals `optLength`. -/
def decodeGtpuHeader (bs : Bytes) : Option (GtpuHeader × Bytes) := do
  let (h, wireLen, rest) ← decodeGtpuHeaderWithLength bs
  if wireLen == h.optLength then pure (h, rest) else none

/-- Round-trip proof for `decodeGtpuHeaderWithLength` on well-formed headers. -/
theorem decodeGtpuHeaderWithLength_encode (h : GtpuHeader) (wireLen : Nat) (rest : Bytes)
    (hw : h.wf) (hl : h.optLength ≤ wireLen) (hlb : wireLen < 2 ^ 16) :
    decodeGtpuHeaderWithLength (h.encodeWithLength wireLen ++ rest) = some (h, wireLen, rest) := by
  obtain ⟨hmt, hteid, hseq, hnpdu, hnext⟩ := hw
  have hfirst_lt := h.firstOctet_lt_256
  have hver : (h.firstOctet / 32 != gtpuVersion) = false := by
    unfold GtpuHeader.firstOctet gtpuVersion
    cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp
  have hlen_lt : wireLen < 256 ^ 2 := by simpa using hlb
  have hteid_lt : h.teid < 256 ^ 4 := by simpa using hteid
  have hpn : h.firstOctet % 2 = if h.nPduNum.isSome then 1 else 0 := by
    unfold GtpuHeader.firstOctet
    cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp
  have hs : h.firstOctet / 2 % 2 = if h.seqNum.isSome then 1 else 0 := by
    unfold GtpuHeader.firstOctet
    cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp
  have he : h.firstOctet / 4 % 2 = if h.nextExtHdr.isSome then 1 else 0 := by
    unfold GtpuHeader.firstOctet
    cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp
  have hpt : h.firstOctet / 16 % 2 = if h.pt then 1 else 0 := by
    unfold GtpuHeader.firstOctet
    cases h.pt <;> cases h.nextExtHdr <;> cases h.seqNum <;> cases h.nPduNum <;> simp
  have hpn_b : (h.firstOctet % 2 == 1) = h.nPduNum.isSome := by
    rw [hpn]; cases h.nPduNum <;> simp
  have hs_b : (h.firstOctet / 2 % 2 == 1) = h.seqNum.isSome := by
    rw [hs]; cases h.seqNum <;> simp
  have he_b : (h.firstOctet / 4 % 2 == 1) = h.nextExtHdr.isSome := by
    rw [he]; cases h.nextExtHdr <;> simp
  have hpt_b : (h.firstOctet / 16 % 2 == 1) = h.pt := by
    rw [hpt]; cases h.pt <;> decide
  have hseq_lt : h.seqNum.getD 0 < 256 ^ 2 := by
    cases hsq : h.seqNum with
    | none => decide
    | some s => simp [hsq] at hseq; simpa using hseq
  have hnpdu_lt : h.nPduNum.getD 0 < 256 := by
    cases hnp : h.nPduNum with
    | none => decide
    | some p => simp [hnp] at hnpdu; simpa using hnpdu
  have hnext_lt : h.nextExtHdr.getD 0 < 256 := by
    cases hnx : h.nextExtHdr with
    | none => decide
    | some e => simp [hnx] at hnext; simpa using hnext
  unfold GtpuHeader.encodeWithLength decodeGtpuHeaderWithLength
  by_cases ho : h.hasOptional = true
  · have hflag_or : (h.nextExtHdr.isSome || h.seqNum.isSome || h.nPduNum.isSome) = true := ho
    have hnot_lt : ¬(wireLen < 4) := by simp [GtpuHeader.optLength, ho] at hl; omega
    simp only [ho, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    rw [gtpuReadNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [gtpuReadNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_beEncode_append _ hteid_lt]
    simp only [Option.bind_some, hver, hpn_b, hs_b, he_b, hpt_b, hflag_or, hnot_lt,
      Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_beEncode_append _ hseq_lt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_one_cons _ hnpdu_lt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_one_cons _ hnext_lt]
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h with
    | mk pt mt teid sq np nx =>
      simp only [GtpuHeader.mk.injEq]
      refine ⟨trivial, trivial, trivial, ?_, ?_, ?_⟩
      · cases sq <;> simp
      · cases np <;> simp
      · cases nx <;> simp
  · have ho_f : h.hasOptional = false := by cases hx : h.hasOptional <;> simp_all
    have hflag_or : (h.nextExtHdr.isSome || h.seqNum.isSome || h.nPduNum.isSome) = false := ho_f
    have hnx_n : h.nextExtHdr = none := by
      unfold GtpuHeader.hasOptional at ho_f; cases hnx : h.nextExtHdr <;> simp_all
    have hsq_n : h.seqNum = none := by
      unfold GtpuHeader.hasOptional at ho_f; cases hsq : h.seqNum <;> simp_all
    have hnp_n : h.nPduNum = none := by
      unfold GtpuHeader.hasOptional at ho_f; cases hnp : h.nPduNum <;> simp_all
    simp only [ho_f, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.append_nil, List.append_assoc]
    rw [gtpuReadNat_one_cons _ hfirst_lt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [gtpuReadNat_one_cons _ hmt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_beEncode_append _ hlen_lt]
    simp only [Option.bind_some]
    rw [gtpuReadNat_beEncode_append _ hteid_lt]
    simp only [Option.bind_some, hver, hpn_b, hs_b, he_b, hpt_b, hflag_or, Bool.false_eq_true,
      ↓reduceIte, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    cases h
    simp_all

/-- Round-trip proof for standalone GTP-U headers on all well-formed inputs. -/
theorem decodeGtpuHeader_encode (h : GtpuHeader) (rest : Bytes) (hw : h.wf) :
    decodeGtpuHeader (h.encode ++ rest) = some (h, rest) := by
  have hlen_lt : h.optLength < 2 ^ 16 := by
    unfold GtpuHeader.optLength; cases h.hasOptional <;> simp
  unfold decodeGtpuHeader GtpuHeader.encode
  rw [decodeGtpuHeaderWithLength_encode h h.optLength rest hw (Nat.le_refl _) hlen_lt]
  simp

private theorem mod2_eq_of_decide_eq {a b : Nat}
    (h : decide (a % 2 = 1) = decide (b % 2 = 1)) : a % 2 = b % 2 := by
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp_all <;> omega

/-- Receivers ignore the spare bit (bit 4 of octet 1, clause 5.1 NOTE 0). -/
theorem decodeGtpuHeaderWithLength_ignores_spare (b0 : UInt8) (rest : Bytes) :
    decodeGtpuHeaderWithLength (Bytes.octet (b0.toNat ^^^ 8) :: rest) =
      decodeGtpuHeaderWithLength (b0 :: rest) := by
  have hlt := b0.toNat_lt
  have hxor_lt : b0.toNat ^^^ 8 < 256 := Nat.xor_lt_two_pow hlt (by decide)
  have h0 : (b0.toNat ^^^ 8) % 2 = b0.toNat % 2 := mod2_eq_of_decide_eq (by simp)
  have h1 : (b0.toNat ^^^ 8) / 2 % 2 = b0.toNat / 2 % 2 := mod2_eq_of_decide_eq (by
    simpa [Nat.testBit_eq_decide_div_mod_eq, show (8 : Nat).testBit 1 = false by decide] using
      Nat.testBit_xor b0.toNat 8 1)
  have h2 : (b0.toNat ^^^ 8) / 4 % 2 = b0.toNat / 4 % 2 := mod2_eq_of_decide_eq (by
    simpa [Nat.testBit_eq_decide_div_mod_eq, show (8 : Nat).testBit 2 = false by decide] using
      Nat.testBit_xor b0.toNat 8 2)
  have h4 : (b0.toNat ^^^ 8) / 16 % 2 = b0.toNat / 16 % 2 := mod2_eq_of_decide_eq (by
    simpa [Nat.testBit_eq_decide_div_mod_eq, show (8 : Nat).testBit 4 = false by decide] using
      Nat.testBit_xor b0.toNat 8 4)
  have h5 : (b0.toNat ^^^ 8) / 32 = b0.toNat / 32 := by
    have h := Nat.xor_div_two_pow (a := b0.toNat) (b := 8) (n := 5)
    simpa using h
  simp [decodeGtpuHeaderWithLength, gtpuReadNat, Bytes.beDecode,
    Bytes.toNat_octet hxor_lt, h0, h1, h2, h4, h5]

/-- Receivers do not evaluate the unused Sequence Number, N-PDU Number or Next
Extension Header bytes when their corresponding flags are 0. -/
@[req "REQ-29281-5.1-003" "REQ-29281-5.1-007" "REQ-29281-5.1-009" "REQ-29281-5.1-015"]
theorem decodeGtpuHeaderWithLength_ignores_unused_e_only (mt wireLen teid seq npdu nextExt : Nat)
    (rest : Bytes)
    (hmt : mt < 256) (hwire : 4 ≤ wireLen ∧ wireLen < 2 ^ 16) (hteid : teid < 2 ^ 32)
    (hseq : seq < 2 ^ 16) (hnpdu : npdu < 256) (hnext : nextExt < 256) :
    decodeGtpuHeaderWithLength
      ([Bytes.octet 52, Bytes.octet mt] ++ Bytes.beEncode 2 wireLen ++
        Bytes.beEncode 4 teid ++ Bytes.beEncode 2 seq ++
        [Bytes.octet npdu, Bytes.octet nextExt] ++ rest) =
      some ({ pt := true, msgType := mt, teid := teid,
              seqNum := none, nPduNum := none, nextExtHdr := some nextExt },
            wireLen, rest) := by
  have hlen_lt : wireLen < 256 ^ 2 := by simpa using hwire.2
  have hteid_lt : teid < 256 ^ 4 := by simpa using hteid
  have hseq_lt : seq < 256 ^ 2 := by simpa using hseq
  have hnot_lt : ¬(wireLen < 4) := by omega
  unfold decodeGtpuHeaderWithLength
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [gtpuReadNat_one_cons _ (by decide : 52 < 256)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [gtpuReadNat_one_cons _ hmt]
  simp only [Option.bind_some]
  rw [gtpuReadNat_beEncode_append _ hlen_lt]
  simp only [Option.bind_some]
  rw [gtpuReadNat_beEncode_append _ hteid_lt]
  simp only [Option.bind_some]
  have h52 : (52 % 2 == 1) = false ∧ (52 / 4 % 2 == 1) = true := by decide
  have hver : (52 / 32 != gtpuVersion) = false := by decide
  simp only [hver, h52.1, h52.2, Bool.or_false, hnot_lt, Bool.false_eq_true, ↓reduceIte]
  rw [gtpuReadNat_beEncode_append _ hseq_lt]
  simp only [Option.bind_some]
  rw [gtpuReadNat_one_cons _ hnpdu]
  simp only [Option.bind_some]
  rw [gtpuReadNat_one_cons _ hnext]
  simp [Option.pure_def]

/-- Check header flag and TEID constraints imposed by the message type (clause 5.1). -/
@[req "REQ-29281-5.1-011" "REQ-29281-5.1-014" "REQ-29281-5.1-020" "REQ-29281-5.1-021"]
def GtpuHeader.validForMsgType (h : GtpuHeader) : Bool :=
  match GtpuMsgType.fromByte? h.msgType with
  | none => false
  | some mt =>
    (!mt.requiresSFlagOne || h.seqNum.isSome) &&
    (!mt.requiresSFlagZero || h.seqNum.isNone) &&
    (!mt.requiresTeidZero || h.teid == 0)

/-- When allocating its own local TEID for a new tunnel, an entity shall not
assign all zeros (clause 5.1). -/
@[req "REQ-29281-5.1-022"]
def gtpuValidLocalTeid (teid : Nat) : Bool :=
  teid != 0 && teid < 2 ^ 32

/-- For backward compatibility, a peer TEID signalled via the control plane
shall be accepted even if it is all zeros (clause 5.1). -/
@[req "REQ-29281-5.1-023"]
def gtpuAcceptPeerTeid (teid : Nat) : Bool :=
  teid < 2 ^ 32

theorem gtpuAcceptPeerTeid_zero : gtpuAcceptPeerTeid 0 = true := by decide

/-- Recommend setting S = 0 on newly originated G-PDUs at EPS/5GS nodes (clause 5.1). -/
@[req "REQ-29281-5.1-012"]
def gtpuShouldOmitSeqOnOriginGpdu : GtpuNodeRole → Bool
  | .pgw | .sgw | .epdg | .enodeb | .twan | .mme | .gnb | .n3iwf | .upf | .psaUpf => true
  | _ => false

/-! ## GTP-U extension headers and comprehension rules (clause 5.2) -/

/-! Well-known GTP-U Extension Header Type values (Figure 5.2.1-3). -/
namespace GtpuExtType
  def noMore : Nat := 0x00
  def longPdcpPduNumNew : Nat := 0x03
  def pduSetInfoNew : Nat := 0x04
  def serviceClassIndicator : Nat := 0x20
  def udpPort : Nat := 0x40
  def ranContainer : Nat := 0x81
  def longPdcpPduNumOld : Nat := 0x82
  def xwRanContainer : Nat := 0x83
  def nrRanContainer : Nat := 0x84
  def pduSessionContainer : Nat := 0x85
  def pduSetInfoOld : Nat := 0x86
  def pdcpPduNum : Nat := 0xC0
end GtpuExtType

/-- Comprehension class encoded by bits 8 and 7 of the Extension Header Type (Figure 5.2.1-2). -/
inductive GtpuExtComprehension where
  /-- Bits 8–7 = 00: not required; intermediate node forwards. -/
  | notRequiredForward
  /-- Bits 8–7 = 01: not required; intermediate node discards content. -/
  | notRequiredDiscard
  /-- Bits 8–7 = 10: required by endpoint receiver only; intermediate node forwards. -/
  | requiredEndpoint
  /-- Bits 8–7 = 11: required by recipient (endpoint or intermediate node). -/
  | requiredAll
  deriving DecidableEq, Repr

/-- Extract comprehension class from bits 8 and 7 of an Extension Header Type octet. -/
@[req "REQ-29281-5.2.1-004"]
def gtpuExtComprehension (extType : Nat) : GtpuExtComprehension :=
  match extType / 64 % 4 with
  | 0 => .notRequiredForward
  | 1 => .notRequiredDiscard
  | 2 => .requiredEndpoint
  | _ => .requiredAll

/-- New extension headers for backwards compatibility with pre-Rel-8 nodes use
bits 8–7 set to `00` or `01` (clause 4.6). -/
@[req "REQ-29281-4.6-003"]
def gtpuExtBackwardsCompatible (extType : Nat) : Bool :=
  match gtpuExtComprehension extType with
  | .notRequiredForward | .notRequiredDiscard => true
  | .requiredEndpoint | .requiredAll => false

/-- Action taken on encountering an unknown GTP-U Extension Header Type. -/
inductive GtpuUnknownExtAction where
  /-- Read Next Extension Header Type and continue parsing (comprehension not required). -/
  | skipToNext
  /-- Intermediate node forwards the whole extension header to the endpoint receiver. -/
  | forwardWhole
  /-- Intermediate node discards this extension header content and continues with others. -/
  | discardContent
  /-- Send Supported Extension Headers Notification, discard message and log error. -/
  | sendSupportedExtAndDiscard
  deriving DecidableEq, Repr

/-- Decide how to handle an unknown extension header type per Figure 5.2.1-2,
including the SGW exception for PDCP PDU Number `0xC0` (NOTE 1). -/
@[req "REQ-29281-5.2.1-005" "REQ-29281-5.2.1-008" "REQ-29281-5.2.1-009" "REQ-29281-5.2.1-010"]
def gtpuHandleUnknownExt (isIntermediate : Bool) (isSgw : Bool) (extType : Nat)
    (isRequestOrGpdu : Bool) : GtpuUnknownExtAction :=
  if isSgw && extType == GtpuExtType.pdcpPduNum then .forwardWhole
  else
    match gtpuExtComprehension extType with
    | .notRequiredForward =>
      if isIntermediate then .forwardWhole else .skipToNext
    | .notRequiredDiscard =>
      if isIntermediate then .discardContent else .skipToNext
    | .requiredEndpoint =>
      if isIntermediate then .forwardWhole
      else if isRequestOrGpdu then .sendSupportedExtAndDiscard
      else .skipToNext
    | .requiredAll =>
      if isRequestOrGpdu then .sendSupportedExtAndDiscard else .skipToNext

theorem gtpuHandleUnknownExt_00_intermediate (isSgw : Bool) (t : Nat) (req : Bool)
    (h : gtpuExtComprehension t = .notRequiredForward) :
    gtpuHandleUnknownExt true isSgw t req = .forwardWhole := by
  unfold gtpuHandleUnknownExt
  split
  · rfl
  · simp [h]

theorem gtpuHandleUnknownExt_01_intermediate (isSgw : Bool) (t : Nat) (req : Bool)
    (h : gtpuExtComprehension t = .notRequiredDiscard) :
    gtpuHandleUnknownExt true isSgw t req = .discardContent := by
  have hne : t ≠ GtpuExtType.pdcpPduNum := by
    intro heq; subst heq; simp [gtpuExtComprehension, GtpuExtType.pdcpPduNum] at h
  unfold gtpuHandleUnknownExt
  simp [hne, h]

theorem gtpuHandleUnknownExt_10_intermediate (isSgw : Bool) (t : Nat) (req : Bool)
    (h : gtpuExtComprehension t = .requiredEndpoint) :
    gtpuHandleUnknownExt true isSgw t req = .forwardWhole := by
  unfold gtpuHandleUnknownExt
  split
  · rfl
  · simp [h]

theorem gtpuHandleUnknownExt_11_rejects (isInt isSgw : Bool) (t : Nat)
    (hne : !(isSgw && t == GtpuExtType.pdcpPduNum) = true)
    (h : gtpuExtComprehension t = .requiredAll) :
    gtpuHandleUnknownExt isInt isSgw t true = .sendSupportedExtAndDiscard := by
  unfold gtpuHandleUnknownExt
  have hf : (isSgw && t == GtpuExtType.pdcpPduNum) = false := by
    cases hx : (isSgw && t == GtpuExtType.pdcpPduNum) <;> simp_all
  simp [hf, h]

/-- A single GTP-U Extension Header entry (clause 5.2.1). -/
structure GtpuExtHeader where
  /-- Extension Header Type carried in the preceding Next Extension Header Type octet. -/
  extType : Nat
  /-- Content octets (octets 2 to 4n−1); length satisfies `(content.length + 2) % 4 = 0`. -/
  content : Bytes
  deriving DecidableEq, Repr

/-- Length field value in 4-octet units (`n` such that total length is `4n`). -/
def GtpuExtHeader.lengthUnits (e : GtpuExtHeader) : Nat :=
  (e.content.length + 2) / 4

/-- Well-formedness of an extension header entry (4-octet alignment and nonzero type). -/
@[req "REQ-29281-5.2.1-003"]
def GtpuExtHeader.wf (e : GtpuExtHeader) : Prop :=
  0 < e.extType ∧ e.extType < 256 ∧
  (e.content.length + 2) % 4 = 0 ∧
  1 ≤ e.lengthUnits ∧ e.lengthUnits < 256

/-- Encode one extension header given the Next Extension Header Type that follows it. -/
@[req "REQ-29281-5.2.1-001" "REQ-29281-5.2.1-002" "REQ-29281-5.2.1-003"]
def GtpuExtHeader.encode (e : GtpuExtHeader) (nextType : Nat) : Bytes :=
  [Bytes.octet e.lengthUnits] ++ e.content ++ [Bytes.octet nextType]

theorem GtpuExtHeader.encode_length (e : GtpuExtHeader) (nextType : Nat)
    (halign : (e.content.length + 2) % 4 = 0) :
    (e.encode nextType).length = 4 * e.lengthUnits := by
  unfold GtpuExtHeader.encode GtpuExtHeader.lengthUnits
  simp
  omega

/-- Encode a chain of extension headers, returning `(firstExtType, bytes)`.
Returns `(0, [])` for an empty list; the last extension header carries Next
Extension Header Type = 0. -/
@[req "REQ-29281-5.2.1-001" "REQ-29281-5.2.1-002"]
def encodeExtChain : List GtpuExtHeader → Nat × Bytes
  | [] => (0, [])
  | [e] => (e.extType, e.encode 0)
  | e :: e' :: es =>
    let (nextT, restBytes) := encodeExtChain (e' :: es)
    (e.extType, e.encode nextT ++ restBytes)

theorem encodeExtChain_fst_eq : ∀ es : List GtpuExtHeader,
    (encodeExtChain es).1 = match es with | [] => 0 | e :: _ => e.extType
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- Total wire length of a well-formed extension header chain is a multiple of 4 octets. -/
theorem encodeExtChain_length_mod_four : ∀ es : List GtpuExtHeader,
    (∀ e ∈ es, e.wf) → (encodeExtChain es).2.length % 4 = 0
  | [], _ => rfl
  | [e], hw => by
    have he := hw e (by simp)
    have hlen := e.encode_length 0 he.2.2.1
    simp [encodeExtChain, hlen]
  | e :: e' :: es, hw => by
    have he := hw e (by simp)
    have hrest := encodeExtChain_length_mod_four (e' :: es) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hlen := e.encode_length (encodeExtChain (e' :: es)).1 he.2.2.1
    simp [encodeExtChain, List.length_append, hlen]
    omega

/-- Decode a chain of extension headers starting from `curType` until
Next Extension Header Type = 0. Uses remaining byte length as fuel so it is
structurally terminating and rejects malformed length fields. -/
def decodeExtChainFuel : Nat → Nat → Bytes → Option (List GtpuExtHeader × Bytes)
  | _, 0, bs => some ([], bs)
  | 0, _, _ => none
  | fuel + 1, curType, bs => do
    let (lenUnits, r1) ← gtpuReadNat 1 bs
    if lenUnits == 0 then none
    else
      let contentLen := 4 * lenUnits - 2
      if r1.length < contentLen + 1 then none
      else
        let content := r1.take contentLen
        let r2 := r1.drop contentLen
        let (nextType, r3) ← gtpuReadNat 1 r2
        let (tail, rest) ← decodeExtChainFuel fuel nextType r3
        pure ({ extType := curType, content := content } :: tail, rest)

/-- Decode a chain of extension headers starting from `firstType`. -/
def decodeExtChain (firstType : Nat) (bs : Bytes) : Option (List GtpuExtHeader × Bytes) :=
  decodeExtChainFuel (bs.length + 1) firstType bs

private theorem decodeExtChainFuel_encode (es : List GtpuExtHeader) (rest : Bytes)
    (fuel : Nat) (hfuel : es.length ≤ fuel) (hw : ∀ e ∈ es, e.wf) :
    decodeExtChainFuel fuel (encodeExtChain es).1 ((encodeExtChain es).2 ++ rest) =
      some (es, rest) := by
  induction es generalizing fuel with
  | nil =>
    simp [encodeExtChain, decodeExtChainFuel]
  | cons e es ih =>
    have he : e.wf := hw e (by simp)
    obtain ⟨hpos, hlt, halign, hlu_ge, hlu_lt⟩ := he
    have hclen : 4 * e.lengthUnits - 2 = e.content.length := by
      unfold GtpuExtHeader.lengthUnits at *; omega
    have hnz : (e.lengthUnits == 0) = false := by
      cases h : (e.lengthUnits == 0)
      · rfl
      · simp_all
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      cases es with
      | nil =>
        simp only [encodeExtChain, GtpuExtHeader.encode,
          List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeExtChainFuel]
        · rw [gtpuReadNat_one_cons _ hlu_lt]
          simp only [Option.bind_eq_bind, Option.bind_some, hnz, Bool.false_eq_true, ↓reduceIte,
            hclen]
          have hnot : ¬((e.content ++ Bytes.octet 0 :: rest).length < e.content.length + 1) := by
            simp
          simp only [hnot, ↓reduceIte, List.take_left', List.drop_left']
          rw [gtpuReadNat_one_cons _ (by decide : 0 < 256)]
          simp [decodeExtChainFuel, Option.pure_def]
        · intro heq; omega
      | cons e' es' =>
        have hnext_lt : (encodeExtChain (e' :: es')).1 < 256 := by
          rw [encodeExtChain_fst_eq]
          exact (hw e' (by simp)).2.1
        have hfuel' : (e' :: es').length ≤ fuel' := by simp at hfuel; omega
        have hrest_wf : ∀ x ∈ e' :: es', x.wf := fun x hx => hw x (List.mem_cons_of_mem _ hx)
        have hih := ih fuel' hfuel' hrest_wf
        simp only [encodeExtChain, GtpuExtHeader.encode,
          List.cons_append, List.nil_append, List.append_assoc]
        rw [decodeExtChainFuel]
        · rw [gtpuReadNat_one_cons _ hlu_lt]
          simp only [Option.bind_eq_bind, Option.bind_some, hnz, Bool.false_eq_true, ↓reduceIte,
            hclen]
          have hnot : ¬((e.content ++ Bytes.octet (encodeExtChain (e' :: es')).1 ::
              ((encodeExtChain (e' :: es')).2 ++ rest)).length < e.content.length + 1) := by
            simp
          simp only [hnot, ↓reduceIte, List.take_left', List.drop_left']
          rw [gtpuReadNat_one_cons _ hnext_lt]
          simp only [Option.bind_some, hih, Option.pure_def]
        · intro heq; omega

/-- Round-trip proof for `decodeExtChain` on any well-formed list of extension headers. -/
theorem decodeExtChain_encodeExtChain (es : List GtpuExtHeader) (rest : Bytes)
    (hw : ∀ e ∈ es, e.wf) :
    decodeExtChain (encodeExtChain es).1 ((encodeExtChain es).2 ++ rest) = some (es, rest) := by
  have hlen : es.length ≤ ((encodeExtChain es).2 ++ rest).length + 1 := by
    have : es.length ≤ (encodeExtChain es).2.length := by
      induction es with
      | nil => simp [encodeExtChain]
      | cons e es ih =>
        have he := hw e (by simp)
        cases es with
        | nil =>
          simp [encodeExtChain, e.encode_length 0 he.2.2.1]; have := he.2.2.2.1; omega
        | cons e' es' =>
          have hih := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
          have hpos : 1 ≤ 4 * e.lengthUnits := by have := he.2.2.2.1; omega
          simp only [encodeExtChain, List.length_append, List.length_cons,
            e.encode_length _ he.2.2.1] at hih ⊢
          omega
    rw [List.length_append]; omega
  exact decodeExtChainFuel_encode es rest _ hlen hw

/-- Next Extension Header Type = 0 immediately terminates the chain without consuming bytes. -/
theorem decodeExtChain_zero (bs : Bytes) : decodeExtChain 0 bs = some ([], bs) := rfl

/-! ## Typed extension header contents (clause 5.2.2) -/

/-- UDP Port extension header payload (type 0x40, length 1, clause 5.2.2.1). -/
@[req "REQ-29281-5.2.2.1-001"]
def encodeUdpPortExt (port : Nat) : GtpuExtHeader :=
  { extType := GtpuExtType.udpPort, content := Bytes.beEncode 2 port }

def decodeUdpPortExt (e : GtpuExtHeader) : Option Nat :=
  if e.extType == GtpuExtType.udpPort && e.content.length == 2 then
    some (Bytes.beDecode e.content)
  else none

theorem decodeUdpPortExt_encode {port : Nat} (h : port < 2 ^ 16) :
    decodeUdpPortExt (encodeUdpPortExt port) = some port := by
  simp [decodeUdpPortExt, encodeUdpPortExt, GtpuExtType.udpPort,
    Bytes.beDecode_beEncode_of_lt (by simpa using h : port < 256 ^ 2)]

/-- Radio access context controlling spare bits in PDCP PDU Number extension header (clause 5.2.2.2). -/
inductive PdcpExtContext where
  | utran
  | eutranX2OrS1
  | ngranXnOrN3
  deriving DecidableEq, Repr

/-- Check spare-bit requirements for PDCP PDU Number (type 0xC0, clause 5.2.2.2). -/
@[req "REQ-29281-5.2.2.2-001" "REQ-29281-5.2.2.2-002"]
def validPdcpPduNumValue (ctx : PdcpExtContext) (val : Nat) : Bool :=
  match ctx with
  | .utran => val < 2 ^ 16
  | .eutranX2OrS1 => val < 2 ^ 15
  | .ngranXnOrN3 => val < 2 ^ 12

def encodePdcpPduNumExt (val : Nat) : GtpuExtHeader :=
  { extType := GtpuExtType.pdcpPduNum, content := Bytes.beEncode 2 val }

def decodePdcpPduNumExt (e : GtpuExtHeader) : Option Nat :=
  if e.extType == GtpuExtType.pdcpPduNum && e.content.length == 2 then
    some (Bytes.beDecode e.content)
  else none

theorem decodePdcpPduNumExt_encode {val : Nat} (h : val < 2 ^ 16) :
    decodePdcpPduNumExt (encodePdcpPduNumExt val) = some val := by
  simp [decodePdcpPduNumExt, encodePdcpPduNumExt, GtpuExtType.pdcpPduNum,
    Bytes.beDecode_beEncode_of_lt (by simpa using h : val < 256 ^ 2)]

/-- Encode Long PDCP PDU Number extension header (length 2, 18-bit value,
octets 5–7 and bits 8–3 of octet 2 set to 0, clause 5.2.2.2A). -/
@[req "REQ-29281-5.2.2.2A-001"]
def encodeLongPdcpPduNumExt (val : Nat) : GtpuExtHeader :=
  let v := val % 2 ^ 18
  { extType := GtpuExtType.longPdcpPduNumNew
    content := Bytes.beEncode 3 v ++ [0, 0, 0] }

def decodeLongPdcpPduNumExt (e : GtpuExtHeader) : Option Nat :=
  if (e.extType == GtpuExtType.longPdcpPduNumNew || e.extType == GtpuExtType.longPdcpPduNumOld) &&
     e.content.length == 6 then
    some (Bytes.beDecode (e.content.take 3) % 2 ^ 18)
  else none

theorem decodeLongPdcpPduNumExt_encode {val : Nat} (h : val < 2 ^ 18) :
    decodeLongPdcpPduNumExt (encodeLongPdcpPduNumExt val) = some val := by
  have hv : val % 2 ^ 18 = val := Nat.mod_eq_of_lt h
  have hlt : val < 256 ^ 3 := by omega
  simp [decodeLongPdcpPduNumExt, encodeLongPdcpPduNumExt, GtpuExtType.longPdcpPduNumNew, hv,
    Bytes.beDecode_beEncode_of_lt hlt]

theorem encodeLongPdcpPduNumExt_spare_zero (val : Nat) :
    (encodeLongPdcpPduNumExt val).content.drop 3 = [0, 0, 0] ∧
    Bytes.field ((encodeLongPdcpPduNumExt val).content.headD 0) 3 6 = 0 := by
  constructor
  · simp [encodeLongPdcpPduNumExt]
  · simp only [encodeLongPdcpPduNumExt, Bytes.beEncode, List.cons_append, List.headD_cons,
      Bytes.field]
    have hlt : val % 2 ^ 18 / 256 ^ 2 % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [Bytes.toNat_octet hlt]
    omega

/-- Service Class Indicator extension header content (type 0x20, clause 5.2.2.3). -/
structure GtpuSci where
  /-- True if standardised (bit 8 = 1), false if operator-specific (bit 8 = 0). -/
  standardised : Bool
  /-- Lower 7 bits of the SCI value (bits 7–1 of octet 2). -/
  value : Nat
  deriving DecidableEq, Repr

/-- Encode SCI extension header with spare octet 3 set to zero (clause 5.2.2.3). -/
@[req "REQ-29281-5.2.2.3-004" "REQ-29281-5.2.2.3-005" "REQ-29281-5.2.2.3-006"]
def encodeSciExt (sci : GtpuSci) : GtpuExtHeader :=
  let b := (if sci.standardised then 128 else 0) + (sci.value % 128)
  { extType := GtpuExtType.serviceClassIndicator, content := [Bytes.octet b, 0] }

def decodeSciExt (e : GtpuExtHeader) : Option GtpuSci :=
  match e.content with
  | [b, _] =>
    if e.extType == GtpuExtType.serviceClassIndicator then
      some { standardised := Bytes.bit b 8, value := b.toNat % 128 }
    else none
  | _ => none

theorem decodeSciExt_encode {sci : GtpuSci} (h : sci.value < 128) :
    decodeSciExt (encodeSciExt sci) = some sci := by
  have hm : sci.value % 128 = sci.value := Nat.mod_eq_of_lt h
  cases sci with
  | mk std v =>
    simp only at h hm
    cases std
    · simp only [encodeSciExt, decodeSciExt, GtpuExtType.serviceClassIndicator, hm,
        beq_self_eq_true, ↓reduceIte, Bytes.bit, Bytes.field, Bool.false_eq_true,
        Nat.zero_add, Option.some.injEq, GtpuSci.mk.injEq]
      rw [Bytes.toNat_octet (by omega)]
      constructor
      · simp; omega
      · exact Nat.mod_eq_of_lt h
    · simp only [encodeSciExt, decodeSciExt, GtpuExtType.serviceClassIndicator, hm,
        beq_self_eq_true, ↓reduceIte, Bytes.bit, Bytes.field,
        Option.some.injEq, GtpuSci.mk.injEq]
      rw [Bytes.toNat_octet (by omega)]
      constructor
      · simp; omega
      · omega

/-- Check whether an entity shall ignore the Service Class Indicator extension
header on the given interface (clause 5.2.2.3). -/
@[req "REQ-29281-5.2.2.3-003"]
def gtpuShouldIgnoreSci (iface : GtpuInterface) : Bool :=
  match iface with
  | .gn | .gp | .s5 | .s8 | .s4 => false
  | _ => true

/-- Interfaces where SCI may be transmitted (clause 5.2.2.3). -/
@[req "REQ-29281-5.2.2.3-002"]
def gtpuSciMayBeSentOn (iface : GtpuInterface) : Bool :=
  !gtpuShouldIgnoreSci iface

/-- Extension headers whose G-PDU may be sent without a T-PDU (clauses 5.2.2.4–5.2.2.7). -/
@[req "REQ-29281-5.2.2.4-002" "REQ-29281-5.2.2.5-002"
  "REQ-29281-5.2.2.6-002" "REQ-29281-5.2.2.7-005"]
def gtpuExtAllowsEmptyTPdu (extType : Nat) : Bool :=
  extType == GtpuExtType.ranContainer ||
  extType == GtpuExtType.xwRanContainer ||
  extType == GtpuExtType.nrRanContainer ||
  extType == GtpuExtType.pduSessionContainer

/-- Interfaces requiring the PDU Session Container extension header in G-PDUs (clause 5.2.2.7). -/
@[req "REQ-29281-5.2.2.7-001" "REQ-29281-5.2.2.7-002" "REQ-29281-5.2.2.7-003"]
def gtpuRequiresPduSessionContainer (iface : GtpuInterface) : Bool :=
  match iface with
  | .n3 | .n9 | .n3mb | .n19mb => true
  | _ => false

/-- Check whether an extension header type may be transmitted on the given
interface (clauses 5.2.2.4–5.2.2.8). -/
@[req "REQ-29281-5.2.2.4-001" "REQ-29281-5.2.2.5-001"
  "REQ-29281-5.2.2.6-001" "REQ-29281-5.2.2.8-001"]
def gtpuExtAllowedOnInterface (extType : Nat) (iface : GtpuInterface) : Bool :=
  if extType == GtpuExtType.ranContainer then iface == .x2u
  else if extType == GtpuExtType.xwRanContainer then iface == .xwu
  else if extType == GtpuExtType.nrRanContainer then
    iface == .x2u || iface == .xnu || iface == .f1u
  else if extType == GtpuExtType.pduSetInfoNew || extType == GtpuExtType.pduSetInfoOld then
    iface == .n3 || iface == .n9 || iface == .xnu || iface == .f1u
  else true

/-! ## Complete GTP-U packet codec (header + extension headers + payload) -/

/-- A complete GTP-U packet consisting of a header, zero or more extension
headers, and the remaining payload (signalling IEs or a T-PDU). -/
structure GtpuPacket where
  header : GtpuHeader
  exts : List GtpuExtHeader := []
  payload : Bytes := []
  deriving DecidableEq, Repr

/-- Normalize `header.nextExtHdr` to match the extension header list. -/
def GtpuPacket.syncHeader (p : GtpuPacket) : GtpuHeader :=
  match p.exts with
  | [] => { p.header with nextExtHdr := none }
  | e :: _ => { p.header with nextExtHdr := some e.extType }

/-- Wire Length field value: optional header bytes (0 or 4) + extension headers + payload. -/
@[req "REQ-29281-5.1-017"]
def GtpuPacket.wirePayloadLength (p : GtpuPacket) : Nat :=
  p.syncHeader.optLength + (encodeExtChain p.exts).2.length + p.payload.length

/-- Well-formedness of a complete GTP-U packet for encoding and round-trip decoding. -/
def GtpuPacket.wf (p : GtpuPacket) : Prop :=
  p.syncHeader.wf ∧
  p.header.nextExtHdr = (match p.exts with | [] => none | e :: _ => some e.extType) ∧
  (∀ e ∈ p.exts, e.wf) ∧
  p.wirePayloadLength < 2 ^ 16

/-- Encode a complete GTP-U packet in network byte order. -/
def GtpuPacket.encode (p : GtpuPacket) : Bytes :=
  let h := p.syncHeader
  let (_, extBytes) := encodeExtChain p.exts
  h.encodeWithLength p.wirePayloadLength ++ extBytes ++ p.payload

/-- Length field equals the exact number of octets following the first 8 octets,
including Sequence Number, N-PDU Number, Extension Headers and payload (clause 5.1). -/
@[req "REQ-29281-5.1-017"]
theorem GtpuPacket.encode_length_drop_eight (p : GtpuPacket) :
    (p.encode.drop 8).length = p.wirePayloadLength := by
  unfold GtpuPacket.encode GtpuPacket.wirePayloadLength
  rw [List.length_drop, List.length_append, List.length_append,
    p.syncHeader.encodeWithLength_length]
  omega

/-- Decode a complete GTP-U packet from the prefix of a byte string. -/
def decodeGtpuPacket (bs : Bytes) : Option (GtpuPacket × Bytes) := do
  let (h, wireLen, afterHdr) ← decodeGtpuHeaderWithLength bs
  let bodyLen := wireLen - h.optLength
  if afterHdr.length < bodyLen then none
  else
    let body := afterHdr.take bodyLen
    let rest := afterHdr.drop bodyLen
    match h.nextExtHdr with
    | none => pure ({ header := h, exts := [], payload := body }, rest)
    | some firstExt => do
      let (exts, payload) ← decodeExtChain firstExt body
      pure ({ header := h, exts := exts, payload := payload }, rest)

/-- End-to-end round-trip proof for complete GTP-U packets (header, extension
header chain and payload). -/
theorem decodeGtpuPacket_encode (p : GtpuPacket) (rest : Bytes) (hw : p.wf) :
    decodeGtpuPacket (p.encode ++ rest) = some (p, rest) := by
  obtain ⟨hh, hsync_eq, hexts, hlen_lt⟩ := hw
  have hsync_hdr : p.syncHeader = p.header := by
    cases p with
    | mk hdr exts payload =>
      unfold GtpuPacket.syncHeader
      cases exts <;> cases hdr <;> simp_all
  have hbody_len : p.wirePayloadLength - p.syncHeader.optLength =
      (encodeExtChain p.exts).2.length + p.payload.length := by
    unfold GtpuPacket.wirePayloadLength; omega
  have hle : p.syncHeader.optLength ≤ p.wirePayloadLength := by
    unfold GtpuPacket.wirePayloadLength; omega
  unfold decodeGtpuPacket GtpuPacket.encode
  rw [List.append_assoc, List.append_assoc]
  rw [decodeGtpuHeaderWithLength_encode p.syncHeader p.wirePayloadLength _ hh hle hlen_lt]
  simp only [Option.bind_eq_bind, Option.bind_some, hbody_len]
  have hnot : ¬(((encodeExtChain p.exts).2 ++ (p.payload ++ rest)).length <
      (encodeExtChain p.exts).2.length + p.payload.length) := by
    simp [List.length_append]
  have htake : ((encodeExtChain p.exts).2 ++ (p.payload ++ rest)).take
      ((encodeExtChain p.exts).2.length + p.payload.length) =
      (encodeExtChain p.exts).2 ++ p.payload := by
    rw [← List.append_assoc, ← List.length_append, List.take_left]
  have hdrop : ((encodeExtChain p.exts).2 ++ (p.payload ++ rest)).drop
      ((encodeExtChain p.exts).2.length + p.payload.length) = rest := by
    rw [← List.append_assoc, ← List.length_append, List.drop_left]
  simp only [hnot, ↓reduceIte, htake, hdrop]
  cases hes : p.exts with
  | nil =>
    simp [encodeExtChain, hsync_hdr, Option.pure_def]
    cases p; simp_all
  | cons e es =>
    have hsome : p.syncHeader.nextExtHdr = some e.extType := by simp [GtpuPacket.syncHeader, hes]
    have hfst : (encodeExtChain (e :: es)).1 = e.extType := by rw [encodeExtChain_fst_eq]
    have hdec := decodeExtChain_encodeExtChain (e :: es) p.payload (by simpa [hes] using hexts)
    rw [hfst] at hdec
    simp only [hsome, hdec, Option.bind_some, Option.pure_def]
    cases p with
    | mk hdr exts payload =>
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      exact by simp [GtpuPacket.mk.injEq, hsync_hdr]; exact hes.symm

/-! ## Information Elements (clause 8) -/

/-! Well-known GTP-U Information Element Type values (Table 8.1-1). -/
namespace GtpuIEType
  def recovery : Nat := 14
  def teidDataI : Nat := 16
  def peerAddress : Nat := 133
  def extHeaderTypeList : Nat := 141
  def tunnelStatusInfo : Nat := 230
  def recoveryTimeStamp : Nat := 231
  def privateExtension : Nat := 255
end GtpuIEType

/-- GTP-U Information Elements defined in clause 8. -/
@[req "REQ-29281-8.1-002"]
inductive GtpuIE where
  /-- Recovery IE (Type 14, TV): 1-octet restart counter (sent as 0, ignored on receipt). -/
  | recovery (restartCounter : Nat)
  /-- Tunnel Endpoint Identifier Data I (Type 16, TV): 4-octet TEID. -/
  | teidDataI (teid : Nat)
  /-- GTP-U Peer Address / GSN Address (Type 133, TLV, 2-octet length 4 or 16). -/
  | peerAddress (addr : GtpuIpAddr)
  /-- Extension Header Type List (Type 141, TLV, 1-octet length `n`). -/
  | extHeaderTypeList (types : List Nat)
  /-- GTP-U Tunnel Status Information (Type 230, TLV, 2-octet length `1 + extra.length`). -/
  | tunnelStatusInfo (spoc : Bool) (extra : Bytes := [])
  /-- Recovery Time Stamp (Type 231, TLV, 2-octet length `4 + extra.length`). -/
  | recoveryTimeStamp (timestamp : Nat) (extra : Bytes := [])
  /-- Private Extension (Type 255, TLV, 2-octet length `2 + value.length`). -/
  | privateExtension (extId : Nat) (value : Bytes := [])
  deriving DecidableEq, Repr

/-- IE Type value (octet 1). -/
def GtpuIE.ieType : GtpuIE → Nat
  | .recovery _ => GtpuIEType.recovery
  | .teidDataI _ => GtpuIEType.teidDataI
  | .peerAddress _ => GtpuIEType.peerAddress
  | .extHeaderTypeList _ => GtpuIEType.extHeaderTypeList
  | .tunnelStatusInfo _ _ => GtpuIEType.tunnelStatusInfo
  | .recoveryTimeStamp _ _ => GtpuIEType.recoveryTimeStamp
  | .privateExtension _ _ => GtpuIEType.privateExtension

/-- True iff the IE uses TLV format (MSB of Type field = 1), false for TV (MSB = 0). -/
def GtpuIE.isTlv : GtpuIE → Bool
  | .recovery _ | .teidDataI _ => false
  | _ => true

/-- The MSB (bit 8) of the IE Type octet matches the TV/TLV format (Figure 8.1-1). -/
theorem GtpuIE.ieType_msb_matches_format (ie : GtpuIE) :
    Bytes.bit (Bytes.octet ie.ieType) 8 = ie.isTlv := by
  cases ie <;>
    simp [GtpuIE.ieType, GtpuIE.isTlv, GtpuIEType.recovery, GtpuIEType.teidDataI,
      GtpuIEType.peerAddress, GtpuIEType.extHeaderTypeList, GtpuIEType.tunnelStatusInfo,
      GtpuIEType.recoveryTimeStamp, GtpuIEType.privateExtension,
      Bytes.bit, Bytes.field, Bytes.toNat_octet]

/-- Well-formedness of an IE value for wire encoding. -/
def GtpuIE.wf : GtpuIE → Prop
  | .recovery c => c < 256
  | .teidDataI t => t < 2 ^ 32
  | .peerAddress a => a.wf = true
  | .extHeaderTypeList ts => ts.length < 256 ∧ ∀ t ∈ ts, t < 256
  | .tunnelStatusInfo _ extra => 1 + extra.length < 2 ^ 16
  | .recoveryTimeStamp ts extra => ts < 2 ^ 32 ∧ 4 + extra.length < 2 ^ 16
  | .privateExtension id val => id < 2 ^ 16 ∧ 2 + val.length < 2 ^ 16

/-- Encode a single GTP-U Information Element. Note that the Recovery IE
restart counter is always transmitted as 0 (clauses 7.2.2 and 8.2), and
Extension Header Type List uses a 1-octet length field (clause 8.5). -/
@[req "REQ-29281-7.2.2-002" "REQ-29281-8.1-005" "REQ-29281-8.7-001" "REQ-29281-8.7-002"]
def GtpuIE.encode : GtpuIE → Bytes
  | .recovery _ => [Bytes.octet GtpuIEType.recovery, 0]
  | .teidDataI t => Bytes.octet GtpuIEType.teidDataI :: Bytes.beEncode 4 t
  | .peerAddress a =>
    Bytes.octet GtpuIEType.peerAddress :: Bytes.beEncode 2 a.bytes.length ++ a.bytes
  | .extHeaderTypeList ts =>
    Bytes.octet GtpuIEType.extHeaderTypeList :: Bytes.octet ts.length :: ts.map Bytes.octet
  | .tunnelStatusInfo spoc extra =>
    let len := 1 + extra.length
    let octet4 := Bytes.octet (if spoc then 1 else 0)
    Bytes.octet GtpuIEType.tunnelStatusInfo :: Bytes.beEncode 2 len ++ (octet4 :: extra)
  | .recoveryTimeStamp ts extra =>
    let len := 4 + extra.length
    Bytes.octet GtpuIEType.recoveryTimeStamp :: Bytes.beEncode 2 len ++
      (Bytes.beEncode 4 ts ++ extra)
  | .privateExtension id val =>
    let len := 2 + val.length
    Bytes.octet GtpuIEType.privateExtension :: Bytes.beEncode 2 len ++
      (Bytes.beEncode 2 id ++ val)

/-- Decode a single GTP-U Information Element. Spare bits (including bits 8–2 of
Tunnel Status Information octet 4 and the Recovery restart counter) are not
relied upon by the receiver. -/
@[req "REQ-29281-8.1-002" "REQ-29281-8.1-006" "REQ-29281-8.2-001" "REQ-29281-8.4-001"]
def decodeGtpuIE (bs : Bytes) : Option (GtpuIE × Bytes) := do
  let (t, r1) ← gtpuReadNat 1 bs
  if t == GtpuIEType.recovery then do
    let (_, r2) ← gtpuReadNat 1 r1
    pure (.recovery 0, r2)
  else if t == GtpuIEType.teidDataI then do
    let (teid, r2) ← gtpuReadNat 4 r1
    pure (.teidDataI teid, r2)
  else if t == GtpuIEType.peerAddress then do
    let (len, r2) ← gtpuReadNat 2 r1
    if (len == 4 || len == 16) && len ≤ r2.length then
      let val := r2.take len
      let rest := r2.drop len
      let addr := if len == 4 then GtpuIpAddr.v4 val else GtpuIpAddr.v6 val
      pure (.peerAddress addr, rest)
    else none
  else if t == GtpuIEType.extHeaderTypeList then do
    let (len, r2) ← gtpuReadNat 1 r1
    if len ≤ r2.length then
      pure (.extHeaderTypeList ((r2.take len).map UInt8.toNat), r2.drop len)
    else none
  else if t == GtpuIEType.tunnelStatusInfo then do
    let (len, r2) ← gtpuReadNat 2 r1
    if 1 ≤ len && len ≤ r2.length then
      let val := r2.take len
      let rest := r2.drop len
      match val with
      | b0 :: extra => pure (.tunnelStatusInfo (Bytes.bit b0 1) extra, rest)
      | [] => none
    else none
  else if t == GtpuIEType.recoveryTimeStamp then do
    let (len, r2) ← gtpuReadNat 2 r1
    if 4 ≤ len && len ≤ r2.length then
      let val := r2.take len
      let rest := r2.drop len
      let (ts, extra) ← gtpuReadNat 4 val
      pure (.recoveryTimeStamp ts extra, rest)
    else none
  else if t == GtpuIEType.privateExtension then do
    let (len, r2) ← gtpuReadNat 2 r1
    if 2 ≤ len && len ≤ r2.length then
      let val := r2.take len
      let rest := r2.drop len
      let (extId, payload) ← gtpuReadNat 2 val
      pure (.privateExtension extId payload, rest)
    else none
  else none

private theorem map_toNat_map_octet : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) →
    (xs.map Bytes.octet).map UInt8.toNat = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp [Bytes.toNat_octet (h x (by simp)),
      map_toNat_map_octet xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Normalize a Recovery IE's restart counter to 0 (matching clause 8.2 semantics). -/
def GtpuIE.normalize : GtpuIE → GtpuIE
  | .recovery _ => .recovery 0
  | ie => ie

/-- Round-trip proof for `decodeGtpuIE` on all well-formed IEs. -/
theorem decodeGtpuIE_encode (ie : GtpuIE) (rest : Bytes) (hw : ie.wf) :
    decodeGtpuIE (ie.encode ++ rest) = some (ie.normalize, rest) := by
  cases ie with
  | recovery c =>
    simp [GtpuIE.encode, GtpuIE.normalize, decodeGtpuIE, GtpuIEType.recovery,
      gtpuReadNat, Bytes.beDecode, Bytes.toNat_octet]
  | teidDataI t =>
    have ht : t < 256 ^ 4 := by simpa [GtpuIE.wf] using hw
    unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
    simp only [List.cons_append]
    rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.teidDataI < 256)]
    simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.teidDataI,
      GtpuIEType.recovery]
    rw [show (16 == 14) = false by decide, show (16 == 16) = true by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_beEncode_append _ ht]
    simp [Option.pure_def]
  | peerAddress a =>
    cases a with
    | v4 bs =>
      have hl : bs.length = 4 := by simpa [GtpuIE.wf, GtpuIpAddr.wf] using hw
      unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
      simp only [GtpuIpAddr.bytes, List.cons_append, List.append_assoc, hl]
      rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.peerAddress < 256)]
      simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.peerAddress,
        GtpuIEType.recovery, GtpuIEType.teidDataI]
      rw [show (133 == 14) = false by decide, show (133 == 16) = false by decide,
        show (133 == 133) = true by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [gtpuReadNat_beEncode_append _ (by decide : 4 < 256 ^ 2)]
      simp [hl, Option.pure_def]
    | v6 bs =>
      have hl : bs.length = 16 := by simpa [GtpuIE.wf, GtpuIpAddr.wf] using hw
      unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
      simp only [GtpuIpAddr.bytes, List.cons_append, List.append_assoc, hl]
      rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.peerAddress < 256)]
      simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.peerAddress,
        GtpuIEType.recovery, GtpuIEType.teidDataI]
      rw [show (133 == 14) = false by decide, show (133 == 16) = false by decide,
        show (133 == 133) = true by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [gtpuReadNat_beEncode_append _ (by decide : 16 < 256 ^ 2)]
      simp [hl, Option.pure_def]
  | extHeaderTypeList ts =>
    obtain ⟨hlen, hall⟩ := hw
    unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
    simp only [List.cons_append]
    rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.extHeaderTypeList < 256)]
    simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.extHeaderTypeList,
      GtpuIEType.recovery, GtpuIEType.teidDataI, GtpuIEType.peerAddress]
    rw [show (141 == 14) = false by decide, show (141 == 16) = false by decide,
      show (141 == 133) = false by decide, show (141 == 141) = true by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_one_cons _ hlen]
    have hmaplen : (ts.map Bytes.octet).length = ts.length := List.length_map _
    simp only [Option.bind_some, List.length_append, hmaplen, Nat.le_add_right, ↓reduceIte,
      List.take_left', List.drop_left', map_toNat_map_octet ts hall, Option.pure_def]
  | tunnelStatusInfo spoc extra =>
    have hlen : 1 + extra.length < 256 ^ 2 := by simpa [GtpuIE.wf] using hw
    unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
    simp only [List.cons_append, List.append_assoc]
    rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.tunnelStatusInfo < 256)]
    simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.tunnelStatusInfo,
      GtpuIEType.recovery, GtpuIEType.teidDataI, GtpuIEType.peerAddress,
      GtpuIEType.extHeaderTypeList]
    rw [show (230 == 14) = false by decide, show (230 == 16) = false by decide,
      show (230 == 133) = false by decide, show (230 == 141) = false by decide,
      show (230 == 230) = true by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_beEncode_append _ hlen]
    have htake : (Bytes.octet (if spoc then 1 else 0) :: (extra ++ rest)).take (1 + extra.length) =
        Bytes.octet (if spoc then 1 else 0) :: extra := by
      rw [Nat.add_comm]; simp
    have hdrop : (Bytes.octet (if spoc then 1 else 0) :: (extra ++ rest)).drop (1 + extra.length) =
        rest := by
      rw [Nat.add_comm]; simp
    simp only [Option.bind_some, List.length_cons, List.length_append]
    have hle : (1 ≤ 1 + extra.length && 1 + extra.length ≤ extra.length + rest.length + 1) = true := by
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simp
      · simp; omega
    simp only [htake, hdrop]
    have hbit : Bytes.bit (Bytes.octet (if spoc then 1 else 0)) 1 = spoc := by
      cases spoc <;> decide
    have hcond : (1 ≤ 1 + extra.length ∧ 1 + extra.length ≤ extra.length + rest.length + 1) := by
      omega
    simp [hcond, hbit]
  | recoveryTimeStamp ts extra =>
    obtain ⟨hts, hlen⟩ := hw
    have hts_lt : ts < 256 ^ 4 := by simpa using hts
    have hlen_lt : 4 + extra.length < 256 ^ 2 := by simpa using hlen
    unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
    simp only [List.cons_append, List.append_assoc]
    rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.recoveryTimeStamp < 256)]
    simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.recoveryTimeStamp,
      GtpuIEType.recovery, GtpuIEType.teidDataI, GtpuIEType.peerAddress,
      GtpuIEType.extHeaderTypeList, GtpuIEType.tunnelStatusInfo]
    rw [show (231 == 14) = false by decide, show (231 == 16) = false by decide,
      show (231 == 133) = false by decide, show (231 == 141) = false by decide,
      show (231 == 230) = false by decide, show (231 == 231) = true by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_beEncode_append _ hlen_lt]
    have hlen_b : (Bytes.beEncode 4 ts ++ (extra ++ rest)).length = 4 + extra.length + rest.length := by
      simp [List.length_append]; omega
    have hcond : (4 ≤ 4 + extra.length && 4 + extra.length ≤ (Bytes.beEncode 4 ts ++ (extra ++ rest)).length) = true := by
      rw [hlen_b]; simp
    have htake : (Bytes.beEncode 4 ts ++ (extra ++ rest)).take (4 + extra.length) =
        Bytes.beEncode 4 ts ++ extra := by
      rw [← List.append_assoc, show 4 + extra.length = (Bytes.beEncode 4 ts ++ extra).length by simp]
      exact List.take_left
    have hdrop : (Bytes.beEncode 4 ts ++ (extra ++ rest)).drop (4 + extra.length) = rest := by
      rw [← List.append_assoc, show 4 + extra.length = (Bytes.beEncode 4 ts ++ extra).length by simp]
      exact List.drop_left
    simp only [Option.bind_some, hcond, ↓reduceIte, htake, hdrop]
    rw [gtpuReadNat_beEncode_append _ hts_lt]
    simp [Option.pure_def]
  | privateExtension id val =>
    obtain ⟨hid, hlen⟩ := hw
    have hid_lt : id < 256 ^ 2 := by simpa using hid
    have hlen_lt : 2 + val.length < 256 ^ 2 := by simpa using hlen
    unfold GtpuIE.encode GtpuIE.normalize decodeGtpuIE
    simp only [List.cons_append, List.append_assoc]
    rw [gtpuReadNat_one_cons _ (by decide : GtpuIEType.privateExtension < 256)]
    simp only [Option.bind_eq_bind, Option.bind_some, GtpuIEType.privateExtension,
      GtpuIEType.recovery, GtpuIEType.teidDataI, GtpuIEType.peerAddress,
      GtpuIEType.extHeaderTypeList, GtpuIEType.tunnelStatusInfo,
      GtpuIEType.recoveryTimeStamp]
    rw [show (255 == 14) = false by decide, show (255 == 16) = false by decide,
      show (255 == 133) = false by decide, show (255 == 141) = false by decide,
      show (255 == 230) = false by decide, show (255 == 231) = false by decide,
      show (255 == 255) = true by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gtpuReadNat_beEncode_append _ hlen_lt]
    have hlen_b : (Bytes.beEncode 2 id ++ (val ++ rest)).length = 2 + val.length + rest.length := by
      simp [List.length_append]; omega
    have hcond : (2 ≤ 2 + val.length && 2 + val.length ≤ (Bytes.beEncode 2 id ++ (val ++ rest)).length) = true := by
      rw [hlen_b]; simp
    have htake : (Bytes.beEncode 2 id ++ (val ++ rest)).take (2 + val.length) =
        Bytes.beEncode 2 id ++ val := by
      rw [← List.append_assoc, show 2 + val.length = (Bytes.beEncode 2 id ++ val).length by simp]
      exact List.take_left
    have hdrop : (Bytes.beEncode 2 id ++ (val ++ rest)).drop (2 + val.length) = rest := by
      rw [← List.append_assoc, show 2 + val.length = (Bytes.beEncode 2 id ++ val).length by simp]
      exact List.drop_left
    simp only [Option.bind_some, hcond, ↓reduceIte, htake, hdrop]
    rw [gtpuReadNat_beEncode_append _ hid_lt]
    simp [Option.pure_def]

/-- Encoding a Recovery IE always sets the restart counter to 0 (clause 8.2). -/
@[req "REQ-29281-8.2-001"]
theorem GtpuIE.recovery_encode_zero (c1 c2 : Nat) :
    (GtpuIE.recovery c1).encode = (GtpuIE.recovery c2).encode := rfl

/-- Receiving a Recovery IE ignores the restart counter octet (clause 8.2). -/
theorem decodeGtpuIE_recovery_ignores_counter (b1 b2 : UInt8) (rest : Bytes) :
    decodeGtpuIE (Bytes.octet GtpuIEType.recovery :: b1 :: rest) =
      decodeGtpuIE (Bytes.octet GtpuIEType.recovery :: b2 :: rest) := by
  simp [decodeGtpuIE, GtpuIEType.recovery, gtpuReadNat, Bytes.beDecode, Bytes.toNat_octet]

/-- Bits 2–8 (spare) of Tunnel Status Information octet 4 are encoded as 0 (clause 8.7). -/
@[req "REQ-29281-8.7-004"]
theorem GtpuIE.tunnelStatusInfo_spare_zero (spoc : Bool) (_extra : Bytes) :
    Bytes.field (Bytes.octet (if spoc then 1 else 0)) 2 7 = 0 := by
  cases spoc <;> decide

/-- Encode a list of GTP-U information elements. -/
@[req "REQ-29281-8.1-001" "REQ-29281-8.6-001" "REQ-29281-8.6-002"]
def encodeGtpuIEs (ies : List GtpuIE) : Bytes :=
  (ies.map GtpuIE.encode).flatten

/-- True for the IE type values this specification defines (Table 8.1-1). -/
def gtpuKnownIEType (t : Nat) : Bool :=
  t == GtpuIEType.recovery || t == GtpuIEType.teidDataI || t == GtpuIEType.peerAddress ||
  t == GtpuIEType.extHeaderTypeList || t == GtpuIEType.tunnelStatusInfo ||
  t == GtpuIEType.recoveryTimeStamp || t == GtpuIEType.privateExtension

/-- Skip one TLV information element of a type unknown to this entity (bit 8 of the
Type set, two-octet Length), so that optional IEs added later do not break reception. -/
def gtpuSkipUnknownTlv (bs : Bytes) : Option Bytes := do
  let (t, r1) ← gtpuReadNat 1 bs
  if t < 128 || gtpuKnownIEType t then none
  else do
    let (len, r2) ← gtpuReadNat 2 r1
    if len ≤ r2.length then pure (r2.drop len) else none

/-- Decode a sequence of GTP-U information elements until the byte list is empty.
Unknown TLV elements are skipped; anything else undecodable rejects the message. -/
def decodeGtpuIEsFuel : Nat → Bytes → Option (List GtpuIE)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeGtpuIE bs with
    | some (ie, rest) => (decodeGtpuIEsFuel fuel rest).map (ie :: ·)
    | none => (gtpuSkipUnknownTlv bs).bind (decodeGtpuIEsFuel fuel)

def decodeGtpuIEs (bs : Bytes) : Option (List GtpuIE) :=
  decodeGtpuIEsFuel (bs.length + 1) bs

private theorem decodeGtpuIEsFuel_encode (ies : List GtpuIE) (fuel : Nat)
    (hfuel : ies.length ≤ fuel) (hw : ∀ ie ∈ ies, ie.wf) :
    decodeGtpuIEsFuel fuel (encodeGtpuIEs ies) = some (ies.map GtpuIE.normalize) := by
  induction ies generalizing fuel with
  | nil => simp [encodeGtpuIEs, decodeGtpuIEsFuel]
  | cons ie ies ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hie : ie.wf := hw ie (by simp)
      have hne : ie.encode ++ encodeGtpuIEs ies ≠ [] := by
        cases ie <;> simp [GtpuIE.encode]
      have hdec := decodeGtpuIE_encode ie (encodeGtpuIEs ies) hie
      have hih := ih fuel' (by simp at hfuel; omega) (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      simp only [encodeGtpuIEs, List.map_cons, List.flatten_cons] at hne hdec hih ⊢
      cases heq : ie.encode ++ (ies.map GtpuIE.encode).flatten with
      | nil => exact absurd heq hne
      | cons b bs =>
        rw [heq] at hdec
        simp [decodeGtpuIEsFuel, hdec, hih]

/-- Round-trip proof for `decodeGtpuIEs` on lists of well-formed IEs. -/
theorem decodeGtpuIEs_encode (ies : List GtpuIE) (hw : ∀ ie ∈ ies, ie.wf) :
    decodeGtpuIEs (encodeGtpuIEs ies) = some (ies.map GtpuIE.normalize) := by
  have hle : ies.length ≤ (encodeGtpuIEs ies).length + 1 := by
    have : ies.length ≤ (encodeGtpuIEs ies).length := by
      induction ies with
      | nil => simp [encodeGtpuIEs]
      | cons ie ies ih =>
        have hpos : 1 ≤ ie.encode.length := by cases ie <;> simp [GtpuIE.encode]
        have hih := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        show (ie :: ies).length ≤ (ie.encode ++ encodeGtpuIEs ies).length
        rw [List.length_cons, List.length_append]
        omega
    omega
  exact decodeGtpuIEsFuel_encode ies _ hle hw

/-- Check that information elements in a signalling message are sorted by
ascending IE Type value (clause 8.1). -/
@[req "REQ-29281-8.1-003"]
def gtpuIEsSorted : List GtpuIE → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => a.ieType ≤ b.ieType && gtpuIEsSorted (b :: rest)

/-- Check that a newly introduced IE satisfies backwards compatibility:
TLV-encoded and optional (clause 4.6). -/
@[req "REQ-29281-4.6-004"]
def gtpuNewIeBackwardsCompatible (ie : GtpuIE) (isOptional : Bool) : Bool :=
  ie.isTlv && isOptional

/-! ## Transport layer checks (clauses 4.2, 4.4) -/

/-- UDP/IP metadata surrounding a GTP-U packet. -/
structure GtpuUdpIpMeta where
  srcIp : GtpuIpAddr
  dstIp : GtpuIpAddr
  srcPort : Nat
  dstPort : Nat
  dscp : Nat := 0
  udpChecksumZero : Bool := false
  peerSupportsZeroChecksum : Bool := false
  flowLabel : Option Nat := none
  deriving DecidableEq, Repr

/-- A GTP-U packet together with its outer UDP/IP metadata. -/
structure GtpuTransportPacket where
  transport : GtpuUdpIpMeta
  pkt : GtpuPacket
  deriving DecidableEq, Repr

/-- Check outer IPv6 UDP zero-checksum rule (clause 4.4.2.0). -/
@[req "REQ-29281-4.4.2.0-002"]
def gtpuValidUdpChecksum (m : GtpuUdpIpMeta) : Bool :=
  match m.srcIp, m.dstIp with
  | .v6 _, _ | _, .v6 _ => !m.udpChecksumZero || m.peerSupportsZeroChecksum
  | .v4 _, .v4 _ => true

/-- Check IP multicast destination address rule (RFC 4607 range, clause 4.2.6.2). -/
@[req "REQ-29281-4.2.6.2-005"]
def gtpuValidMulticastDest (m : GtpuUdpIpMeta) : Bool :=
  m.dstIp.isMulticast

/-- Minimum IP reassembly buffer size at a GTP-U receiver (clause 4.2.5). -/
@[req "REQ-29281-4.2.5-002"]
def gtpuMinReassemblyBuffer (innerMtu outerIpHdr outerUdpHdr gtpuHdrLen : Nat) : Nat :=
  innerMtu + outerIpHdr + outerUdpHdr + gtpuHdrLen

/-- Check whether the receiver's IP reassembly buffer meets the minimum requirement. -/
def gtpuReassemblyBufferOk (bufSize innerMtu outerIpHdr outerUdpHdr gtpuHdrLen : Nat) : Bool :=
  gtpuMinReassemblyBuffer innerMtu outerIpHdr outerUdpHdr gtpuHdrLen ≤ bufSize

/-- Check whether an outer IP packet requires fragmentation against the link MTU (clause 4.2.4). -/
@[req "REQ-29281-4.2.4-001" "REQ-29281-4.2.4-002" "REQ-29281-4.2.4-003"]
def gtpuNeedsFragmentation (outerPacketSize pathMinMtu : Nat) : Bool :=
  pathMinMtu < outerPacketSize

/-- Check DSCP range (6-bit field, 0–63) and equality against the expected QoS mapping (clause 4.4.1). -/
@[req "REQ-29281-4.4.1-003" "REQ-29281-4.4.1-004" "REQ-29281-4.4.1-005"]
def gtpuValidDscp (expectedDscp actualDscp : Nat) : Bool :=
  actualDscp < 64 && actualDscp == expectedDscp

/-- Check outer UDP/IP fields for Echo Response replying to an Echo Request
(clauses 4.4.2.2, 4.4.3.2). -/
@[req "REQ-29281-4.4.2.2-001" "REQ-29281-4.4.2.2-002" "REQ-29281-4.4.3.2-001" "REQ-29281-4.4.3.2-002"]
def gtpuValidEchoResponseMeta (reqMeta respMeta : GtpuUdpIpMeta) : Bool :=
  respMeta.srcIp == reqMeta.dstIp &&
  respMeta.dstIp == reqMeta.srcIp &&
  respMeta.srcPort == reqMeta.dstPort &&
  respMeta.dstPort == reqMeta.srcPort

/-- Check outer UDP/IP fields for an Error Indication (clauses 4.4.2.4, 4.4.3.4). -/
@[req "REQ-29281-4.4.2.4-001" "REQ-29281-4.4.3.4-001" "REQ-29281-4.4.3.4-002"]
def gtpuValidErrorIndMeta (localIp : GtpuIpAddr) (triggerMeta errMeta : GtpuUdpIpMeta) : Bool :=
  errMeta.srcIp == localIp &&
  errMeta.dstIp == triggerMeta.srcIp &&
  errMeta.dstPort == gtpuPort

/-- Check outer UDP/IP fields for Supported Extension Headers Notification (clauses 4.4.2.5, 4.4.3.5). -/
@[req "REQ-29281-4.4.2.5-001" "REQ-29281-4.4.3.5-001" "REQ-29281-4.4.3.5-002"]
def gtpuValidSupportedExtMeta (triggerMeta sehnMeta : GtpuUdpIpMeta) : Bool :=
  sehnMeta.srcIp == triggerMeta.dstIp &&
  sehnMeta.dstIp == triggerMeta.srcIp &&
  sehnMeta.dstPort == gtpuPort

/-- Check outer UDP/IP fields for an End Marker (clauses 4.4.2.6, 4.4.3.6). -/
@[req "REQ-29281-4.4.2.6-001" "REQ-29281-4.4.2.6-002"
  "REQ-29281-4.4.3.6-001" "REQ-29281-4.4.3.6-002"]
def gtpuValidEndMarkerMeta (tunnelSrcIp tunnelDstIp : GtpuIpAddr) (tunnelSrcPort : Nat)
    (emMeta : GtpuUdpIpMeta) : Bool :=
  emMeta.srcIp == tunnelSrcIp &&
  emMeta.dstIp == tunnelDstIp &&
  emMeta.srcPort == tunnelSrcPort &&
  emMeta.dstPort == gtpuPort

/-- Check outer UDP/IP fields for a Tunnel Status message (clauses 4.4.2.7, 4.4.3.7). -/
@[req "REQ-29281-4.4.2.7-001" "REQ-29281-4.4.3.7-001" "REQ-29281-4.4.3.7-002" "REQ-29281-4.4.3.7-003"]
def gtpuValidTunnelStatusMeta (tunnelSrcIp tunnelDstIp : GtpuIpAddr)
    (tsMeta : GtpuUdpIpMeta) : Bool :=
  tsMeta.srcIp == tunnelSrcIp &&
  tsMeta.dstIp == tunnelDstIp &&
  tsMeta.dstPort == gtpuPort

/-- Check outer UDP/IP fields for encapsulated T-PDUs (clauses 4.4.2.3, 4.4.3.3). -/
@[req "REQ-29281-4.4.2.3-001" "REQ-29281-4.4.3.3-001" "REQ-29281-4.4.3.3-002"]
def gtpuValidGpduMeta (localIp peerIp : GtpuIpAddr) (transport : GtpuUdpIpMeta) : Bool :=
  transport.srcIp == localIp && transport.dstIp == peerIp && transport.dstPort == gtpuPort

/-! ## GTP-U protocol entity, path management and tunnel management (clauses 4.3, 7, 11) -/

/-- Local tunnel endpoint context. -/
@[req "REQ-29281-4.2.1-001" "REQ-29281-5.1-019" "REQ-29281-7.1-001"]
structure GtpuTunnelEndpoint where
  /-- Locally assigned TEID used to demultiplex incoming packets. -/
  localTeid : Nat
  /-- Peer IP address associated with the tunnel. -/
  peerIp : GtpuIpAddr
  /-- Peer TEID used when sending packets towards the peer. -/
  peerTeid : Nat
  /-- Local UDP source port used on this tunnel. -/
  localPort : Nat := gtpuPort
  /-- True for IP multicast tunnels (unidirectional C-TEID, clause 4.2.6.2). -/
  isMulticast : Bool := false
  /-- True if an End Marker has been received on this tunnel (clause 7.3.2.1). -/
  ended : Bool := false
  /-- True if this tunnel is used for user-traffic forwarding (e.g. X2/Xn). -/
  isForwarding : Bool := false
  /-- True if forwarding shares the same path as normal traffic. -/
  sharesNormalPath : Bool := false
  /-- True if the tunnel is on the N19 interface. -/
  isN19 : Bool := false
  /-- True if the tunnel is an S11-U tunnel terminated at an MME. -/
  isMmeS11U : Bool := false
  /-- True if in-sequence delivery is required on this tunnel (clause 4.3.1). -/
  inSequence : Bool := false
  /-- Interface type associated with this tunnel. -/
  iface : GtpuInterface := .n3
  deriving DecidableEq, Repr

/-- An outstanding GTP-U signalling request awaiting a response (clause 11). -/
structure GtpuPendingReq where
  peerIp : GtpuIpAddr
  peerPort : Nat
  seqNum : Nat
  msgType : Nat
  attempts : Nat
  remainingMs : Nat
  packet : GtpuTransportPacket
  deriving DecidableEq, Repr

/-- Per-path state tracking Echo Request rate limiting (clause 7.2.1). -/
structure GtpuPathState where
  peerIp : GtpuIpAddr
  lastEchoSentSec : Option Nat := none
  inUse : Bool := false
  deriving DecidableEq, Repr

/-- State of a GTP-U protocol entity (one per local IP address, clause 4.3.0). -/
structure GtpuEntityState where
  params : GtpuParams := {}
  localIp : GtpuIpAddr
  role : GtpuNodeRole := .upf
  supportsTunnelStatus : Bool := true
  supportedExtHeaders : List Nat := [GtpuExtType.pduSessionContainer, GtpuExtType.udpPort]
  tunnels : List GtpuTunnelEndpoint := []
  pendingReqs : List GtpuPendingReq := []
  paths : List GtpuPathState := []
  peerSupportedExts : List (GtpuIpAddr × List Nat) := []
  nextSeq : Nat := 0
  errorLog : List (GtpuIpAddr × Nat) := []
  /-- Implementation choice: discard G-PDUs arriving after an End Marker (allowed, not
  required, by clause 7.3.2.1). -/
  discardAfterEndMarker : Bool := true
  deriving DecidableEq, Repr

/-- Observable output actions produced by a GTP-U entity step. -/
inductive GtpuAction where
  | send (pkt : GtpuTransportPacket)
  | discard
  | ignore
  | deliver (teid : Nat) (seqNum : Option Nat) (tpdu : Bytes) (exts : List GtpuExtHeader := [])
  | logError (peerIp : GtpuIpAddr) (extType : Nat)
  | recordPeerExts (peerIp : GtpuIpAddr) (exts : List Nat)
  | notifyTransferFailed (peerIp : GtpuIpAddr) (seqNum : Nat) (msgType : Nat)
  deriving DecidableEq, Repr

/-- Look up a tunnel endpoint context by incoming header TEID. -/
@[req "REQ-29281-4.2.1-001" "REQ-29281-5.1-019" "REQ-29281-7.1-001"]
def GtpuEntityState.findTunnel (s : GtpuEntityState) (teid : Nat) : Option GtpuTunnelEndpoint :=
  s.tunnels.find? (fun t => t.localTeid == teid)

/-- True if the entity is a PSA UPF or PGW-U terminating N6/SGi (clause 8.7). -/
def GtpuNodeRole.terminatesN6OrSgi : GtpuNodeRole → Bool
  | .psaUpf | .pgw => true
  | _ => false

/-- Check whether an Echo Request may be sent on a path (clauses 7.1, 7.2.1).
Enforces the 60-second minimum interval, forbids multicast paths, and forbids
forwarding-only paths unless they share the normal data path. -/
@[req "REQ-29281-7.1-004" "REQ-29281-7.2.1-001" "REQ-29281-7.2.1-002" "REQ-29281-7.2.1-005"]
def gtpuCanSendEcho (isMulticast isForwardingOnly sharesNormalPath : Bool)
    (lastSentSec? : Option Nat) (nowSec : Nat) : Bool :=
  !isMulticast &&
  (!isForwardingOnly || sharesNormalPath) &&
  match lastSentSec? with
  | none => true
  | some last => gtpuEchoMinIntervalSec ≤ nowSec - last

/-- Check whether a G-PDU may be sent without a T-PDU given its extension headers. -/
def gtpuHasEmptyTPduAllowedExt (exts : List GtpuExtHeader) : Bool :=
  exts.any (fun e => gtpuExtAllowsEmptyTPdu e.extType)

/-- Check if an incoming packet contains an extension header that is unknown to
this entity and requires comprehension (triggering Supported Extension Headers
Notification, clause 5.2.1). -/
def GtpuEntityState.firstUnknownRequiredExt (s : GtpuEntityState)
    (isIntermediate : Bool) (exts : List GtpuExtHeader) : Option Nat :=
  let isSgw := s.role == .sgw
  exts.findSome? fun e =>
    if s.supportedExtHeaders.contains e.extType then none
    else
      match gtpuHandleUnknownExt isIntermediate isSgw e.extType true with
      | .sendSupportedExtAndDiscard => some e.extType
      | _ => none

/-- Build a Supported Extension Headers Notification packet in response to an
unknown comprehension-required extension header (clauses 4.4.2.5, 4.4.3.5, 5.1, 5.2.1, 7.2.3). -/
@[req "REQ-29281-4.4.2.5-001" "REQ-29281-4.4.3.5-001" "REQ-29281-4.4.3.5-002" "REQ-29281-5.1-020"]
def gtpuBuildSupportedExtNotif (triggerMeta : GtpuUdpIpMeta) (seqNum : Nat)
    (supportedExts : List Nat) : GtpuTransportPacket :=
  let transport : GtpuUdpIpMeta := {
    srcIp := triggerMeta.dstIp
    dstIp := triggerMeta.srcIp
    srcPort := gtpuPort
    dstPort := gtpuPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.supportedExtHeadersNotification.toByte
    teid := 0
    seqNum := some (seqNum % 2 ^ 16)
    nPduNum := none
    nextExtHdr := none
  }
  let body := encodeGtpuIEs [.extHeaderTypeList supportedExts]
  { transport := transport, pkt := { header := hdr, exts := [], payload := body } }

/-- Build an Echo Response replying to an Echo Request (clauses 4.3.1, 4.4.2.2,
4.4.3.2, 5.1, 7.2.2, 8.2). Sequence number is copied from the request, IP and
UDP source/destination are swapped, TEID = 0, S = 1, Recovery restart counter = 0. -/
@[req "REQ-29281-4.3.1-010" "REQ-29281-4.4.2.2-001" "REQ-29281-4.4.2.2-002" "REQ-29281-7.2.2-002"]
def gtpuBuildEchoResponse (req : GtpuTransportPacket)
    (recoveryTs? : Option Nat := none) : GtpuTransportPacket :=
  let transport : GtpuUdpIpMeta := {
    srcIp := req.transport.dstIp
    dstIp := req.transport.srcIp
    srcPort := req.transport.dstPort
    dstPort := req.transport.srcPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.echoResponse.toByte
    teid := 0
    seqNum := some (req.pkt.header.seqNum.getD 0)
    nPduNum := none
    nextExtHdr := none
  }
  let ies : List GtpuIE :=
    match recoveryTs? with
    | none => [.recovery 0]
    | some ts => [.recovery 0, .recoveryTimeStamp ts []]
  { transport := transport, pkt := { header := hdr, exts := [], payload := encodeGtpuIEs ies } }

/-- Build an Error Indication packet triggered by a G-PDU with an unknown
nonzero TEID (clauses 4.4.2.4, 4.4.3.4, 5.1, 5.2.2.1, 7.3.1). -/
@[req "REQ-29281-4.4.2.4-001" "REQ-29281-4.4.3.4-001" "REQ-29281-4.4.3.4-002" "REQ-29281-7.3.1-003"]
def gtpuBuildErrorIndication (localIp : GtpuIpAddr) (trigger : GtpuTransportPacket)
    (includeUdpPortExt : Bool := false) (seqNum : Nat := 0) : GtpuTransportPacket :=
  let transport : GtpuUdpIpMeta := {
    srcIp := localIp
    dstIp := trigger.transport.srcIp
    srcPort := gtpuPort
    dstPort := gtpuPort
  }
  let exts := if includeUdpPortExt then [encodeUdpPortExt trigger.transport.srcPort] else []
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.errorIndication.toByte
    teid := 0
    seqNum := some (seqNum % 2 ^ 16)
    nPduNum := none
    nextExtHdr := match exts with | [] => none | e :: _ => some e.extType
  }
  let ies : List GtpuIE := [
    .teidDataI trigger.pkt.header.teid,
    .peerAddress trigger.transport.dstIp
  ]
  { transport := transport, pkt := { header := hdr, exts := exts, payload := encodeGtpuIEs ies } }

/-- Build an End Marker packet for a tunnel (clauses 4.4.2.6, 4.4.3.6, 5.1, 7.3.2.3).
Returns `none` on the N19 interface where End Markers are forbidden. -/
@[req "REQ-29281-4.4.3.6-003" "REQ-29281-5.2.2.7-004"
  "REQ-29281-7.3.2.3-001" "REQ-29281-7.3.2.3-002"]
def gtpuBuildEndMarker (localIp : GtpuIpAddr) (tunnel : GtpuTunnelEndpoint)
    (pduSessionContainerForEpsFwd? : Option Bytes := none) : Option GtpuTransportPacket :=
  if tunnel.isN19 || tunnel.isMulticast || tunnel.peerIp.isMulticast then none
  else
    let exts : List GtpuExtHeader :=
      match pduSessionContainerForEpsFwd? with
      | none => []
      | some c => [{ extType := GtpuExtType.pduSessionContainer, content := c }]
    let transport : GtpuUdpIpMeta := {
      srcIp := localIp
      dstIp := tunnel.peerIp
      srcPort := tunnel.localPort
      dstPort := gtpuPort
    }
    let hdr : GtpuHeader := {
      pt := true
      msgType := GtpuMsgType.endMarker.toByte
      teid := tunnel.peerTeid
      seqNum := none
      nPduNum := none
      nextExtHdr := match exts with | [] => none | e :: _ => some e.extType
    }
    some { transport := transport, pkt := { header := hdr, exts := exts, payload := [] } }

/-- Build a Tunnel Status packet for a tunnel (clauses 4.4.2.7, 4.4.3.7, 5.1, 7.3.3, 8.7). -/
@[req "REQ-29281-4.4.2.7-001" "REQ-29281-4.4.3.7-001" "REQ-29281-4.4.3.7-002" "REQ-29281-7.3.3-001"]
def gtpuBuildTunnelStatus (localIp : GtpuIpAddr) (tunnel : GtpuTunnelEndpoint)
    (spoc : Bool) : GtpuTransportPacket :=
  let transport : GtpuUdpIpMeta := {
    srcIp := localIp
    dstIp := tunnel.peerIp
    srcPort := tunnel.localPort
    dstPort := gtpuPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.tunnelStatus.toByte
    teid := tunnel.peerTeid
    seqNum := none
    nPduNum := none
    nextExtHdr := none
  }
  let body := encodeGtpuIEs [.tunnelStatusInfo spoc []]
  { transport := transport, pkt := { header := hdr, exts := [], payload := body } }

/-- Handle an incoming Echo Request. A GTP-U peer shall reply with an Echo
Response at any time, even when no path is in use (clauses 7.2.1, 7.2.2). -/
@[req "REQ-29281-7.2.1-004" "REQ-29281-7.2.2-001" "REQ-29281-4.3.1-010"]
def gtpuHandleEchoRequest (s : GtpuEntityState) (req : GtpuTransportPacket) :
    GtpuEntityState × List GtpuAction :=
  (s, [.send (gtpuBuildEchoResponse req)])

/-- Handle an incoming Echo Response. Matches against outstanding requests on
the same path; unmatched or duplicate responses are discarded (clause 11). -/
@[req "REQ-29281-11-005" "REQ-29281-11-006"]
def gtpuHandleEchoResponse (s : GtpuEntityState) (resp : GtpuTransportPacket) :
    GtpuEntityState × List GtpuAction :=
  match resp.pkt.header.seqNum with
  | none => (s, [.discard])
  | some seq =>
    let matchesReq (r : GtpuPendingReq) : Bool :=
      r.peerIp == resp.transport.srcIp && r.seqNum == seq && r.msgType == GtpuMsgType.echoRequest.toByte
    if s.pendingReqs.any matchesReq then
      ({ s with pendingReqs := s.pendingReqs.filter (fun r => !matchesReq r) }, [])
    else
      (s, [.discard])

/-- Handle an incoming Supported Extension Headers Notification. Sequence Number
is ignored (clauses 4.3.1, 5.1, 7.2.3). -/
@[req "REQ-29281-4.3.1-011" "REQ-29281-5.1-024"]
def gtpuHandleSupportedExtNotif (s : GtpuEntityState) (pkt : GtpuTransportPacket) :
    GtpuEntityState × List GtpuAction :=
  match decodeGtpuIEs pkt.pkt.payload with
  | some ies =>
    match ies.findSome? (fun | .extHeaderTypeList ts => some ts | _ => none) with
    | some ts =>
      let updated := (pkt.transport.srcIp, ts) :: s.peerSupportedExts.filter (fun p => p.1 != pkt.transport.srcIp)
      ({ s with peerSupportedExts := updated }, [.recordPeerExts pkt.transport.srcIp ts])
    | none => (s, [.discard])
  | none => (s, [.discard])

/-- Handle an incoming Error Indication. Sequence Number is ignored (clauses 4.3.1, 5.1). -/
@[req "REQ-29281-4.3.1-011" "REQ-29281-5.1-024"]
def gtpuHandleErrorIndication (s : GtpuEntityState) (_pkt : GtpuTransportPacket) :
    GtpuEntityState × List GtpuAction :=
  (s, [])

/-- Handle an incoming G-PDU (clauses 5.2.1, 7.3.1, 7.3.2.1). -/
@[req "REQ-29281-7.3.1-001" "REQ-29281-7.3.1-002" "REQ-29281-7.3.2.1-001"]
def gtpuHandleGPdu (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isIntermediate : Bool := false) : GtpuEntityState × List GtpuAction :=
  match s.findTunnel pkt.pkt.header.teid with
  | none =>
    if pkt.pkt.header.teid == 0 || pkt.transport.dstIp.isMulticast then
      (s, [.discard])
    else
      let err := gtpuBuildErrorIndication s.localIp pkt false s.nextSeq
      ({ s with nextSeq := (s.nextSeq + 1) % 2 ^ 16 }, [.discard, .send err])
  | some tunnel =>
    if tunnel.ended && s.discardAfterEndMarker then
      (s, [.discard])
    else
      match s.firstUnknownRequiredExt isIntermediate pkt.pkt.exts with
      | some unknownExt =>
        let sehn := gtpuBuildSupportedExtNotif pkt.transport s.nextSeq s.supportedExtHeaders
        ({ s with
            nextSeq := (s.nextSeq + 1) % 2 ^ 16
            errorLog := (pkt.transport.srcIp, unknownExt) :: s.errorLog },
         [.send sehn, .discard, .logError pkt.transport.srcIp unknownExt])
      | none =>
        (s, [.deliver pkt.pkt.header.teid pkt.pkt.header.seqNum pkt.pkt.payload pkt.pkt.exts])

/-- Handle an incoming End Marker (clauses 7.3.2.1, 7.3.2.2). Unknown TEID is
ignored; MME S11-U discards the End Marker; otherwise marks the tunnel ended. -/
@[req "REQ-29281-7.3.2.1-002" "REQ-29281-7.3.2.2-007"]
def gtpuHandleEndMarker (s : GtpuEntityState) (pkt : GtpuTransportPacket) :
    GtpuEntityState × List GtpuAction :=
  match s.findTunnel pkt.pkt.header.teid with
  | none => (s, [.ignore])
  | some tunnel =>
    if tunnel.isMmeS11U then (s, [.discard])
    else
      let ts := s.tunnels.map fun t =>
        if t.localTeid == tunnel.localTeid then { t with ended := true } else t
      ({ s with tunnels := ts }, [])

/-- Handle an incoming Tunnel Status message (clauses 7.3.3, 8.7). Unknown TEID
or unsupported message is ignored; non-PSA-UPF/PGW-U nodes forward upstream. -/
@[req "REQ-29281-7.3.3-002" "REQ-29281-8.7-003"]
def gtpuHandleTunnelStatus (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (upstreamTunnel? : Option GtpuTunnelEndpoint := none) :
    GtpuEntityState × List GtpuAction :=
  if !s.supportsTunnelStatus then (s, [.ignore])
  else
    match s.findTunnel pkt.pkt.header.teid with
    | none => (s, [.ignore])
    | some _ =>
      if s.role.terminatesN6OrSgi then (s, [])
      else
        match upstreamTunnel? with
        | none => (s, [])
        | some up =>
          let fwdMeta : GtpuUdpIpMeta := {
            srcIp := s.localIp
            dstIp := up.peerIp
            srcPort := up.localPort
            dstPort := gtpuPort
          }
          let fwdHdr : GtpuHeader := { pkt.pkt.header with teid := up.peerTeid }
          (s, [.send { transport := fwdMeta, pkt := { pkt.pkt with header := fwdHdr } }])

/-- Top-level dispatcher for incoming GTP-U packets. -/
def gtpuDispatch (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isIntermediate : Bool) : GtpuEntityState × List GtpuAction :=
  match GtpuMsgType.fromByte? pkt.pkt.header.msgType with
  | some .echoRequest =>
    match s.firstUnknownRequiredExt isIntermediate pkt.pkt.exts with
    | none => gtpuHandleEchoRequest s pkt
    | some unknownExt =>
      let sehn := gtpuBuildSupportedExtNotif pkt.transport s.nextSeq s.supportedExtHeaders
      ({ s with
          nextSeq := (s.nextSeq + 1) % 2 ^ 16
          errorLog := (pkt.transport.srcIp, unknownExt) :: s.errorLog },
       [.send sehn, .discard, .logError pkt.transport.srcIp unknownExt])
  | some .echoResponse => gtpuHandleEchoResponse s pkt
  | some .errorIndication => gtpuHandleErrorIndication s pkt
  | some .supportedExtHeadersNotification => gtpuHandleSupportedExtNotif s pkt
  | some .gPdu => gtpuHandleGPdu s pkt isIntermediate
  | some .endMarker => gtpuHandleEndMarker s pkt
  | some .tunnelStatus => gtpuHandleTunnelStatus s pkt
  | none => (s, [.discard])

/-- Reception entry point. GTP' packets (PT = 0) are not GTP-U, and the path, tunnel
management and notification messages are not used with IP multicast distribution. -/
@[req "REQ-29281-7.1-004"]
def gtpuStep (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isIntermediate : Bool := false) : GtpuEntityState × List GtpuAction :=
  if !pkt.pkt.header.pt then (s, [.discard])
  else if pkt.transport.dstIp.isMulticast &&
      (GtpuMsgType.fromByte? pkt.pkt.header.msgType).any (fun m => !m.allowedOnMulticast) then
    (s, [.discard])
  else gtpuDispatch s pkt isIntermediate

/-- Nothing but a discard comes out of a prohibited message on a multicast address. -/
theorem gtpuStep_multicast_prohibited (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isInt : Bool) (m : GtpuMsgType) (hm : GtpuMsgType.fromByte? pkt.pkt.header.msgType = some m)
    (hd : pkt.transport.dstIp.isMulticast = true) (hp : m.allowedOnMulticast = false) :
    gtpuStep s pkt isInt = (s, [.discard]) := by
  unfold gtpuStep
  split
  · rfl
  · simp [hm, hd, hp]

/-- The extension headers an Intermediate Node forwards: all it understands, and every
unknown one except those of class `01` (clause 5.2.1). -/
@[req "REQ-29281-5.2.1-007"]
def gtpuForwardExts (understood : List Nat) (exts : List GtpuExtHeader) : List GtpuExtHeader :=
  exts.filter fun e =>
    understood.contains e.extType || gtpuExtComprehension e.extType != .notRequiredDiscard

theorem gtpuForwardExts_eq_self (understood : List Nat) (exts : List GtpuExtHeader)
    (h : ∀ e ∈ exts, gtpuExtComprehension e.extType ≠ .notRequiredDiscard) :
    gtpuForwardExts understood exts = exts := by
  unfold gtpuForwardExts
  exact List.filter_eq_self.mpr fun e he => by simp [h e he]

/-- Relay a G-PDU to the next GTP-U entity, preserving its Sequence Number
(and S flag) as well as any PDU Session Container extension header
(clauses 4.3.1, 5.1, 5.2.2.7). Acting as an Intermediate Node, it discards the
extension headers it does not understand whose bits 8-7 are `01` (clause 5.2.1). -/
@[req "REQ-29281-4.3.1-001" "REQ-29281-4.3.1-007" "REQ-29281-5.1-013" "REQ-29281-5.2.2.7-006"]
def gtpuRelayGPdu (localIp : GtpuIpAddr) (nextTunnel : GtpuTunnelEndpoint)
    (incoming : GtpuPacket) (understood : List Nat := []) : GtpuTransportPacket :=
  let exts := gtpuForwardExts understood incoming.exts
  let transport : GtpuUdpIpMeta := {
    srcIp := localIp
    dstIp := nextTunnel.peerIp
    srcPort := nextTunnel.localPort
    dstPort := gtpuPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.gPdu.toByte
    teid := nextTunnel.peerTeid
    seqNum := incoming.header.seqNum
    nPduNum := incoming.header.nPduNum
    nextExtHdr := match exts with | [] => none | e :: _ => some e.extType
  }
  { transport := transport, pkt := { header := hdr, exts := exts, payload := incoming.payload } }

/-- Allocate the next unused 16-bit Sequence Number among outstanding requests
for the same peer endpoint (clauses 4.3.1, 11). -/
@[req "REQ-29281-4.3.1-008" "REQ-29281-4.3.1-009" "REQ-29281-11-002"]
def gtpuAllocSeqFuel : Nat → List GtpuPendingReq → GtpuIpAddr → Nat → Nat
  | 0, _, _, candidate => candidate % 2 ^ 16
  | fuel + 1, pending, peerIp, candidate =>
    let c := candidate % 2 ^ 16
    if pending.any (fun r => r.peerIp == peerIp && r.seqNum == c) then
      gtpuAllocSeqFuel fuel pending peerIp (c + 1)
    else c

/-- Send an Echo Request reliably: assigns a unique Sequence Number, starts
`T3-RESPONSE` and holds the request in the path list (clauses 11, 12.2). -/
@[req "REQ-29281-11-001" "REQ-29281-11-002" "REQ-29281-11-003" "REQ-29281-11-004"]
def gtpuSendEchoRequest (s : GtpuEntityState) (peerIp : GtpuIpAddr) (nowSec : Nat)
    (srcPort : Nat := gtpuPort) : GtpuEntityState × List GtpuAction :=
  let lastSent := (s.paths.find? (fun p => p.peerIp == peerIp)).bind (·.lastEchoSentSec)
  if !gtpuCanSendEcho peerIp.isMulticast false false lastSent nowSec then (s, [])
  else
  let seq := gtpuAllocSeqFuel (2 ^ 16) s.pendingReqs peerIp s.nextSeq
  let transport : GtpuUdpIpMeta := {
    srcIp := s.localIp
    dstIp := peerIp
    srcPort := srcPort
    dstPort := gtpuPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.echoRequest.toByte
    teid := 0
    seqNum := some seq
    nPduNum := none
    nextExtHdr := none
  }
  let pkt : GtpuTransportPacket :=
    { transport := transport, pkt := { header := hdr, exts := [], payload := [] } }
  let pending : GtpuPendingReq := {
    peerIp := peerIp
    peerPort := gtpuPort
    seqNum := seq
    msgType := GtpuMsgType.echoRequest.toByte
    attempts := 1
    remainingMs := s.params.t3ResponseMs
    packet := pkt
  }
  ({ s with
      pendingReqs := pending :: s.pendingReqs
      paths := { peerIp := peerIp, lastEchoSentSec := some nowSec, inUse := true } ::
        s.paths.filter (fun p => p.peerIp != peerIp)
      nextSeq := (seq + 1) % 2 ^ 16 },
   [.send pkt])

/-- The sending entity never emits a second Echo Request on a path within 60 s. -/
@[req "REQ-29281-7.2.1-003"]
theorem gtpuSendEchoRequest_rate_limited (s : GtpuEntityState) (peerIp : GtpuIpAddr)
    (last now port : Nat) (h : now - last < 60)
    (hp : (s.paths.find? (fun p => p.peerIp == peerIp)).bind (·.lastEchoSentSec) = some last) :
    gtpuSendEchoRequest s peerIp now port = (s, []) := by
  have hn : ¬(60 ≤ now - last) := by omega
  simp [gtpuSendEchoRequest, hp, gtpuCanSendEcho, gtpuEchoMinIntervalSec, hn]

/-- Advance a single pending request's `T3-RESPONSE` timer on expiry:
retransmit while `attempts < N3-REQUESTS`, otherwise inform the upper layer
(clauses 11, 12.2, 12.3). -/
@[req "REQ-29281-11-003" "REQ-29281-11-007"]
def gtpuTickPendingReq (params : GtpuParams) (r : GtpuPendingReq) (elapsedMs : Nat) :
    Option GtpuPendingReq × List GtpuAction :=
  if elapsedMs < r.remainingMs then
    (some { r with remainingMs := r.remainingMs - elapsedMs }, [])
  else if r.attempts < params.n3Requests then
    let r' := { r with attempts := r.attempts + 1, remainingMs := params.t3ResponseMs }
    (some r', [.send r.packet])
  else
    (none, [.notifyTransferFailed r.peerIp r.seqNum r.msgType])

/-- Insert a T-PDU into an in-sequence reorder buffer and emit any contiguous
prefix starting from `expectedSeq` (clause 4.3.1). -/
@[req "REQ-29281-4.3.1-002" "REQ-29281-4.3.1-003"]
def gtpuFlushReorderFuel : Nat → Nat → List (Nat × Bytes) →
    Nat × List (Nat × Bytes) × List (Nat × Bytes)
  | 0, expected, buf => (expected, buf, [])
  | fuel + 1, expected, buf =>
    match buf.find? (fun p => p.1 == expected) with
    | none => (expected, buf, [])
    | some item =>
      let rest := buf.filter (fun p => p.1 != expected)
      let (exp', buf', out) := gtpuFlushReorderFuel fuel ((expected + 1) % 2 ^ 16) rest
      (exp', buf', item :: out)

/-- Handle an incoming T-PDU with a sequence number on an in-sequence tunnel. -/
def gtpuReorderInSeq (expected : Nat) (buf : List (Nat × Bytes)) (seq : Nat) (tpdu : Bytes) :
    Nat × List (Nat × Bytes) × List (Nat × Bytes) :=
  let buf' := if buf.any (fun p => p.1 == seq) then buf else (seq, tpdu) :: buf
  gtpuFlushReorderFuel (buf'.length + 1) expected buf'

/-! ## Proved protocol properties -/

/-- An Echo Response always copies the Sequence Number from the Echo Request. -/
@[req "REQ-29281-4.3.1-010"]
theorem gtpuBuildEchoResponse_copies_seq (req : GtpuTransportPacket) (ts? : Option Nat) :
    (gtpuBuildEchoResponse req ts?).pkt.header.seqNum = some (req.pkt.header.seqNum.getD 0) := rfl

/-- An Echo Response swaps the outer IP addresses and UDP ports of the Echo Request. -/
@[req "REQ-29281-4.4.2.2-001" "REQ-29281-4.4.2.2-002" "REQ-29281-4.4.3.2-001" "REQ-29281-4.4.3.2-002"]
theorem gtpuBuildEchoResponse_swaps_meta (req : GtpuTransportPacket) (ts? : Option Nat) :
    gtpuValidEchoResponseMeta req.transport (gtpuBuildEchoResponse req ts?).transport = true := by
  simp [gtpuValidEchoResponseMeta, gtpuBuildEchoResponse]

/-- An Echo Response always sets TEID = 0, S = 1 and msgType = 2. -/
theorem gtpuBuildEchoResponse_header_fields (req : GtpuTransportPacket) (ts? : Option Nat) :
    (gtpuBuildEchoResponse req ts?).pkt.header.teid = 0 ∧
    (gtpuBuildEchoResponse req ts?).pkt.header.seqNum.isSome = true ∧
    (gtpuBuildEchoResponse req ts?).pkt.header.msgType = GtpuMsgType.echoResponse.toByte := by
  simp [gtpuBuildEchoResponse]

/-- A GTP-U entity replies to an Echo Request even when `paths` is empty. -/
@[req "REQ-29281-7.2.1-004" "REQ-29281-7.2.2-001"]
theorem gtpuHandleEchoRequest_always_replies (s : GtpuEntityState) (req : GtpuTransportPacket) :
    gtpuHandleEchoRequest s req = (s, [.send (gtpuBuildEchoResponse req)]) := rfl

/-- A G-PDU with an unknown nonzero TEID is discarded and triggers an Error
Indication carrying the incoming TEID and destination IP address. -/
@[req "REQ-29281-7.3.1-001" "REQ-29281-7.3.1-002" "REQ-29281-7.3.1-004" "REQ-29281-7.3.1-005"]
theorem gtpuHandleGPdu_unknown_nonzero_teid (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isInt : Bool) (hmiss : s.findTunnel pkt.pkt.header.teid = none)
    (hne : pkt.pkt.header.teid ≠ 0) (hm : pkt.transport.dstIp.isMulticast = false) :
    (gtpuHandleGPdu s pkt isInt).2 =
      [.discard, .send (gtpuBuildErrorIndication s.localIp pkt false s.nextSeq)] := by
  have hb : (pkt.pkt.header.teid == 0) = false := by
    cases h : (pkt.pkt.header.teid == 0) <;> simp_all
  simp [gtpuHandleGPdu, hmiss, hb, hm]

/-- The Error Indication generated for an unknown TEID contains the exact TEID
Data I and GTP-U Peer Address IEs from the triggering G-PDU. -/
theorem gtpuBuildErrorIndication_ies (localIp : GtpuIpAddr) (trigger : GtpuTransportPacket)
    (incUdp : Bool) (seq : Nat) :
    (gtpuBuildErrorIndication localIp trigger incUdp seq).pkt.payload =
      encodeGtpuIEs [.teidDataI trigger.pkt.header.teid, .peerAddress trigger.transport.dstIp] := rfl

/-- The Error Indication sets TEID = 0, S = 1 and valid outer UDP/IP metadata. -/
theorem gtpuBuildErrorIndication_valid_meta (localIp : GtpuIpAddr) (trigger : GtpuTransportPacket)
    (incUdp : Bool) (seq : Nat) :
    gtpuValidErrorIndMeta localIp trigger.transport
      (gtpuBuildErrorIndication localIp trigger incUdp seq).transport = true := by
  simp [gtpuValidErrorIndMeta, gtpuBuildErrorIndication]

/-- A G-PDU with an unknown TEID equal to all zeros is discarded silently
without sending an Error Indication. -/
@[req "REQ-29281-7.3.1-001" "REQ-29281-7.3.1-002"]
theorem gtpuHandleGPdu_unknown_zero_teid (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isInt : Bool) (hmiss : s.findTunnel pkt.pkt.header.teid = none)
    (hz : pkt.pkt.header.teid = 0) :
    gtpuHandleGPdu s pkt isInt = (s, [.discard]) := by
  rw [hz] at hmiss
  simp [gtpuHandleGPdu, hz, hmiss]

/-- On an active tunnel, an unknown comprehension-required extension header
triggers a Supported Extension Headers Notification, discards the G-PDU and logs an error. -/
@[req "REQ-29281-5.2.1-006"]
theorem gtpuHandleGPdu_unknown_ext_sends_sehn (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (isInt : Bool) (t : GtpuTunnelEndpoint) (unknownExt : Nat)
    (hfound : s.findTunnel pkt.pkt.header.teid = some t)
    (hopen : t.ended = false)
    (hunk : s.firstUnknownRequiredExt isInt pkt.pkt.exts = some unknownExt) :
    (gtpuHandleGPdu s pkt isInt).2 =
      [.send (gtpuBuildSupportedExtNotif pkt.transport s.nextSeq s.supportedExtHeaders),
       .discard, .logError pkt.transport.srcIp unknownExt] := by
  simp [gtpuHandleGPdu, hfound, hopen, hunk]

/-- Supported Extension Headers Notification swaps trigger IP addresses and uses port 2152. -/
theorem gtpuBuildSupportedExtNotif_valid_meta (triggerMeta : GtpuUdpIpMeta)
    (seq : Nat) (exts : List Nat) :
    gtpuValidSupportedExtMeta triggerMeta (gtpuBuildSupportedExtNotif triggerMeta seq exts).transport = true := by
  simp [gtpuValidSupportedExtMeta, gtpuBuildSupportedExtNotif]

/-- An End Marker received with an unknown TEID is ignored. -/
@[req "REQ-29281-7.3.2.1-002"]
theorem gtpuHandleEndMarker_unknown_teid_ignored (s : GtpuEntityState) (pkt : GtpuTransportPacket)
    (hmiss : s.findTunnel pkt.pkt.header.teid = none) :
    gtpuHandleEndMarker s pkt = (s, [.ignore]) := by
  simp [gtpuHandleEndMarker, hmiss]

/-- An End Marker is never generated on the N19 interface. -/
@[req "REQ-29281-7.3.2.3-004"]
theorem gtpuBuildEndMarker_n19_none (localIp : GtpuIpAddr) (t : GtpuTunnelEndpoint)
    (psc : Option Bytes) (hn19 : t.isN19 = true) :
    gtpuBuildEndMarker localIp t psc = none := by
  simp [gtpuBuildEndMarker, hn19]

/-- Any generated End Marker has S = 0 and matching tunnel addresses/ports. -/
theorem gtpuBuildEndMarker_s_zero (localIp : GtpuIpAddr) (t : GtpuTunnelEndpoint)
    (psc : Option Bytes) (em : GtpuTransportPacket)
    (h : gtpuBuildEndMarker localIp t psc = some em) :
    em.pkt.header.seqNum = none ∧
    gtpuValidEndMarkerMeta localIp t.peerIp t.localPort em.transport = true := by
  unfold gtpuBuildEndMarker at h
  by_cases hn : (t.isN19 || t.isMulticast || t.peerIp.isMulticast) = true
  · rw [ite_eq_left hn] at h
    cases h
  · rw [ite_eq_right hn] at h
    cases h
    simp [gtpuValidEndMarkerMeta]

/-- A Tunnel Status message with an unknown TEID or when unsupported is ignored. -/
@[req "REQ-29281-7.3.3-002"]
theorem gtpuHandleTunnelStatus_unsupported_ignored (s : GtpuEntityState)
    (pkt : GtpuTransportPacket) (up? : Option GtpuTunnelEndpoint)
    (hu : s.supportsTunnelStatus = false) :
    gtpuHandleTunnelStatus s pkt up? = (s, [.ignore]) := by
  simp [gtpuHandleTunnelStatus, hu]

theorem gtpuHandleTunnelStatus_unknown_teid_ignored (s : GtpuEntityState)
    (pkt : GtpuTransportPacket) (up? : Option GtpuTunnelEndpoint)
    (hmiss : s.findTunnel pkt.pkt.header.teid = none) :
    gtpuHandleTunnelStatus s pkt up? = (s, [.ignore]) := by
  unfold gtpuHandleTunnelStatus
  cases s.supportsTunnelStatus <;> simp [hmiss]

/-- Error Indication ignores the Sequence Number field. -/
@[req "REQ-29281-4.3.1-011" "REQ-29281-5.1-024"]
theorem gtpuHandleErrorIndication_ignores_seq (s : GtpuEntityState)
    (pkt : GtpuTransportPacket) (seq' : Option Nat) :
    gtpuHandleErrorIndication s { pkt with pkt := { pkt.pkt with header := { pkt.pkt.header with seqNum := seq' } } } =
      gtpuHandleErrorIndication s pkt := rfl

/-- Supported Extension Headers Notification ignores the Sequence Number field. -/
@[req "REQ-29281-4.3.1-011" "REQ-29281-5.1-024"]
theorem gtpuHandleSupportedExtNotif_ignores_seq (s : GtpuEntityState)
    (pkt : GtpuTransportPacket) (seq' : Option Nat) :
    gtpuHandleSupportedExtNotif s { pkt with pkt := { pkt.pkt with header := { pkt.pkt.header with seqNum := seq' } } } =
      gtpuHandleSupportedExtNotif s pkt := rfl

/-- An Echo Response without a matching outstanding request is discarded as a duplicate. -/
@[req "REQ-29281-11-005" "REQ-29281-11-006"]
theorem gtpuHandleEchoResponse_unmatched_discarded (s : GtpuEntityState)
    (resp : GtpuTransportPacket) (hno : s.pendingReqs = []) :
    gtpuHandleEchoResponse s resp = (s, [.discard]) := by
  unfold gtpuHandleEchoResponse
  cases resp.pkt.header.seqNum <;> simp [hno]

/-- On `T3-RESPONSE` expiry below `N3-REQUESTS`, the request is retransmitted
with incremented attempt count. -/
theorem gtpuTickPendingReq_retransmits (p : GtpuParams) (r : GtpuPendingReq)
    (elapsed : Nat) (hexp : r.remainingMs ≤ elapsed) (hlt : r.attempts < p.n3Requests) :
    gtpuTickPendingReq p r elapsed =
      (some { r with attempts := r.attempts + 1, remainingMs := p.t3ResponseMs }, [.send r.packet]) := by
  unfold gtpuTickPendingReq
  simp [Nat.not_lt_of_ge hexp, hlt]

/-- On `T3-RESPONSE` expiry at or above `N3-REQUESTS`, the upper layer is
notified of the unsuccessful transfer. -/
@[req "REQ-29281-11-007"]
theorem gtpuTickPendingReq_fails_at_n3 (p : GtpuParams) (r : GtpuPendingReq)
    (elapsed : Nat) (hexp : r.remainingMs ≤ elapsed) (hge : p.n3Requests ≤ r.attempts) :
    gtpuTickPendingReq p r elapsed =
      (none, [.notifyTransferFailed r.peerIp r.seqNum r.msgType]) := by
  unfold gtpuTickPendingReq
  simp [Nat.not_lt_of_ge hexp, Nat.not_lt_of_ge hge]

/-- Relaying a G-PDU preserves its Sequence Number, S flag and extension headers. -/
@[req "REQ-29281-4.3.1-001" "REQ-29281-4.3.1-007" "REQ-29281-5.1-013" "REQ-29281-5.2.2.7-006"]
theorem gtpuRelayGPdu_preserves_seq_and_exts (localIp : GtpuIpAddr)
    (t : GtpuTunnelEndpoint) (inc : GtpuPacket) (understood : List Nat)
    (h : ∀ e ∈ inc.exts, gtpuExtComprehension e.extType ≠ .notRequiredDiscard) :
    (gtpuRelayGPdu localIp t inc understood).pkt.header.seqNum = inc.header.seqNum ∧
    (gtpuRelayGPdu localIp t inc understood).pkt.exts = inc.exts :=
  ⟨rfl, gtpuForwardExts_eq_self understood inc.exts h⟩

/-- Echo Requests may not be sent more frequently than every 60 seconds on a path. -/
@[req "REQ-29281-7.2.1-003"]
theorem gtpuCanSendEcho_enforces_60s (last now : Nat) (h : now - last < 60) :
    gtpuCanSendEcho false false false (some last) now = false := by
  simp [gtpuCanSendEcho, gtpuEchoMinIntervalSec, Nat.not_le_of_gt h]

/-- PDU Set information may travel over Xn-U and F1-U (clause 5.2.2.8). -/
@[req "REQ-29281-5.2.2.8-002"]
theorem gtpuPduSetInfo_ngran_interfaces :
    gtpuExtAllowedOnInterface GtpuExtType.pduSetInfoNew .xnu = true ∧
    gtpuExtAllowedOnInterface GtpuExtType.pduSetInfoNew .f1u = true := by decide

/-- For flows moved between Master and Secondary RAN Node, the End Marker goes over
the given (old) tunnel without a QoS Flow Identifier, hence with no extension header
(clause 7.3.2.3). -/
@[req "REQ-29281-7.3.2.3-003"]
theorem gtpuBuildEndMarker_dc_no_qfi (localIp : GtpuIpAddr) (t : GtpuTunnelEndpoint)
    (em : GtpuTransportPacket) (h : gtpuBuildEndMarker localIp t none = some em) :
    em.pkt.exts = [] ∧ em.pkt.header.teid = t.peerTeid := by
  unfold gtpuBuildEndMarker at h
  by_cases hn : (t.isN19 || t.isMulticast || t.peerIp.isMulticast) = true
  · rw [ite_eq_left hn] at h
    cases h
  · rw [ite_eq_right hn] at h
    cases h
    exact ⟨rfl, rfl⟩

/-! ## Additional transport, multicast, G-PDU and EPS helpers -/

/-- Lower-layer transport capabilities required for a GTPv1-U peer (clauses 4.2.3, 4.4.1). -/
@[req "REQ-29281-4.2.3-001" "REQ-29281-4.4.1-001" "REQ-29281-4.4.1-002"]
structure GtpuTransportCaps where
  /-- Support for UDP (RFC 768). -/
  udp : Bool := true
  /-- Support for outer IPv4 (RFC 791, mandatory). -/
  ipv4 : Bool := true
  /-- Support for outer IPv6 (RFC 8200, recommended). -/
  ipv6 : Bool := true
  deriving DecidableEq, Repr

/-- Check mandatory lower-layer support (UDP and IPv4). -/
def GtpuTransportCaps.wf (c : GtpuTransportCaps) : Bool :=
  c.udp && c.ipv4

/-- Check outer IP addresses for an Echo Request (clause 4.4.3.1). -/
@[req "REQ-29281-4.4.3.1-001" "REQ-29281-4.4.3.1-002"]
def gtpuValidEchoRequestMeta (localIp peerIp : GtpuIpAddr) (reqMeta : GtpuUdpIpMeta) : Bool :=
  reqMeta.srcIp == localIp && reqMeta.dstIp == peerIp && reqMeta.dstPort == gtpuPort

/-- Check that a G-PDU packet carries user data with optional extension headers
and no GTP-U signalling information elements (clause 7.1). -/
@[req "REQ-29281-7.1-005" "REQ-29281-7.1-006"]
def GtpuPacket.isWellFormedGpdu (p : GtpuPacket) (hasSignallingIEs : Bool) : Bool :=
  p.header.msgType == GtpuMsgType.gPdu.toByte && !hasSignallingIEs

/-- Multicast tunnel descriptor using a single Common TEID (C-TEID) per MBMS
bearer service or MBS session for unidirectional transfer (clause 4.2.6.2). -/
@[req "REQ-29281-4.2.6.2-001" "REQ-29281-4.2.6.2-002" "REQ-29281-4.2.6.2-004"]
structure GtpuMulticastTunnel where
  /-- Common Tunnel Endpoint ID (one per MBMS bearer service or MBS session). -/
  cTeid : Nat
  /-- Multicast destination IP address (RFC 4607 range). -/
  groupIp : GtpuIpAddr
  /-- Multicast source IP address. -/
  sourceIp : GtpuIpAddr
  /-- Multicast GTP-U tunnels are strictly unidirectional. -/
  unidirectional : Bool := true
  deriving DecidableEq, Repr

/-- Validate a multicast tunnel descriptor. -/
def GtpuMulticastTunnel.wf (mt : GtpuMulticastTunnel) : Bool :=
  mt.unidirectional && mt.groupIp.isMulticast && mt.cTeid < 2 ^ 32

/-- Encapsulate an outgoing T-PDU with a caller-provided sequence number for
in-sequence delivery (clause 4.3.1). -/
@[req "REQ-29281-4.3.1-004"]
def gtpuBuildSequencedGpdu (localIp : GtpuIpAddr) (tunnel : GtpuTunnelEndpoint)
    (seqNum : Nat) (tpdu : Bytes) (exts : List GtpuExtHeader := []) : GtpuTransportPacket :=
  let transport : GtpuUdpIpMeta := {
    srcIp := localIp
    dstIp := tunnel.peerIp
    srcPort := tunnel.localPort
    dstPort := gtpuPort
  }
  let hdr : GtpuHeader := {
    pt := true
    msgType := GtpuMsgType.gPdu.toByte
    teid := tunnel.peerTeid
    seqNum := some (seqNum % 2 ^ 16)
    nPduNum := none
    nextExtHdr := match exts with | [] => none | e :: _ => some e.extType
  }
  { transport := transport, pkt := { header := hdr, exts := exts, payload := tpdu } }

/-- During an E-UTRAN Initiated E-RAB modification procedure, the SGW sends
an End Marker on the old S1-U tunnel iff the eNodeB F-TEID changed (clause 7.3.2.2). -/
@[req "REQ-29281-7.3.2.2-003"]
def gtpuShouldSendEndMarkerOnErabMod (oldFteidTeid newFteidTeid : Nat)
    (oldFteidIp newFteidIp : GtpuIpAddr) : Bool :=
  oldFteidTeid != newFteidTeid || oldFteidIp != newFteidIp

theorem gtpuShouldSendEndMarkerOnErabMod_unchanged (teid : Nat) (ip : GtpuIpAddr) :
    gtpuShouldSendEndMarkerOnErabMod teid teid ip ip = false := by
  simp [gtpuShouldSendEndMarkerOnErabMod]

theorem gtpuShouldSendEndMarkerOnErabMod_changed_teid (t1 t2 : Nat) (ip : GtpuIpAddr)
    (h : t1 ≠ t2) :
    gtpuShouldSendEndMarkerOnErabMod t1 t2 ip ip = true := by
  simp [gtpuShouldSendEndMarkerOnErabMod, h]

theorem gtpuBuildSequencedGpdu_has_seq (localIp : GtpuIpAddr) (tunnel : GtpuTunnelEndpoint)
    (seqNum : Nat) (tpdu : Bytes) (exts : List GtpuExtHeader) :
    (gtpuBuildSequencedGpdu localIp tunnel seqNum tpdu exts).pkt.header.seqNum =
      some (seqNum % 2 ^ 16) := rfl

end FiveGLean.TS29281
