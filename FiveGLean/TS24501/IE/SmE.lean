/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmB

/-!
# TS 24.501 clauses 9.11.4.14 to 9.11.4.28: typed 5GSM information elements

* 9.11.4.14 Session-AMBR
* 9.11.4.15 SM PDU DN request container
* 9.11.4.16 SSC mode
* 9.11.4.17 Re-attempt indicator
* 9.11.4.18 5GSM network feature support
* 9.11.4.19 Void
* 9.11.4.20 Serving PLMN rate control (opaque, defined in TS 24.301)
* 9.11.4.21 5GSM congestion re-attempt indicator
* 9.11.4.22 ATSSS container (opaque, defined in TS 24.193)
* 9.11.4.23 Control plane only indication
* 9.11.4.24 IP header compression configuration
* 9.11.4.25 DS-TT Ethernet port MAC address
* 9.11.4.26 UE-DS-TT residence time
* 9.11.4.27 Port management information container (opaque, defined in TS 24.539)
* 9.11.4.28 Ethernet header compression configuration
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Session-AMBR (9.11.4.14), six octets -/

/-- Session-AMBR for downlink and uplink: unit octet and a two-octet value each. The unit
coding is the one of `BitRate.unitKbps` ("Other values shall be interpreted as multiples of
256 Pbps in this version of the protocol"). -/
@[req "REQ-24501-9.11.4.14-001"]
structure SessionAmbr where
  downlink : BitRate
  uplink : BitRate
  deriving Repr, DecidableEq

namespace SessionAmbr

def wf (s : SessionAmbr) : Prop := s.downlink.wf ∧ s.uplink.wf

def encode (s : SessionAmbr) : Bytes := s.downlink.bytes ++ s.uplink.bytes

def decode : Bytes → Option SessionAmbr
  | [ud, d1, d2, uu, u1, u2] =>
    some ⟨⟨ud, d1.toNat * 256 + d2.toNat⟩, ⟨uu, u1.toNat * 256 + u2.toNat⟩⟩
  | _ => none

theorem decode_encode (s : SessionAmbr) (h : s.wf) : decode (encode s) = some s := by
  obtain ⟨⟨ud, d⟩, ⟨uu, u⟩⟩ := s
  obtain ⟨h1, h2⟩ := h
  simp only [BitRate.wf] at h1 h2
  simp [encode, decode, BitRate.bytes, toNat_octet_mod]
  omega

end SessionAmbr

-- Downlink 100 Mbps (unit 0x06 = 1 Mbps, value 100), uplink 50 Mbps.
#guard SessionAmbr.encode ⟨⟨6, 100⟩, ⟨6, 50⟩⟩ = [0x06, 0x00, 0x64, 0x06, 0x00, 0x32]
#guard SessionAmbr.decode [0x06, 0x00, 0x64, 0x06, 0x00, 0x32] = some ⟨⟨6, 100⟩, ⟨6, 50⟩⟩
#guard (BitRate.kbps ⟨6, 100⟩) = 100000

/-! ## SM PDU DN request container (9.11.4.15) -/

/-- The DN-specific identity of the UE in NAI format (IETF RFC 7542), a UTF-8 string of 1 to 253
octets (the IE has 3 to 255 octets). -/
structure SmPduDnRequestContainer where
  dnSpecificIdentity : Bytes
  deriving Repr, DecidableEq

namespace SmPduDnRequestContainer

def wf (c : SmPduDnRequestContainer) : Prop :=
  1 ≤ c.dnSpecificIdentity.length ∧ c.dnSpecificIdentity.length ≤ 253

def encode (c : SmPduDnRequestContainer) : Bytes := c.dnSpecificIdentity

def decode (b : Bytes) : Option SmPduDnRequestContainer :=
  if 1 ≤ b.length ∧ b.length ≤ 253 then some ⟨b⟩ else none

theorem decode_encode (c : SmPduDnRequestContainer) (h : c.wf) : decode (encode c) = some c := by
  obtain ⟨b⟩ := c
  simp_all [decode, encode, wf]

end SmPduDnRequestContainer

-- "user@example.com" as UTF-8.
#guard (SmPduDnRequestContainer.decode "user@example.com".toUTF8.toList).isSome

/-! ## SSC mode (9.11.4.16), half octet -/

/-- SSC mode 1 to 3. -/
inductive SscMode where
  | mode1 | mode2 | mode3
  deriving Repr, DecidableEq

namespace SscMode

def toBits : SscMode → Nat
  | mode1 => 1 | mode2 => 2 | mode3 => 3

/-- The values 4 to 6 are "unused; shall be interpreted as SSC mode 1 to 3, if received by the
network"; the other values (0 and 7) are reserved and rejected. -/
@[req "REQ-24501-9.11.4.16-001" "REQ-24501-9.11.4.16-002" "REQ-24501-9.11.4.16-003"]
def ofBits : Nat → Option SscMode
  | 1 | 4 => some mode1
  | 2 | 5 => some mode2
  | 3 | 6 => some mode3
  | _ => none

theorem ofBits_toBits (m : SscMode) : ofBits m.toBits = some m := by cases m <;> rfl

/-- Half octet: bit 4 spare (zero). -/
def toNibble (m : SscMode) : Fin 16 := ⟨m.toBits, by cases m <;> decide⟩

def ofNibble (n : Fin 16) : Option SscMode := ofBits (n.val % 8)

theorem ofNibble_toNibble (m : SscMode) : ofNibble m.toNibble = some m := by cases m <;> rfl

end SscMode

#guard SscMode.ofNibble 5 = some .mode2

/-! ## Re-attempt indicator (9.11.4.17), one octet -/

/-- RATC (bit 1): not allowed to re-attempt in S1 mode; EPLMNC (bit 2): not allowed to re-attempt
in an equivalent PLMN or SNPN. -/
structure ReattemptIndicator where
  ratc : Bool
  eplmnc : Bool
  deriving Repr, DecidableEq

namespace ReattemptIndicator

/-- "Bits 3 to 8 of octet 3 are spare and shall be encoded as zero." -/
@[req "REQ-24501-9.11.4.17-001"]
def encode (r : ReattemptIndicator) : Bytes := [octet (2 * bn r.eplmnc + bn r.ratc)]

def decode : Bytes → Option ReattemptIndicator
  | [b] => some ⟨flag b 0, flag b 1⟩
  | _ => none

theorem decode_encode (r : ReattemptIndicator) : decode (encode r) = some r := by
  obtain ⟨a, b⟩ := r
  have := bn_le a; have := bn_le b
  simp only [encode, decode, Option.some.injEq, ReattemptIndicator.mk.injEq]
  constructor <;> rw [flag_octet_iff] <;> omega

end ReattemptIndicator

#guard ReattemptIndicator.encode ⟨true, true⟩ = [0x03]

/-! ## 5GSM network feature support (9.11.4.18), 1 to 13 octets -/

/-- IEPT-S1 (octet 3, bit 1), NAPS (octet 3, bit 2) and the number of further octets 4 to 15
(all spare), at most 12. -/
structure NetworkFeatureSupport5GSM where
  eptS1 : Bool
  naps : Bool
  spareOctets : Nat
  deriving Repr, DecidableEq

namespace NetworkFeatureSupport5GSM

def wf (n : NetworkFeatureSupport5GSM) : Prop := n.spareOctets ≤ 12

/-- "All other bits in octet 3 to 15 are spare and shall be coded as zero, if the respective
octet is included in the information element." -/
@[req "REQ-24501-9.11.4.18-001"]
def encode (n : NetworkFeatureSupport5GSM) : Bytes :=
  octet (2 * bn n.naps + bn n.eptS1) :: List.replicate n.spareOctets 0

def decode : Bytes → Option NetworkFeatureSupport5GSM
  | [] => none
  | b :: rest => if rest.length ≤ 12 then some ⟨flag b 0, flag b 1, rest.length⟩ else none

theorem decode_encode (n : NetworkFeatureSupport5GSM) (h : n.wf) :
    decode (encode n) = some n := by
  obtain ⟨a, b, k⟩ := n
  have := bn_le a; have := bn_le b
  simp only [wf] at h
  simp only [encode, decode, List.length_replicate, h, ite_true, Option.some.injEq,
    NetworkFeatureSupport5GSM.mk.injEq, and_true]
  constructor <;> rw [flag_octet_iff] <;> omega

end NetworkFeatureSupport5GSM

#guard NetworkFeatureSupport5GSM.encode ⟨true, false, 0⟩ = [0x01]

/-! ## Serving PLMN rate control (9.11.4.20) -/

/-- The clause refers to clause 9.9.4.28 of TS 24.301, which is not part of the formalized
specifications: the value part is carried as octets. -/
structure ServingPlmnRateControl where
  contents : Bytes
  deriving Repr, DecidableEq

namespace ServingPlmnRateControl

def encode (s : ServingPlmnRateControl) : Bytes := s.contents
def decode (b : Bytes) : Option ServingPlmnRateControl := some ⟨b⟩

theorem decode_encode (s : ServingPlmnRateControl) : decode (encode s) = some s := rfl

end ServingPlmnRateControl

/-! ## 5GSM congestion re-attempt indicator (9.11.4.21), one octet -/

/-- ABO (bit 1): back-off timer applied in all PLMNs or all equivalent SNPNs; CATBO (bit 2):
back-off timer applied in the current access type only. -/
structure CongestionReattemptIndicator where
  abo : Bool
  catbo : Bool
  deriving Repr, DecidableEq

namespace CongestionReattemptIndicator

/-- "Bits 3 to 8 of octet 3 are spare and shall be encoded as zero." -/
@[req "REQ-24501-9.11.4.21-001"]
def encode (c : CongestionReattemptIndicator) : Bytes := [octet (2 * bn c.catbo + bn c.abo)]

def decode : Bytes → Option CongestionReattemptIndicator
  | [b] => some ⟨flag b 0, flag b 1⟩
  | _ => none

theorem decode_encode (c : CongestionReattemptIndicator) : decode (encode c) = some c := by
  obtain ⟨a, b⟩ := c
  have := bn_le a; have := bn_le b
  simp only [encode, decode, Option.some.injEq, CongestionReattemptIndicator.mk.injEq]
  constructor <;> rw [flag_octet_iff] <;> omega

end CongestionReattemptIndicator

#guard CongestionReattemptIndicator.encode ⟨false, true⟩ = [0x02]

/-! ## ATSSS container (9.11.4.22) -/

/-- The contents are defined in TS 24.193: opaque octets, at most 65535 (type 6 IE). -/
structure AtsssContainer where
  contents : Bytes
  deriving Repr, DecidableEq

namespace AtsssContainer

def wf (a : AtsssContainer) : Prop := a.contents.length < 65536
def encode (a : AtsssContainer) : Bytes := a.contents
def decode (b : Bytes) : Option AtsssContainer := if b.length < 65536 then some ⟨b⟩ else none

theorem decode_encode (a : AtsssContainer) (h : a.wf) : decode (encode a) = some a := by
  simp_all [decode, encode, wf]

end AtsssContainer

/-! ## Control plane only indication (9.11.4.23), half octet -/

/-- The indication "PDU session can be used for control plane CIoT 5GS optimization only"
(CPOI = 1). The value 0 is reserved and has no representation. -/
structure ControlPlaneOnlyIndication where
  deriving Repr, DecidableEq

namespace ControlPlaneOnlyIndication

/-- "Bits 4 to 2 of octet 1 are spare and shall be all encoded as zero." -/
@[req "REQ-24501-9.11.4.23-002"]
def toNibble (_ : ControlPlaneOnlyIndication) : Fin 16 := 1

/-- "The value 0 is reserved. If received, it shall be interpreted as if the control plane only
indication IE was not included in the message." -/
@[req "REQ-24501-9.11.4.23-001"]
def ofNibble (n : Fin 16) : Option ControlPlaneOnlyIndication :=
  if n.val % 2 = 1 then some {} else none

theorem ofNibble_toNibble (c : ControlPlaneOnlyIndication) : ofNibble c.toNibble = some c := rfl

end ControlPlaneOnlyIndication

#guard ControlPlaneOnlyIndication.ofNibble 0 = none

/-! ## IP header compression configuration (9.11.4.24), 3 to 255 octets -/

/-- ROHC profile support indicators of octet 3, bits 1 to 7 (bit 8 is spare). -/
structure RohcProfiles where
  p0x0002 : Bool
  p0x0003 : Bool
  p0x0004 : Bool
  p0x0006 : Bool
  p0x0102 : Bool
  p0x0103 : Bool
  p0x0104 : Bool
  deriving Repr, DecidableEq

namespace RohcProfiles

/-- "Bits 8 is spare and shall be set to 0." -/
@[req "REQ-24501-9.11.4.24-003"]
def toByte (p : RohcProfiles) : UInt8 :=
  octet (64 * bn p.p0x0104 + 32 * bn p.p0x0103 + 16 * bn p.p0x0102 + 8 * bn p.p0x0006
    + 4 * bn p.p0x0004 + 2 * bn p.p0x0003 + bn p.p0x0002)

def ofByte (b : UInt8) : RohcProfiles :=
  ⟨flag b 0, flag b 1, flag b 2, flag b 3, flag b 4, flag b 5, flag b 6⟩

theorem ofByte_toByte (p : RohcProfiles) : ofByte p.toByte = p := by
  obtain ⟨a, b, c, d, e, f, g⟩ := p
  have := bn_le a; have := bn_le b; have := bn_le c; have := bn_le d; have := bn_le e
  have := bn_le f; have := bn_le g
  simp only [toByte, ofByte, flag_octet_iff, RohcProfiles.mk.injEq]
  omega

/-- The supported profiles as ROHC profile identifiers: "The No Compression profile 0x0000 shall
always be supported. When all the bits are set to 0, this indicates that only the No Compression
profile 0x0000 is supported." -/
@[req "REQ-24501-9.11.4.24-001" "REQ-24501-9.11.4.24-002"]
def supported (p : RohcProfiles) : List Nat :=
  [0x0000] ++ (if p.p0x0002 then [0x0002] else []) ++ (if p.p0x0003 then [0x0003] else []) ++
    (if p.p0x0004 then [0x0004] else []) ++ (if p.p0x0006 then [0x0006] else []) ++
    (if p.p0x0102 then [0x0102] else []) ++ (if p.p0x0103 then [0x0103] else []) ++
    (if p.p0x0104 then [0x0104] else [])

end RohcProfiles

/-- The IP header compression configuration. `additional` is the optional additional IP header
compression context setup parameters type (octet 6) with the container (octets 7 to n, at most
251 octets; "if the container is included, then the type shall be included"). -/
structure IpHeaderCompressionConfig where
  profiles : RohcProfiles
  maxCid : Nat
  additional : Option (UInt8 × Bytes)
  deriving Repr, DecidableEq

namespace IpHeaderCompressionConfig

/-- MAX_CID is in the range 1 to 16383 and the container has at most 251 octets. -/
def wf (c : IpHeaderCompressionConfig) : Prop :=
  1 ≤ c.maxCid ∧ c.maxCid ≤ 16383 ∧
  (match c.additional with | none => True | some (_, k) => k.length ≤ 251)

def encode (c : IpHeaderCompressionConfig) : Bytes :=
  c.profiles.toByte :: (be16 c.maxCid ++
    match c.additional with
    | none => []
    | some (t, k) => t :: k)

def decode : Bytes → Option IpHeaderCompressionConfig
  | b3 :: c1 :: c2 :: rest =>
    match rest with
    | [] => some ⟨RohcProfiles.ofByte b3, beDecode [c1, c2], none⟩
    | t :: k =>
      if k.length ≤ 251 then some ⟨RohcProfiles.ofByte b3, beDecode [c1, c2], some (t, k)⟩
      else none
  | _ => none

theorem decode_encode (c : IpHeaderCompressionConfig) (h : c.wf) : decode (encode c) = some c := by
  obtain ⟨p, m, a⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have hm : beDecode [octet (m / 256 % 256), octet (m % 256)] = m := by
    simp only [beDecode_two, toNat_octet_mod]; omega
  rcases a with _ | ⟨t, k⟩
  · simp [encode, decode, be16_eq, hm, RohcProfiles.ofByte_toByte]
  · simp only [] at h3
    simp [encode, decode, be16_eq, hm, RohcProfiles.ofByte_toByte, h3]

end IpHeaderCompressionConfig

-- ROHC profiles 0x0002 and 0x0006 (bits 1 and 4), MAX_CID 15, no additional parameters.
#guard IpHeaderCompressionConfig.encode
    ⟨⟨true, false, false, true, false, false, false⟩, 15, none⟩ = [0x09, 0x00, 0x0F]
#guard IpHeaderCompressionConfig.decode [0x09, 0x00, 0x0F] =
  some ⟨⟨true, false, false, true, false, false, false⟩, 15, none⟩
-- Additional parameters of type 0x0006 (TCP/IP, code 4) with a two-octet container.
#guard (IpHeaderCompressionConfig.decode [0x00, 0x00, 0x01, 0x04, 0xAA, 0xBB]).isSome
#guard (RohcProfiles.supported ⟨false, false, false, false, false, false, false⟩) = [0]

/-! ## DS-TT Ethernet port MAC address (9.11.4.25), six octets -/

/-- The MAC address as the six octets of octets 3 to 8 (the first octet of the address in
octet 3, its least significant bit in bit 1). -/
structure DsTtMacAddress where
  mac : Bytes
  deriving Repr, DecidableEq

namespace DsTtMacAddress

def wf (m : DsTtMacAddress) : Prop := m.mac.length = 6
def encode (m : DsTtMacAddress) : Bytes := m.mac
def decode (b : Bytes) : Option DsTtMacAddress := if b.length = 6 then some ⟨b⟩ else none

theorem decode_encode (m : DsTtMacAddress) (h : m.wf) : decode (encode m) = some m := by
  simp_all [decode, encode, wf]

end DsTtMacAddress

#guard DsTtMacAddress.decode [0x00, 0x1B, 0x44, 0x11, 0x3A, 0xB7] =
  some ⟨[0x00, 0x1B, 0x44, 0x11, 0x3A, 0xB7]⟩

/-! ## UE-DS-TT residence time (9.11.4.26), eight octets -/

/-- The residence time as the eight octets of the IEEE Std 1588-2019 correctionField, in
octets 3 to 10. -/
structure ResidenceTime where
  field : Bytes
  deriving Repr, DecidableEq

namespace ResidenceTime

def wf (r : ResidenceTime) : Prop := r.field.length = 8

/-- "If the UE-DS-TT residence time is too big to be represented, all bits of octets 3 to 10
shall be coded as '1' except the MSB bit of octet 10." -/
@[req "REQ-24501-9.11.4.26-001"]
def tooBig : ResidenceTime := ⟨[0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]⟩

def encode (r : ResidenceTime) : Bytes := r.field
def decode (b : Bytes) : Option ResidenceTime := if b.length = 8 then some ⟨b⟩ else none

theorem decode_encode (r : ResidenceTime) (h : r.wf) : decode (encode r) = some r := by
  simp_all [decode, encode, wf]

theorem tooBig_wf : tooBig.wf := rfl

end ResidenceTime

#guard ResidenceTime.decode ResidenceTime.tooBig.field = some ResidenceTime.tooBig

/-! ## Port management information container (9.11.4.27) -/

/-- A port management service message of TS 24.539 (opaque), 1 to 65535 octets. -/
structure PortManagementContainer where
  message : Bytes
  deriving Repr, DecidableEq

namespace PortManagementContainer

def wf (p : PortManagementContainer) : Prop := 1 ≤ p.message.length ∧ p.message.length < 65536
def encode (p : PortManagementContainer) : Bytes := p.message
def decode (b : Bytes) : Option PortManagementContainer :=
  if 1 ≤ b.length ∧ b.length < 65536 then some ⟨b⟩ else none

theorem decode_encode (p : PortManagementContainer) (h : p.wf) : decode (encode p) = some p := by
  simp_all [decode, encode, wf]

end PortManagementContainer

/-! ## Ethernet header compression configuration (9.11.4.28), one octet -/

/-- Length of the CID field (octet 3, bits 2 and 1). -/
inductive EhcCidLength where
  | notUsed | bits7 | bits15
  deriving Repr, DecidableEq

namespace EhcCidLength

def toBits : EhcCidLength → Nat
  | notUsed => 0 | bits7 => 1 | bits15 => 2

/-- "All other values shall be interpreted as '7 bits'." -/
@[req "REQ-24501-9.11.4.28-001"]
def ofBits : Nat → EhcCidLength
  | 0 => notUsed | 1 => bits7 | 2 => bits15 | _ => bits7

theorem ofBits_toBits (c : EhcCidLength) : ofBits c.toBits = c := by cases c <;> rfl

end EhcCidLength

/-- The Ethernet header compression configuration. -/
structure EthernetHeaderCompressionConfig where
  cidLength : EhcCidLength
  deriving Repr, DecidableEq

namespace EthernetHeaderCompressionConfig

/-- "Bits 3 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.28-002"]
def encode (e : EthernetHeaderCompressionConfig) : Bytes := [octet e.cidLength.toBits]

def decode : Bytes → Option EthernetHeaderCompressionConfig
  | [b] => some ⟨EhcCidLength.ofBits (fld b 0 2)⟩
  | _ => none

theorem decode_encode (e : EthernetHeaderCompressionConfig) : decode (encode e) = some e := by
  obtain ⟨c⟩ := e
  have : c.toBits < 4 := by cases c <;> decide
  simp only [encode, decode, fld_octet]
  rw [show c.toBits % 256 / 2 ^ 0 % 2 ^ 2 = c.toBits by simp; omega, EhcCidLength.ofBits_toBits]

end EthernetHeaderCompressionConfig

#guard EthernetHeaderCompressionConfig.decode [0x03] = some ⟨.bits7⟩
#guard EthernetHeaderCompressionConfig.encode ⟨.bits15⟩ = [0x02]

end FiveGLean.TS24501.IE.Sm
