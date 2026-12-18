/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clauses 9.11.4.1 to 9.11.4.11: typed 5GSM information elements

Value parts only (no IEI, no length indicator; half octet for type 1 IEs):

* 9.11.4.1 5GSM capability
* 9.11.4.2 5GSM cause
* 9.11.4.3 Always-on PDU session indication
* 9.11.4.4 Always-on PDU session requested
* 9.11.4.5 Allowed SSC mode
* 9.11.4.6 Extended protocol configuration options (opaque, defined in TS 24.008)
* 9.11.4.7 Integrity protection maximum data rate
* 9.11.4.9 Maximum number of supported packet filters
* 9.11.4.10 PDU address
* 9.11.4.11 PDU session type

Clauses 9.11.4.8 and 9.11.4.12 are in `SmB`.
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## 5GSM capability (9.11.4.1), type 4, value part of 1 to 13 octets -/

/-- Octet 4 of the 5GSM capability. `atsssLl` are bits 5 and 4, the other fields are single bits. -/
structure Cap4 where
  mpquicIp : Bool
  mpquicUdp : Bool
  mptcp : Bool
  atsssLl : Fin 4
  rtpmmii : Bool
  sdnaepc : Bool
  apmqf : Bool
  deriving Repr, DecidableEq

/-- Octet 5 of the 5GSM capability. -/
structure Cap5 where
  e8pcpdei : Bool
  mpquicE : Bool
  deriving Repr, DecidableEq

/-- The 5GSM capability. Octet 3 is mandatory; octet 4, then octet 5, then `spare` octets
(6 to 15, at most 10) follow only if the preceding octet is included, hence the nesting.
`atsssSt` are bits 7 to 4 of octet 3 (supported ATSSS steering functionalities and modes). -/
structure Capability5GSM where
  tpmic : Bool
  atsssSt : Fin 16
  eptS1 : Bool
  mh6Pdu : Bool
  rqos : Bool
  ext : Option (Cap4 × Option (Cap5 × Nat))
  deriving Repr, DecidableEq

namespace Capability5GSM

def Cap4.pack (o : Cap4) : UInt8 :=
  octet (128 * bn o.mpquicIp + 64 * bn o.mpquicUdp + 32 * bn o.mptcp + 8 * o.atsssLl.val
    + 4 * bn o.rtpmmii + 2 * bn o.sdnaepc + bn o.apmqf)

def Cap4.unpack (b : UInt8) : Cap4 :=
  ⟨flag b 7, flag b 6, flag b 5, ⟨fld b 3 2, by simp [fld]; omega⟩, flag b 2, flag b 1, flag b 0⟩

/-- Spare bits 8 to 3 of octet 5 are coded as zero. -/
def Cap5.pack (o : Cap5) : UInt8 := octet (2 * bn o.e8pcpdei + bn o.mpquicE)

def Cap5.unpack (b : UInt8) : Cap5 := ⟨flag b 1, flag b 0⟩

/-- Octet 3. -/
def pack3 (c : Capability5GSM) : UInt8 :=
  octet (128 * bn c.tpmic + 8 * c.atsssSt.val + 4 * bn c.eptS1 + 2 * bn c.mh6Pdu + bn c.rqos)

/-- The number of spare octets (6 to 15) is limited to 10. -/
def wf (c : Capability5GSM) : Prop :=
  match c.ext with
  | some (_, some (_, n)) => n ≤ 10
  | _ => True

/-- "All other bits in octet 5 and bits in octets 6 to 15 are spare and shall be coded as zero,
if the respective octet is included in the information element." -/
@[req "REQ-24501-9.11.4.1-001"]
def encode (c : Capability5GSM) : Bytes :=
  pack3 c ::
    match c.ext with
    | none => []
    | some (o4, none) => [Cap4.pack o4]
    | some (o4, some (o5, n)) => Cap4.pack o4 :: Cap5.pack o5 :: List.replicate n 0

/-- Spare bits and octets are ignored; the number of octets 6 and above is kept. -/
def decode : Bytes → Option Capability5GSM
  | [] => none
  | b3 :: rest =>
    let mk (e : Option (Cap4 × Option (Cap5 × Nat))) : Capability5GSM :=
      ⟨flag b3 7, ⟨fld b3 3 4, by simp [fld]; omega⟩, flag b3 2, flag b3 1, flag b3 0, e⟩
    match rest with
    | [] => some (mk none)
    | [b4] => some (mk (some (Cap4.unpack b4, none)))
    | b4 :: b5 :: tail =>
      if tail.length ≤ 10 then some (mk (some (Cap4.unpack b4, some (Cap5.unpack b5, tail.length))))
      else none

theorem decode_encode (c : Capability5GSM) (h : c.wf) : decode (encode c) = some c := by
  obtain ⟨a, ⟨s, hs⟩, e, m, r, ext⟩ := c
  have := bn_le a; have := bn_le e; have := bn_le m; have := bn_le r
  have h3 : (flag (pack3 ⟨a, ⟨s, hs⟩, e, m, r, ext⟩) 7 = a) ∧
      fld (pack3 ⟨a, ⟨s, hs⟩, e, m, r, ext⟩) 3 4 = s ∧
      flag (pack3 ⟨a, ⟨s, hs⟩, e, m, r, ext⟩) 2 = e ∧
      flag (pack3 ⟨a, ⟨s, hs⟩, e, m, r, ext⟩) 1 = m ∧
      flag (pack3 ⟨a, ⟨s, hs⟩, e, m, r, ext⟩) 0 = r := by
    simp only [pack3, flag_octet_iff, fld_octet]
    omega
  obtain ⟨h7, h3', h2, h1, h0⟩ := h3
  have hc4 : ∀ o : Cap4, Cap4.unpack (Cap4.pack o) = o := by
    intro o
    obtain ⟨a, b, c, ⟨s, hs⟩, e, f, g⟩ := o
    have := bn_le a; have := bn_le b; have := bn_le c; have := bn_le e; have := bn_le f
    have := bn_le g
    simp only [Cap4.pack, Cap4.unpack, flag_octet_iff, fld_octet, Cap4.mk.injEq, Fin.mk.injEq]
    omega
  have hc5 : ∀ o : Cap5, Cap5.unpack (Cap5.pack o) = o := by
    intro o
    obtain ⟨a, c⟩ := o
    have := bn_le a; have := bn_le c
    simp only [Cap5.pack, Cap5.unpack, flag_octet_iff, Cap5.mk.injEq]
    omega
  rcases ext with _ | ⟨o4, _ | ⟨o5, n⟩⟩
  · simp [encode, decode, h7, h3', h2, h1, h0]
  · simp [encode, decode, h7, h3', h2, h1, h0, hc4]
  · simp only [wf] at h
    simp [encode, decode, h7, h3', h2, h1, h0, hc4, hc5, h]

end Capability5GSM

-- TPMIC and ATSSS-ST in octet 3 bit 8 and bits 7 to 4: the example sets RQoS and MH6-PDU.
#guard Capability5GSM.encode ⟨false, 0, false, true, true, none⟩ = [0x03]
-- ATSSS-ST = 0010 (MPTCP and ATSSS-LL active-standby), RQoS: octet 3 = 0001 0001.
#guard Capability5GSM.encode ⟨false, 2, false, false, true, none⟩ = [0x11]
-- octet 4: MPQUIC-IP (bit 8), ATSSS-LL = 10 (bits 5, 4), APMQF (bit 1); octet 5: MPQUIC-E.
#guard Capability5GSM.encode
    ⟨true, 1, false, false, true, some (⟨true, false, false, 2, false, false, true⟩,
      some (⟨false, true⟩, 1))⟩ = [0x89, 0x91, 0x01, 0x00]
#guard Capability5GSM.decode [0x89, 0x91, 0x01, 0x00] =
  some ⟨true, 1, false, false, true, some (⟨true, false, false, 2, false, false, true⟩,
      some (⟨false, true⟩, 1))⟩

/-! ## 5GSM cause (9.11.4.2), one octet -/

/-- A 5GSM cause value (octet 2). -/
structure Cause5GSM where
  value : UInt8
  deriving Repr, DecidableEq

namespace Cause5GSM

/-- The values of table 9.11.4.2.1, from "Operator determined barring" (8) to
"Protocol error, unspecified" (111). -/
def defined : List Nat :=
  [8, 26, 27, 28, 29, 31, 32, 33, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 50, 51, 54, 57,
    58, 59, 61, 67, 68, 69, 70, 81, 82, 83, 84, 85, 86, 87, 95, 96, 97, 98, 99, 100, 101, 111]

/-- "Request rejected, unspecified" (0001 1111). -/
def requestRejectedUnspecified : Cause5GSM := ⟨31⟩
/-- "Protocol error, unspecified" (0110 1111). -/
def protocolErrorUnspecified : Cause5GSM := ⟨111⟩

/-- "Any other value received by the UE shall be treated as 0001 1111,
'Request rejected, unspecified'." -/
@[req "REQ-24501-9.11.4.2-001"]
def normalizeAtUe (c : Cause5GSM) : Cause5GSM :=
  if c.value.toNat ∈ defined then c else requestRejectedUnspecified

/-- "Any other value received by the network shall be treated as 0110 1111,
'protocol error, unspecified'." -/
@[req "REQ-24501-9.11.4.2-002"]
def normalizeAtNetwork (c : Cause5GSM) : Cause5GSM :=
  if c.value.toNat ∈ defined then c else protocolErrorUnspecified

def encode (c : Cause5GSM) : Bytes := [c.value]

def decode : Bytes → Option Cause5GSM
  | [b] => some ⟨b⟩
  | _ => none

theorem decode_encode (c : Cause5GSM) : decode (encode c) = some c := rfl

theorem normalizeAtUe_idem (c : Cause5GSM) : c.normalizeAtUe.normalizeAtUe = c.normalizeAtUe := by
  unfold normalizeAtUe
  split
  · rename_i h; simp [normalizeAtUe, h]
  · decide

theorem normalizeAtNetwork_idem (c : Cause5GSM) :
    c.normalizeAtNetwork.normalizeAtNetwork = c.normalizeAtNetwork := by
  unfold normalizeAtNetwork
  split
  · rename_i h; simp [normalizeAtNetwork, h]
  · decide

end Cause5GSM

#guard Cause5GSM.encode ⟨0b00011010⟩ = [26]  -- "Insufficient resources"
#guard (Cause5GSM.normalizeAtUe ⟨0⟩).value = 0b00011111
#guard (Cause5GSM.normalizeAtNetwork ⟨0⟩).value = 0b01101111
#guard (Cause5GSM.normalizeAtUe ⟨0b00011010⟩).value = 26

/-! ## Always-on PDU session indication (9.11.4.3), half octet -/

/-- APSI (bit 1): `true` for "Always-on PDU session required". -/
structure AlwaysOnIndication where
  required : Bool
  deriving Repr, DecidableEq

namespace AlwaysOnIndication

/-- "Bits 2, 3 and 4 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.3-001"]
def toNibble (a : AlwaysOnIndication) : Fin 16 := ⟨bn a.required, by have := bn_le a.required; omega⟩

def ofNibble (n : Fin 16) : AlwaysOnIndication := ⟨n.val % 2 == 1⟩

theorem ofNibble_toNibble (a : AlwaysOnIndication) : ofNibble a.toNibble = a := by
  obtain ⟨r⟩ := a; cases r <;> rfl

end AlwaysOnIndication

#guard (AlwaysOnIndication.toNibble ⟨true⟩).val = 1

/-! ## Always-on PDU session requested (9.11.4.4), half octet -/

/-- APSR (bit 1): `true` for "Always-on PDU session requested". -/
structure AlwaysOnRequested where
  requested : Bool
  deriving Repr, DecidableEq

namespace AlwaysOnRequested

/-- "Bits 2, 3 and 4 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.4-001"]
def toNibble (a : AlwaysOnRequested) : Fin 16 := ⟨bn a.requested, by have := bn_le a.requested; omega⟩

def ofNibble (n : Fin 16) : AlwaysOnRequested := ⟨n.val % 2 == 1⟩

theorem ofNibble_toNibble (a : AlwaysOnRequested) : ofNibble a.toNibble = a := by
  obtain ⟨r⟩ := a; cases r <;> rfl

end AlwaysOnRequested

#guard (AlwaysOnRequested.toNibble ⟨false⟩).val = 0

/-! ## Allowed SSC mode (9.11.4.5), half octet -/

/-- SSC1 (bit 1), SSC2 (bit 2), SSC3 (bit 3): the SSC mode is allowed. -/
structure AllowedSscMode where
  ssc1 : Bool
  ssc2 : Bool
  ssc3 : Bool
  deriving Repr, DecidableEq

namespace AllowedSscMode

/-- "Bit 4 is spare and shall be encoded as zero." -/
@[req "REQ-24501-9.11.4.5-001"]
def toNibble (a : AllowedSscMode) : Fin 16 :=
  ⟨4 * bn a.ssc3 + 2 * bn a.ssc2 + bn a.ssc1, by
    have := bn_le a.ssc1; have := bn_le a.ssc2; have := bn_le a.ssc3; omega⟩

def ofNibble (n : Fin 16) : AllowedSscMode := ⟨n.val % 2 == 1, n.val / 2 % 2 == 1, n.val / 4 % 2 == 1⟩

theorem ofNibble_toNibble (a : AllowedSscMode) : ofNibble a.toNibble = a := by
  obtain ⟨x, y, z⟩ := a; cases x <;> cases y <;> cases z <;> rfl

end AllowedSscMode

-- SSC modes 1 and 3 allowed: bits 1 and 3 set.
#guard (AllowedSscMode.toNibble ⟨true, false, true⟩).val = 5

/-! ## Extended protocol configuration options (9.11.4.6) -/

/-- The clause only refers to clause 10.5.6.3A of TS 24.008: the value part is opaque here and
carried as octets (the codec of that clause belongs to the TS 24.008 formalization). -/
structure ExtendedProtocolConfigurationOptions where
  contents : Bytes
  deriving Repr, DecidableEq

namespace ExtendedProtocolConfigurationOptions

def encode (e : ExtendedProtocolConfigurationOptions) : Bytes := e.contents
def decode (b : Bytes) : Option ExtendedProtocolConfigurationOptions := some ⟨b⟩

theorem decode_encode (e : ExtendedProtocolConfigurationOptions) : decode (encode e) = some e := rfl

end ExtendedProtocolConfigurationOptions

/-! ## Integrity protection maximum data rate (9.11.4.7), two octets -/

/-- Maximum data rate per UE for user-plane integrity protection (one direction). -/
inductive IpRate where
  | kbps64
  | null
  | full
  deriving Repr, DecidableEq

namespace IpRate

/-- "All other values are spare and shall not be used by a UE compliant to the present version
of this specification": only the three defined values are produced. -/
@[req "REQ-24501-9.11.4.7-001" "REQ-24501-9.11.4.7-003"]
def toByte : IpRate → UInt8
  | kbps64 => 0
  | null => 1
  | full => 255

/-- "If received they shall be interpreted as '64 kbps'." -/
@[req "REQ-24501-9.11.4.7-002" "REQ-24501-9.11.4.7-004"]
def ofByte (b : UInt8) : IpRate :=
  if b = 1 then null else if b = 255 then full else kbps64

theorem ofByte_toByte (r : IpRate) : ofByte r.toByte = r := by cases r <;> decide

theorem ofByte_spare (b : UInt8) (h1 : b ≠ 1) (h2 : b ≠ 255) : ofByte b = kbps64 := by
  simp [ofByte, h1, h2]

end IpRate

/-- Uplink (octet 2) and downlink (octet 3) maximum data rates. -/
structure IntegrityProtectionMaxDataRate where
  uplink : IpRate
  downlink : IpRate
  deriving Repr, DecidableEq

namespace IntegrityProtectionMaxDataRate

def encode (r : IntegrityProtectionMaxDataRate) : Bytes := [r.uplink.toByte, r.downlink.toByte]

def decode : Bytes → Option IntegrityProtectionMaxDataRate
  | [u, d] => some ⟨IpRate.ofByte u, IpRate.ofByte d⟩
  | _ => none

theorem decode_encode (r : IntegrityProtectionMaxDataRate) : decode (encode r) = some r := by
  obtain ⟨u, d⟩ := r
  simp [encode, decode, IpRate.ofByte_toByte]

end IntegrityProtectionMaxDataRate

-- A UE supporting N3 data transfer and standalone NR uses the full data rate (NOTE 2).
#guard IntegrityProtectionMaxDataRate.encode ⟨.full, .full⟩ = [0xFF, 0xFF]
#guard IntegrityProtectionMaxDataRate.decode [0x00, 0x05] = some ⟨.kbps64, .kbps64⟩

/-! ## Maximum number of supported packet filters (9.11.4.9), two octets -/

/-- The number of supported packet filters (11 bits). -/
structure MaxPacketFilters where
  count : Nat
  deriving Repr, DecidableEq

namespace MaxPacketFilters

/-- "The number of supported packet filters shall be in the range of 17 to 1024." -/
@[req "REQ-24501-9.11.4.9-002"]
def wf (m : MaxPacketFilters) : Prop := 17 ≤ m.count ∧ m.count ≤ 1024

/-- Bit 8 of the first octet is the most significant bit, bit 6 of the second octet the least
significant; "bit 5 to bit 1 of the second octet are spare bits and shall be coded as zero". -/
@[req "REQ-24501-9.11.4.9-001"]
def encode (m : MaxPacketFilters) : Bytes := [octet (m.count / 8), octet (m.count % 8 * 32)]

def decode : Bytes → Option MaxPacketFilters
  | [a, b] => some ⟨a.toNat * 8 + b.toNat / 32⟩
  | _ => none

theorem decode_encode (m : MaxPacketFilters) (h : m.wf) : decode (encode m) = some m := by
  obtain ⟨n⟩ := m
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  simp only [encode, decode, toNat_octet_mod]
  have : n / 8 % 256 = n / 8 := by omega
  rw [this]
  have : n % 8 * 32 % 256 / 32 = n % 8 := by omega
  rw [this]
  congr 2
  omega

end MaxPacketFilters

-- 1024 filters: 100 0000 0000 in bits 8 to 6 of octet 2 and all of octet 2... = 0x80 0x00.
#guard MaxPacketFilters.encode ⟨1024⟩ = [0x80, 0x00]
#guard MaxPacketFilters.encode ⟨17⟩ = [0x02, 0x20]
#guard MaxPacketFilters.decode [0x02, 0x20] = some ⟨17⟩

/-! ## PDU address (9.11.4.10), value part of 5 to 29 octets -/

/-- PDU address information (octets 4 to 15): an IPv4 address (4 octets), an interface
identifier of the IPv6 link local address (8 octets), or both (identifier, then address). -/
inductive PduAddressInfo where
  | ipv4 (addr : Bytes)
  | ipv6 (iid : Bytes)
  | ipv4v6 (iid addr : Bytes)
  deriving Repr, DecidableEq

/-- The PDU address IE. `smfLinkLocal` is SMF's IPv6 link local address (16 octets), present iff
the SI6LLA bit is 1. -/
structure PduAddress where
  info : PduAddressInfo
  smfLinkLocal : Option Bytes
  deriving Repr, DecidableEq

namespace PduAddress

/-- The field lengths of table 9.11.4.10.1. -/
def wf (p : PduAddress) : Prop :=
  (match p.info with
   | .ipv4 a => a.length = 4
   | .ipv6 i => i.length = 8
   | .ipv4v6 i a => i.length = 8 ∧ a.length = 4) ∧
  (match p.smfLinkLocal with
   | none => True
   | some l => l.length = 16)

/-- PDU session type value of octet 3, bits 1 to 3. -/
def typeBits : PduAddressInfo → Nat
  | .ipv4 _ => 1
  | .ipv6 _ => 2
  | .ipv4v6 _ _ => 3

def infoBytes : PduAddressInfo → Bytes
  | .ipv4 a => a
  | .ipv6 i => i
  | .ipv4v6 i a => i ++ a

/-- Octet 3: SI6LLA in bit 4, the PDU session type value in bits 3 to 1, bits 8 to 5 zero. -/
def octet3 (si : Bool) (t : Nat) : UInt8 := octet (8 * bn si + t)

theorem flag_octet3 (si : Bool) (t : Nat) (ht : t < 8) : flag (octet3 si t) 3 = si := by
  have := bn_le si
  rw [octet3, flag_octet_iff]; omega

theorem fld_octet3 (si : Bool) (t : Nat) (ht : t < 8) : fld (octet3 si t) 0 3 = t := by
  have := bn_le si
  rw [octet3, fld_octet]; omega

/-- "Bits 5 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.10-001"]
def encode (p : PduAddress) : Bytes :=
  octet3 p.smfLinkLocal.isSome (typeBits p.info) :: (infoBytes p.info ++ p.smfLinkLocal.getD [])

/-- Reserved PDU session type values (0, 4 to 7) are rejected. -/
def decode : Bytes → Option PduAddress
  | [] => none
  | b3 :: rest =>
    let ll (r : Bytes) : Option (Option Bytes) :=
      if flag b3 3 then
        (if r.length = 16 then some (some r) else none)
      else (if r = [] then some none else none)
    match fld b3 0 3 with
    | 1 => do
      let (a, r) ← split? 4 rest
      let l ← ll r
      some ⟨.ipv4 a, l⟩
    | 2 => do
      let (i, r) ← split? 8 rest
      let l ← ll r
      some ⟨.ipv6 i, l⟩
    | 3 => do
      let (i, r) ← split? 8 rest
      let (a, r) ← split? 4 r
      let l ← ll r
      some ⟨.ipv4v6 i a, l⟩
    | _ => none

theorem decode_encode (p : PduAddress) (h : p.wf) : decode (encode p) = some p := by
  obtain ⟨info, l⟩ := p
  simp only [wf] at h
  obtain ⟨h1, h2⟩ := h
  rcases l with _ | l'
  · cases info with
    | ipv4 a =>
      have h1 : a.length = 4 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes, split?_self _ _ h1]
    | ipv6 i =>
      have h1 : i.length = 8 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes, split?_self _ _ h1]
    | ipv4v6 i a =>
      have h1 : i.length = 8 ∧ a.length = 4 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes,
        split?_append' _ _ _ h1.1, split?_self _ _ h1.2]
  · have h2 : l'.length = 16 := h2
    cases info with
    | ipv4 a =>
      have h1 : a.length = 4 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes,
        split?_append' _ _ _ h1, h2]
    | ipv6 i =>
      have h1 : i.length = 8 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes,
        split?_append' _ _ _ h1, h2]
    | ipv4v6 i a =>
      have h1 : i.length = 8 ∧ a.length = 4 := h1
      simp [encode, decode, flag_octet3, fld_octet3, typeBits, infoBytes,
        split?_append' _ _ _ h1.1, split?_append' _ _ _ h1.2, h2]

end PduAddress

/-! ## PDU session type (9.11.4.11), half octet -/

/-- PDU session type value, bits 1 to 3. -/
inductive PduSessionType where
  | ipv4 | ipv6 | ipv4v6 | unstructured | ethernet | reserved
  deriving Repr, DecidableEq

namespace PduSessionType

def toBits : PduSessionType → Nat
  | ipv4 => 1 | ipv6 => 2 | ipv4v6 => 3 | unstructured => 4 | ethernet => 5 | reserved => 7

/-- "All other values are unused and shall be interpreted as 'IPv4v6', if received by the UE or
the network." The value 7 is "reserved" and is kept as such. -/
@[req "REQ-24501-9.11.4.11-001"]
def ofBits (n : Nat) : PduSessionType :=
  match n % 8 with
  | 1 => ipv4 | 2 => ipv6 | 3 => ipv4v6 | 4 => unstructured | 5 => ethernet | 7 => reserved
  | _ => ipv4v6

theorem ofBits_toBits (t : PduSessionType) : ofBits t.toBits = t := by cases t <;> rfl

/-- The half octet: bit 4 is spare (zero). -/
def toNibble (t : PduSessionType) : Fin 16 := ⟨t.toBits, by cases t <;> decide⟩

def ofNibble (n : Fin 16) : PduSessionType := ofBits n.val

theorem ofNibble_toNibble (t : PduSessionType) : ofNibble t.toNibble = t := ofBits_toBits t

end PduSessionType

#guard (PduSessionType.toNibble .ethernet).val = 5
#guard PduSessionType.ofNibble 6 = .ipv4v6
#guard PduSessionType.ofNibble 0 = .ipv4v6

-- PDU address (9.11.4.10): IPv4 10.0.0.1, then IPv4v6 with interface identifier and address.
#guard PduAddress.encode ⟨.ipv4 [10, 0, 0, 1], none⟩ = [0x01, 10, 0, 0, 1]
#guard PduAddress.decode [0x01, 10, 0, 0, 1] = some ⟨.ipv4 [10, 0, 0, 1], none⟩
#guard PduAddress.encode ⟨.ipv4v6 [1, 2, 3, 4, 5, 6, 7, 8] [10, 0, 0, 1], none⟩ =
  [0x03, 1, 2, 3, 4, 5, 6, 7, 8, 10, 0, 0, 1]
#guard PduAddress.decode [0x05, 10, 0, 0, 1] = none

end FiveGLean.TS24501.IE.Sm
