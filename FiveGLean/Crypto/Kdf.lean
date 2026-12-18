/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Sha256

/-!
# Key derivation function of TS 33.220 Annex B and the 5G key derivations of
# TS 33.501 Annex A

`kdf key fc params` computes `HMAC-SHA-256 (Key, S)` with
`S = FC || P0 || L0 || P1 || L1 || ...` where `Li` is the two-octet big-endian
length of `Pi` (TS 33.220 clauses B.2.0 and B.2.1). Each key derivation of
TS 33.501 Annex A is a function fixing FC, the parameters and the truncation.

Requirement links are at clause granularity: each clause of Annex A describes
exactly one derivation, which the corresponding function formalizes as a whole.

Test vectors: neither TS 33.220 nor TS 33.501 publishes numeric examples for
these functions, so `KdfTests` checks them against values computed by an
independent implementation (Python `hmac`/`hashlib`) of the same input
strings.
-/

namespace FiveGLean.Crypto.Kdf

open FiveGLean.Crypto

/-- Two-octet big-endian encoding of a length (TS 33.220 B.2.1.1). -/
def len16 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-- Big-endian octet string of exactly `w` bytes encoding `n` (TS 33.220 B.2.1.3,
used for NAS COUNT, SN counter, PCI, ARFCN, ...). -/
def natBE (w n : Nat) : List UInt8 :=
  (List.range w).map fun i => UInt8.ofNat (n / 256 ^ (w - 1 - i) % 256)

/-- UTF-8 octets of a character string such as a serving network name
(TS 33.220 B.2.1.2). The NFKC normalization step is not modelled; callers pass
already-normalized text (see `ambiguities.md`). -/
def utf8 (s : String) : List UInt8 := s.toUTF8.toList

/-- Access type distinguisher (Table A.9-1); reserved values are unrepresentable. -/
inductive AccessType | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

def AccessType.code : AccessType → UInt8 | .threeGpp => 0x01 | .nonThreeGpp => 0x02

/-- Usage type distinguisher (Table A.22-1). -/
inductive UsageType | ipsec | tnap | tnapFtRefresh
  deriving DecidableEq, Repr

def UsageType.code : UsageType → UInt8 | .ipsec => 0x01 | .tnap => 0x02 | .tnapFtRefresh => 0x03

/-- The two cases of K_AMF' derivation (A.13): handover uses DIRECTION 0x01 and the
downlink NAS COUNT, idle mode mobility uses DIRECTION 0x00 and the uplink NAS COUNT. -/
inductive Mobility | handover (dlCount : UInt32) | idle (ulCount : UInt32)
  deriving DecidableEq, Repr

/-- The input string `S = FC || P0 || L0 || ... || Pn || Ln` (clause B.2.0). -/
def inputString (fc : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  fc ++ ps.flatMap fun p => p ++ len16 p.length


/-- Generic KDF: `HMAC-SHA-256 (Key, S)`; the derived key has 32 bytes. -/
@[req "REQ-33220-B.2.0-001" "REQ-33220-B.2.0-002" "REQ-33220-B.2.0-003" "REQ-33220-B.2.0-004" "REQ-33220-B.2.0-005" "REQ-33220-B.2.1.1-001" "REQ-33220-B.2.1.2-001" "REQ-33220-B.2.1.3-001" "REQ-33220-B.2.1.3-002" "REQ-33220-B.2.1.3-003" "REQ-33220-B.2.1.3-004" "REQ-33220-B.2.1.3-005" "REQ-33220-B.2.2-001"]
def kdf (key : List UInt8) (fc : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  hmacSha256 key (inputString fc ps)

/-- The `n` least significant bytes (rightmost) of a byte string. -/
def lsb (n : Nat) (bs : List UInt8) : List UInt8 := bs.drop (bs.length - n)

theorem inputString_length (fc : List UInt8) (ps : List (List UInt8)) :
    (inputString fc ps).length = fc.length + (ps.map fun p => p.length + 2).sum := by
  unfold inputString
  rw [List.length_append]
  congr 1
  induction ps with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, len16]; omega

/-- K_AUSF from CK, IK, SNN and SQN xor AK (A.2), 5G AKA. -/
@[req "REQ-33501-A.2-001" "REQ-33501-A.2-002" "REQ-33501-A.2-003" "REQ-33501-A.2-004" "REQ-33501-A.2-005" "REQ-33501-A.2-006" "REQ-33501-A.2-007" "REQ-33501-A.2-008" "REQ-33501-A.2-009"]
def kausf (ck ik snn sqnXorAk : List UInt8) : List UInt8 :=
  kdf (ck ++ ik) [0x6A] [snn, sqnXorAk]

/-- RES*/XRES* (A.4): 128 least significant bits of the KDF output. -/
@[req "REQ-33501-A.4-001" "REQ-33501-A.4-002" "REQ-33501-A.4-003"]
def resStar (ck ik snn rand res : List UInt8) : List UInt8 :=
  lsb 16 (kdf (ck ++ ik) [0x6B] [snn, rand, res])

/-- HRES*/HXRES* (A.5): 128 least significant bits of SHA-256 (RAND || RES*). -/
@[req "REQ-33501-A.5-001" "REQ-33501-A.5-002" "REQ-33501-A.5-003" "REQ-33501-A.5-004"]
def hresStar (rand resStar : List UInt8) : List UInt8 :=
  lsb 16 (sha256 (rand ++ resStar))

/-- K_SEAF from K_AUSF and the serving network name (A.6). -/
@[req "REQ-33501-A.6-001" "REQ-33501-A.6-002" "REQ-33501-A.6-003" "REQ-33501-A.6-004" "REQ-33501-A.6-005" "REQ-33501-A.6-006"]
def kseaf (kausf snn : List UInt8) : List UInt8 :=
  kdf kausf [0x6C] [snn]

/-- K_AMF from K_SEAF, the SUPI string (IMSI or NAI, as bytes) and ABBA (A.7.0). -/
@[req "REQ-33501-A.7.0-001" "REQ-33501-A.7.0-002" "REQ-33501-A.7.0-003" "REQ-33501-A.7.0-004" "REQ-33501-A.7.0-005" "REQ-33501-A.7.0-006" "REQ-33501-A.7.0-007"]
def kamf (kseaf supi abba : List UInt8) : List UInt8 :=
  kdf kseaf [0x6D] [supi, abba]

/-- The only ABBA value defined so far, set by the SEAF (A.7.1). -/
@[req "REQ-33501-A.7.1-001" "REQ-33501-A.7.1-002" "REQ-33501-A.7.1-003"]
def abbaInitial : List UInt8 := [0x00, 0x00]

/-- Algorithm type distinguishers (Table A.8-1). -/
inductive AlgType | nasEnc | nasInt | rrcEnc | rrcInt | upEnc | upInt
  deriving DecidableEq, Repr

def AlgType.code : AlgType → UInt8
  | .nasEnc => 0x01 | .nasInt => 0x02 | .rrcEnc => 0x03
  | .rrcInt => 0x04 | .upEnc => 0x05 | .upInt => 0x06

/-- Algorithm key of `nBits` bits (n at most 256) from K_AMF or K_gNB/K_SN (A.8): the n least significant bits of the KDF output (`nBits` is a multiple of 8 here). -/
@[req "REQ-33501-A.8-001" "REQ-33501-A.8-002" "REQ-33501-A.8-003" "REQ-33501-A.8-004" "REQ-33501-A.8-005" "REQ-33501-A.8-006" "REQ-33501-A.8-007" "REQ-33501-A.8-008"]
def algKey (key : List UInt8) (t : AlgType) (algId : UInt8) (nBits : Nat) : List UInt8 :=
  lsb (nBits / 8) (kdf key [0x69] [[t.code], [algId &&& 0x0F]])

/-- K_gNB (and K_N3IWF, K_TNGF, ...) from K_AMF, uplink NAS COUNT and access type distinguisher (A.9). -/
@[req "REQ-33501-A.9-001" "REQ-33501-A.9-002" "REQ-33501-A.9-003" "REQ-33501-A.9-004" "REQ-33501-A.9-005" "REQ-33501-A.9-006"]
def kgnb (kamf : List UInt8) (nasCount : UInt32) (accessType : AccessType) : List UInt8 :=
  kdf kamf [0x6E] [natBE 4 nasCount.toNat, [accessType.code]]

/-- NH from K_AMF and the SYNC input (A.10). -/
@[req "REQ-33501-A.10-001" "REQ-33501-A.10-002" "REQ-33501-A.10-003"]
def nextHop (kamf sync : List UInt8) : List UInt8 :=
  kdf kamf [0x6F] [sync]

/-- K_NG-RAN* from K_gNB or NH, PCI (2 bytes) and ARFCN-DL (3 bytes) (A.11). -/
@[req "REQ-33501-A.11-001" "REQ-33501-A.11-002"]
def kngranStarNr (key pci arfcn : List UInt8) : List UInt8 :=
  kdf key [0x70] [pci, arfcn]

/-- K_NG-RAN* from K_gNB or NH, PCI and EARFCN-DL (A.12). -/
@[req "REQ-33501-A.12-001" "REQ-33501-A.12-002"]
def kngranStarEutra (key pci earfcn : List UInt8) : List UInt8 :=
  kdf key [0x71] [pci, earfcn]

/-- K_AMF' on mobility (A.13): direction 0x01 for handover, 0x00 for idle mode. -/
@[req "REQ-33501-A.13-001" "REQ-33501-A.13-002" "REQ-33501-A.13-003" "REQ-33501-A.13-004"]
def kamfPrime (kamf : List UInt8) (m : Mobility) : List UInt8 :=
  match m with
  | .handover c => kdf kamf [0x72] [[0x01], natBE 4 c.toNat]
  | .idle c => kdf kamf [0x72] [[0x00], natBE 4 c.toNat]

/-- K'_ASME from K_AMF at idle mode mobility 5G to EPS (A.14.1). -/
@[req "REQ-33501-A.14.1-001" "REQ-33501-A.14.1-002"]
def kasmeIdle (kamf ulCount : List UInt8) : List UInt8 :=
  kdf kamf [0x73] [ulCount]

/-- K'_ASME from K_AMF at handover 5G to EPS (A.14.2). -/
@[req "REQ-33501-A.14.2-001" "REQ-33501-A.14.2-002"]
def kasmeHo (kamf dlCount : List UInt8) : List UInt8 :=
  kdf kamf [0x74] [dlCount]

/-- K'_AMF from K_ASME at idle mode mobility EPS to 5G (A.15.1). -/
@[req "REQ-33501-A.15.1-001" "REQ-33501-A.15.1-002"]
def kamfFromKasmeIdle (kasme ulCount : List UInt8) : List UInt8 :=
  kdf kasme [0x75] [ulCount]

/-- K'_AMF from K_ASME at handover EPS to 5G (A.15.2). -/
@[req "REQ-33501-A.15.2-001" "REQ-33501-A.15.2-002"]
def kamfFromKasmeHo (kasme nh : List UInt8) : List UInt8 :=
  kdf kasme [0x76] [nh]

/-- K_SN from K_eNB or K_gNB and the SN counter (2 bytes) (A.16). -/
@[req "REQ-33501-A.16-001" "REQ-33501-A.16-002" "REQ-33501-A.16-003" "REQ-33501-A.16-004" "REQ-33501-A.16-005"]
def ksn (key snCounter : List UInt8) : List UInt8 :=
  kdf key [0x79] [snCounter]

/-- SoR-MAC-I_AUSF (A.17); P2 is omitted when empty. -/
@[req "REQ-33501-A.17-001" "REQ-33501-A.17-002" "REQ-33501-A.17-003"]
def sorMacIAusf (kausf header counter extra : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [0x77] ([header, counter] ++ (if extra.isEmpty then [] else [extra])))

/-- SoR-MAC-I_UE / XMAC-I_UE (A.18). -/
@[req "REQ-33501-A.18-001" "REQ-33501-A.18-002"]
def sorMacIUe (kausf counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [0x78] [[0x01], counter])

/-- UPU-MAC-I_AUSF (A.19). -/
@[req "REQ-33501-A.19-001" "REQ-33501-A.19-002"]
def upuMacIAusf (kausf data counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [0x7B] [data, counter])

/-- UPU-MAC-I_UE / XMAC-I_UE (A.20). -/
@[req "REQ-33501-A.20-001" "REQ-33501-A.20-002"]
def upuMacIUe (kausf counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [0x7C] [[0x01], counter])

/-- K_ASME_SRVCC from K_AMF and the downlink NAS COUNT (A.21). -/
@[req "REQ-33501-A.21-001" "REQ-33501-A.21-002"]
def kasmeSrvcc (kamf dlCount : List UInt8) : List UInt8 :=
  kdf kamf [0x7D] [dlCount]

/-- K_TIPSec / K_TNAP / K_FT from K_TNGF or K_TWIF and the usage type (A.22). -/
@[req "REQ-33501-A.22-001" "REQ-33501-A.22-002" "REQ-33501-A.22-003" "REQ-33501-A.22-004" "REQ-33501-A.22-005"]
def ktnap (key : List UInt8) (usage : UsageType) : List UInt8 :=
  kdf key [0x84] [[usage.code]]

/-- K_IAB (A.23): the whole 256-bit output. -/
@[req "REQ-33501-A.23-001" "REQ-33501-A.23-002" "REQ-33501-A.23-003" "REQ-33501-A.23-004" "REQ-33501-A.23-005" "REQ-33501-A.23-006" "REQ-33501-A.23-007" "REQ-33501-A.23-008" "REQ-33501-A.23-009" "REQ-33501-A.23-010" "REQ-33501-A.23-011"]
def kiab (key cuIp duIp : List UInt8) : List UInt8 :=
  kdf key [0x83] [cuIp, duIp]

end FiveGLean.Crypto.Kdf

namespace FiveGLean.Crypto.KdfTests
open FiveGLean.Crypto FiveGLean.Crypto.Kdf

-- generic KDF: FC=0x10 with two parameters
#guard toHex (kdf (hex "000102030405060708090a0b0c0d0e0f") [0x10] [hex "aabb", []]) == "d008b0dcb802f95b84bf133a043a0f9d1d997670b39c369d22378fa1c5af896e"
#guard toHex (kausf (hex "000102030405060708090a0b0c0d0e0f") (hex "101112131415161718191a1b1c1d1e1f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267") (hex "112233445566")) == "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f"
#guard toHex (resStar (hex "000102030405060708090a0b0c0d0e0f") (hex "101112131415161718191a1b1c1d1e1f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267") (hex "404142434445464748494a4b4c4d4e4f") (hex "0102030405060708")) == "c0c562855730d06be9a38ea125d3bf84"
#guard toHex (hresStar (hex "404142434445464748494a4b4c4d4e4f") (hex "c0c562855730d06be9a38ea125d3bf84")) == "0d81c3a9dbf95ee2967b7a2a9c70fd91"
#guard toHex (kseaf (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267")) == "6fa5f5d6d4c6f59517809345e682f4275065e145f6681c63eec5ccdd914dc893"
#guard toHex (kamf (hex "6fa5f5d6d4c6f59517809345e682f4275065e145f6681c63eec5ccdd914dc893") (hex "303031303130303030303030303031") abbaInitial) == "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032"
#guard toHex (algKey (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") .nasEnc 2 128) == "55b672489c9182000ff870ab4769f9f8"
#guard toHex (kgnb (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") 5 .threeGpp) == "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2"
#guard toHex (nextHop (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2")) == "3ac715e6b7acf757b55d2dcf775ea96103007e526f821237262d51621e3ac1d0"
#guard toHex (kngranStarNr (hex "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2") (hex "012c") (hex "001000")) == "77b4940caa38cf854e124e6e586002dba4a6df26a56a78ba09ff0ef641ad4b5d"
#guard toHex (kamfPrime (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (.handover 7)) == "77c7788acbd5af1678a00b14c5076a1eef803c6060ffaf0b073f81f06384beea"
#guard (inputString [0x6A] [[1,2,3]]).length == 1 + 3 + 2

#guard natBE 4 5 == [0, 0, 0, 5]
#guard utf8 "5G:mnc001" == hex "35473a6d6e63303031"

end FiveGLean.Crypto.KdfTests
