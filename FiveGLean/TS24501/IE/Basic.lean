/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Core.Bytes

/-!
# TS 24.501 clause 9.11: typed information elements (first family)

Value parts of IEs, as typed values with `encode` (to a half octet or to the
octets of the value part, without IEI and length indicator, which belong to
the message description) and `decode`, each with a round-trip theorem.
Reserved values are handled as the clause prescribes.

* 9.11.3.32 NAS key set identifier
* 9.11.3.7 5GS registration type
* 9.11.3.2 5GMM cause
* 9.11.3.34 NAS security algorithms
* 9.11.2.8 S-NSSAI
-/

namespace FiveGLean.TS24501.IE

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## NAS key set identifier (9.11.3.32), half octet -/

/-- TSC in bit 4 (`true`: mapped security context), key set identifier in bits 3 to 1.
The value 7 means "no key is available" (UE to network) or "reserved" (network
to UE). -/
structure NgKSI where
  mapped : Bool
  ksi : Fin 8
  deriving Repr, DecidableEq

namespace NgKSI

def toNibble (k : NgKSI) : Fin 16 := ⟨(if k.mapped then 8 else 0) + k.ksi.val, by
  have := k.ksi.isLt; split <;> omega⟩

def ofNibble (n : Fin 16) : NgKSI := ⟨decide (8 ≤ n.val), ⟨n.val % 8, by omega⟩⟩

theorem ofNibble_toNibble (k : NgKSI) : ofNibble k.toNibble = k := by
  obtain ⟨m, ⟨v, hv⟩⟩ := k
  cases m <;> simp [toNibble, ofNibble] <;> omega

/-- "No key is available". -/
def noKey : NgKSI := ⟨false, 7⟩

end NgKSI

/-! ## 5GS registration type (9.11.3.7), half octet -/

/-- Registration type value, bits 3 to 1. -/
inductive RegType where
  | initial | mobilityUpdating | periodicUpdating | emergency | snpnOnboarding
  | disasterMobilityUpdating | disasterInitial
  deriving Repr, DecidableEq

namespace RegType

def toBits : RegType → Fin 8
  | initial => 1 | mobilityUpdating => 2 | periodicUpdating => 3 | emergency => 4
  | snpnOnboarding => 5 | disasterMobilityUpdating => 6 | disasterInitial => 7

/-- All other values are unused and shall be interpreted as "initial registration",
if received by the network. -/
@[req "REQ-24501-9.11.3.7-001"]
def ofBits : Fin 8 → RegType
  | 1 => initial | 2 => mobilityUpdating | 3 => periodicUpdating | 4 => emergency
  | 5 => snpnOnboarding | 6 => disasterMobilityUpdating | 7 => disasterInitial
  | _ => initial

theorem ofBits_toBits (t : RegType) : ofBits t.toBits = t := by cases t <;> rfl

theorem ofBits_zero : ofBits 0 = initial := rfl

end RegType

/-- 5GS registration type IE: follow-on request pending (bit 4) and the type. -/
structure RegistrationType where
  followOnRequest : Bool
  type : RegType
  deriving Repr, DecidableEq

namespace RegistrationType

def toNibble (r : RegistrationType) : Fin 16 :=
  ⟨(if r.followOnRequest then 8 else 0) + r.type.toBits.val, by
    have := r.type.toBits.isLt; split <;> omega⟩

def ofNibble (n : Fin 16) : RegistrationType :=
  ⟨decide (8 ≤ n.val), RegType.ofBits ⟨n.val % 8, by omega⟩⟩

theorem ofNibble_toNibble (r : RegistrationType) : ofNibble r.toNibble = r := by
  obtain ⟨f, t⟩ := r
  cases f <;> cases t <;> decide

end RegistrationType

/-! ## 5GMM cause (9.11.3.2), one octet -/

/-- A 5GMM cause value. -/
structure Cause5GMM where
  value : UInt8
  deriving Repr, DecidableEq

namespace Cause5GMM

/-- The values defined by table 9.11.3.2.1 (illegal UE, ... , protocol error, unspecified). -/
def defined : List Nat :=
  [3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 20, 21, 22, 23, 24, 26, 27, 28, 31, 36, 43, 62, 65, 67, 69,
    71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    101, 111]

/-- "Any other value received by the mobile station shall be treated as
0110 1111, protocol error, unspecified. Any other value received by the network
shall be treated as 0110 1111, protocol error, unspecified." -/
@[req "REQ-24501-9.11.3.2-001" "REQ-24501-9.11.3.2-002"]
def normalize (c : Cause5GMM) : Cause5GMM :=
  if c.value.toNat ∈ defined then c else ⟨111⟩

def protocolErrorUnspecified : Cause5GMM := ⟨111⟩

theorem normalize_idem (c : Cause5GMM) : c.normalize.normalize = c.normalize := by
  unfold normalize
  split
  · rename_i h; simp [normalize, h]
  · decide

end Cause5GMM

/-! ## NAS security algorithms (9.11.3.34), one octet -/

/-- Ciphering algorithm type, bits 8 to 5 of the octet (5G-EA0 to 5G-EA7). -/
abbrev CipheringAlg := Fin 16
/-- Integrity algorithm type, bits 4 to 1 (5G-IA0 to 5G-IA7). -/
abbrev IntegrityAlg := Fin 16

structure NasSecurityAlgorithms where
  ciphering : CipheringAlg
  integrity : IntegrityAlg
  deriving Repr, DecidableEq

namespace NasSecurityAlgorithms

def encode (a : NasSecurityAlgorithms) : UInt8 := ofNibbles a.ciphering a.integrity

def decode (b : UInt8) : NasSecurityAlgorithms := ⟨hi b, lo b⟩

theorem decode_encode (a : NasSecurityAlgorithms) : decode a.encode = a := by
  obtain ⟨c, i⟩ := a
  simp [encode, decode, hi_ofNibbles, lo_ofNibbles]

end NasSecurityAlgorithms

/-! ## S-NSSAI (9.11.2.8), value part -/

/-- A slice differentiator, three octets. -/
abbrev SD := UInt8 × UInt8 × UInt8

/-- Value part of the S-NSSAI IE (octets 3 to 10). Notes 2 and 4 of the figure:
when octet 4 is present octets 5 and 6 are present, and when octet 8 is present
octets 9 and 10 are present; HPLMN values (octets 7 to 10) can follow an SD only
(the sender sets the SD to "no SD value associated with the SST" (0xFFFFFF) when
only a mapped value needs to be included). The five lengths are 1, 2, 4, 5 and 8. -/
inductive SNssai where
  | sst (s : UInt8)
  | sstMapped (s m : UInt8)
  | sstSd (s : UInt8) (d : SD)
  | sstSdMapped (s : UInt8) (d : SD) (m : UInt8)
  | full (s : UInt8) (d : SD) (m : UInt8) (md : SD)
  deriving Repr, DecidableEq

namespace SNssai

def encode : SNssai → Bytes
  | sst s => [s]
  | sstMapped s m => [s, m]
  | sstSd s (a, b, c) => [s, a, b, c]
  | sstSdMapped s (a, b, c) m => [s, a, b, c, m]
  | full s (a, b, c) m (x, y, z) => [s, a, b, c, m, x, y, z]

/-- Decoding by length; other lengths are not defined by the figure. -/
def decode : Bytes → Option SNssai
  | [s] => some (sst s)
  | [s, m] => some (sstMapped s m)
  | [s, a, b, c] => some (sstSd s (a, b, c))
  | [s, a, b, c, m] => some (sstSdMapped s (a, b, c) m)
  | [s, a, b, c, m, x, y, z] => some (full s (a, b, c) m (x, y, z))
  | _ => none

theorem decode_encode (n : SNssai) : decode n.encode = some n := by
  cases n with
  | sst s => rfl
  | sstMapped s m => rfl
  | sstSd s d => obtain ⟨a, b, c⟩ := d; rfl
  | sstSdMapped s d m => obtain ⟨a, b, c⟩ := d; rfl
  | full s d m md => obtain ⟨a, b, c⟩ := d; obtain ⟨x, y, z⟩ := md; rfl

end SNssai

/-! ## Service-provider network name (9.12.1) -/

/-- The SNN: a UTF-8 string without terminating null characters. Kept as octets;
the predicate says the octets are valid UTF-8 and contain no null character. -/
@[req "REQ-24501-9.12.1-001"]
structure Snn where
  octets : Bytes
  deriving Repr, DecidableEq

def Snn.WellFormed (s : Snn) : Prop :=
  String.validateUTF8 (ByteArray.mk s.octets.toArray) = true ∧ ∀ b ∈ s.octets, b ≠ 0

end FiveGLean.TS24501.IE
