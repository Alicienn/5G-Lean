/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A

/-!
# TS 24.501 clause 9.11.3 (part G): IEs defined by reference to TS 24.008 and TS 24.301

* 9.11.3.14 Authentication failure parameter (24.008 10.5.3.2.2), 9.11.3.15 Authentication
  parameter AUTN (24.008 10.5.3.1.1), 9.11.3.16 Authentication parameter RAND (24.008 10.5.3.1),
  9.11.3.17 Authentication response parameter (24.301 9.9.3.4), 9.11.3.19 Daylight saving time
  (24.008 10.5.3.12), 9.11.3.23 Emergency number list (24.008 10.5.3.13), 9.11.3.23A EPS bearer
  context status (24.301 9.9.2.1), 9.11.3.25 NAS security algorithms (24.301 9.9.3.23),
  9.11.3.26 Extended emergency number list (24.301 9.9.3.37A), 9.11.3.26A Extended DRX
  parameters (24.008 10.5.5.32), 9.11.3.28 IMEISV request (24.008 10.5.5.10).

The 24.501 clauses only name the referenced clause. The layouts here are those of the referenced
clauses of TS 24.008 (`raw/24/24008`) and TS 24.301 (`raw/24/24301`); the value part excludes IEI
and length indicator. The `@[req]` links use the requirement IDs of those two specifications.
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Value part of the Daylight saving time IE (TS 24.008 clause 10.5.3.12, a type 4 IE of 3
octets, so one octet for the value part): bits 8 to 3 are spare (zero), bits 2 and 1 the value. -/
structure DaylightSavingTime where
  /-- Adjustment for daylight saving time (bits 2-1): 0 no adjustment, 1 +1 hour, 2 +2 hours,
  3 reserved (the clause does not say how a receiver treats it; kept as received) -/
  adjustment : Fin 4
  deriving Repr, DecidableEq

namespace DaylightSavingTime

/-- Octet 3 of the IE (spare bits zero). -/
def val0 (x : DaylightSavingTime) : Nat := x.adjustment.val

theorem val_lt (x : DaylightSavingTime) : x.val0 < 256 := by
  have := x.adjustment.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : DaylightSavingTime where
  adjustment := ⟨field o0 1 2, by simpa using field_lt o0 1 2⟩

theorem ofOctets_val (x : DaylightSavingTime) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨adjustment⟩ := x
  have hv := val_lt ⟨adjustment⟩
  simp only [val0] at hv ⊢
  have := adjustment.isLt
  simp only [ofOctets, DaylightSavingTime.mk.injEq]
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end DaylightSavingTime

namespace DaylightSavingTime

/-- Bits 8 to 3 are spare. -/
def encode (x : DaylightSavingTime) : Bytes := [octet x.val0]

def decode : Bytes → Option DaylightSavingTime
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : DaylightSavingTime) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end DaylightSavingTime

#guard DaylightSavingTime.encode ⟨1⟩ = [1]
#guard DaylightSavingTime.encode ⟨2⟩ = [2]
-- Spare bits are ignored on decoding; the reserved value 3 is kept as it is.
#guard DaylightSavingTime.decode [0xFD] = some ⟨1⟩
#guard DaylightSavingTime.decode [0x03] = some ⟨3⟩
#guard (DaylightSavingTime.decode []).isNone

/-- Value part of the EPS bearer context status IE (octets 3 and 4; TS 24.301 clause 9.9.2.1,
figure 9.9.2.1.1). Octet 3 carries EBI(7) to EBI(0) in bits 8 to 1 and octet 4 carries EBI(15)
to EBI(8) in bits 8 to 1. Bit 1 of octet 3 (EBI(0)) is spare and coded as zero; for EBI(1) to
EBI(15), 0 means the ESM state of the bearer context is BEARER CONTEXT-INACTIVE and 1 means it
is not. -/
structure EpsBearerContextStatus where
  /-- EBI(1) (octet 3, bit 2) -/
  ebi1 : Bool
  /-- EBI(2) (octet 3, bit 3) -/
  ebi2 : Bool
  /-- EBI(3) (octet 3, bit 4) -/
  ebi3 : Bool
  /-- EBI(4) (octet 3, bit 5) -/
  ebi4 : Bool
  /-- EBI(5) (octet 3, bit 6) -/
  ebi5 : Bool
  /-- EBI(6) (octet 3, bit 7) -/
  ebi6 : Bool
  /-- EBI(7) (octet 3, bit 8) -/
  ebi7 : Bool
  /-- EBI(8) (octet 4, bit 1) -/
  ebi8 : Bool
  /-- EBI(9) (octet 4, bit 2) -/
  ebi9 : Bool
  /-- EBI(10) (octet 4, bit 3) -/
  ebi10 : Bool
  /-- EBI(11) (octet 4, bit 4) -/
  ebi11 : Bool
  /-- EBI(12) (octet 4, bit 5) -/
  ebi12 : Bool
  /-- EBI(13) (octet 4, bit 6) -/
  ebi13 : Bool
  /-- EBI(14) (octet 4, bit 7) -/
  ebi14 : Bool
  /-- EBI(15) (octet 4, bit 8) -/
  ebi15 : Bool
  deriving Repr, DecidableEq

namespace EpsBearerContextStatus

/-- Octet 3 (bit 1, EBI(0), is spare and zero). -/
def val0 (x : EpsBearerContextStatus) : Nat := 2 * b2n x.ebi1 + 4 * b2n x.ebi2 + 8 * b2n x.ebi3 + 16 * b2n x.ebi4 + 32 * b2n x.ebi5 + 64 * b2n x.ebi6 + 128 * b2n x.ebi7

/-- Octet 4. -/
def val1 (x : EpsBearerContextStatus) : Nat := b2n x.ebi8 + 2 * b2n x.ebi9 + 4 * b2n x.ebi10 + 8 * b2n x.ebi11 + 16 * b2n x.ebi12 + 32 * b2n x.ebi13 + 64 * b2n x.ebi14 + 128 * b2n x.ebi15

theorem val_lt (x : EpsBearerContextStatus) : x.val0 < 256 ∧ x.val1 < 256 := by
  have := b2n_le x.ebi1
  have := b2n_le x.ebi2
  have := b2n_le x.ebi3
  have := b2n_le x.ebi4
  have := b2n_le x.ebi5
  have := b2n_le x.ebi6
  have := b2n_le x.ebi7
  have := b2n_le x.ebi8
  have := b2n_le x.ebi9
  have := b2n_le x.ebi10
  have := b2n_le x.ebi11
  have := b2n_le x.ebi12
  have := b2n_le x.ebi13
  have := b2n_le x.ebi14
  have := b2n_le x.ebi15
  simp only [val0, val1]
  omega

/-- The value of the octets (the spare bit of octet 3 is ignored). -/
def ofOctets (o0 o1 : UInt8) : EpsBearerContextStatus where
  ebi1 := bit o0 2
  ebi2 := bit o0 3
  ebi3 := bit o0 4
  ebi4 := bit o0 5
  ebi5 := bit o0 6
  ebi6 := bit o0 7
  ebi7 := bit o0 8
  ebi8 := bit o1 1
  ebi9 := bit o1 2
  ebi10 := bit o1 3
  ebi11 := bit o1 4
  ebi12 := bit o1 5
  ebi13 := bit o1 6
  ebi14 := bit o1 7
  ebi15 := bit o1 8

theorem ofOctets_val (x : EpsBearerContextStatus) :
    ofOctets (octet x.val0) (octet x.val1) = x := by
  obtain ⟨ebi1, ebi2, ebi3, ebi4, ebi5, ebi6, ebi7, ebi8, ebi9, ebi10, ebi11, ebi12, ebi13, ebi14, ebi15⟩ := x
  have hv := val_lt ⟨ebi1, ebi2, ebi3, ebi4, ebi5, ebi6, ebi7, ebi8, ebi9, ebi10, ebi11, ebi12, ebi13, ebi14, ebi15⟩
  simp only [val0, val1] at hv ⊢
  have := b2n_le ebi1
  have := b2n_le ebi2
  have := b2n_le ebi3
  have := b2n_le ebi4
  have := b2n_le ebi5
  have := b2n_le ebi6
  have := b2n_le ebi7
  have := b2n_le ebi8
  have := b2n_le ebi9
  have := b2n_le ebi10
  have := b2n_le ebi11
  have := b2n_le ebi12
  have := b2n_le ebi13
  have := b2n_le ebi14
  have := b2n_le ebi15
  simp only [ofOctets, EpsBearerContextStatus.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end EpsBearerContextStatus

namespace EpsBearerContextStatus

/-- The IE has 4 octets (length 2 for the value part). -/
@[req "REQ-24301-9.9.2.1-001" "REQ-24301-9.9.2.1-002"]
def encode (x : EpsBearerContextStatus) : Bytes := [octet x.val0, octet x.val1]

def decode : Bytes → Option EpsBearerContextStatus
  | [a, b] => some (ofOctets a b)
  | _ => none

theorem decode_encode (x : EpsBearerContextStatus) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end EpsBearerContextStatus

-- EBI(5) active: octet 3 bit 6 (EBI(n) is bit n+1 of octet 3 for n = 0 to 7).
#guard EpsBearerContextStatus.decode [0x20, 0x00] =
  some (EpsBearerContextStatus.ofOctets 0x20 0x00)
#guard ((EpsBearerContextStatus.decode [0x20, 0x00]).map (·.ebi5)) = some true
-- EBI(1) active: octet 3 bit 2; EBI(15) active: octet 4 bit 8.
#guard ((EpsBearerContextStatus.decode [0x02, 0x80]).map fun x => (x.ebi1, x.ebi15, x.ebi5, x.ebi8)) =
  some (true, true, false, false)
-- The spare bit (EBI(0)) is coded as zero.
#guard (EpsBearerContextStatus.ofOctets 0x01 0x00).encode = [0x00, 0x00]
#guard (EpsBearerContextStatus.decode [0xFE, 0xFF]).map EpsBearerContextStatus.encode = some [0xFE, 0xFF]
#guard (EpsBearerContextStatus.decode [0xFE]).isNone

/-- Value part of the NAS security algorithms IE (9.11.3.25; TS 24.301 clause 9.9.3.23, a type 3 IE
of 2 octets, so one octet for the value part): bits 7 to 5 the type of ciphering algorithm
(EEA0 to EEA7), bits 3 to 1 the type of integrity protection algorithm (EIA0 to EIA7); bits 8
and 4 are spare and coded as zero. -/
structure EpsNasSecurityAlgorithms where
  /-- Type of integrity protection algorithm (bits 3-1, EIA0 to EIA7) -/
  integrity : Fin 8
  /-- Type of ciphering algorithm (bits 7-5, EEA0 to EEA7) -/
  ciphering : Fin 8
  deriving Repr, DecidableEq

namespace EpsNasSecurityAlgorithms

/-- Octet 2 of the IE (spare bits zero). -/
def val0 (x : EpsNasSecurityAlgorithms) : Nat := x.integrity.val + 16 * x.ciphering.val

theorem val_lt (x : EpsNasSecurityAlgorithms) : x.val0 < 256 := by
  have := x.integrity.isLt
  have := x.ciphering.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : EpsNasSecurityAlgorithms where
  integrity := ⟨field o0 1 3, by simpa using field_lt o0 1 3⟩
  ciphering := ⟨field o0 5 3, by simpa using field_lt o0 5 3⟩

theorem ofOctets_val (x : EpsNasSecurityAlgorithms) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨integrity, ciphering⟩ := x
  have hv := val_lt ⟨integrity, ciphering⟩
  simp only [val0] at hv ⊢
  have := integrity.isLt
  have := ciphering.isLt
  simp only [ofOctets, EpsNasSecurityAlgorithms.mk.injEq]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end EpsNasSecurityAlgorithms

namespace EpsNasSecurityAlgorithms

@[req "REQ-24301-9.9.3.23-001"]
def encode (x : EpsNasSecurityAlgorithms) : Bytes := [octet x.val0]

def decode : Bytes → Option EpsNasSecurityAlgorithms
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : EpsNasSecurityAlgorithms) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end EpsNasSecurityAlgorithms

-- EEA2 and EIA2: 0010 0010.
#guard EpsNasSecurityAlgorithms.encode ⟨2, 2⟩ = [0x22]
-- 128-EEA1 (001) with 128-EIA3 (011): 0001 0011; the spare bits 8 and 4 are ignored on decoding.
#guard EpsNasSecurityAlgorithms.encode ⟨3, 1⟩ = [0x13]
#guard EpsNasSecurityAlgorithms.decode [0x9B] = some ⟨3, 1⟩
#guard (EpsNasSecurityAlgorithms.decode [0x13, 0x00]).isNone

/-- Value part of the Extended DRX parameters IE (TS 24.008 clause 10.5.5.32): octet 3 holds the
Paging Time Window in bits 8 to 5 and the eDRX value in bits 4 to 1; the optional octet 4 holds
the Extended Paging Time Window (used for NR connected to 5GCN). The IE has a length of 3 or 4
octets, i.e. 1 or 2 octets for the value part. The raw field values are kept: the
interpretation of unassigned values is given by the functions below. -/
structure ExtendedDrxParameters where
  /-- eDRX value (octet 3, bits 4-1) -/
  edrxValue : Fin 16
  /-- Paging Time Window (octet 3, bits 8-5) -/
  pagingTimeWindow : Fin 16
  /-- Extended Paging Time Window (octet 4, bits 8-1), absent when the IE has 3 octets -/
  extendedPagingTimeWindow : Option (Fin 256) := none
  deriving Repr, DecidableEq

namespace ExtendedDrxParameters

/-- Octet 3 (no spare bits). -/
def val0 (x : ExtendedDrxParameters) : Nat := x.edrxValue.val + 16 * x.pagingTimeWindow.val

theorem val_lt (x : ExtendedDrxParameters) : x.val0 < 256 := by
  have := x.edrxValue.isLt
  have := x.pagingTimeWindow.isLt
  simp only [val0]
  omega

/-- Octet 3 as the two half octets. -/
def ofOctet3 (o0 : UInt8) (e : Option (Fin 256)) : ExtendedDrxParameters where
  edrxValue := ⟨field o0 1 4, by simpa using field_lt o0 1 4⟩
  pagingTimeWindow := ⟨field o0 5 4, by simpa using field_lt o0 5 4⟩
  extendedPagingTimeWindow := e

theorem ofOctet3_val (x : ExtendedDrxParameters) :
    ofOctet3 (octet x.val0) x.extendedPagingTimeWindow = x := by
  obtain ⟨edrxValue, pagingTimeWindow, e⟩ := x
  have hv := val_lt ⟨edrxValue, pagingTimeWindow, e⟩
  simp only [val0] at hv ⊢
  have := edrxValue.isLt
  have := pagingTimeWindow.isLt
  simp only [ofOctet3, ExtendedDrxParameters.mk.injEq, and_true]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

/-- Octet 3, then octet 4 when present. -/
@[req "REQ-24008-10.5.5.32-001" "REQ-24008-10.5.5.32-002" "REQ-24008-10.5.5.32-003"
  "REQ-24008-10.5.5.32-004" "REQ-24008-10.5.5.32-005"]
def encode (x : ExtendedDrxParameters) : Bytes :=
  octet x.val0 :: match x.extendedPagingTimeWindow with
    | none => []
    | some p => [octet p.val]

def decode : Bytes → Option ExtendedDrxParameters
  | [o] => some (ofOctet3 o none)
  | [o, p] => some (ofOctet3 o (some ⟨p.toNat, p.toNat_lt⟩))
  | _ => none

theorem decode_encode (x : ExtendedDrxParameters) : decode x.encode = some x := by
  obtain ⟨a, b, e⟩ := x
  have h := ofOctet3_val ⟨a, b, e⟩
  cases e with
  | none => simpa [encode, decode] using h
  | some p =>
    have hp : (octet p.val).toNat = p.val := toNat_octet p.isLt
    have : (⟨(octet p.val).toNat, (octet p.val).toNat_lt⟩ : Fin 256) = p := Fin.ext hp
    simp only [encode, decode, this]
    simpa using h

/-! Interpretation of the raw values: "all other values shall be interpreted as 0000" (or
00000000 for the Extended Paging Time Window) by this version of the protocol. The tables of
the clause assign the following numbers of values per mode. -/

/-- eDRX value used in A/Gb mode: values 12 to 15 are interpreted as 0000. -/
@[req "REQ-24008-10.5.5.32-001"]
def effectiveEdrxAGb (n : Fin 16) : Fin 16 := if n.val < 12 then n else 0

/-- eDRX value used in Iu mode: values 10 to 15 are interpreted as 0000. -/
@[req "REQ-24008-10.5.5.32-002"]
def effectiveEdrxIu (n : Fin 16) : Fin 16 := if n.val < 10 then n else 0

/-- eDRX value used in S1 mode, NB-N1 mode and WB-N1 mode: the table assigns all 16 values
(0000 to 1111), so the clause's "all other values" rule is vacuous for the wide-band
interpretation; the per-mode substitutions of notes 4 to 6 are not modelled. -/
@[req "REQ-24008-10.5.5.32-003"]
def effectiveEdrxS1 (n : Fin 16) : Fin 16 := n

/-- eDRX value used for NR connected to 5GCN: values 13 to 15 are interpreted as 0000. -/
@[req "REQ-24008-10.5.5.32-004"]
def effectiveEdrxNr (n : Fin 16) : Fin 16 := if n.val < 13 then n else 0

/-- Extended Paging Time Window used for NR connected to 5GCN: values 32 to 255 are
interpreted as 00000000. -/
@[req "REQ-24008-10.5.5.32-005"]
def effectiveEptw (n : Fin 256) : Fin 256 := if n.val < 32 then n else 0

end ExtendedDrxParameters

-- eDRX value 5 (0101), PTW 3 (0011), no octet 4.
#guard ExtendedDrxParameters.encode ⟨5, 3, none⟩ = [0x35]
-- With the Extended Paging Time Window 0x1F (40,96 seconds).
#guard ExtendedDrxParameters.encode ⟨5, 3, some 0x1F⟩ = [0x35, 0x1F]
#guard ExtendedDrxParameters.decode [0x35, 0x1F] = some ⟨5, 3, some 0x1F⟩
#guard ExtendedDrxParameters.decode [0x35] = some ⟨5, 3, none⟩
#guard (ExtendedDrxParameters.decode []).isNone
#guard (ExtendedDrxParameters.decode [1, 2, 3]).isNone
#guard ExtendedDrxParameters.effectiveEdrxNr 13 = 0 && ExtendedDrxParameters.effectiveEdrxNr 12 = 12
#guard ExtendedDrxParameters.effectiveEptw 32 = 0 && ExtendedDrxParameters.effectiveEptw 31 = 31


/-! ## Authentication parameters, IMEISV request

Layouts of TS 24.008 clauses 10.5.3.2.2, 10.5.3.1.1, 10.5.3.1, 10.5.5.10 and TS 24.301
clause 9.9.3.4, checked against the raw text. -/

/-- Authentication failure parameter (9.11.3.14, TS 24.008 clause 10.5.3.2.2): AUTS in octets 3 to
16 of the type 4 IE (length 16), hence 14 octets for the value part. -/
structure AuthenticationFailureParameter where
  auts : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationFailureParameter
def wf (a : AuthenticationFailureParameter) : Prop := a.auts.length = 14
def encode (a : AuthenticationFailureParameter) : Bytes := a.auts
def decode (bs : Bytes) : Option AuthenticationFailureParameter :=
  if bs.length = 14 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationFailureParameter) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
end AuthenticationFailureParameter

#guard (AuthenticationFailureParameter.decode (List.replicate 14 0xAB)).isSome
#guard (AuthenticationFailureParameter.decode (List.replicate 13 0xAB)).isNone
#guard (AuthenticationFailureParameter.decode (List.replicate 16 0xAB)).isNone

/-- Authentication parameter AUTN (9.11.3.15, TS 24.008 clause 10.5.3.1.1): AUTN =
(SQN xor AK) || AMF || MAC (48 + 16 + 64 bits) in octets 3 to 18 of the type 4 IE (length 18),
hence 16 octets for the value part. Bit 8 of octet 9 (the first AMF bit) is the separation bit. -/
structure AuthenticationParameterAutn where
  autn : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationParameterAutn
def wf (a : AuthenticationParameterAutn) : Prop := a.autn.length = 16
def encode (a : AuthenticationParameterAutn) : Bytes := a.autn
def decode (bs : Bytes) : Option AuthenticationParameterAutn :=
  if bs.length = 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationParameterAutn) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
/-- SQN xor AK, octets 3 to 8 of the IE. -/
def sqnXorAk (a : AuthenticationParameterAutn) : Bytes := a.autn.take 6
/-- AMF, octets 9 and 10 of the IE; bit 8 of octet 9 is the separation bit. -/
def amf (a : AuthenticationParameterAutn) : Bytes := (a.autn.drop 6).take 2
/-- MAC, octets 11 to 18 of the IE. -/
def mac (a : AuthenticationParameterAutn) : Bytes := a.autn.drop 8
/-- The separation bit of the AMF field (3GPP TS 33.401). -/
def separationBit (a : AuthenticationParameterAutn) : Bool :=
  match a.amf with
  | o :: _ => bit o 8
  | [] => false
end AuthenticationParameterAutn

#guard (AuthenticationParameterAutn.decode (List.replicate 16 0)).isSome
#guard (AuthenticationParameterAutn.decode (List.replicate 18 0)).isNone
#guard (AuthenticationParameterAutn.decode (List.replicate 16 0x80)).map (·.separationBit) = some true
#guard (AuthenticationParameterAutn.decode ((List.replicate 6 0) ++ [0x80, 0] ++ List.replicate 8 0)).map
  (·.separationBit) = some true
#guard (AuthenticationParameterAutn.decode (List.replicate 16 0x7F)).map (·.mac.length) = some 8

/-- Authentication parameter RAND (9.11.3.16, TS 24.008 clause 10.5.3.1): the 128-bit RAND value,
bit 8 of the first octet being the most significant bit. The type 3 IE has 17 octets (IEI and 16
octets of value). -/
structure AuthenticationParameterRand where
  rand : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationParameterRand
def wf (a : AuthenticationParameterRand) : Prop := a.rand.length = 16
def encode (a : AuthenticationParameterRand) : Bytes := a.rand
def decode (bs : Bytes) : Option AuthenticationParameterRand :=
  if bs.length = 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationParameterRand) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h]
end AuthenticationParameterRand

#guard (AuthenticationParameterRand.decode (List.replicate 16 1)) = some ⟨List.replicate 16 1⟩
#guard (AuthenticationParameterRand.decode (List.replicate 17 1)).isNone

/-- Authentication response parameter (9.11.3.17, TS 24.301 clause 9.9.3.4): RES or RES* in octets
3 to 18 of the type 4 IE, minimum length 6 and maximum 18 octets, hence 4 to 16 octets for the
value part. In an EPS authentication challenge RES is at least 4 and may be up to 16 octets long;
in a 5G AKA challenge RES* is 16 octets long. -/
structure AuthenticationResponseParameter where
  res : Bytes
  deriving Repr, DecidableEq

namespace AuthenticationResponseParameter
@[req "REQ-24301-9.9.3.4-001"]
def wf (a : AuthenticationResponseParameter) : Prop := 4 ≤ a.res.length ∧ a.res.length ≤ 16
def encode (a : AuthenticationResponseParameter) : Bytes := a.res
def decode (bs : Bytes) : Option AuthenticationResponseParameter :=
  if 4 ≤ bs.length ∧ bs.length ≤ 16 then some ⟨bs⟩ else none
theorem decode_encode (a : AuthenticationResponseParameter) (h : a.wf) :
    decode a.encode = some a := by
  unfold wf at h; simp [decode, encode, h.1, h.2]
end AuthenticationResponseParameter

#guard (AuthenticationResponseParameter.decode [1, 2, 3, 4]).isSome
#guard (AuthenticationResponseParameter.decode [1, 2, 3]).isNone
#guard (AuthenticationResponseParameter.decode (List.replicate 16 9)).isSome
#guard (AuthenticationResponseParameter.decode (List.replicate 17 9)).isNone

/-- IMEISV request (9.11.3.28, TS 24.008 clause 10.5.5.10), half octet: bit 4 spare, bits 3 to 1
the request value; 001 means "IMEISV requested", 000 "IMEISV not requested", and all other
values are interpreted as "IMEISV not requested". The spare bit is coded as zero. -/
structure ImeisvRequest where
  requested : Bool
  deriving Repr, DecidableEq

namespace ImeisvRequest

@[req "REQ-24008-10.5.5.10-001"]
def encode (x : ImeisvRequest) : Fin 16 := if x.requested then 1 else 0

def decode (n : Fin 16) : ImeisvRequest := ⟨n.val % 8 = 1⟩

theorem decode_encode (x : ImeisvRequest) : decode x.encode = x := by
  obtain ⟨b⟩ := x
  cases b <;> rfl

end ImeisvRequest

example : ImeisvRequest.encode ⟨true⟩ = 1 := rfl
example : ImeisvRequest.encode ⟨false⟩ = 0 := rfl
example : ImeisvRequest.decode 3 = ⟨false⟩ := rfl
-- Spare bit set: value 001 still means "requested".
example : ImeisvRequest.decode 9 = ⟨true⟩ := rfl

/-! ## Emergency numbers

Number digits (TS 24.008 table 10.5.118, "Number digits"): 0 to 9, `*` (1010), `#` (1011),
`a` (1100), `b` (1101), `c` (1110); `1111` is the end mark used after an odd number of digits. A
digit is a `Fin 15` holding its half-octet value. -/

/-- A number digit as a half octet. -/
def digitNib (d : Fin 15) : Fin 16 := ⟨d.val, by omega⟩

/-- A half octet read as a number digit, if it is one (not the end mark). -/
def nibDigit? (n : Fin 16) : Option (Fin 15) :=
  if h : n.val < 15 then some ⟨n.val, h⟩ else none

@[simp] theorem nibDigit?_digitNib (d : Fin 15) : nibDigit? (digitNib d) = some d := by
  simp [nibDigit?, digitNib, d.isLt]

/-- The first digit of an octet is in bits 4 to 1, the second one in bits 8 to 5; an odd count
ends with the end mark `1111` in bits 8 to 5 of the last octet. -/
def digitsEncode : List (Fin 15) → Bytes
  | [] => []
  | [d] => [ofNibbles 15 (digitNib d)]
  | d₁ :: d₂ :: ds => ofNibbles (digitNib d₂) (digitNib d₁) :: digitsEncode ds

/-- Decoding; the end mark is accepted only in bits 8 to 5 of the last octet. -/
def digitsDecode : Bytes → Option (List (Fin 15))
  | [] => some []
  | [b] =>
    match nibDigit? (lo b) with
    | none => none
    | some d₁ =>
      if hi b = 15 then some [d₁]
      else (nibDigit? (hi b)).map fun d₂ => [d₁, d₂]
  | b :: b' :: bs =>
    match nibDigit? (lo b), nibDigit? (hi b), digitsDecode (b' :: bs) with
    | some d₁, some d₂, some ds => some (d₁ :: d₂ :: ds)
    | _, _, _ => none

theorem fifteen_ne_digitNib (d : Fin 15) : (15 : Fin 16) ≠ digitNib d := by
  intro h; have := congrArg Fin.val h; simp [digitNib] at this; omega

theorem digitsDecode_digitsEncode (ds : List (Fin 15)) :
    digitsDecode (digitsEncode ds) = some ds := by
  induction ds using digitsEncode.induct with
  | case1 => rfl
  | case2 d => simp [digitsEncode, digitsDecode]
  | case3 d₁ d₂ ds ih =>
    cases ds with
    | nil =>
      simp only [digitsEncode, digitsDecode, lo_ofNibbles, hi_ofNibbles, nibDigit?_digitNib]
      simp [Ne.symm (fifteen_ne_digitNib d₂)]
    | cons d₃ ds =>
      cases ds with
      | nil => simp_all [digitsEncode, digitsDecode]
      | cons d₄ ds => simp_all [digitsEncode, digitsDecode]

@[simp] theorem length_digitsEncode (ds : List (Fin 15)) :
    (digitsEncode ds).length = (ds.length + 1) / 2 := by
  induction ds using digitsEncode.induct with
  | case1 => rfl
  | case2 d => simp [digitsEncode]
  | case3 d₁ d₂ ds ih => simp [digitsEncode, ih]; omega

theorem digitsEncode_ne_nil {ds : List (Fin 15)} (h : ds ≠ []) : digitsEncode ds ≠ [] := by
  intro h'
  have := length_digitsEncode ds
  rw [h'] at this
  cases ds with
  | nil => exact h rfl
  | cons d ds => simp at this; omega

/-- Decodes a sequence of items by repeated application of `p` (with fuel, so that `decodeAll`
is structurally recursive). -/
def decodeAll {α : Type} (p : Bytes → Option (α × Bytes)) : Nat → Bytes → Option (List α)
  | _, [] => some []
  | 0, _ => none
  | n + 1, bs =>
    match p bs with
    | some (e, r) => (decodeAll p n r).map (e :: ·)
    | none => none

theorem decodeAll_flatMap {α : Type} (p : Bytes → Option (α × Bytes)) (enc : α → Bytes)
    (P : α → Prop) (hp : ∀ e r, P e → p (enc e ++ r) = some (e, r))
    (hne : ∀ e, P e → enc e ≠ []) :
    ∀ (es : List α), (∀ e ∈ es, P e) → ∀ n, es.length ≤ n →
      decodeAll p n (es.flatMap enc) = some es := by
  intro es
  induction es with
  | nil => intro _ n _; simp [decodeAll]
  | cons e es ih =>
    intro hw n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 : P e := hw e (by simp)
    have h2 : ∀ x ∈ es, P x := fun x hx => hw x (by simp [hx])
    have hne' : enc e ++ es.flatMap enc ≠ [] := by
      intro h; exact hne e h1 (List.append_eq_nil_iff.mp h).1
    simp only [List.flatMap_cons]
    cases hh : enc e ++ es.flatMap enc with
    | nil => exact absurd hh hne'
    | cons a b =>
      rw [← hh, decodeAll, hp e _ h1]
      · simp [ih h2 m (by simp at hn; omega)]
      · exact hne'

theorem length_le_flatMap {α : Type} (enc : α → Bytes) (P : α → Prop) (hne : ∀ e, P e → enc e ≠ []) :
    ∀ (es : List α), (∀ e ∈ es, P e) → es.length ≤ (es.flatMap enc).length := by
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro hw
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : 0 < (enc e).length :=
      List.length_pos_iff.mpr (hne e (hw e (by simp)))
    have := ih (fun x hx => hw x (by simp [hx]))
    omega

/-! ### Emergency number list (9.11.3.23, TS 24.008 clause 10.5.3.13) -/

/-- One emergency number: the Emergency Service Category Value (octet 4, bits 5 to 1, coded as
bits 5 to 1 of the Service category IE of clause 10.5.4.33: police, ambulance, fire brigade,
marine guard, mountain rescue, manually and automatically initiated eCall in bits 1 to 7) and
the number digits. Octet 4 bits 8 to 6 are spare (zero). -/
structure EmergencyNumber where
  serviceCategory : Fin 32
  digits : List (Fin 15)
  deriving Repr, DecidableEq

namespace EmergencyNumber

def decCat (o : UInt8) : Fin 32 := ⟨field o 1 5, by simpa using field_lt o 1 5⟩

/-- At least one digit octet (the IE has at least 5 octets) and a length octet that fits. -/
def wf (e : EmergencyNumber) : Prop :=
  e.digits ≠ [] ∧ 1 + (digitsEncode e.digits).length < 256

/-- Length octet (category octet and digit octets), category octet, digit octets. -/
def encode (e : EmergencyNumber) : Bytes :=
  lv (octet e.serviceCategory.val :: digitsEncode e.digits)

/-- Reads one entry off the front; the length counts the category octet and the digit octets. -/
def decodePrefix (bs : Bytes) : Option (EmergencyNumber × Bytes) :=
  match takeLv bs with
  | some (o :: db, r) =>
    if db = [] then none else (digitsDecode db).map fun d => (⟨decCat o, d⟩, r)
  | _ => none

theorem decodePrefix_encode (e : EmergencyNumber) (h : e.wf) (r : Bytes) :
    decodePrefix (e.encode ++ r) = some (e, r) := by
  obtain ⟨c, ds⟩ := e
  obtain ⟨hne, hb⟩ := h
  have hb : 1 + (digitsEncode ds).length < 256 := hb
  have hne : ds ≠ [] := hne
  have hc := c.isLt
  have hf : decCat (octet c.val) = c := by
    apply Fin.ext
    simp only [decCat]
    rw [field_octet (by omega)]; simp <;> omega
  have hdb : digitsEncode ds ≠ [] := digitsEncode_ne_nil hne
  have hlen : (octet c.val :: digitsEncode ds).length < 256 := by
    simp only [List.length_cons]; omega
  simp only [encode, decodePrefix, takeLv_lv hlen, hdb, ite_false, hf, digitsDecode_digitsEncode]
  rfl

end EmergencyNumber

/-- The Emergency number list IE: a sequence of entries. The IE has a minimum length of 5 and a
maximum length of 50 octets, i.e. 3 to 48 octets for the value part. -/
structure EmergencyNumberList where
  entries : List EmergencyNumber
  deriving Repr, DecidableEq

namespace EmergencyNumberList

def encode (l : EmergencyNumberList) : Bytes := l.entries.flatMap EmergencyNumber.encode

def wf (l : EmergencyNumberList) : Prop :=
  (∀ e ∈ l.entries, e.wf) ∧ 3 ≤ l.encode.length ∧ l.encode.length ≤ 48

def decode (bs : Bytes) : Option EmergencyNumberList :=
  if 3 ≤ bs.length ∧ bs.length ≤ 48 then
    (decodeAll EmergencyNumber.decodePrefix bs.length bs).map (⟨·⟩)
  else none

theorem encode_ne_nil (e : EmergencyNumber) : e.encode ≠ [] := by
  simp [EmergencyNumber.encode, lv]

theorem decode_encode (l : EmergencyNumberList) (h : l.wf) : decode l.encode = some l := by
  obtain ⟨hw, h3, h48⟩ := h
  have hl := length_le_flatMap EmergencyNumber.encode EmergencyNumber.wf
    (fun e _ => encode_ne_nil e) l.entries hw
  simp only [decode, h3, h48, and_self, ite_true]
  have := decodeAll_flatMap EmergencyNumber.decodePrefix EmergencyNumber.encode
    EmergencyNumber.wf (fun e r h => EmergencyNumber.decodePrefix_encode e h r)
    (fun e _ => encode_ne_nil e) l.entries hw l.encode.length hl
  simp only [encode] at this ⊢
  rw [this]; rfl

end EmergencyNumberList

-- Number "112" with service category "police" (bit 1), digits 1,1,2 in BCD:
-- length 3 (category octet and two digit octets), category 01, digits 11 F2.
#guard EmergencyNumberList.encode ⟨[⟨1, [1, 1, 2]⟩]⟩ = [3, 0x01, 0x11, 0xF2]
#guard (EmergencyNumberList.decode [3, 0x01, 0x11, 0xF2]) = some ⟨[⟨1, [1, 1, 2]⟩]⟩
-- Spare bits of the category octet are ignored.
#guard (EmergencyNumberList.decode [3, 0xE1, 0x11, 0xF2]) = some ⟨[⟨1, [1, 1, 2]⟩]⟩
-- Digits `*`, `#`, a, b, c (1010 to 1110) are numbers digits as well.
#guard EmergencyNumberList.encode ⟨[⟨2, [10, 11, 12, 13, 14]⟩]⟩ = [4, 0x02, 0xBA, 0xDC, 0xFE]
#guard (EmergencyNumberList.decode [4, 0x02, 0xBA, 0xDC, 0xFE]) = some ⟨[⟨2, [10, 11, 12, 13, 14]⟩]⟩
-- Two numbers: 112 (police) and 999 (ambulance, bit 2).
#guard (EmergencyNumberList.decode [3, 0x01, 0x11, 0xF2, 3, 0x02, 0x99, 0xF9]) =
  some ⟨[⟨1, [1, 1, 2]⟩, ⟨2, [9, 9, 9]⟩]⟩
-- Shorter than 3 octets, an entry without digits and a truncated entry are rejected.
#guard (EmergencyNumberList.decode [1, 0x01]).isNone
#guard (EmergencyNumberList.decode []).isNone
#guard (EmergencyNumberList.decode [2, 0x01, 0x11, 0xF2]).isNone
-- More than 48 octets are rejected.
#guard (EmergencyNumberList.decode (List.replicate 12 [3, 0x01, 0x11, 0xF2] |>.flatten |>.append [0])).isNone

/-! ### Extended emergency number list (9.11.3.26, TS 24.301 clause 9.9.3.37A) -/

/-- One entry of the Extended emergency number list: the number digits and the sub-services
field of the associated emergency service URN ("urn:service:sos.<sub-services>"; empty for
"urn:service:sos"). The sub-services characters are coded in the GSM 7 bit default alphabet with
the padding and bit-fill of TS 23.038 clause 6.1.2.3.1 (first character in the first octet); the
octets are kept as they are. -/
structure ExtendedEmergencyNumber where
  digits : List (Fin 15)
  subServices : Bytes
  deriving Repr, DecidableEq

namespace ExtendedEmergencyNumber

/-- At least one digit octet (the IE has at least 7 octets), both lengths fit in an octet. -/
def wf (e : ExtendedEmergencyNumber) : Prop :=
  e.digits ≠ [] ∧ (digitsEncode e.digits).length < 256 ∧ e.subServices.length < 256

/-- Length of the number digits, the digits, length of the sub-services field, the sub-services
field. -/
def encode (e : ExtendedEmergencyNumber) : Bytes :=
  lv (digitsEncode e.digits) ++ lv e.subServices

def decodePrefix (bs : Bytes) : Option (ExtendedEmergencyNumber × Bytes) :=
  match takeLv bs with
  | some (db, r) =>
    if db = [] then none
    else
      match digitsDecode db, takeLv r with
      | some d, some (sub, r') => some (⟨d, sub⟩, r')
      | _, _ => none
  | none => none

theorem decodePrefix_encode (e : ExtendedEmergencyNumber) (h : e.wf) (r : Bytes) :
    decodePrefix (e.encode ++ r) = some (e, r) := by
  obtain ⟨ds, sub⟩ := e
  obtain ⟨hne, hb, hs⟩ := h
  have hdb : digitsEncode ds ≠ [] := digitsEncode_ne_nil hne
  simp only [encode, List.append_assoc, decodePrefix, takeLv_lv hb, hdb, ite_false,
    digitsDecode_digitsEncode, takeLv_lv hs]

theorem encode_ne_nil (e : ExtendedEmergencyNumber) : e.encode ≠ [] := by
  simp [encode, lv]

end ExtendedEmergencyNumber

/-- Value part of the Extended emergency number list IE (type 6, minimum length 7 and maximum
length 65538 octets, i.e. 4 to 65535 octets for the value part): octet 4 holds the Extended
Emergency Number List Validity (EENLV) in bit 1 (bits 8 to 2 spare, zero), followed by the
emergency numbers. -/
structure ExtendedEmergencyNumberList where
  /-- EENLV: `false` (0) the list is valid in the country of the PLMN from which the IE is
  received, `true` (1) the list is valid only in that PLMN. -/
  validOnlyInPlmn : Bool
  entries : List ExtendedEmergencyNumber
  deriving Repr, DecidableEq

namespace ExtendedEmergencyNumberList

def encode (l : ExtendedEmergencyNumberList) : Bytes :=
  octet (b2n l.validOnlyInPlmn) :: l.entries.flatMap ExtendedEmergencyNumber.encode

def wf (l : ExtendedEmergencyNumberList) : Prop :=
  (∀ e ∈ l.entries, e.wf) ∧ 4 ≤ l.encode.length ∧ l.encode.length ≤ 65535

def decode : Bytes → Option ExtendedEmergencyNumberList
  | [] => none
  | o :: rest =>
    if 4 ≤ rest.length + 1 ∧ rest.length + 1 ≤ 65535 then
      (decodeAll ExtendedEmergencyNumber.decodePrefix rest.length rest).map
        fun es => ⟨bit o 1, es⟩
    else none

theorem decode_encode (l : ExtendedEmergencyNumberList) (h : l.wf) :
    decode l.encode = some l := by
  obtain ⟨b, es⟩ := l
  obtain ⟨hw, h4, h65⟩ := h
  simp only [encode, List.length_cons] at h4 h65
  have hl := length_le_flatMap ExtendedEmergencyNumber.encode ExtendedEmergencyNumber.wf
    (fun e _ => ExtendedEmergencyNumber.encode_ne_nil e) es hw
  have hd := decodeAll_flatMap ExtendedEmergencyNumber.decodePrefix ExtendedEmergencyNumber.encode
    ExtendedEmergencyNumber.wf (fun e r h => ExtendedEmergencyNumber.decodePrefix_encode e h r)
    (fun e _ => ExtendedEmergencyNumber.encode_ne_nil e) es hw
    (es.flatMap ExtendedEmergencyNumber.encode).length hl
  have hb : bit (octet (b2n b)) 1 = b := by
    have := b2n_le b
    apply bit_of_field
    rw [field_octet (by omega)]
    cases b <;> simp [b2n]
  simp only [encode, decode, h4, h65, and_self, ite_true, hd, hb]
  rfl

end ExtendedEmergencyNumberList

-- The sub-services field below is the GSM 7 bit packing of "gas" (g = 0x67, a = 0x61,
-- s = 0x73; septets packed from the least significant bit): E7 F0 1C.
-- EENLV = 1 (valid only in the PLMN), number "112" (digits 11 F2), sub-services "gas".
#guard ExtendedEmergencyNumberList.encode ⟨true, [⟨[1, 1, 2], [0xE7, 0xF0, 0x1C]⟩]⟩ =
  [0x01, 0x02, 0x11, 0xF2, 0x03, 0xE7, 0xF0, 0x1C]
#guard ExtendedEmergencyNumberList.decode [0x01, 0x02, 0x11, 0xF2, 0x03, 0xE7, 0xF0, 0x1C] =
  some ⟨true, [⟨[1, 1, 2], [0xE7, 0xF0, 0x1C]⟩]⟩
-- Minimal IE: EENLV 0, one number "1" without sub-services (octets 4 to 7: 00, 01, F1, 00).
#guard ExtendedEmergencyNumberList.decode [0x00, 0x01, 0xF1, 0x00] =
  some ⟨false, [⟨[1], []⟩]⟩
-- Spare bits of octet 4 are ignored; two entries.
#guard ExtendedEmergencyNumberList.decode [0xFE, 0x02, 0x11, 0xF2, 0x00, 0x01, 0x91, 0x00] =
  some ⟨false, [⟨[1, 1, 2], []⟩, ⟨[1, 9], []⟩]⟩
-- Too short (3 octets of value), no digit octet, truncated sub-services are rejected.
#guard (ExtendedEmergencyNumberList.decode [0x00, 0x01, 0xF1]).isNone
#guard (ExtendedEmergencyNumberList.decode [0x00, 0x00, 0x00, 0x00]).isNone
#guard (ExtendedEmergencyNumberList.decode [0x00, 0x01, 0xF1, 0x02, 0x00]).isNone

-- Requirement IDs: the 24.008 clauses 10.5.3.2.2, 10.5.3.1.1, 10.5.3.1, 10.5.3.12, 10.5.3.13
-- and the 24.301 clause 9.9.3.37A have none (no normative keyword outside notes, which the
-- extraction skips), so there is nothing to waive for them.
-- Linked (10): REQ-24008-10.5.5.10-001, REQ-24008-10.5.5.32-001 to -005,
-- REQ-24301-9.9.2.1-001 and -002, REQ-24301-9.9.3.23-001, REQ-24301-9.9.3.4-001.

end FiveGLean.TS24501.IE.Mm1
