/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A

/-!
# TS 24.501 clause 9.11.3 (part C): octet-structured IEs

* 9.11.3.5 5GS network feature support
* 9.11.3.6 5GS registration result
* 9.11.3.9A 5GS update type
* 9.11.3.12 Additional 5G security information
* 9.11.3.12A Additional information requested
* 9.11.3.18 Configuration update indication (half octet)
* 9.11.3.20 De-registration type (half octet)

The structures are generated from the figures: each field has the position of the
figure (octet, lowest bit) and the spare bits are zero when encoding and ignored when decoding.
-/

namespace FiveGLean.TS24501.IE.Mm1

open FiveGLean.Core FiveGLean.Core.Bytes

/-- Value part of the 5GS network feature support IE (octets 3 to 6; octets that are not included are read as zero). -/
structure NetworkFeatureSupport where
  /-- IMS voice over PS session over 3GPP access (octet 3, bit 1) -/
  imsVoPs3gpp : Bool
  /-- IMS voice over PS session over non-3GPP access (octet 3, bit 2) -/
  imsVoPsN3gpp : Bool
  /-- Emergency service support for 3GPP access (octet 3, bits 4-3): 0 not supported, 1 NR only, 2 E-UTRA only, 3 both -/
  emc : Fin 4
  /-- Emergency services fallback for 3GPP access (octet 3, bits 6-5): 0 not supported, 1 NR only, 2 E-UTRA only, 3 both -/
  emf : Fin 4
  /-- Interworking without N26 (octet 3, bit 7) -/
  iwkN26 : Bool
  /-- MPS indicator (octet 3, bit 8) -/
  mpsi : Bool
  /-- Emergency services over non-3GPP access (octet 4, bit 1) -/
  emcn3 : Bool
  /-- MCS indicator (octet 4, bit 2) -/
  mcsi : Bool
  /-- Restriction on enhanced coverage (octet 4, bits 4-3), meaning depends on WB-N1 or NB-N1 mode; 3 is reserved -/
  restrictEc : Fin 4
  /-- Control plane CIoT 5GS optimization (octet 4, bit 5) -/
  cpCiot : Bool
  /-- N3 data transfer (octet 4, bit 6): note the polarity, 0 means supported -/
  n3Data : Bool
  /-- IP header compression for control plane CIoT (octet 4, bit 7) -/
  iphcCpCiot : Bool
  /-- User plane CIoT 5GS optimization (octet 4, bit 8) -/
  upCiot : Bool
  /-- Location services via 5GC (octet 5, bit 1) -/
  lcs : Bool
  /-- ATSSS support (octet 5, bit 2) -/
  atsInd : Bool
  /-- Ethernet header compression for control plane CIoT (octet 5, bit 3) -/
  ehcCpCiot : Bool
  /-- N1 NAS signalling connection release (octet 5, bit 4) -/
  ncr : Bool
  /-- Paging indication for voice services (octet 5, bit 5) -/
  piv : Bool
  /-- Reject paging request (octet 5, bit 6) -/
  rpr : Bool
  /-- Paging restriction (octet 5, bit 7) -/
  pr : Bool
  /-- Unavailability period (octet 5, bit 8) -/
  unPer : Bool
  /-- Non-3GPP access path switching (octet 6, bit 1) -/
  naps : Bool
  /-- LCS-UPP user plane positioning (octet 6, bit 2) -/
  lcsUpp : Bool
  /-- SUPL user plane positioning (octet 6, bit 3) -/
  supl : Bool
  /-- Ranging and sidelink positioning (octet 6, bit 4) -/
  rslp : Bool
  /-- Multiple LCS secured user plane connections (octet 6, bit 5) -/
  mlcsup : Bool
  /-- ExtendedFacility IE for 5G LCS (octet 6, bit 6) -/
  ef5l : Bool
  deriving Repr, DecidableEq

namespace NetworkFeatureSupport

/-- Octet 3 (spare bits zero). -/
def val0 (x : NetworkFeatureSupport) : Nat := b2n x.imsVoPs3gpp + 2 * b2n x.imsVoPsN3gpp + 4 * x.emc.val + 16 * x.emf.val + 64 * b2n x.iwkN26 + 128 * b2n x.mpsi

/-- Octet 4 (spare bits zero). -/
def val1 (x : NetworkFeatureSupport) : Nat := b2n x.emcn3 + 2 * b2n x.mcsi + 4 * x.restrictEc.val + 16 * b2n x.cpCiot + 32 * b2n x.n3Data + 64 * b2n x.iphcCpCiot + 128 * b2n x.upCiot

/-- Octet 5 (spare bits zero). -/
def val2 (x : NetworkFeatureSupport) : Nat := b2n x.lcs + 2 * b2n x.atsInd + 4 * b2n x.ehcCpCiot + 8 * b2n x.ncr + 16 * b2n x.piv + 32 * b2n x.rpr + 64 * b2n x.pr + 128 * b2n x.unPer

/-- Octet 6 (spare bits zero). -/
def val3 (x : NetworkFeatureSupport) : Nat := b2n x.naps + 2 * b2n x.lcsUpp + 4 * b2n x.supl + 8 * b2n x.rslp + 16 * b2n x.mlcsup + 32 * b2n x.ef5l

theorem val_lt (x : NetworkFeatureSupport) : x.val0 < 256 ∧ x.val1 < 256 ∧ x.val2 < 256 ∧ x.val3 < 256 := by
  have := b2n_le x.imsVoPs3gpp
  have := b2n_le x.imsVoPsN3gpp
  have := x.emc.isLt
  have := x.emf.isLt
  have := b2n_le x.iwkN26
  have := b2n_le x.mpsi
  have := b2n_le x.emcn3
  have := b2n_le x.mcsi
  have := x.restrictEc.isLt
  have := b2n_le x.cpCiot
  have := b2n_le x.n3Data
  have := b2n_le x.iphcCpCiot
  have := b2n_le x.upCiot
  have := b2n_le x.lcs
  have := b2n_le x.atsInd
  have := b2n_le x.ehcCpCiot
  have := b2n_le x.ncr
  have := b2n_le x.piv
  have := b2n_le x.rpr
  have := b2n_le x.pr
  have := b2n_le x.unPer
  have := b2n_le x.naps
  have := b2n_le x.lcsUpp
  have := b2n_le x.supl
  have := b2n_le x.rslp
  have := b2n_le x.mlcsup
  have := b2n_le x.ef5l
  simp only [val0, val1, val2, val3]
  omega

/-- The value of the octets (spare bits are ignored). -/
def ofOctets (o0 o1 o2 o3 : UInt8) : NetworkFeatureSupport where
  imsVoPs3gpp := bit o0 1
  imsVoPsN3gpp := bit o0 2
  emc := ⟨field o0 3 2, by simpa using field_lt o0 3 2⟩
  emf := ⟨field o0 5 2, by simpa using field_lt o0 5 2⟩
  iwkN26 := bit o0 7
  mpsi := bit o0 8
  emcn3 := bit o1 1
  mcsi := bit o1 2
  restrictEc := ⟨field o1 3 2, by simpa using field_lt o1 3 2⟩
  cpCiot := bit o1 5
  n3Data := bit o1 6
  iphcCpCiot := bit o1 7
  upCiot := bit o1 8
  lcs := bit o2 1
  atsInd := bit o2 2
  ehcCpCiot := bit o2 3
  ncr := bit o2 4
  piv := bit o2 5
  rpr := bit o2 6
  pr := bit o2 7
  unPer := bit o2 8
  naps := bit o3 1
  lcsUpp := bit o3 2
  supl := bit o3 3
  rslp := bit o3 4
  mlcsup := bit o3 5
  ef5l := bit o3 6

theorem ofOctets_val (x : NetworkFeatureSupport) :
    ofOctets (octet x.val0) (octet x.val1) (octet x.val2) (octet x.val3) = x := by
  obtain ⟨imsVoPs3gpp, imsVoPsN3gpp, emc, emf, iwkN26, mpsi, emcn3, mcsi, restrictEc, cpCiot, n3Data, iphcCpCiot, upCiot, lcs, atsInd, ehcCpCiot, ncr, piv, rpr, pr, unPer, naps, lcsUpp, supl, rslp, mlcsup, ef5l⟩ := x
  have hv := val_lt ⟨imsVoPs3gpp, imsVoPsN3gpp, emc, emf, iwkN26, mpsi, emcn3, mcsi, restrictEc, cpCiot, n3Data, iphcCpCiot, upCiot, lcs, atsInd, ehcCpCiot, ncr, piv, rpr, pr, unPer, naps, lcsUpp, supl, rslp, mlcsup, ef5l⟩
  simp only [val0, val1, val2, val3] at hv ⊢
  have := b2n_le imsVoPs3gpp
  have := b2n_le imsVoPsN3gpp
  have := emc.isLt
  have := emf.isLt
  have := b2n_le iwkN26
  have := b2n_le mpsi
  have := b2n_le emcn3
  have := b2n_le mcsi
  have := restrictEc.isLt
  have := b2n_le cpCiot
  have := b2n_le n3Data
  have := b2n_le iphcCpCiot
  have := b2n_le upCiot
  have := b2n_le lcs
  have := b2n_le atsInd
  have := b2n_le ehcCpCiot
  have := b2n_le ncr
  have := b2n_le piv
  have := b2n_le rpr
  have := b2n_le pr
  have := b2n_le unPer
  have := b2n_le naps
  have := b2n_le lcsUpp
  have := b2n_le supl
  have := b2n_le rslp
  have := b2n_le mlcsup
  have := b2n_le ef5l
  simp only [ofOctets, NetworkFeatureSupport.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end NetworkFeatureSupport

namespace NetworkFeatureSupport

/-- Octets 3 to 6 of the value part, shortened to the shortest length that the receiver
reads back unchanged: octets 4 to 6 are omitted while they are zero. -/
@[req "REQ-24501-9.11.3.5-004"]
def encode (x : NetworkFeatureSupport) : Bytes :=
  octet x.val0 ::
    if x.val1 = 0 ∧ x.val2 = 0 ∧ x.val3 = 0 then []
    else octet x.val1 ::
      (if x.val2 = 0 ∧ x.val3 = 0 then []
       else octet x.val2 :: (if x.val3 = 0 then [] else [octet x.val3]))

/-- "If the length of the contents is set to one, then the UE shall interpret this as a
receipt of an information element with all bits of octet 4, octet 5 and octet 6 coded as
zero" (and likewise for two and three). Lengths 1 to 4 are accepted. -/
@[req "REQ-24501-9.11.3.5-001" "REQ-24501-9.11.3.5-002" "REQ-24501-9.11.3.5-003"]
def decode : Bytes → Option NetworkFeatureSupport
  | [a] => some (ofOctets a 0 0 0)
  | [a, b] => some (ofOctets a b 0 0)
  | [a, b, c] => some (ofOctets a b c 0)
  | [a, b, c, d] => some (ofOctets a b c d)
  | _ => none

theorem decode_encode (x : NetworkFeatureSupport) : decode x.encode = some x := by
  have hv := val_lt x
  have key := ofOctets_val x
  have h0 : (octet 0 : UInt8) = 0 := rfl
  by_cases h3 : x.val3 = 0
  · by_cases h2 : x.val2 = 0
    · by_cases h1 : x.val1 = 0
      · simp [encode, decode, h1, h2, h3, h0] at key ⊢
        exact key
      · simp [encode, decode, h1, h2, h3, h0] at key ⊢
        exact key
    · by_cases h1 : x.val1 = 0 <;> simp [encode, decode, h1, h2, h3, h0] at key ⊢ <;> exact key
  · by_cases h2 : x.val2 = 0 <;> by_cases h1 : x.val1 = 0 <;>
      simp [encode, decode, h1, h2, h3, h0] at key ⊢ <;> exact key

end NetworkFeatureSupport

-- MPSI, IWK N26 and IMS-VoPS-3GPP: octet 3 = 1100 0001; the shortest form has one octet.
#guard (NetworkFeatureSupport.decode [0xC1]).map NetworkFeatureSupport.encode = some [0xC1]
#guard (NetworkFeatureSupport.decode [0xC1, 0, 0]).map NetworkFeatureSupport.encode = some [0xC1]
-- octet 4 bit 8 (5G-UP CIoT) and octet 6 bit 1 (NAPS)
#guard (NetworkFeatureSupport.decode [0x00, 0x80, 0x00, 0x01]).map NetworkFeatureSupport.encode =
  some [0x00, 0x80, 0x00, 0x01]
#guard (NetworkFeatureSupport.decode [0x00, 0x80, 0x00, 0x01]).map (·.naps) = some true
-- EMC = 11 (NR and E-UTRA), EMF = 01: octet 3 = 0001 1100
#guard (NetworkFeatureSupport.decode [0x1C]).map (fun x => (x.emc.val, x.emf.val)) = some (3, 1)
#guard NetworkFeatureSupport.decode [] = none
#guard NetworkFeatureSupport.decode [0, 0, 0, 0, 0] = none

/-- Value part of the 5GS registration result IE (octet 3). -/
structure RegistrationResult where
  /-- 5GS registration result value (bits 3-1), raw: 1 3GPP access, 2 non-3GPP access, 3 both, 7 reserved; see `RegistrationResult.access` -/
  result : Fin 8
  /-- SMS over NAS transport allowed (bit 4) -/
  smsAllowed : Bool
  /-- Network slice-specific authentication and authorization is to be performed (bit 5) -/
  nssaaToBePerformed : Bool
  /-- Emergency registered (bit 6) -/
  emergencyRegistered : Bool
  /-- Disaster roaming registration result value (bit 7): the request for registration for disaster roaming service was accepted as registration not for disaster roaming service -/
  disasterRoaming : Bool
  deriving Repr, DecidableEq

namespace RegistrationResult

/-- Octet 3 (spare bits zero). -/
def val0 (x : RegistrationResult) : Nat := x.result.val + 8 * b2n x.smsAllowed + 16 * b2n x.nssaaToBePerformed + 32 * b2n x.emergencyRegistered + 64 * b2n x.disasterRoaming

theorem val_lt (x : RegistrationResult) : x.val0 < 256 := by
  have := x.result.isLt
  have := b2n_le x.smsAllowed
  have := b2n_le x.nssaaToBePerformed
  have := b2n_le x.emergencyRegistered
  have := b2n_le x.disasterRoaming
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : RegistrationResult where
  result := ⟨field o0 1 3, by simpa using field_lt o0 1 3⟩
  smsAllowed := bit o0 4
  nssaaToBePerformed := bit o0 5
  emergencyRegistered := bit o0 6
  disasterRoaming := bit o0 7

theorem ofOctets_val (x : RegistrationResult) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨result, smsAllowed, nssaaToBePerformed, emergencyRegistered, disasterRoaming⟩ := x
  have hv := val_lt ⟨result, smsAllowed, nssaaToBePerformed, emergencyRegistered, disasterRoaming⟩
  simp only [val0] at hv ⊢
  have := result.isLt
  have := b2n_le smsAllowed
  have := b2n_le nssaaToBePerformed
  have := b2n_le emergencyRegistered
  have := b2n_le disasterRoaming
  simp only [ofOctets, RegistrationResult.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end RegistrationResult

namespace RegistrationResult

inductive Access where
  | threeGpp | nonThreeGpp | both
  deriving Repr, DecidableEq

/-- "All other values are unused and shall be treated as "3GPP access", if received by the UE"
(this includes the reserved value 111 and 000). -/
@[req "REQ-24501-9.11.3.6-001"]
def access (x : RegistrationResult) : Access :=
  match x.result.val with
  | 2 => .nonThreeGpp
  | 3 => .both
  | _ => .threeGpp

/-- "Bit 8 of octet 3 is spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.6-002"]
def encode (x : RegistrationResult) : Bytes := [octet x.val0]

def decode : Bytes → Option RegistrationResult
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : RegistrationResult) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end RegistrationResult

-- 3GPP access, SMS allowed, emergency registered: 0010 1001.
#guard (RegistrationResult.decode [0x29]).map (fun x => (x.result.val, x.smsAllowed, x.emergencyRegistered,
  x.nssaaToBePerformed)) = some (1, true, true, false)
#guard (RegistrationResult.decode [0x07]).map RegistrationResult.access = some .threeGpp
#guard (RegistrationResult.decode [0x03]).map RegistrationResult.access = some .both
#guard (RegistrationResult.decode [0x29]).map RegistrationResult.encode = some [0x29]

/-- Value part of the 5GS update type IE (octet 3). -/
structure UpdateType where
  /-- SMS over NAS transport requested (bit 1) -/
  smsRequested : Bool
  /-- NG-RAN radio capability update needed (bit 2) -/
  ngRanRcu : Bool
  /-- 5GS preferred CIoT network behaviour (bits 4-3): 0 no additional information, 1 control plane CIoT 5GS optimization, 2 user plane CIoT 5GS optimization, 3 reserved -/
  pnbCiot5gs : Fin 4
  /-- EPS preferred CIoT network behaviour (bits 6-5): 0 no additional information, 1 control plane CIoT EPS optimization, 2 user plane CIoT EPS optimization, 3 reserved -/
  pnbCiotEps : Fin 4
  deriving Repr, DecidableEq

namespace UpdateType

/-- Octet 3 (spare bits zero). -/
def val0 (x : UpdateType) : Nat := b2n x.smsRequested + 2 * b2n x.ngRanRcu + 4 * x.pnbCiot5gs.val + 16 * x.pnbCiotEps.val

theorem val_lt (x : UpdateType) : x.val0 < 256 := by
  have := b2n_le x.smsRequested
  have := b2n_le x.ngRanRcu
  have := x.pnbCiot5gs.isLt
  have := x.pnbCiotEps.isLt
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : UpdateType where
  smsRequested := bit o0 1
  ngRanRcu := bit o0 2
  pnbCiot5gs := ⟨field o0 3 2, by simpa using field_lt o0 3 2⟩
  pnbCiotEps := ⟨field o0 5 2, by simpa using field_lt o0 5 2⟩

theorem ofOctets_val (x : UpdateType) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨smsRequested, ngRanRcu, pnbCiot5gs, pnbCiotEps⟩ := x
  have hv := val_lt ⟨smsRequested, ngRanRcu, pnbCiot5gs, pnbCiotEps⟩
  simp only [val0] at hv ⊢
  have := b2n_le smsRequested
  have := b2n_le ngRanRcu
  have := pnbCiot5gs.isLt
  have := pnbCiotEps.isLt
  simp only [ofOctets, UpdateType.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end UpdateType

namespace UpdateType

/-- "Bits 7 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.9A-001"]
def encode (x : UpdateType) : Bytes := [octet x.val0]

def decode : Bytes → Option UpdateType
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : UpdateType) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end UpdateType

-- SMS requested and control plane CIoT 5GS optimization: 0000 0101.
#guard (UpdateType.decode [0x05]).map (fun x => (x.smsRequested, x.ngRanRcu, x.pnbCiot5gs.val,
  x.pnbCiotEps.val)) = some (true, false, 1, 0)
#guard (UpdateType.decode [0x05]).map UpdateType.encode = some [0x05]

/-- Value part of the Additional 5G security information IE (octet 3). -/
structure AdditionalSecurityInformation where
  /-- Horizontal derivation parameter: KAMF derivation is required (bit 1) -/
  hdp : Bool
  /-- Retransmission of the initial NAS message requested (bit 2) -/
  rinmr : Bool
  deriving Repr, DecidableEq

namespace AdditionalSecurityInformation

/-- Octet 3 (spare bits zero). -/
def val0 (x : AdditionalSecurityInformation) : Nat := b2n x.hdp + 2 * b2n x.rinmr

theorem val_lt (x : AdditionalSecurityInformation) : x.val0 < 256 := by
  have := b2n_le x.hdp
  have := b2n_le x.rinmr
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : AdditionalSecurityInformation where
  hdp := bit o0 1
  rinmr := bit o0 2

theorem ofOctets_val (x : AdditionalSecurityInformation) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨hdp, rinmr⟩ := x
  have hv := val_lt ⟨hdp, rinmr⟩
  simp only [val0] at hv ⊢
  have := b2n_le hdp
  have := b2n_le rinmr
  simp only [ofOctets, AdditionalSecurityInformation.mk.injEq]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end AdditionalSecurityInformation

namespace AdditionalSecurityInformation

/-- "Bits 3 to 8 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.12-001"]
def encode (x : AdditionalSecurityInformation) : Bytes := [octet x.val0]

def decode : Bytes → Option AdditionalSecurityInformation
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : AdditionalSecurityInformation) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end AdditionalSecurityInformation

#guard (AdditionalSecurityInformation.decode [0x03]).map (fun x => (x.hdp, x.rinmr)) =
  some (true, true)
#guard AdditionalSecurityInformation.encode ⟨false, true⟩ = [0x02]

/-- Value part of the Additional information requested IE (octet 3). -/
structure AdditionalInformationRequested where
  /-- Ciphering keys for ciphered broadcast assistance data requested (bit 1) -/
  cipherKey : Bool
  deriving Repr, DecidableEq

namespace AdditionalInformationRequested

/-- Octet 3 (spare bits zero). -/
def val0 (x : AdditionalInformationRequested) : Nat := b2n x.cipherKey

theorem val_lt (x : AdditionalInformationRequested) : x.val0 < 256 := by
  have := b2n_le x.cipherKey
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : AdditionalInformationRequested where
  cipherKey := bit o0 1

theorem ofOctets_val (x : AdditionalInformationRequested) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨cipherKey⟩ := x
  have hv := val_lt ⟨cipherKey⟩
  simp only [val0] at hv ⊢
  have := b2n_le cipherKey
  simp only [ofOctets, AdditionalInformationRequested.mk.injEq]
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

end AdditionalInformationRequested

namespace AdditionalInformationRequested

/-- "Bits 8 to 2 of octet 3 are spare and shall be coded as zero." -/
@[req "REQ-24501-9.11.3.12A-001"]
def encode (x : AdditionalInformationRequested) : Bytes := [octet x.val0]

def decode : Bytes → Option AdditionalInformationRequested
  | [o] => some (ofOctets o)
  | _ => none

theorem decode_encode (x : AdditionalInformationRequested) : decode x.encode = some x := by
  simp [encode, decode, ofOctets_val]

end AdditionalInformationRequested

#guard AdditionalInformationRequested.encode ⟨true⟩ = [0x01]
#guard (AdditionalInformationRequested.decode [0xFE]).map (·.cipherKey) = some false

/-- Configuration update indication IE (type 1: half octet, bit 4 and 3 spare). -/
structure ConfigurationUpdateIndication where
  /-- Acknowledgement requested (bit 1) -/
  ack : Bool
  /-- Registration requested (bit 2) -/
  red : Bool
  deriving Repr, DecidableEq

namespace ConfigurationUpdateIndication

/-- Octet 3 (spare bits zero). -/
def val0 (x : ConfigurationUpdateIndication) : Nat := b2n x.ack + 2 * b2n x.red

theorem val_lt (x : ConfigurationUpdateIndication) : x.val0 < 256 := by
  have := b2n_le x.ack
  have := b2n_le x.red
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : ConfigurationUpdateIndication where
  ack := bit o0 1
  red := bit o0 2

theorem ofOctets_val (x : ConfigurationUpdateIndication) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨ack, red⟩ := x
  have hv := val_lt ⟨ack, red⟩
  simp only [val0] at hv ⊢
  have := b2n_le ack
  have := b2n_le red
  simp only [ofOctets, ConfigurationUpdateIndication.mk.injEq]
  refine ⟨?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

theorem val0_lt16 (x : ConfigurationUpdateIndication) : x.val0 < 16 := by
  have := b2n_le x.ack
  have := b2n_le x.red
  simp only [val0]
  omega

end ConfigurationUpdateIndication

namespace ConfigurationUpdateIndication

/-- The half octet; "Bits 3 and 4 are spare and shall be coded as zero". -/
@[req "REQ-24501-9.11.3.18-001"]
def encode (x : ConfigurationUpdateIndication) : Fin 16 :=
  ⟨x.val0, val0_lt16 x⟩

def decode (n : Fin 16) : ConfigurationUpdateIndication := ofOctets (octet n.val)

theorem decode_encode (x : ConfigurationUpdateIndication) : decode x.encode = x := by
  simp [encode, decode, ofOctets_val]

end ConfigurationUpdateIndication

example : ConfigurationUpdateIndication.encode ⟨true, true⟩ = 3 := rfl
example : ConfigurationUpdateIndication.decode 2 = ⟨false, true⟩ := rfl

/-- De-registration type IE (type 1: half octet). -/
structure DeregistrationType where
  /-- Access type (bits 2-1): 1 3GPP access, 2 non-3GPP access, 3 both, 0 reserved -/
  accessType : Fin 4
  /-- Re-registration required (bit 3; network to UE only, spare in the other direction) -/
  reRegistrationRequired : Bool
  /-- Switch off (bit 4; UE to network only, spare in the other direction) -/
  switchOff : Bool
  deriving Repr, DecidableEq

namespace DeregistrationType

/-- Octet 3 (spare bits zero). -/
def val0 (x : DeregistrationType) : Nat := x.accessType.val + 4 * b2n x.reRegistrationRequired + 8 * b2n x.switchOff

theorem val_lt (x : DeregistrationType) : x.val0 < 256 := by
  have := x.accessType.isLt
  have := b2n_le x.reRegistrationRequired
  have := b2n_le x.switchOff
  simp only [val0]
  omega

/-- The value of the octet (spare bits are ignored). -/
def ofOctets (o0 : UInt8) : DeregistrationType where
  accessType := ⟨field o0 1 2, by simpa using field_lt o0 1 2⟩
  reRegistrationRequired := bit o0 3
  switchOff := bit o0 4

theorem ofOctets_val (x : DeregistrationType) :
    ofOctets (octet x.val0) = x := by
  obtain ⟨accessType, reRegistrationRequired, switchOff⟩ := x
  have hv := val_lt ⟨accessType, reRegistrationRequired, switchOff⟩
  simp only [val0] at hv ⊢
  have := accessType.isLt
  have := b2n_le reRegistrationRequired
  have := b2n_le switchOff
  simp only [ofOctets, DeregistrationType.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  all_goals first
    | (apply bit_of_field; rw [field_octet (by omega)]; simp <;> omega)
    | (apply Fin.ext; dsimp only; rw [field_octet (by omega)]; simp <;> omega)

theorem val0_lt16 (x : DeregistrationType) : x.val0 < 16 := by
  have := x.accessType.isLt
  have := b2n_le x.reRegistrationRequired
  have := b2n_le x.switchOff
  simp only [val0]
  omega

end DeregistrationType

namespace DeregistrationType

/-- "In the network to UE direction bit 4 is spare. The network shall set this bit to zero." -/
@[req "REQ-24501-9.11.3.20-001"]
def networkToUe (accessType : Fin 4) (reRegistrationRequired : Bool) : DeregistrationType :=
  ⟨accessType, reRegistrationRequired, false⟩

/-- "In the UE to network direction bit 3 is spare. The UE shall set this bit to zero." -/
@[req "REQ-24501-9.11.3.20-002"]
def ueToNetwork (accessType : Fin 4) (switchOff : Bool) : DeregistrationType :=
  ⟨accessType, false, switchOff⟩

def encode (x : DeregistrationType) : Fin 16 :=
  ⟨x.val0, val0_lt16 x⟩

def decode (n : Fin 16) : DeregistrationType := ofOctets (octet n.val)

theorem decode_encode (x : DeregistrationType) : decode x.encode = x := by
  simp [encode, decode, ofOctets_val]

end DeregistrationType

-- UE-initiated switch off, 3GPP access and non-3GPP access: 1001.
example : (DeregistrationType.ueToNetwork 3 true).encode = 11 := rfl
example : DeregistrationType.decode 10 = ⟨2, false, true⟩ := rfl

end FiveGLean.TS24501.IE.Mm1
