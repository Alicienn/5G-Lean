/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clause 9.9.3: coding rules of the EMM information elements

Coding rules that clause 9.9.3 states in words: spare bits coded as zero, reception of reserved
and unused values, optional octets, the PLMN and tracking area codings and the piggybacked
messages. Octets are natural numbers; bit 1 of the specification is `Nat.testBit 0`. Every
`@[req]` declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.IeRules

open FiveGLean.Spec

/-! ## Half octet (type 1) information elements -/

/-- A type 1 octet: IEI in bits 8 to 5 and value part in bits 4 to 1. -/
def type1 (iei : Fin 16) (value : Nat) : Nat := iei.val * 16 + value % 16

/-- Additional update result (9.9.3.0A): value in bits 2 and 1. -/
def additionalUpdateResult (iei : Fin 16) (v : Fin 4) : Nat := type1 iei v.val

/-- SMS services status (9.9.3.4B): value in bits 3 to 1. -/
def smsServicesStatus (iei : Fin 16) (v : Fin 8) : Nat := type1 iei v.val

/-- GUTI type (9.9.3.45): mapped GUTI in bit 1. -/
def gutiType (iei : Fin 16) (mapped : Bool) : Nat := type1 iei mapped.toNat

/-- Network policy (9.9.3.52): redir-policy in bit 1. -/
def networkPolicy (iei : Fin 16) (notAllowed : Bool) : Nat := type1 iei notAllowed.toNat

@[req "REQ-24301-9.9.3.0A-001", req "REQ-24301-9.9.3.4B-002", req "REQ-24301-9.9.3.45-001",
  req "REQ-24301-9.9.3.52-001"]
theorem type1_spare_bits (iei : Fin 16) :
    (∀ v, additionalUpdateResult iei v / 4 % 4 = 0) ∧
      (∀ v, smsServicesStatus iei v / 8 % 2 = 0) ∧
      (∀ m, gutiType iei m / 2 % 8 = 0) ∧ (∀ p, networkPolicy iei p / 2 % 8 = 0) := by
  revert iei; decide

/-- EPS attach result, EPS attach type and EPS update result (9.9.3.10, 9.9.3.11, 9.9.3.13):
value in bits 3 to 1. -/
def threeBitValue (iei : Fin 16) (v : Fin 8) : Nat := type1 iei v.val

/-- Detach type sent by the network (9.9.3.7): bit 4 is spare. -/
def networkDetachType (iei : Fin 16) (v : Fin 8) : Nat := type1 iei v.val

/-- UE information request (9.9.3.71): UCLIR in bit 1. -/
def ueInformationRequest (iei : Fin 16) (uclir : Bool) : Nat := type1 iei uclir.toNat

/-- Bit 4 of the EPS attach result and update result, and bit 4 of the attach type. -/
@[req "REQ-24301-9.9.3.10-001", req "REQ-24301-9.9.3.11-002", req "REQ-24301-9.9.3.13-001"]
theorem threeBitValue_spare (iei : Fin 16) (v : Fin 8) : threeBitValue iei v / 8 % 2 = 0 := by
  revert iei v; decide

@[req "REQ-24301-9.9.3.7-001", req "REQ-24301-9.9.3.71-001"]
theorem networkDetach_and_ueInformation_spare (iei : Fin 16) :
    (∀ v, networkDetachType iei v / 8 % 2 = 0) ∧
      (∀ u, ueInformationRequest iei u / 2 % 8 = 0) := by
  revert iei; decide

/-! ## Type 3 and type 4 value octets -/

/-- Additional information requested (9.9.3.55): CipherKey in bit 1 of octet 2. -/
def additionalInformationRequested (cipherKey : Bool) : Nat := cipherKey.toNat

/-- UE radio capability ID availability (9.9.3.58): value in bits 3 to 1. -/
def radioCapabilityIdAvailability (v : Fin 8) : Nat := v.val

/-- UE radio capability ID request (9.9.3.59): URCIDR in bit 1. -/
def radioCapabilityIdRequest (urcidr : Bool) : Nat := urcidr.toNat

/-- NB-S1 DRX parameter (9.9.3.63): value in bits 4 to 1. -/
def nbS1Drx (v : Fin 16) : Nat := v.val

/-- UE request type (9.9.3.65) and the type field of paging restriction (9.9.3.66): bits 4 to 1. -/
def lowNibble (v : Fin 16) : Nat := v.val

/-- EPS additional request result (9.9.3.67): paging restriction decision in bits 2 and 1. -/
def additionalRequestResult (prd : Fin 4) : Nat := prd.val

@[req "REQ-24301-9.9.3.55-001", req "REQ-24301-9.9.3.58-001", req "REQ-24301-9.9.3.59-002",
  req "REQ-24301-9.9.3.63-002"]
theorem value_octet_spare_a :
    (∀ k, additionalInformationRequested k / 2 = 0) ∧
      (∀ v, radioCapabilityIdAvailability v / 8 = 0) ∧
      (∀ u, radioCapabilityIdRequest u / 2 = 0) ∧ (∀ v, nbS1Drx v / 16 = 0) := by
  decide

@[req "REQ-24301-9.9.3.65-001", req "REQ-24301-9.9.3.66-001", req "REQ-24301-9.9.3.67-001"]
theorem value_octet_spare_b :
    (∀ v, lowNibble v / 16 = 0) ∧ (∀ p, additionalRequestResult p / 4 = 0) := by
  decide

/-- Octet 4 of paging restriction: EBI(0) in bit 1 is spare, EBI(1) to EBI(7) follow. -/
def pagingRestrictionOctet4 (ebi1to7 : Fin 128) : Nat := ebi1to7.val * 2

@[req "REQ-24301-9.9.3.66-002"]
theorem pagingRestriction_ebi0 (e : Fin 128) : pagingRestrictionOctet4 e % 2 = 0 := by
  simp only [pagingRestrictionOctet4]; omega

/-- Octet 5 of EPS network feature support (9.9.3.12A): seven indicators in bits 7 to 1. -/
def featureSupportOctet5 (bits : Fin 128) : Nat := bits.val

/-- Octet 3 of the N1 UE network capability (9.9.3.57): seven bits, bit 8 spare. -/
def n1CapabilityOctet3 (bits : Fin 128) : Nat := bits.val

/-- Octets 6 and 7 of the UE security capability (9.9.3.36): UIA1 to UIA7 or GEA1 to GEA7. -/
def securityAlgorithmOctet (bits : Fin 128) : Nat := bits.val

@[req "REQ-24301-9.9.3.12A-006", req "REQ-24301-9.9.3.57-001", req "REQ-24301-9.9.3.36-005",
  req "REQ-24301-9.9.3.36-006"]
theorem seven_bit_octets (b : Fin 128) :
    featureSupportOctet5 b / 128 = 0 ∧ n1CapabilityOctet3 b / 128 = 0 ∧
      securityAlgorithmOctet b / 128 = 0 := by
  have := b.isLt
  simp only [featureSupportOctet5, n1CapabilityOctet3, securityAlgorithmOctet]; omega

/-- Octets 12 to 15 of the UE network capability: only bit 1 of octet 12 is assigned. -/
def ueCapabilityOctets12to15 (nonSatLsp : Bool) : List Nat := [nonSatLsp.toNat, 0, 0, 0]

@[req "REQ-24301-9.9.3.34-006"]
theorem ueCapability_spare (b : Bool) :
    ∀ o ∈ ueCapabilityOctets12to15 b, o / 2 = 0 := by
  cases b <;> decide

/-- Octets 4 and 5 of the access technology utilization control (9.9.3.3A): six restriction
bits in octet 4, octet 5 spare. -/
def accessTechnologyOctets (restrictions : Fin 64) : List Nat := [restrictions.val, 0]

@[req "REQ-24301-9.9.3.3A-005"]
theorem accessTechnology_spare (r : Fin 64) :
    accessTechnologyOctets r = [r.val, 0] ∧ r.val / 64 = 0 :=
  ⟨rfl, by have := r.isLt; omega⟩

/-- Octet 19 of a ciphering data set (9.9.3.56): c0 length in bits 5 to 1. -/
def c0LengthOctet (len : Fin 32) : Nat := len.val

/-- Octet k+4 of a ciphering data set: positioning SIB types 2-18, 2-19 and 3-1 in bits 8 to
6. -/
def sibTypesLastOctet (bits : Fin 8) : Nat := bits.val * 32

@[req "REQ-24301-9.9.3.56-003", req "REQ-24301-9.9.3.56-004"]
theorem cipheringDataSet_spare (len : Fin 32) (bits : Fin 8) :
    c0LengthOctet len / 32 = 0 ∧ sibTypesLastOctet bits % 32 = 0 := by
  have := len.isLt
  simp only [c0LengthOctet, sibTypesLastOctet]; omega

/-! ## Data container (9.9.3.74) -/

/-- Data type in bits 8 to 6 of octet 1 of the data container. -/
inductive DataType where
  | userData
  | sms
  | location
  deriving DecidableEq, Repr

/-- Transmission direction of a NAS message. -/
inductive Direction where
  | ueToNetwork
  | networkToUe
  deriving DecidableEq, Repr

/-- Octet 1 of the data container. DDX (bits 5 and 4) is used only from UE to network; bits 3 to
1 hold the EPS bearer identity for control plane user data only. -/
def dataContainerOctet1 (d : Direction) (t : DataType) (ddx : Fin 4) (ebi : Fin 8) : Nat :=
  let ddxBits := if d = .ueToNetwork then ddx.val * 8 else 0
  match t with
  | .userData => ddxBits + ebi.val
  | .sms => 32
  | .location => 64 + ddxBits

@[req "REQ-24301-9.9.3.74-001", req "REQ-24301-9.9.3.74-002", req "REQ-24301-9.9.3.74-003"]
theorem dataContainer_spare (ddx : Fin 4) (ebi : Fin 8) :
    (∀ t, dataContainerOctet1 .networkToUe t ddx ebi / 8 % 4 = 0) ∧
      (∀ d, dataContainerOctet1 d .sms ddx ebi % 32 = 0) ∧
      (∀ d, dataContainerOctet1 d .location ddx ebi % 8 = 0) := by
  have h1 := ddx.isLt
  have h2 := ebi.isLt
  refine ⟨fun t => ?_, fun d => ?_, fun d => ?_⟩
  · cases t <;> simp [dataContainerOctet1]; omega
  · cases d <;> simp [dataContainerOctet1]
  · cases d <;> simp [dataContainerOctet1]

/-! ## Reserved and unused values on reception -/

/-- Additional update type (9.9.3.0B), bit 1. -/
inductive AdditionalUpdate where
  /-- Request for combined attach or combined tracking area updating. -/
  | combined
  | smsOnly
  deriving DecidableEq, Repr

/-- Reading of the additional update type value. -/
@[req "REQ-24301-9.9.3.0B-001"]
def additionalUpdateType (bit1 : Bool) : AdditionalUpdate := if bit1 then .smsOnly else .combined

/-- Type of access technology utilization control (9.9.3.3A). -/
inductive UtilizationScope where
  | currentPlmn
  | currentAndEquivalent
  deriving DecidableEq, Repr

/-- The UE reads the unused values 10 and 11 as "current PLMN". -/
@[req "REQ-24301-9.9.3.3A-003", req "REQ-24301-9.9.3.3A-004"]
def utilizationScope (v : Fin 4) : UtilizationScope :=
  if v.val = 1 then .currentAndEquivalent else .currentPlmn

/-- Value part of the access technology utilization control: empty (removal) or the type octet
and the restriction octet. A type octet without restriction octet makes the whole IE ignored. -/
@[req "REQ-24301-9.9.3.3A-002"]
def decodeUtilization : List Nat → Option (Option (UtilizationScope × Nat))
  | [] => some none
  | [_] => none
  | t :: r :: _ => some (some (utilizationScope ⟨t % 4, Nat.mod_lt _ (by decide)⟩, r))

/-- The value part that carries information: the type octet together with the restriction
octet. -/
def encodeUtilization (scope : UtilizationScope) (restrictions : Nat) : List Nat :=
  [if scope = .currentAndEquivalent then 1 else 0, restrictions]

/-- A sender that includes octet 3 includes octet 4 too. -/
@[req "REQ-24301-9.9.3.3A-001"]
theorem encodeUtilization_octets (scope : UtilizationScope) (restrictions : Nat) :
    (encodeUtilization scope restrictions).length = 2 := rfl

/-- SMS services status values (9.9.3.4B); the others are an abnormal case at the UE. -/
inductive SmsStatus where
  | notAvailable
  | notAvailableInPlmn
  | networkFailure
  | congestion
  deriving DecidableEq, Repr

/-- `none` is the abnormal case. -/
@[req "REQ-24301-9.9.3.4B-001"]
def smsStatus : Fin 8 → Option SmsStatus
  | 0 => some .notAvailable
  | 1 => some .notAvailableInPlmn
  | 2 => some .networkFailure
  | 3 => some .congestion
  | _ => none

/-- EMM cause values defined by table 9.9.3.9.1. -/
def definedEmmCauses : List Nat :=
  [2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31,
    35, 36, 39, 40, 42, 78, 80, 83, 95, 96, 97, 98, 99, 100, 101, 111]

/-- Cause used by the receiver: an unknown value is "protocol error, unspecified" (0x6F), both at
the mobile station and at the network. -/
@[req "REQ-24301-9.9.3.9-001", req "REQ-24301-9.9.3.9-002"]
def receivedEmmCause (v : Nat) : Nat := if v ∈ definedEmmCauses then v else 0x6F

/-- EPS attach type values (9.9.3.11). -/
inductive AttachType where
  | eps
  | combined
  | rlos
  | emergency
  | disasterRoaming
  deriving DecidableEq, Repr

/-- Reading by the network. -/
@[req "REQ-24301-9.9.3.11-001"]
def attachType : Fin 8 → AttachType
  | 2 => .combined
  | 3 => .rlos
  | 6 => .emergency
  | 7 => .disasterRoaming
  | _ => .eps

/-- EPS update type values (9.9.3.14); `none` is a reserved value. -/
inductive UpdateType where
  | ta
  | combined
  | combinedWithImsi
  | periodic
  | disasterRoaming
  deriving DecidableEq, Repr

/-- Reading by the network: 100 and 101 are unused and read as "TA updating". -/
@[req "REQ-24301-9.9.3.14-001", req "REQ-24301-9.9.3.14-002"]
def updateType : Fin 8 → Option UpdateType
  | 0 | 4 | 5 => some .ta
  | 1 => some .combined
  | 2 => some .combinedWithImsi
  | 3 => some .periodic
  | 6 => some .disasterRoaming
  | 7 => none

/-- Service type values (9.9.3.27). -/
inductive ServiceType where
  | moCsFallback
  | mtCsFallback
  | csFallbackEmergency
  | packetViaS1
  deriving DecidableEq, Repr

/-- Reading by the network; `none` is a reserved value. -/
def serviceType : Fin 16 → Option ServiceType
  | 0 | 3 | 4 => some .moCsFallback
  | 1 => some .mtCsFallback
  | 2 => some .csFallbackEmergency
  | 8 | 9 | 10 | 11 => some .packetViaS1
  | _ => none

/-- The unused values 0011 and 0100 are read as mobile originating CS fallback. -/
@[req "REQ-24301-9.9.3.27-001", req "REQ-24301-9.9.3.27-002"]
theorem serviceType_unused_cs :
    serviceType 3 = some .moCsFallback ∧ serviceType 4 = some .moCsFallback := ⟨rfl, rfl⟩

/-- The unused values 1001 to 1011 are read as "packet services via S1". -/
@[req "REQ-24301-9.9.3.27-003", req "REQ-24301-9.9.3.27-004", req "REQ-24301-9.9.3.27-005"]
theorem serviceType_unused_packet :
    serviceType 9 = some .packetViaS1 ∧ serviceType 10 = some .packetViaS1 ∧
      serviceType 11 = some .packetViaS1 := ⟨rfl, rfl, rfl⟩

/-- Control plane service type (9.9.3.47) read by the network: `true` is mobile terminating, any
unused value is mobile originating. -/
@[req "REQ-24301-9.9.3.47-001"]
def controlPlaneMobileTerminating (v : Fin 8) : Bool := v.val == 1

/-- UE paging probability (9.9.3.62): values above p100 (10100) are read as p100. -/
@[req "REQ-24301-9.9.3.62-001"]
def pagingProbability (v : Fin 32) : Nat := if v.val ≤ 20 then v.val else 20

/-- DRX cycle parameter T in NB-S1 mode (9.9.3.63); `none` uses the cell specific value. -/
@[req "REQ-24301-9.9.3.63-001"]
def nbS1DrxCycle (v : Fin 16) : Option Nat :=
  if 1 ≤ v.val ∧ v.val ≤ 6 then some (16 * 2 ^ v.val) else none

/-- Unavailability type (9.9.3.69): `true` is discontinuous coverage, any spare value is read as
UE reasons. -/
@[req "REQ-24301-9.9.3.69-001"]
def unavailabilityDiscontinuousCoverage (v : Fin 8) : Bool := v.val == 1

/-- S&F monitoring list indication (9.9.3.73): the unused value 11 is read as 00. -/
@[req "REQ-24301-9.9.3.73-001"]
def monitoringListIndication (v : Fin 4) : Fin 4 := if v = 3 then 0 else v

/-! ## Capability information elements -/

/-- Capability bits of EPS network feature support that depend on CP CIoT (9.9.3.12A) and of the
UE network capability (9.9.3.34). -/
structure CiotBits where
  cpCiot : Bool
  s1uData : Bool
  ohrCpCiot : Bool
  deriving DecidableEq, Repr

/-- S1-U data transfer support as the receiver assumes it: the S1-U bit counts only with CP CIoT,
and without CP CIoT S1-U is assumed supported. -/
def s1uSupported (c : CiotBits) : Bool := if c.cpCiot then c.s1uData else true

/-- OHR-CP CIoT as the receiver reads it: ignored without CP CIoT. -/
def ohrSupported (c : CiotBits) : Bool := c.cpCiot && c.ohrCpCiot

/-- UE side, for the EPS network feature support received from the network. -/
@[req "REQ-24301-9.9.3.12A-002", req "REQ-24301-9.9.3.12A-003", req "REQ-24301-9.9.3.12A-004",
  req "REQ-24301-9.9.3.12A-005"]
theorem feature_ciot_bits (c d : CiotBits) :
    (c.cpCiot = true → s1uSupported c = c.s1uData ∧ ohrSupported c = c.ohrCpCiot) ∧
      (d.cpCiot = false → s1uSupported d = true ∧ ohrSupported d = false) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [s1uSupported, ohrSupported, h]

/-- MME side, for the UE network capability. -/
@[req "REQ-24301-9.9.3.34-002", req "REQ-24301-9.9.3.34-003", req "REQ-24301-9.9.3.34-004",
  req "REQ-24301-9.9.3.34-005"]
theorem ue_ciot_bits (c d : CiotBits) :
    (c.cpCiot = true → s1uSupported c = c.s1uData ∧ ohrSupported c = c.ohrCpCiot) ∧
      (d.cpCiot = false → s1uSupported d = true ∧ ohrSupported d = false) :=
  feature_ciot_bits c d

/-- Octets 4 and 5 of EPS network feature support; absent octets read as all zeros. -/
@[req "REQ-24301-9.9.3.12A-001"]
def featureOctets4and5 (contents : List Nat) : Nat × Nat :=
  ((contents[1]?).getD 0, (contents[2]?).getD 0)

/-- UE radio capability information update needed (9.9.3.35): the flag makes the MME delete the
stored UE radio capability information. -/
@[req "REQ-24301-9.9.3.35-001"]
def storedRadioCapability {α : Type} (updateNeeded : Bool) (stored : Option α) : Option α :=
  if updateNeeded then none else stored

/-- UE radio capability ID request (9.9.3.59): what SECURITY MODE COMPLETE carries. -/
@[req "REQ-24301-9.9.3.59-001"]
def securityModeCompleteCapabilityId (requested : Bool) (id : Nat) : Option Nat :=
  if requested then some id else none

/-- Optional octets present in the UE security capability, by support of Iu mode and of Gb mode
algorithms. -/
def securityOptionalOctets (iu gb : Bool) : List Nat :=
  if gb then [5, 6, 7] else if iu then [5, 6] else []

/-- Octet 6 accompanies octet 5; no octet 7 without Gb; none of the three without Iu and Gb; all
three with Gb only. -/
@[req "REQ-24301-9.9.3.36-001", req "REQ-24301-9.9.3.36-002", req "REQ-24301-9.9.3.36-003",
  req "REQ-24301-9.9.3.36-004"]
theorem securityOptionalOctets_rules :
    (∀ iu gb, 5 ∈ securityOptionalOctets iu gb → 6 ∈ securityOptionalOctets iu gb) ∧
      (∀ iu, 7 ∉ securityOptionalOctets iu false) ∧
      securityOptionalOctets false false = [] ∧ securityOptionalOctets false true = [5, 6, 7] := by
  decide

/-! ## PLMN identity and tracking area (9.9.3.12, 9.9.3.32, 9.9.3.33) -/

/-- MCC and MNC digits as half octets, so that abnormal hexadecimal values can be stored. `mnc3`
is `none` for a two digit MNC. -/
structure Plmn where
  mcc1 : Fin 16
  mcc2 : Fin 16
  mcc3 : Fin 16
  mnc1 : Fin 16
  mnc2 : Fin 16
  mnc3 : Option (Fin 16) := .none
  deriving DecidableEq, Repr

/-- The three PLMN octets; a missing third MNC digit is coded 1111. Digits are sent as stored
(full hexadecimal encoding). -/
@[req "REQ-24301-9.9.3.32-002", req "REQ-24301-9.9.3.32-008", req "REQ-24301-9.9.3.32-010",
  req "REQ-24301-9.9.3.12-004"]
def encodePlmn (p : Plmn) : List Nat :=
  [p.mcc2.val * 16 + p.mcc1.val, (p.mnc3.getD 15).val * 16 + p.mcc3.val,
    p.mnc2.val * 16 + p.mnc1.val]

/-- A BCD digit. -/
def isBcd (d : Fin 16) : Bool := d.val < 10

/-- All MCC and MNC digits are BCD and the MNC has two or three digits. -/
def Plmn.wellFormed (p : Plmn) : Bool :=
  isBcd p.mcc1 && isBcd p.mcc2 && isBcd p.mcc3 && isBcd p.mnc1 && isBcd p.mnc2 &&
    (p.mnc3.map isBcd).getD true

/-- A PLMN from decimal digits: BCD coding, MNC of two or three digits. -/
@[req "REQ-24301-9.9.3.12-002", req "REQ-24301-9.9.3.12-003", req "REQ-24301-9.9.3.32-004",
  req "REQ-24301-9.9.3.32-005"]
def Plmn.ofDecimal (mcc1 mcc2 mcc3 mnc1 mnc2 : Fin 10) (mnc3 : Option (Fin 10)) : Plmn :=
  let d (x : Fin 10) : Fin 16 := ⟨x.val, by omega⟩
  ⟨d mcc1, d mcc2, d mcc3, d mnc1, d mnc2, mnc3.map d⟩

/-- The same BCD and length rules for the PLMN of a TAI list. -/
@[req "REQ-24301-9.9.3.33-005", req "REQ-24301-9.9.3.33-006"]
theorem ofDecimal_wellFormed (a b c d e : Fin 10) (f : Option (Fin 10)) :
    (Plmn.ofDecimal a b c d e f).wellFormed = true := by
  have h : ∀ x : Fin 10, isBcd ⟨x.val, by omega⟩ = true := fun x => by
    simp [isBcd, x.isLt]
  cases f <;> simp [Plmn.wellFormed, Plmn.ofDecimal, h]

/-- Decoding accepts the 1111 filler as a two digit MNC. -/
@[req "REQ-24301-9.9.3.32-007", req "REQ-24301-9.9.3.32-009"]
def decodePlmn (o2 o3 o4 : Nat) : Plmn :=
  let h (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩
  let third := h (o3 / 16)
  ⟨h o2, h (o2 / 16), h o3, h o4, h (o4 / 16), if third.val = 15 then none else some third⟩

/-- With a two digit MNC, digit 3 is coded as 1111. -/
@[req "REQ-24301-9.9.3.33-007"]
theorem encodePlmn_twoDigitMnc (p : Plmn) (h : p.mnc3 = none) :
    (encodePlmn p)[1]? = some (15 * 16 + p.mcc3.val) := by
  simp [encodePlmn, h]
  decide

/-- PCS 1900 for North America mandates a three digit MNC. -/
@[req "REQ-24301-9.9.3.32-006"]
def validForPcs1900 (p : Plmn) : Bool := p.mnc3.isSome

/-- The network treats a TAI as deleted if the MCC or MNC is not BCD, or if a three digit MNC
arrives at a network using a two digit MNC. -/
@[req "REQ-24301-9.9.3.32-003", req "REQ-24301-9.9.3.32-011", req "REQ-24301-9.9.3.32-012"]
def networkTreatsDeleted (networkTwoDigitMnc : Bool) (p : Plmn) : Bool :=
  !p.wellFormed || (networkTwoDigitMnc && p.mnc3.isSome)

/-- A tracking area identity. -/
structure Tai where
  plmn : Plmn
  tac : Fin 65536
  deriving DecidableEq, Repr

/-- Deleting a TAI keeps its MCC and MNC and sets the TAC to FFFE. -/
@[req "REQ-24301-9.9.3.32-001", req "REQ-24301-9.9.3.32-014"]
def Tai.delete (t : Tai) : Tai := { t with tac := 0xFFFE }

/-- TACs that mark a deleted TAI: FFFE, or all zeros as found on a USIM. Every other value is a
legal TAC coded in full hexadecimal. -/
@[req "REQ-24301-9.9.3.32-015"]
def Tai.isDeleted (t : Tai) : Bool := t.tac == 0xFFFE || t.tac == 0

/-- Number of elements of a partial TAI list from its 5 bit field: 1 to 16, unused values read as
16. -/
@[req "REQ-24301-9.9.3.33-003"]
def elementCount (field : Fin 32) : Nat := if field.val < 16 then field.val + 1 else 16

/-- Octet 1 of a partial TAI list: type of list in bits 7 and 6, number of elements in bits 5 to
1. -/
def partialListOctet1 (typeOfList : Fin 3) (field : Fin 32) : Nat :=
  typeOfList.val * 32 + field.val

@[req "REQ-24301-9.9.3.33-004"]
theorem partialList_spare (t : Fin 3) (f : Fin 32) : partialListOctet1 t f / 128 = 0 := by
  have := t.isLt; have := f.isLt
  simp only [partialListOctet1]; omega

/-- The UE stores the complete list, up to 16 TAIs; the rest is ignored. -/
@[req "REQ-24301-9.9.3.33-001", req "REQ-24301-9.9.3.33-002"]
def storedTaiList (received : List Tai) : List Tai := received.take 16

/-- The UE stores the complete list of ciphering data sets, up to 16; the rest is ignored. -/
@[req "REQ-24301-9.9.3.56-001", req "REQ-24301-9.9.3.56-002"]
def storedCipheringSets {α : Type} (received : List α) : List α := received.take 16

/-! ## Identity digits (9.9.3.12) -/

/-- Octets 4 onwards of an IMSI or IMEI: two digits per octet, low half first, with the end mark
1111 when a half octet is left over. `rest` excludes digit 1, which is in octet 3. -/
@[req "REQ-24301-9.9.3.12-001"]
def identityTail : List (Fin 10) → List Nat
  | [] => []
  | [a] => [15 * 16 + a.val]
  | a :: b :: rest => (b.val * 16 + a.val) :: identityTail rest

/-! ## Piggybacked messages and the short MAC -/

/-- Protocol discriminator: bits 4 to 1 of the first octet. -/
def protocolDiscriminator (msg : List Nat) : Nat := msg.headD 0 % 16

/-- An ESM message without NAS security header. -/
@[req "REQ-24301-9.9.3.15-001"]
def validEsmContainer (msg : List Nat) : Bool := protocolDiscriminator msg == 2

/-- A plain EMM message of type `mt`: security header type 0 and EMM protocol discriminator. -/
def plainEmm (mt : Nat) : List Nat → Bool
  | o1 :: o2 :: _ => o1 == 7 && o2 == mt
  | _ => false

/-- A replayed message container holds a plain ATTACH REQUEST or TRACKING AREA UPDATE
REQUEST. -/
@[req "REQ-24301-9.9.3.51-001", req "REQ-24301-9.9.3.51-002"]
def validReplayedContainer (msg : List Nat) : Bool := plainEmm 0x41 msg || plainEmm 0x48 msg

/-- The short MAC of a SERVICE REQUEST covers octets 1 and 2 of the message. -/
@[req "REQ-24301-9.9.3.28-001"]
def shortMacInput (serviceRequest : List Nat) : List Nat := serviceRequest.take 2

end FiveGLean.TS24301.IeRules
