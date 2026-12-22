/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clauses 11.2 and 11.3: coding of the parameters

One octet (or a small group of octets) per parameter: an encoder that sets the spare
bits to zero, a decoder that applies the rules for values the receiver does not
understand, and the round trip.
-/

namespace FiveGLean.TS24554.IE

/-! ## Discovery message type (11.2.1) -/

/-- The content type field value announcing an extended content type (11.2.1a). -/
@[req "REQ-24554-11.2.1-001"]
def extendedContentType : UInt8 := 0b1101

def usesExtendedContentType (contentType : UInt8) : Bool := contentType == extendedContentType

/-! ## One-bit indications (11.2.9, 11.2.19, 11.3.46, 11.3.56) -/

/-- An octet carrying a single indication in bit 1, the rest spare. -/
def encodeFlag (b : Bool) : UInt8 := if b then 1 else 0

def decodeFlag (o : UInt8) : Bool := o &&& 1 == 1

theorem decodeFlag_encode (b : Bool) : decodeFlag (encodeFlag b) = b := by cases b <;> decide

@[req "REQ-24554-11.2.9-001"]
theorem statusIndicator_spare (b : Bool) : encodeFlag b &&& 0xFE = 0 := by cases b <;> decide

@[req "REQ-24554-11.2.19-001"]
theorem announceProhibited_spare (b : Bool) : encodeFlag b &&& 0x0E = 0 := by cases b <;> decide

@[req "REQ-24554-11.3.56-001"]
theorem relayIndication_spare (b : Bool) : encodeFlag b &&& 0x0E = 0 := by cases b <;> decide

@[req "REQ-24554-11.3.46-001"]
theorem relayReselection_spare (b : Bool) : encodeFlag b &&& 0x0C = 0 := by cases b <;> decide

@[req "REQ-24554-11.3.24-001"]
theorem reauthentication_spare (b : Bool) : encodeFlag b &&& 0xFE = 0 := by cases b <;> decide

/-! ## Values with a spare high nibble (11.2.11, 11.2.17, 11.3.6, 11.3.19, 11.3.32) -/

/-- A four-bit value in bits 1 to 4, bits 5 to 8 spare. -/
def encodeNibble (v : BitVec 4) : UInt8 := UInt8.ofNat v.toNat

def decodeNibble (o : UInt8) : BitVec 4 := BitVec.ofNat 4 (o.toNat % 16)

theorem decodeNibble_encode (v : BitVec 4) : decodeNibble (encodeNibble v) = v := by
  revert v; decide

theorem encodeNibble_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 := by
  revert v; decide

@[req "REQ-24554-11.2.11-001"]
theorem utcCounterLsb_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 := encodeNibble_spare v

@[req "REQ-24554-11.2.17-001"]
theorem directDiscoverySet_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 :=
  encodeNibble_spare v

@[req "REQ-24554-11.3.6-001"]
theorem ipAddressConfiguration_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 :=
  encodeNibble_spare v

@[req "REQ-24554-11.3.19-001"]
theorem linkModificationOperation_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 :=
  encodeNibble_spare v

@[req "REQ-24554-11.3.32-001"]
theorem userSecurityKeyId_spare (v : BitVec 4) : encodeNibble v &&& 0xF0 = 0 :=
  encodeNibble_spare v

/-! ## Two three-bit fields with bits 4 and 8 spare (11.3.12, 11.3.18, 11.3.22, 11.3.23) -/

/-- Bits 1 to 3 hold `lo`, bits 5 to 7 hold `hi`. -/
def encodePair (lo hi : BitVec 3) : UInt8 := UInt8.ofNat (lo.toNat + 16 * hi.toNat)

def decodePair (o : UInt8) : BitVec 3 × BitVec 3 :=
  (BitVec.ofNat 3 (o.toNat % 8), BitVec.ofNat 3 (o.toNat / 16 % 8))

theorem decodePair_encode (lo hi : BitVec 3) : decodePair (encodePair lo hi) = (lo, hi) := by
  revert lo hi; decide

theorem encodePair_spare (lo hi : BitVec 3) : encodePair lo hi &&& 0x88 = 0 := by
  revert lo hi; decide

@[req "REQ-24554-11.3.12-003"]
theorem signallingPolicy_spare (lo hi : BitVec 3) : encodePair lo hi &&& 0x88 = 0 :=
  encodePair_spare lo hi

@[req "REQ-24554-11.3.18-001"]
theorem userPlaneConfiguration_spare (lo hi : BitVec 3) : encodePair lo hi &&& 0x88 = 0 :=
  encodePair_spare lo hi

@[req "REQ-24554-11.3.22-001"]
theorem selectedAlgorithms_spare (lo hi : BitVec 3) : encodePair lo hi &&& 0x88 = 0 :=
  encodePair_spare lo hi

@[req "REQ-24554-11.3.23-003"]
theorem userPlanePolicy_spare (lo hi : BitVec 3) : encodePair lo hi &&& 0x88 = 0 :=
  encodePair_spare lo hi

/-! ## Security policy values (11.3.12, 11.3.23) -/

inductive Policy where
  | notNeeded | preferred | required
  deriving Repr, DecidableEq

def Policy.code : Policy → BitVec 3
  | .notNeeded => 0
  | .preferred => 1
  | .required => 2

/-- Every value the receiver does not understand is read as "required". -/
def Policy.ofCode (v : BitVec 3) : Policy :=
  if v = 0 then .notNeeded else if v = 1 then .preferred else .required

theorem Policy.ofCode_code (p : Policy) : Policy.ofCode p.code = p := by cases p <;> decide

@[req "REQ-24554-11.3.12-001"]
theorem signallingIntegrity_unknown (v : BitVec 3) (h0 : v ≠ 0) (h1 : v ≠ 1) :
    Policy.ofCode v = .required := by
  unfold Policy.ofCode; rw [ite_eq_right h0, ite_eq_right h1]

@[req "REQ-24554-11.3.12-002"]
theorem signallingCiphering_unknown (v : BitVec 3) (h0 : v ≠ 0) (h1 : v ≠ 1) :
    Policy.ofCode v = .required := by
  unfold Policy.ofCode; rw [ite_eq_right h0, ite_eq_right h1]

@[req "REQ-24554-11.3.23-001"]
theorem userPlaneIntegrity_unknown (v : BitVec 3) (h0 : v ≠ 0) (h1 : v ≠ 1) :
    Policy.ofCode v = .required := by
  unfold Policy.ofCode; rw [ite_eq_right h0, ite_eq_right h1]

@[req "REQ-24554-11.3.23-002"]
theorem userPlaneCiphering_unknown (v : BitVec 3) (h0 : v ≠ 0) (h1 : v ≠ 1) :
    Policy.ofCode v = .required := by
  unfold Policy.ofCode; rw [ite_eq_right h0, ite_eq_right h1]

/-! ## PC5 signalling protocol cause (11.3.8) -/

inductive Cause where
  | notAllowed | noLongerNeeded | layer2IdConflict | connectionNotAvailable | lackOfResources
  | authenticationFailure | integrityFailure | securityCapabilitiesMismatch | knrpSessIdConflict
  | signallingPolicyMismatch | requiredServiceNotAllowed | securityPolicyNotAligned
  | congestion | synchronisationError | u2nSecurityFailure | unknownTarget | unknownInitiator
  | pathSwitchNotAllowed | uuPathUnavailable | endUeFailure | linkAlreadyExists
  | u2uSecurityFailure | macNotUnique | relayNotSelected | securityProcedureNotPossible
  | protocolErrorUnspecified
  deriving Repr, DecidableEq

def Cause.code : Cause → UInt8
  | .notAllowed => 1 | .noLongerNeeded => 2 | .layer2IdConflict => 3
  | .connectionNotAvailable => 4 | .lackOfResources => 5 | .authenticationFailure => 6
  | .integrityFailure => 7 | .securityCapabilitiesMismatch => 8 | .knrpSessIdConflict => 9
  | .signallingPolicyMismatch => 10 | .requiredServiceNotAllowed => 11
  | .securityPolicyNotAligned => 12 | .congestion => 13 | .synchronisationError => 14
  | .u2nSecurityFailure => 15 | .unknownTarget => 16 | .unknownInitiator => 17
  | .pathSwitchNotAllowed => 18 | .uuPathUnavailable => 19 | .endUeFailure => 20
  | .linkAlreadyExists => 21 | .u2uSecurityFailure => 22 | .macNotUnique => 23
  | .relayNotSelected => 24 | .securityProcedureNotPossible => 25
  | .protocolErrorUnspecified => 0x6F

def Cause.all : List Cause :=
  [.notAllowed, .noLongerNeeded, .layer2IdConflict, .connectionNotAvailable, .lackOfResources,
   .authenticationFailure, .integrityFailure, .securityCapabilitiesMismatch, .knrpSessIdConflict,
   .signallingPolicyMismatch, .requiredServiceNotAllowed, .securityPolicyNotAligned, .congestion,
   .synchronisationError, .u2nSecurityFailure, .unknownTarget, .unknownInitiator,
   .pathSwitchNotAllowed, .uuPathUnavailable, .endUeFailure, .linkAlreadyExists,
   .u2uSecurityFailure, .macNotUnique, .relayNotSelected, .securityProcedureNotPossible,
   .protocolErrorUnspecified]

/-- Any other value is treated as "protocol error, unspecified". -/
@[req "REQ-24554-11.3.8-001"]
def Cause.decode (o : UInt8) : Cause :=
  (Cause.all.find? fun c => c.code == o).getD .protocolErrorUnspecified

theorem Cause.decode_code (c : Cause) : Cause.decode c.code = c := by cases c <;> decide

/-! ## Numbers that may not be zero, and other rules -/

/-- The hop limit (11.2.22, 11.3.59): the value zero is not used. -/
structure HopLimit where
  val : UInt8
  nonzero : val ≠ 0

@[req "REQ-24554-11.2.22-001" "REQ-24554-11.3.59-001"]
def HopLimit.decode (o : UInt8) : Option HopLimit :=
  if h : o = 0 then none else some ⟨o, h⟩

theorem HopLimit.decode_val (h : HopLimit) : HopLimit.decode h.val = some h := by
  simp [HopLimit.decode, h.nonzero]

/-- NCGI digits are coded in BCD. -/
@[req "REQ-24554-11.2.12-001"]
def bcdDigits (a b : Fin 10) : UInt8 := UInt8.ofNat (a.val + 16 * b.val)

theorem bcdDigits_nibbles (a b : Fin 10) :
    (bcdDigits a b &&& 0x0F).toNat = a.val ∧ (bcdDigits a b >>> 4).toNat = b.val := by
  revert a b; decide

/-- The OS Id field of a ProSe identifier is sent before the application id. -/
@[req "REQ-24554-11.3.3-001"]
def encodeProseIdentifier (osId appId : List UInt8) : List UInt8 := osId ++ appId

theorem encodeProseIdentifier_prefix (o a : List UInt8) :
    (encodeProseIdentifier o a).take o.length = o := by simp [encodeProseIdentifier]

/-- The IP address/prefix needed indication: a single defined value, others spare. -/
@[req "REQ-24554-11.3.42-001"]
def encodeAddressNeeded (needed : Bool) : UInt8 := encodeFlag needed

end FiveGLean.TS24554.IE
