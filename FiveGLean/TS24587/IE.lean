/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Config

/-!
# TS 24.587 clauses 8.2, 8.4 and 9.2 to 9.3: coding of the PC5 parameters

Spare and reserved values, the PC5 signalling protocol causes, the PC5 QoS flow
descriptions, the security policies and algorithms, and the non-IP PDU.
-/

namespace FiveGLean.TS24587.IE

open FiveGLean.TS24554.IE (Policy encodePair decodePair encodeNibble decodeNibble)

/-! ## Spare bits and reserved values (clause 8.2) -/

/-- A field of `n` bits at the bottom of an octet, the rest spare: the sender codes the spare
bits as zero. -/
@[req "REQ-24587-8.2-001"]
def encodeLow (v : Fin 16) : UInt8 := UInt8.ofNat v.val

/-- The receiver ignores the spare bits. -/
@[req "REQ-24587-8.2-002"]
def decodeLow (o : UInt8) : Fin 16 := ⟨o.toNat % 16, Nat.mod_lt _ (by omega)⟩

theorem encodeLow_spare (v : Fin 16) : encodeLow v &&& 0xF0 = 0 := by
  revert v; decide

theorem decodeLow_ignores_spare (v s : Fin 16) :
    decodeLow (encodeLow v ||| UInt8.ofNat (16 * s.val)) = v := by
  revert v s; decide

/-! ## IP address configuration (8.4.6) -/

inductive IpAddressConfiguration where
  | ipv6Router
  /-- "IPv6 address allocation not supported". -/
  | notSupported
  deriving Repr, DecidableEq

def IpAddressConfiguration.value : IpAddressConfiguration → Fin 16
  | .ipv6Router => 1
  | .notSupported => 2

/-- A sender cannot code a reserved value: only the two defined values exist. -/
@[req "REQ-24587-8.2-003" "REQ-24587-8.4.6-001"]
def IpAddressConfiguration.encode (c : IpAddressConfiguration) : UInt8 := encodeLow c.value

/-- A reserved value makes the decoding fail, so the message is discarded. -/
@[req "REQ-24587-8.2-004"]
def IpAddressConfiguration.decode (o : UInt8) : Option IpAddressConfiguration :=
  if decodeLow o = 1 then some .ipv6Router
  else if decodeLow o = 2 then some .notSupported
  else none

theorem IpAddressConfiguration.decode_encode (c : IpAddressConfiguration) :
    IpAddressConfiguration.decode c.encode = some c := by
  cases c <;> decide

/-! ## Link modification operation code (8.4.8) -/

inductive Operation where
  | addFlows | modifyParameters | removeFlows | associateServices | removeServices
  deriving Repr, DecidableEq

def Operation.value : Operation → Fin 16
  | .addFlows => 3 | .modifyParameters => 4 | .removeFlows => 5
  | .associateServices => 6 | .removeServices => 7

/-- Bits 5 to 8 of the octet are spare. -/
@[req "REQ-24587-8.4.8-001"]
def Operation.encode (o : Operation) : UInt8 := encodeLow o.value

def Operation.decode (b : UInt8) : Option Operation :=
  [Operation.addFlows, .modifyParameters, .removeFlows, .associateServices,
    .removeServices].find? fun o => o.value == decodeLow b

theorem Operation.decode_encode (o : Operation) : Operation.decode o.encode = some o := by
  cases o <;> decide

theorem Operation.encode_spare (o : Operation) : o.encode &&& 0xF0 = 0 :=
  encodeLow_spare o.value

/-! ## PC5 signalling protocol cause (8.4.9) -/

inductive Cause where
  | notAllowed | noLongerNeeded | layer2IdConflict | connectionNotAvailable | lackOfResources
  | authenticationFailure | integrityFailure | securityCapabilitiesMismatch | knrpSessIdConflict
  | signallingPolicyMismatch | requiredServiceNotAllowed | securityPolicyNotAligned
  | protocolErrorUnspecified
  deriving Repr, DecidableEq

def Cause.code : Cause → UInt8
  | .notAllowed => 1 | .noLongerNeeded => 2 | .layer2IdConflict => 3
  | .connectionNotAvailable => 4 | .lackOfResources => 5 | .authenticationFailure => 6
  | .integrityFailure => 7 | .securityCapabilitiesMismatch => 8 | .knrpSessIdConflict => 9
  | .signallingPolicyMismatch => 10 | .requiredServiceNotAllowed => 11
  | .securityPolicyNotAligned => 12 | .protocolErrorUnspecified => 0x6F

def Cause.all : List Cause :=
  [.notAllowed, .noLongerNeeded, .layer2IdConflict, .connectionNotAvailable, .lackOfResources,
   .authenticationFailure, .integrityFailure, .securityCapabilitiesMismatch, .knrpSessIdConflict,
   .signallingPolicyMismatch, .requiredServiceNotAllowed, .securityPolicyNotAligned,
   .protocolErrorUnspecified]

/-- Any other value is treated as "protocol error, unspecified". -/
@[req "REQ-24587-8.4.9-001"]
def Cause.decode (o : UInt8) : Cause :=
  (Cause.all.find? fun c => c.code == o).getD .protocolErrorUnspecified

theorem Cause.decode_code (c : Cause) : Cause.decode c.code = c := by cases c <;> decide

/-! ## PC5 QoS flow descriptions (8.4.5) -/

/-- A PC5 QoS flow identifier: the value zero is not used. -/
structure Pqfi where
  val : Fin 64
  nonzero : val ≠ 0
  deriving DecidableEq

instance : Repr Pqfi := ⟨fun p n => reprPrec p.val n⟩

@[req "REQ-24587-8.4.5-001"]
def Pqfi.ofNat (n : Nat) : Option Pqfi :=
  if h : n < 64 then
    if h₀ : (⟨n, h⟩ : Fin 64) = 0 then none else some ⟨⟨n, h⟩, h₀⟩
  else none

theorem Pqfi.ofNat_zero : Pqfi.ofNat 0 = none := by decide

/-- A parameter of a flow: identifier and contents. -/
abbrev Param := UInt8 × List UInt8

/-- The parameter identifiers of this version: 01H (PQI) to 09H (default maximum data burst
volume). -/
def supportedParameter (id : UInt8) : Bool := 1 ≤ id && id ≤ 9

/-- A receiver discards the parameters it does not support. -/
@[req "REQ-24587-8.4.5-003"]
def receivedParameters (ps : List Param) : List Param := ps.filter fun p => supportedParameter p.1

theorem received_supported (ps : List Param) (p : Param) (h : p ∈ receivedParameters ps) :
    supportedParameter p.1 = true ∧ p ∈ ps := by
  simp [receivedParameters] at h
  exact ⟨h.2, h.1⟩

/-- The PQI values defined in this version: the standardised ones and the operator specific
range. Every other value is unsupported. -/
@[req "REQ-24587-8.4.5-004"]
def pqiSupported (v : UInt8) : Bool :=
  [21, 22, 23, 55, 56, 57, 58, 59, 90, 91].contains v || (128 ≤ v && v ≤ 254)

/-- "Extension of previously provided parameters": a parameter already present takes the
new value. -/
@[req "REQ-24587-8.4.5-002"]
def extendParameters (old new : List Param) : List Param :=
  (old.filter fun p => !new.any (·.1 == p.1)) ++ new

theorem extend_takes_new (old new : List Param) (p : Param)
    (h : p ∈ extendParameters old new) (hn : new.any (·.1 == p.1) = true) : p ∈ new := by
  simp only [extendParameters, List.mem_append, List.mem_filter] at h
  rcases h with h | h
  · simp [hn] at h
  · exact h

/-- The unit of a guaranteed or maximum flow bit rate, in kbit/s: unit 0 is not used, then
1, 4, 16, 64, 256 times each of kbit/s, Mbit/s, Gbit/s, Tbit/s and Pbit/s. Every value above
the table is read as 256 Pbit/s. -/
@[req "REQ-24587-8.4.5-005"]
def bitRateUnitKbps (code : UInt8) : Option Nat :=
  if code = 0 then none
  else
    let n := min (code.toNat - 1) 24
    some (4 ^ (n % 5) * 1000 ^ (n / 5))

theorem bitRateUnit_above (c : UInt8) (h : 25 ≤ c.toNat) :
    bitRateUnitKbps c = some (256 * 1000 ^ 4) := by
  have h0 : c ≠ 0 := by
    intro e; subst e; simp at h
  have h24 : min (c.toNat - 1) 24 = 24 := by omega
  simp [bitRateUnitKbps, h0, h24]

/-! ## Security policies (8.4.15 and 8.4.22) -/

/-- The signalling security policies of a UE: integrity in bits 1 to 3, ciphering in bits 5 to
7; bits 4 and 8 are spare. -/
structure PolicyPair where
  integrity : Policy
  ciphering : Policy
  deriving Repr, DecidableEq

/-- The sender codes bits 4 and 8 of the signalling policy as zero. -/
@[req "REQ-24587-8.4.15-003"]
def encodeSignallingPolicy (p : PolicyPair) : UInt8 :=
  encodePair p.integrity.code p.ciphering.code

/-- A value the receiver does not understand is "signalling integrity protection required",
and likewise for ciphering. -/
@[req "REQ-24587-8.4.15-001" "REQ-24587-8.4.15-002"]
def decodeSignallingPolicy (o : UInt8) : PolicyPair :=
  ⟨Policy.ofCode (decodePair o).1, Policy.ofCode (decodePair o).2⟩

theorem signallingPolicy_roundTrip (p : PolicyPair) :
    decodeSignallingPolicy (encodeSignallingPolicy p) = p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

theorem signallingPolicy_spare (p : PolicyPair) : encodeSignallingPolicy p &&& 0x88 = 0 :=
  FiveGLean.TS24554.IE.encodePair_spare _ _

@[req "REQ-24587-8.4.22-003"]
def encodeUserPlanePolicy (p : PolicyPair) : UInt8 := encodePair p.integrity.code p.ciphering.code

/-- The same rule for the user plane: unknown values mean "required". -/
@[req "REQ-24587-8.4.22-001" "REQ-24587-8.4.22-002"]
def decodeUserPlanePolicy (o : UInt8) : PolicyPair :=
  ⟨Policy.ofCode (decodePair o).1, Policy.ofCode (decodePair o).2⟩

theorem userPlanePolicy_roundTrip (p : PolicyPair) :
    decodeUserPlanePolicy (encodeUserPlanePolicy p) = p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

/-! ## Algorithms and user plane protection (8.4.18, 8.4.23, 8.4.24) -/

/-- Selected security algorithms: identity 0 is the null algorithm. -/
structure Algorithms where
  integrity : BitVec 3
  ciphering : BitVec 3
  deriving Repr, DecidableEq

@[req "REQ-24587-8.4.18-001"]
def encodeAlgorithms (a : Algorithms) : UInt8 := encodePair a.integrity a.ciphering

theorem algorithms_spare (a : Algorithms) : encodeAlgorithms a &&& 0x88 = 0 :=
  FiveGLean.TS24554.IE.encodePair_spare _ _

/-- The agreed user plane protection (on, off or either), two three-bit fields. -/
@[req "REQ-24587-8.4.23-001"]
def encodeUserPlaneProtection (integrity ciphering : BitVec 3) : UInt8 :=
  encodePair integrity ciphering

theorem userPlaneProtection_spare (i c : BitVec 3) : encodeUserPlaneProtection i c &&& 0x88 = 0 :=
  FiveGLean.TS24554.IE.encodePair_spare _ _

/-- Bit 1 asks for a fresh K NRP; bits 2 to 8 are spare. -/
@[req "REQ-24587-8.4.24-001"]
def encodeReauthentication (wanted : Bool) : UInt8 := if wanted then 1 else 0

theorem reauthentication_spare (b : Bool) : encodeReauthentication b &&& 0xFE = 0 := by
  cases b <;> decide

/-! ## Non-IP PDU (clauses 9.2 and 9.3) -/

/-- The V2X message families of table 9.2.1. -/
inductive Family where
  | ieee1609 | iso | etsiIts | ccsa | slpp | rspp
  deriving Repr, DecidableEq

def Family.code : Family → UInt8
  | .ieee1609 => 1 | .iso => 2 | .etsiIts => 3 | .ccsa => 4 | .slpp => 5 | .rspp => 6

def Family.all : List Family := [.ieee1609, .iso, .etsiIts, .ccsa, .slpp, .rspp]

def Family.decode (o : UInt8) : Option Family := Family.all.find? fun f => f.code == o

theorem Family.decode_code (f : Family) : Family.decode f.code = some f := by
  cases f <;> decide

/-- Octet 1 is the non-IP type field (the message family), the rest the payload. -/
def encodeNonIp (f : Family) (payload : List UInt8) : List UInt8 := f.code :: payload

def decodeNonIp : List UInt8 → Option (Family × List UInt8)
  | [] => none
  | t :: payload => (Family.decode t).map (·, payload)

theorem decodeNonIp_encode (f : Family) (p : List UInt8) :
    decodeNonIp (encodeNonIp f p) = some (f, p) := by
  simp [encodeNonIp, decodeNonIp, Family.decode_code]

end FiveGLean.TS24587.IE
