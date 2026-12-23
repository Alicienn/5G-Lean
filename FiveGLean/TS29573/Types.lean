/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Subscription
import FiveGLean.TS29500.RespHeaders

/-!
# TS 29.573: identifiers, features and enumerations of the N32 interface

64 bit identifiers of the N32 interface (N32-f context id, N32 handshake id, N32-f message
id) with their hexadecimal encodings, the features of the N32 Handshake service and the
enumerations of clause 6.1.5.3.
-/

namespace FiveGLean.TS29573

open FiveGLean.TS29571
open FiveGLean.TS29500 (N32Purpose)

/-! ## Hexadecimal identifiers -/

/-- Upper case hexadecimal digit of a value below 16. -/
def hexChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('A'.toNat + (d - 10))

theorem hexVal_hexChar (d : Nat) (h : d < 16) : hexVal? (hexChar d) = some d := by
  have : ∀ i : Fin 16, hexVal? (hexChar i.val) = some i.val := by decide
  exact this ⟨d, h⟩

/-- `w` hexadecimal characters of `n`, most significant first. -/
def encodeHex : Nat → Nat → List Char
  | 0, _ => []
  | w + 1, n => encodeHex w (n / 16) ++ [hexChar (n % 16)]

/-- Value of a list of hexadecimal characters, most significant first. -/
def decodeHex (cs : List Char) : Option Nat :=
  cs.foldlM (fun acc c => (hexVal? c).map (acc * 16 + ·)) 0

theorem encodeHex_length (w n : Nat) : (encodeHex w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeHex, ih]

theorem decodeHex_encodeHex (w n : Nat) (h : n < 16 ^ w) : decodeHex (encodeHex w n) = some n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst this
    rfl
  | succ w ih =>
    have h1 : n / 16 < 16 ^ w := by
      rw [Nat.pow_succ] at h
      omega
    have h2 := ih (n / 16) h1
    unfold decodeHex at h2 ⊢
    rw [encodeHex, List.foldlM_append, h2]
    simp [hexVal_hexChar (n % 16) (Nat.mod_lt _ (by decide))]
    omega

/-- Encoding of a 64 bit identifier as 16 hexadecimal characters. -/
@[req "REQ-29573-6.1.5.2.2-004" "REQ-29573-6.1.5.2.2-005" "REQ-29573-6.1.5.2.2-006"]
def encodeId64 (v : UInt64) : String := String.ofList (encodeHex 16 v.toNat)

/-- Decoding accepts both letter cases, as the published pattern does (see AMB-2957301). -/
def decodeId64 (s : String) : Option UInt64 :=
  if s.toList.length = 16 then (decodeHex s.toList).map UInt64.ofNat else none

theorem decodeId64_encodeId64 (v : UInt64) : decodeId64 (encodeId64 v) = some v := by
  have h : v.toNat < 16 ^ 16 := by
    have := v.toNat_lt
    simpa using this
  simp [decodeId64, encodeId64, encodeHex_length, decodeHex_encodeHex 16 v.toNat h]

/-- The encoding has 16 characters out of "0" to "9" and "A" to "F", four bits each, and the
most significant character comes first. -/
@[req "REQ-29573-6.1.5.2.3-007" "REQ-29573-6.1.5.2.3-008" "REQ-29573-6.1.5.2.3-009"]
theorem encodeId64_spec (v : UInt64) :
    (encodeId64 v).toList.length = 16 ∧ decodeHex (encodeId64 v).toList = some v.toNat ∧
      ∀ c ∈ (encodeId64 v).toList, c ∈ "0123456789ABCDEF".toList := by
  have h : v.toNat < 16 ^ 16 := by
    have := v.toNat_lt
    simpa using this
  have upper : ∀ i : Fin 16, hexChar i.val ∈ "0123456789ABCDEF".toList := by decide
  have digits : ∀ w n : Nat, ∀ c ∈ encodeHex w n, c ∈ "0123456789ABCDEF".toList := by
    intro w
    induction w with
    | zero => intro n c hc; simp [encodeHex] at hc
    | succ w ih =>
      intro n c hc
      rw [encodeHex, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih _ c hc
      · exact upper ⟨n % 16, Nat.mod_lt _ (by decide)⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [encodeId64, encodeHex_length]
  · simp [encodeId64, decodeHex_encodeHex 16 v.toNat h]
  · simpa [encodeId64] using digits 16 v.toNat

/-- Distinct identifiers have distinct encodings. -/
theorem encodeId64_injective (a b : UInt64) (h : encodeId64 a = encodeId64 b) : a = b := by
  have := congrArg decodeId64 h
  simpa [decodeId64_encodeId64] using this

/-- `^[A-Fa-f0-9]{16}$`, the pattern of the context and handshake identifiers. -/
def isId64 (s : String) : Bool := (decodeId64 s).isSome

/-- The N32-f message identifier: a 64 bit integer in hexadecimal, 1 to 16 characters
(see AMB-2957302 about the published pattern). -/
def isMessageId (s : String) : Bool :=
  !s.isEmpty && s.toList.length ≤ 16 && s.toList.all isHexChar

theorem isMessageId_encodeHex (w n : Nat) (h0 : 0 < w) (h : w ≤ 16)
    (hall : (encodeHex w n).all isHexChar = true) :
    isMessageId (String.ofList (encodeHex w n)) = true := by
  have hl := encodeHex_length w n
  have hne : encodeHex w n ≠ [] := by
    intro hc
    rw [hc] at hl
    simp at hl
    omega
  simp [isMessageId, hl, h, hall, hne]

/-! ## Security capabilities (Table 6.1.5.3.3-1) -/

inductive SecurityCapability where
  | tls
  | prins
  /-- Termination of the N32-f TLS connection (feature NFTLST). -/
  | none
  deriving DecidableEq, Repr

def SecurityCapability.toString : SecurityCapability → String
  | .tls => "TLS"
  | .prins => "PRINS"
  | .none => "NONE"

def SecurityCapability.parse : String → Option SecurityCapability
  | "TLS" => some .tls
  | "PRINS" => some .prins
  | "NONE" => some .none
  | _ => Option.none

theorem SecurityCapability.parse_toString (c : SecurityCapability) :
    SecurityCapability.parse c.toString = some c := by
  cases c <;> rfl

/-! ## Features of the N32 Handshake service (Table 6.1.7-1) -/

inductive Feature where
  | nftlst
  | psepro
  | psiu
  | sndn32f
  | tlscor
  deriving DecidableEq, Repr

/-- Position of a feature in `supportedFeatures`, starting with 1. -/
def Feature.number : Feature → Nat
  | .nftlst => 1
  | .psepro => 2
  | .psiu => 3
  | .sndn32f => 4
  | .tlscor => 5

def allFeatures : List Feature := [.nftlst, .psepro, .psiu, .sndn32f, .tlscor]

theorem Feature.number_injective (a b : Feature) (h : a.number = b.number) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Only PSIU is mandatory in this release. -/
@[req "REQ-29573-6.1.7-007"]
def Feature.mandatory : Feature → Bool
  | .psiu => true
  | _ => false

/-- A conforming SEPP supports every mandatory feature. -/
@[req "REQ-29573-6.1.7-007"]
def featuresConform (supported : List Feature) : Bool :=
  (allFeatures.filter Feature.mandatory).all supported.contains

theorem featuresConform_psiu (s : List Feature) : featuresConform s = s.contains .psiu := by
  simp [featuresConform, allFeatures, Feature.mandatory]

/-- The features in use are those both sides support (TS 29.500 clause 6.6). -/
@[req "REQ-29573-6.1.7-001" "REQ-29573-6.1.7-004"]
def negotiateFeatures (consumer producer : List Feature) : List Feature :=
  producer.filter consumer.contains

theorem negotiateFeatures_mutual (c p : List Feature) (f : Feature)
    (h : f ∈ negotiateFeatures c p) : f ∈ c ∧ f ∈ p := by
  simp [negotiateFeatures] at h
  exact ⟨h.2, h.1⟩

/-! ## Purposes of an N32 connection (Table 6.1.5.3.9-1) -/

/-- The purposes listed in TS 29.573; TS 29.500 reuses the same type. -/
def definedPurposes : List N32Purpose :=
  [.roaming, .interPlmnMobility, .smsInterconnect, .roamingTest, .interPlmnMobilityTest,
    .smsInterconnectTest, .snpnInterconnect, .snpnInterconnectTest, .disasterRoaming,
    .disasterRoamingTest, .dataAnalyticsExchange, .dataAnalyticsExchangeTest,
    .subscriptionBasedRouting]

theorem definedPurposes_roundTrip :
    definedPurposes.all (fun p => N32Purpose.parse p.toString == some p) = true := by decide

def isDisasterPurpose (p : N32Purpose) : Bool :=
  p == .disasterRoaming || p == .disasterRoamingTest

/-- `IntendedN32Purpose` (clause 6.1.5.2.16). -/
structure IntendedN32Purpose where
  usagePurpose : N32Purpose
  additionalInfo : Option String := none
  cause : Option String := none
  deriving DecidableEq, Repr

/-- The cause is only present on a rejected purpose. -/
@[req "REQ-29573-6.1.5.2.16-001" "REQ-29573-6.1.5.2.3-014"]
def IntendedN32Purpose.allowed (p : IntendedN32Purpose) : IntendedN32Purpose :=
  { p with cause := none }

theorem IntendedN32Purpose.allowed_no_cause (p : IntendedN32Purpose) :
    p.allowed.cause = none := rfl

/-! ## Enumerations used by protection policies and error reports -/

/-- `IeType` (Table 6.1.5.3.5-1). -/
@[req "REQ-29573-6.1.5.3.5-001"]
inductive IeType where
  | ueId
  | location
  | keyMaterial
  | authenticationMaterial
  | authorizationToken
  | recursiveNonLeaf
  | other
  | nonsensitive
  deriving DecidableEq, Repr

def IeType.toString : IeType → String
  | .ueId => "UEID"
  | .location => "LOCATION"
  | .keyMaterial => "KEY_MATERIAL"
  | .authenticationMaterial => "AUTHENTICATION_MATERIAL"
  | .authorizationToken => "AUTHORIZATION_TOKEN"
  | .recursiveNonLeaf => "RECURSIVE_NON_LEAF"
  | .other => "OTHER"
  | .nonsensitive => "NONSENSITIVE"

/-- `IeLocation` (Table 6.1.5.3.6-1). -/
inductive IeLocation where
  | uriParam
  | header
  | body
  | multipartBinary
  | uriPath
  deriving DecidableEq, Repr

def IeLocation.toString : IeLocation → String
  | .uriParam => "URI_PARAM"
  | .header => "HEADER"
  | .body => "BODY"
  | .multipartBinary => "MULTIPART_BINARY"
  | .uriPath => "URI_PATH"

/-- `N32fErrorType` (Table 6.1.5.3.7-1). -/
inductive N32fErrorType where
  | integrityCheckFailed
  | integrityCheckOnModificationsFailed
  | modificationsInstructionsFailed
  | decipheringFailed
  | messageReconstructionFailed
  | contextNotFound
  | integrityKeyExpired
  | encryptionKeyExpired
  | policyMismatch
  | networkMaintenance
  | insufficientResources
  | noConnectionDueToContract
  | idleN32fConnection
  | switchingToAnotherRi
  | noConnectionDueToConnectivity
  deriving DecidableEq, Repr

/-- Causes that only a roaming intermediary sends, possibly with a release indication. -/
def N32fErrorType.fromRi : N32fErrorType → Bool
  | .networkMaintenance | .insufficientResources | .noConnectionDueToContract
  | .idleN32fConnection | .switchingToAnotherRi | .noConnectionDueToConnectivity => true
  | _ => false

/-- `CONTEXT_NOT_FOUND` is deprecated for error reports over N32-c. -/
def N32fErrorType.usableOnN32c (t : N32fErrorType) : Bool := t != .contextNotFound

/-- `FailureReason` (Table 6.1.5.3.8-1). -/
inductive FailureReason where
  | invalidJsonPointer
  | invalidIndexToEncryptedBlock
  | invalidHttpHeader
  deriving DecidableEq, Repr

/-- `N32ReleaseIndication` (Table 6.1.5.3.10-1). -/
inductive N32ReleaseIndication where
  | releaseReestablishmentAllowed
  | releaseReestablishmentNotAllowed
  | reestablish
  deriving DecidableEq, Repr

/-- May the SEPP set the context or connection up again later? -/
@[req "REQ-29573-6.1.5.3.10-001" "REQ-29573-6.1.5.3.10-002"]
def N32ReleaseIndication.mayReestablish : N32ReleaseIndication → Bool
  | .releaseReestablishmentAllowed => true
  | .releaseReestablishmentNotAllowed => false
  | .reestablish => true

/-- The simple data types of clauses 6.1.5.3.2 and 6.2.5.3.2: table 6.1.5.3.2-1 is empty. -/
@[req "REQ-29573-6.1.5.3.2-001" "REQ-29573-6.2.5.3.2-001"]
def simpleDataTypes : List String := []

end FiveGLean.TS29573
