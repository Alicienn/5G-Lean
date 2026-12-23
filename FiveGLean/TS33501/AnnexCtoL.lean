/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Services

/-!
# TS 33.501 annexes C, D, F, J, K and L: subscriber identity concealment,
null algorithms, EAP identities, SRVCC, 5G LAN and time sensitive communication

Elliptic curve operations, the KDF, the MAC and the block cipher are abstract.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Protection schemes (annex C) -/

/-- Largest scheme output of a proprietary scheme. -/
@[req "REQ-33501-C.1-001" "REQ-33501-C.1-002" "REQ-33501-C.1-003"]
def proprietaryOutputOk (inputSize outputSize : Nat) : Bool := outputSize ≤ 3000 + inputSize

/-- The null scheme returns its input, both ways. -/
@[req "REQ-33501-C.2-001"]
def nullScheme (input : Octets) : Octets := input

theorem nullScheme_round_trip (x : Octets) : nullScheme (nullScheme x) = x := rfl

/-- BCD coding of the MSIN: first digit in the low half octet; an odd last digit
is padded with 1111 in bits 5 to 8. -/
@[req "REQ-33501-C.3.1-002" "REQ-33501-C.3.1-003"]
def msinOctets : List (Fin 10) → Octets
  | [] => []
  | [d] => [UInt8.ofNat (0xF0 + d.val)]
  | a :: b :: rest => UInt8.ofNat (b.val * 16 + a.val) :: msinOctets rest

theorem msinOctets_length (l : List (Fin 10)) : (msinOctets l).length = (l.length + 1) / 2 := by
  induction l using msinOctets.induct with
  | case1 => rfl
  | case2 => simp [msinOctets]
  | case3 a b rest ih => simp [msinOctets, ih]; omega

#guard msinOctets [0, 0, 1, 2, 3] == [0x00, 0x21, 0xF3]

/-- The scheme input follows the identity type: BCD digits for an IMSI, the
username octets for a network specific identifier. -/
@[req "REQ-33501-C.3.1-001" "REQ-33501-C.3.1-004"]
def schemeInput (msin : List (Fin 10)) (username : Option String) : Octets :=
  match username with
  | some u => utf8 u
  | none => msinOctets msin

/-- The primitives of an ECIES suite. -/
structure Ecies where
  publicOf : Octets → Octets
  agree : Octets → Octets → Octets
  kdf : Octets → Octets → Octets × Octets × Octets
  encrypt : Octets → Octets → Octets → Octets
  mac : Octets → Octets → Octets

structure EciesOutput where
  ephemeral : Octets
  cipher : Octets
  tag : Octets
  deriving DecidableEq, Repr

/-- UE side: a fresh ephemeral key pair, the shared key, the KDF with the
ephemeral public key as SharedInfo1, CTR encryption and the MAC over the
ciphertext. -/
@[req "REQ-33501-C.3.2-001" "REQ-33501-C.3.2-002" "REQ-33501-C.3.2-003"]
def conceal (e : Ecies) (hnPublic ephemeralPrivate input : Octets) : EciesOutput :=
  let eph := e.publicOf ephemeralPrivate
  let (ek, icb, mk) := e.kdf (e.agree ephemeralPrivate hnPublic) eph
  let c := e.encrypt ek icb input
  ⟨eph, c, e.mac mk c⟩

/-- Home network side: the same key from the received ephemeral key, the MAC
checked before decryption. -/
@[req "REQ-33501-C.3.3-001" "REQ-33501-C.3.3-002"]
def deconceal (e : Ecies) (hnPrivate : Octets) (o : EciesOutput) : Option Octets :=
  let (ek, icb, mk) := e.kdf (e.agree hnPrivate o.ephemeral) o.ephemeral
  if e.mac mk o.cipher == o.tag then some (e.encrypt ek icb o.cipher) else none

/-- Concealment and de-concealment are inverse when Diffie-Hellman agrees and
CTR mode is its own inverse. -/
theorem deconceal_conceal (e : Ecies) (hn x input : Octets)
    (dh : e.agree hn (e.publicOf x) = e.agree x (e.publicOf hn))
    (ctr : ∀ k i m, e.encrypt k i (e.encrypt k i m) = m) :
    deconceal e hn (conceal e (e.publicOf hn) x input) = some input := by
  simp [deconceal, conceal, dh, ctr]

/-- Parameters of a standardised profile. -/
structure EciesProfile where
  curve : String
  primitive : String
  pointCompression : Bool
  kdfName : String := "ANSI-X9.63-KDF"
  hash : String := "SHA-256"
  macName : String := "HMAC-SHA-256"
  macKeyLen : Nat := 32
  macLen : Nat := 8
  enc : String := "AES-128-CTR"
  encKeyLen : Nat := 16
  icbLen : Nat := 16
  backwardsCompatible : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-33501-C.3.4.0-001" "REQ-33501-C.3.4.0-004" "REQ-33501-C.3.4.0-005" "REQ-33501-C.3.4.0-006"]
def profileA : EciesProfile :=
  { curve := "Curve25519", primitive := "X25519", pointCompression := false }

@[req "REQ-33501-C.3.4.0-007" "REQ-33501-C.3.4.0-008"]
def profileB : EciesProfile :=
  { curve := "secp256r1", primitive := "ECCDH", pointCompression := true }

/-- The MAC tag is the `maclen` most significant octets of the HMAC output. -/
@[req "REQ-33501-C.3.4.0-002" "REQ-33501-C.3.4.0-003"]
def truncatedTag (p : EciesProfile) (hmacOutput : Octets) : Octets := hmacOutput.take p.macLen

@[req "REQ-33501-C.3.4.1-001" "REQ-33501-C.3.4.1-002" "REQ-33501-C.3.4.1-003" "REQ-33501-C.3.4.1-004"]
theorem profileA_curve : profileA.curve = "Curve25519" ∧ profileA.primitive = "X25519" :=
  ⟨rfl, rfl⟩

@[req "REQ-33501-C.3.4.1-005" "REQ-33501-C.3.4.1-006" "REQ-33501-C.3.4.1-007" "REQ-33501-C.3.4.1-008"]
theorem profileA_kdf : profileA.pointCompression = false ∧ profileA.kdfName = "ANSI-X9.63-KDF" ∧
    profileA.hash = "SHA-256" := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-C.3.4.1-009" "REQ-33501-C.3.4.1-010" "REQ-33501-C.3.4.1-011" "REQ-33501-C.3.4.1-012"]
theorem profileA_mac : profileA.macName = "HMAC-SHA-256" ∧ profileA.macKeyLen = 32 ∧
    profileA.macLen = 8 := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-C.3.4.1-013" "REQ-33501-C.3.4.1-014" "REQ-33501-C.3.4.1-015" "REQ-33501-C.3.4.1-016"]
theorem profileA_enc : profileA.enc = "AES-128-CTR" ∧ profileA.encKeyLen = 16 ∧
    profileA.icbLen = 16 ∧ profileA.backwardsCompatible = false := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-33501-C.3.4.2-001" "REQ-33501-C.3.4.2-002" "REQ-33501-C.3.4.2-003" "REQ-33501-C.3.4.2-004"]
theorem profileB_curve : profileB.curve = "secp256r1" ∧ profileB.primitive = "ECCDH" :=
  ⟨rfl, rfl⟩

@[req "REQ-33501-C.3.4.2-005" "REQ-33501-C.3.4.2-006" "REQ-33501-C.3.4.2-007" "REQ-33501-C.3.4.2-008"]
theorem profileB_kdf : profileB.pointCompression = true ∧ profileB.kdfName = "ANSI-X9.63-KDF" ∧
    profileB.hash = "SHA-256" := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-C.3.4.2-009" "REQ-33501-C.3.4.2-010" "REQ-33501-C.3.4.2-011" "REQ-33501-C.3.4.2-012"]
theorem profileB_mac : profileB.macName = "HMAC-SHA-256" ∧ profileB.macKeyLen = 32 ∧
    profileB.macLen = 8 := ⟨rfl, rfl, rfl⟩

@[req "REQ-33501-C.3.4.2-013" "REQ-33501-C.3.4.2-014" "REQ-33501-C.3.4.2-015" "REQ-33501-C.3.4.2-016"]
theorem profileB_enc : profileB.enc = "AES-128-CTR" ∧ profileB.encKeyLen = 16 ∧
    profileB.icbLen = 16 ∧ profileB.backwardsCompatible = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Null ciphering and integrity (annex D) -/

/-- NEA0: a keystream of zeroes of the requested length, used like any other. -/
@[req "REQ-33501-D.1-001" "REQ-33501-D.1-002" "REQ-33501-D.1-003"]
def nea0Keystream (length : Nat) : List Bool := List.replicate length false

def applyKeystream (keystream data : List Bool) : List Bool := List.zipWith xor data keystream

theorem nea0_identity (d : List Bool) : applyKeystream (nea0Keystream d.length) d = d := by
  induction d with
  | nil => rfl
  | cons a t ih =>
    simpa [applyKeystream, nea0Keystream, List.replicate_succ] using ih

/-- Deciphering applies the same keystream again. -/
@[req "REQ-33501-D.2.1.1-001" "REQ-33501-D.2.1.1-002" "REQ-33501-D.2.1.1-003"]
theorem applyKeystream_twice (k d : List Bool) (h : d.length ≤ k.length) :
    applyKeystream k (applyKeystream k d) = d := by
  induction d generalizing k with
  | nil => simp [applyKeystream]
  | cons a t ih =>
    cases k with
    | nil => simp at h
    | cons b k =>
      have := ih k (by simpa using h)
      simp [applyKeystream] at this ⊢
      exact this

/-- NIA0 gives an all zero 32-bit MAC and no replay protection; it is never used
on data radio bearers, and on signalling bearers only for unauthenticated
emergency sessions. -/
@[req "REQ-33501-D.1-004" "REQ-33501-D.1-005" "REQ-33501-D.1-006"]
def nia0Mac : BitVec 32 := 0

@[req "REQ-33501-D.1-007" "REQ-33501-D.1-008"]
def nia0Allowed (dataBearer unauthenticatedEmergency : Bool) : Bool :=
  !dataBearer && unauthenticatedEmergency

theorem nia0_never_on_drb (e : Bool) : nia0Allowed true e = false := rfl

@[req "REQ-33501-D.3.1.1-001"]
def directionBit (downlink : Bool) : Nat := if downlink then 1 else 0

/-! ## EAP identities (annex F) -/

/-- With the SUCI sent outside EAP, the UE answers an identity request with a
client error and the exchange ends. -/
@[req "REQ-33501-F.2-001" "REQ-33501-F.2-002" "REQ-33501-F.2-003" "REQ-33501-F.2-004"]
def onEapIdentityRequest : String × String := ("EAP-Response/AKA-Client-Error", "unable to process packet")

@[req "REQ-33501-F.3-001"]
def use5gKeyDerivation (kdfInput : String) (atKdf : Nat) (fastReauth : Bool) : Bool :=
  kdfInput.startsWith "5G:" && atKdf == 1 && !fastReauth

inductive EapSupi where
  | imsi (value : String)
  | nsi (nai : String)
  | gli (nai : String)
  | gci (nai : String)
  deriving DecidableEq, Repr

@[req "REQ-33501-F.3-002" "REQ-33501-F.3-003" "REQ-33501-F.3-004" "REQ-33501-F.3-005"]
def eapIdentity : EapSupi → String
  | .imsi v | .nsi v | .gli v | .gci v => v

/-! ## SRVCC from 5G to UTRAN (annex J) -/

@[req "REQ-33501-J.1.1-001"]
def srvccFromUtranAllowed : Bool := false

@[req "REQ-33501-J.1.1-002"]
def mayAccess5gAfterSrvcc (reauthenticated : Bool) : Bool := reauthenticated

/-- The AMF derives K_ASME_SRVCC (A.21, `derive`) from K_AMF and the downlink
COUNT; K_AMF itself never leaves; the HO command carries 4 bits of the COUNT. -/
structure SrvccRequest where
  kasme : Octets
  eksi : Nat
  capability : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-J.1.2-001" "REQ-33501-J.1.2-002" "REQ-33501-J.1.2-003"]
def amfSrvcc (derive : Octets → Nat → Octets) (kamfKey : Octets) (downlink ngKsi : Nat)
    (capability : Octets) : SrvccRequest := ⟨derive kamfKey downlink, ngKsi, capability⟩

@[req "REQ-33501-J.1.1-003"]
theorem srvcc_sends_derived_key (d : Octets → Nat → Octets) (k : Octets) (n i : Nat)
    (c : Octets) : (amfSrvcc d k n i c).kasme = d k n := rfl

@[req "REQ-33501-J.1.2-004" "REQ-33501-J.1.2-005"]
def srvccCountBits (downlink : Nat) : Nat := downlink % 16

/-- The UE estimates the downlink COUNT from the 4 low bits in the handover command:
the first value above its stored COUNT with those bits. -/
def ueSrvccEstimate (stored lsb : Nat) : Nat :=
  if stored < stored - stored % 16 + lsb then stored - stored % 16 + lsb
  else stored - stored % 16 + lsb + 16

/-- The UE estimates the COUNT and derives the same keys, identified by eKSI. -/
@[req "REQ-33501-J.1.2-006" "REQ-33501-J.1.2-007" "REQ-33501-J.1.2-008" "REQ-33501-J.1.2-009"]
def ueSrvcc (derive : Octets → Nat → Octets) (kamfKey : Octets) (stored lsb eksi : Nat) :
    Nat × Octets := (eksi, derive kamfKey (ueSrvccEstimate stored lsb))

/-- The 4 bits are enough while the AMF's COUNT is ahead of the UE's stored one by 1 to 16. -/
theorem ueSrvccEstimate_correct (s d : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    ueSrvccEstimate s (srvccCountBits d) = d := by
  unfold ueSrvccEstimate srvccCountBits
  split <;> omega

/-- UE and AMF derive the same K_ASME_SRVCC inside that window. -/
theorem srvcc_agreement (derive : Octets → Nat → Octets) (k c : Octets) (s d i : Nat)
    (h1 : s < d) (h2 : d ≤ s + 16) :
    (ueSrvcc derive k s (srvccCountBits d) i).2 = (amfSrvcc derive k d i c).kasme := by
  simp [ueSrvcc, amfSrvcc, ueSrvccEstimate_correct s d h1 h2]

/-- Outside that window the UE derives a key the AMF did not use: the estimate never
exceeds the stored COUNT by more than 16. -/
theorem srvcc_wrong_outside_window (s : Nat) :
    ueSrvccEstimate s (srvccCountBits (s + 17)) ≠ s + 17 := by
  unfold ueSrvccEstimate srvccCountBits
  split <;> omega

/-! ## 5G LAN and time sensitive communication (annexes K and L) -/

@[req "REQ-33501-K.2-001"]
def lanAuthorization : String := "secondary authentication"

/-- One UP security policy for all PDU sessions of a LAN group. -/
@[req "REQ-33501-K.3-001"]
def uniformGroupPolicy {α : Type} [BEq α] (policies : List α) : Bool :=
  policies.all fun p => policies.head? == some p

/-- TSC user data, (g)PTP included, is protected on the UP with enforcement
"required" towards the TSC UE; time synchronisation exposure uses clause 12. -/
@[req "REQ-33501-L.3-001" "REQ-33501-L.3-002"]
def tscUpEnforcement : String := "required"

@[req "REQ-33501-L.4-001"]
def timeExposureProtection : Mechanism := .tls

end FiveGLean.TS33501
