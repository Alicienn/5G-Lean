/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Services
import FiveGLean.TS33501.AsUpSecurity

/-!
# TS 33.501 annexes C, D, F, J, K and L: subscriber identity concealment,
null algorithms, EAP identities, SRVCC, 5G LAN and time sensitive communication

The ECIES profiles of Annex C are in `FiveGLean.Crypto.Ecies` and the SUCI
computation in `SuciCompute.lean`.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Protection schemes (annex C) -/

/-- Largest scheme output of a proprietary scheme: 3000 octets plus the input. -/
@[req "REQ-33501-C.1-002"]
def proprietaryOutputOk (inputSize outputSize : Nat) : Bool := outputSize ≤ 3000 + inputSize

/-- The UE does not send a SUCI whose scheme output is larger, and the network
may reject one; a scheme output is passed on only within the bound. -/
@[req "REQ-33501-C.1-003"]
def boundedSchemeOutput (input output : Octets) : Option Octets :=
  if proprietaryOutputOk input.length output.length then some output else none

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
@[req "REQ-33501-D.2.1.1-002"]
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

/-- NIA0 gives a 32-bit MAC-I and NAS-MAC of all zeroes. -/
@[req "REQ-33501-D.1-004"]
def nia0Mac : BitVec 32 := 0

/-- NIA0 is used on no data radio bearer, and on a signalling radio bearer only
for unauthenticated emergency sessions. -/
@[req "REQ-33501-D.1-007" "REQ-33501-D.1-008"]
def nia0Allowed (dataBearer unauthenticatedEmergency : Bool) : Bool :=
  !dataBearer && unauthenticatedEmergency

theorem nia0_never_on_drb (e : Bool) : nia0Allowed true e = false := rfl

@[req "REQ-33501-D.3.1.1-001" "REQ-33501-D.2.1.1-001"]
def directionBit (downlink : Bool) : Nat := if downlink then 1 else 0

/-! ## EAP identities (annex F) -/

/-- The EAP requests for an identity a UE can still receive. -/
inductive EapIdentityRequest where
  | identity
  | akaIdentity
  deriving DecidableEq, Repr

/-- The response of the UE, and whether the exchange ends with it. -/
structure EapIdentityAnswer where
  packet : String
  errorCode : String
  terminates : Bool
  deriving DecidableEq, Repr

/-- The UE does not reveal its permanent identity: it answers with a client error
and the exchange ends. -/
@[req "REQ-33501-F.2-003" "REQ-33501-F.2-004"]
def ueOnEapIdentityRequest (_ : EapIdentityRequest) : EapIdentityAnswer :=
  ⟨"EAP-Response/AKA-Client-Error", "unable to process packet", true⟩

/-- The identity of the SUPI in the key derivation: the IMSI digits, or the NAI
of a network specific identifier, GLI or GCI. -/
def identityOfSupi : FiveGLean.TS23003.Subscriber.Supi → List Char
  | .imsi i => i.toChars
  | .nsi n => n.toChars
  | .gli n => n.toChars
  | .gci n => n.toChars

/-- The identity is set for key derivation when `AT_KDF_INPUT` has the prefix
"5G:", `AT_KDF` is 1 and this is not a fast re-authentication. -/
@[req "REQ-33501-F.3-001"]
def keyDerivationIdentity (kdfInput : String) (atKdf : Nat) (fastReauth : Bool)
    (supi : FiveGLean.TS23003.Subscriber.Supi) : Option (List Char) :=
  if kdfInput.startsWith "5G:" && atKdf == 1 && !fastReauth then some (identityOfSupi supi)
  else none

@[req "REQ-33501-F.3-002" "REQ-33501-F.3-003" "REQ-33501-F.3-004" "REQ-33501-F.3-005"]
theorem identity_by_supi_type (i : FiveGLean.TS23003.Subscriber.Imsi)
    (n : FiveGLean.TS23003.Subscriber.Nai) :
    identityOfSupi (.imsi i) = i.toChars ∧ identityOfSupi (.nsi n) = n.toChars ∧
      identityOfSupi (.gli n) = n.toChars ∧ identityOfSupi (.gci n) = n.toChars :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## SRVCC from 5G to UTRAN (annex J) -/

/-- After an SRVCC session from 5G to UTRAN has ended, the UE accesses 5G only
after a successful (re)authentication in 5GS. -/
@[req "REQ-33501-J.1.1-002"]
def mayAccess5g (afterSrvcc reauthenticatedSince : Bool) : Bool :=
  !afterSrvcc || reauthenticatedSince

/-- What the AMF sends to the MME_SRVCC in the Forward Relocation Request. -/
structure SrvccRequest where
  kasme : Octets
  eksi : Nat
  capability : Octets
  deriving DecidableEq, Repr

/-- The AMF derives K_ASME_SRVCC from K_AMF and the current downlink NAS COUNT
(A.21), assigns ngKSI to eKSI and sends both with the UE security capability. -/
@[req "REQ-33501-J.1.2-001" "REQ-33501-J.1.2-002"]
def amfSrvcc (kamfKey : Octets) (downlink ngKsi : Nat) (capability : Octets) : SrvccRequest :=
  ⟨kasmeSrvcc kamfKey (natBE 4 downlink), ngKsi, capability⟩

/-- K_AMF does not leave the AMF: the request carries the derived key. -/
@[req "REQ-33501-J.1.1-003"]
theorem srvcc_sends_derived_key (k : Octets) (n i : Nat) (c : Octets) :
    (amfSrvcc k n i c).kasme = kasmeSrvcc k (natBE 4 n) := rfl

/-- The 4 least significant bits of the COUNT in the handover command. -/
structure SrvccHoCommand where
  countLsb : Nat
  deriving DecidableEq, Repr

/-- The HO command of the AMF to the gNB. -/
def amfSrvccHoCommand (downlink : Nat) : SrvccHoCommand := ⟨downlink % 16⟩

/-- The HO command of the gNB to the UE takes the bits received from the AMF. -/
def gnbSrvccHoCommand (fromAmf : SrvccHoCommand) : SrvccHoCommand := ⟨fromAmf.countLsb⟩

@[req "REQ-33501-J.1.2-004" "REQ-33501-J.1.2-005"]
theorem ue_receives_count_bits (downlink : Nat) :
    (gnbSrvccHoCommand (amfSrvccHoCommand downlink)).countLsb = downlink % 16 := rfl

/-- The UE estimates the downlink COUNT from the 4 low bits in the handover command:
the first value above its stored COUNT with those bits. -/
def ueSrvccEstimate (stored lsb : Nat) : Nat :=
  if stored < stored - stored % 16 + lsb then stored - stored % 16 + lsb
  else stored - stored % 16 + lsb + 16

/-- The UE derives K_ASME_SRVCC from K_AMF and the COUNT estimated from the 4
bits, and identifies the keys by eKSI (= ngKSI). -/
@[req "REQ-33501-J.1.2-006" "REQ-33501-J.1.2-008"]
def ueSrvcc (kamfKey : Octets) (stored lsb ngKsi : Nat) : Nat × Octets :=
  (ngKsi, kasmeSrvcc kamfKey (natBE 4 (ueSrvccEstimate stored lsb)))

/-- The 4 bits are enough while the AMF's COUNT is ahead of the UE's stored one by 1 to 16. -/
theorem ueSrvccEstimate_correct (s d : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    ueSrvccEstimate s (d % 16) = d := by
  unfold ueSrvccEstimate
  split <;> omega

/-- UE and AMF derive the same K_ASME_SRVCC inside that window. -/
theorem srvcc_agreement (k c : Octets) (s d i : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    (ueSrvcc k s (amfSrvccHoCommand d).countLsb i).2 = (amfSrvcc k d i c).kasme := by
  simp [ueSrvcc, amfSrvcc, amfSrvccHoCommand, ueSrvccEstimate_correct s d h1 h2]

/-- Outside that window the UE estimates another COUNT: the estimate never exceeds
the stored COUNT by more than 16. -/
theorem srvcc_wrong_outside_window (s : Nat) :
    ueSrvccEstimate s ((s + 17) % 16) ≠ s + 17 := by
  unfold ueSrvccEstimate
  split <;> omega

/-! ## 5G LAN and time sensitive communication (annexes K and L) -/

/-- One UP security policy for all PDU sessions of a LAN group. -/
@[req "REQ-33501-K.3-001"]
def uniformGroupPolicy {α : Type} [BEq α] (policies : List α) : Bool :=
  policies.all fun p => policies.head? == some p

/-- The UP security enforcement information towards a TSC UE. -/
@[req "REQ-33501-L.3-002"]
def tscUpPolicy : UpPolicy := ⟨.required, .required⟩

/-- TSC user data, (g)PTP included, is protected by the UP security of clause
6.6: every DRB of such a session has integrity and ciphering on. -/
@[req "REQ-33501-L.3-001"]
theorem tsc_data_protected (c : UpCapability) (i j : Bool) (a : UpActivation)
    (h : admitSession tscUpPolicy c i j = some a) :
    a.integrity = true ∧ a.confidentiality = true :=
  required_is_on tscUpPolicy c i j a h |> fun x => ⟨x.1 rfl, x.2 rfl⟩

end FiveGLean.TS33501
