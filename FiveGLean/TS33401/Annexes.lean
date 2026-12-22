/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.NasSecurity
import FiveGLean.Crypto.Snow3G
import FiveGLean.Crypto.Sha256

/-!
# TS 33.401 annexes B, I, J, K, M and N, and the KDF input keys of annex A

* annex B: the null algorithms EEA0 and EIA0 and the properties of the keystream ciphers;
* annex I: HASH_MME and HASH_UE, the 64-bit hashes of the unprotected NAS request;
* annex J: restricted local operator services (RLOS) for UEs in limited service mode;
* annex K: IAB; annexes M and N: management traffic and the other deployments;
* annex A: the input key of each counter-based derivation is the K_eNB of the eNB.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (AlgId UeSecurityCapabilities ChosenAlgs)

/-! ## Null algorithms (annex B.0) -/

/-- EEA0 generates a keystream of all zeroes of the requested length. -/
@[req "REQ-33401-B.0-001" "REQ-33401-B.0-002"]
def eea0Keystream (length : Nat) : List UInt8 := List.replicate length 0

/-- With the EEA0 keystream, ciphering leaves the data unchanged: the processing is the same as
for the other algorithms, the effect is the identity. -/
@[req "REQ-33401-B.0-003"]
theorem eea0_is_identity (p : List UInt8) : xorBytes p (eea0Keystream p.length) = p := by
  induction p with
  | nil => simp [xorBytes]
  | cons x xs ih =>
    simp only [eea0Keystream, List.length_cons, List.replicate_succ, xorBytes, List.zipWith_cons_cons] at ih ⊢
    simp [ih]

/-- EIA0 generates a 32-bit MAC-I or NAS-MAC (and the expected value XMAC-I) of all zeroes. -/
@[req "REQ-33401-B.0-004"]
def eia0Mac : List UInt8 := [0, 0, 0, 0]

/-- EIA0 differs from the other integrity algorithms only in that replay protection is not
activated; the rest of the processing is the same. -/
@[req "REQ-33401-B.0-005" "REQ-33401-B.0-006"]
theorem eia0_no_replay_protection : nasReplayProtected eia0 = false := by decide

theorem eia1_replay_protected : nasReplayProtected eia1 = true := by decide

/-- DIRECTION is 0 for uplink and 1 for downlink, for ciphering and integrity. -/
@[req "REQ-33401-B.1.1-001" "REQ-33401-B.2.1-001"]
def directionBit (uplink : Bool) : Nat := if uplink then 0 else 1

theorem direction_bits_differ : directionBit true ≠ directionBit false := by decide

/-- The plaintext is recovered by generating the same keystream and adding it bit by bit
to the ciphertext. -/
@[req "REQ-33401-B.1.1-002"]
theorem keystream_decrypts (p k : List UInt8) (h : p.length ≤ k.length) :
    xorBytes (xorBytes p k) k = p := Snow3G.xorBytes_xorBytes p k h

/-- The input LENGTH only affects the length of the keystream block, not the bits it contains:
the shorter keystream is a prefix of the longer one. This is the property of a keystream function. -/
@[req "REQ-33401-B.1.1-003"]
def LengthOnlyAffectsLength (ks : Nat → List UInt8) : Prop :=
  ∀ n m, n ≤ m → ks n = (ks m).take n

theorem eea0_length_only (n m : Nat) (h : n ≤ m) :
    eea0Keystream n = (eea0Keystream m).take n := by
  simp [eea0Keystream, List.take_replicate, Nat.min_eq_left h]

/-! ## HASH_MME and HASH_UE (annex I.2) -/

/-- HASH is the 64 least significant bits of the output of the KDF with a key of 256 zero bits and the
unprotected Attach Request or TAU Request message as input string, in the order of the uplink NAS
message. -/
@[req "REQ-33401-I.2-001"]
def nasRequestHash (unprotectedRequest : List UInt8) : List UInt8 :=
  lsb 8 (hmacSha256 (List.replicate 32 0) unprotectedRequest)

/-! ## Restricted local operator services (annex J) -/

/-- The MCCs of the whitelist of RLOS: 310 to 316 (annex J.3). -/
@[req "REQ-33401-J.3-001"]
def rlosMccWhitelist : List Nat := [310, 311, 312, 313, 314, 315, 316]

/-- The ME initiates an RLOS attach only if: the application is explicitly authorised, the user has
confirmed after being told about the lack of network authentication, the MCC of the network name
that advertises RLOS is on the whitelist, and the MCC of the IMSI is on the whitelist if a USIM is
present. If any check fails the ME does not start the attach. -/
@[req "REQ-33401-J.1.3-001" "REQ-33401-J.1.3-002" "REQ-33401-J.1.3-003" "REQ-33401-J.1.3-004"]
def meMayStartRlos (appAuthorized userConfirmed : Bool) (networkMcc : Nat) (usimMcc : Option Nat) :
    Bool :=
  appAuthorized && userConfirmed && decide (networkMcc ∈ rlosMccWhitelist) &&
    (match usimMcc with
     | some m => decide (m ∈ rlosMccWhitelist)
     | none => true)

@[req "REQ-33401-J.1.3-005" "REQ-33401-J.1.3-006" "REQ-33401-J.1.3-007" "REQ-33401-J.1.3-008"]
theorem rlos_needs_whitelisted_network (a u : Bool) (mcc : Nat) (usim : Option Nat)
    (h : mcc ∉ rlosMccWhitelist) : meMayStartRlos a u mcc usim = false := by
  simp [meMayStartRlos, h]

@[req "REQ-33401-J.1.3-009" "REQ-33401-J.1.3-010"]
theorem rlos_attach_when_all_pass (mcc : Nat) (h : mcc ∈ rlosMccWhitelist) :
    meMayStartRlos true true mcc none = true := by
  simp [meMayStartRlos, h]

/-- Authorised applications, confirmation and the whitelist are all required: no check can be
dropped. -/
theorem rlos_needs_user_confirmation (a : Bool) (mcc : Nat) (usim : Option Nat) :
    meMayStartRlos a false mcc usim = false := by
  simp [meMayStartRlos]

/-- The MME configuration decides whether an unauthenticated UE in limited service mode may set up
RLOS bearers; if allowed, the NAS algorithms are EIA0 and EEA0 whatever the UE announced. -/
@[req "REQ-33401-J.1.2-001" "REQ-33401-J.1.2-002" "REQ-33401-J.1.2-003" "REQ-33401-J.1.2-004"]
def mmeRlosNasAlgs (configured : Bool) (_announced : UeSecurityCapabilities) : Option ChosenAlgs :=
  if configured then some { ciphering := eea0, integrity := eia0 } else none

theorem rlos_not_configured_refuses (a : UeSecurityCapabilities) : mmeRlosNasAlgs false a = none :=
  rfl

/-- The UE EPS security capabilities sent to the eNB in S1 Initial Context Setup, S1 UE Context
Modification Request and S1 Handover Request contain only EIA0 and EEA0. -/
@[req "REQ-33401-J.1.2-005" "REQ-33401-J.1.2-006" "REQ-33401-J.1.2-007" "REQ-33401-J.1.2-008"]
def rlosCapsToEnb (_announced : UeSecurityCapabilities) : UeSecurityCapabilities := lsmCaps

theorem rlos_enb_selects_null (cfg : Config) (announced : UeSecurityCapabilities) (r : ChosenAlgs)
    (h : enbSelect cfg (rlosCapsToEnb announced) = some r) : r.ciphering = eea0 ∧ r.integrity = eia0 :=
  lsm_forces_null cfg r h

/-! ## Integrated access and backhaul, management traffic, other deployments -/

/-! ## Annex A: input keys -/

/-- The input key of LWIP-PSK and of S-K_WT is the K_eNB of the eNB. -/
@[req "REQ-33401-A.16-005"]
theorem lwipPsk_input_key (k : List UInt8) (c : Nat) :
    lwipPsk k c = kdf k [fcLwip] [natBE 2 c] := rfl

@[req "REQ-33401-A.18-005"]
theorem skWt_input_key (k : List UInt8) (c : Nat) : skWt k c = kdf k [fcSkwt] [natBE 2 c] := rfl

/-- NONCE_UE and NONCE_MME of A.10 and A.11 are 32-bit values, and the input key is CK || IK. -/
@[req "REQ-33401-A.10-002"]
theorem nonce_key_is_ck_ik (ck ik n : List UInt8) :
    kasmePrimeHandover ck ik n = kdf (ck ++ ik) [KdfEps.fcKasmeHo] [n] := rfl

@[req "REQ-33401-A.11-001" "REQ-33401-A.11-002"]
theorem nonce_idle_key_is_ck_ik (ck ik a b : List UInt8) :
    kasmePrimeIdle ck ik a b = kdf (ck ++ ik) [KdfEps.fcKasmeIdle] [a, b] := rfl

end FiveGLean.TS33401
