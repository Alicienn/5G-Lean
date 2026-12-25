/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Exchange
import FiveGLean.TS33501.Features
import FiveGLean.Crypto.Ecies

/-!
# TS 33.501 clause 5: theorems behind the feature checklists

This module proves the clause 5 statements whose content is a property of the key derivation of Annex A, so that they hold of
the model and not only of a claim:

* the algorithm keys have 128 bits (clause 5.1.3);
* the derived keys of the hierarchy have 256 bits;
* an algorithm key depends on the algorithm type and the algorithm identity (clause 5.1.3).
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-! ## Length of the derived keys -/

theorem u32ToBE_length (x : UInt32) : (u32ToBE x).length = 4 := by
  simp [u32ToBE]

/-- The compression function keeps the eight words of the hash state. -/
theorem sha256Block_size (h blk : Array UInt32) : (sha256Block h blk).size = 8 := by
  unfold sha256Block
  simp

theorem sha256_state_size (nblk : Nat) (ws : Array UInt32) :
    ((List.range nblk).foldl
      (fun h i => sha256Block h (ws.extract (16 * i) (16 * i + 16))) sha256H0).size = 8 := by
  induction nblk using Nat.rec with
  | zero => simp [sha256H0]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp [sha256Block_size]

/-- SHA-256 gives 256 bits. -/
theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := by
  have key : ∀ h : Array UInt32, h.size = 8 → (h.toList.flatMap u32ToBE).length = 32 := by
    intro h hs
    rw [List.length_flatMap]
    simp [u32ToBE_length, List.map_const', Array.length_toList, hs]
  exact key _ (sha256_state_size _ _)

theorem hmacSha256_length (k m : List UInt8) : (hmacSha256 k m).length = 32 :=
  sha256_length _

/-- The MAC key of both ECIES profiles has 32 octets. -/
@[req "REQ-33501-C.3.4.1-010" "REQ-33501-C.3.4.2-010"]
theorem ecies_mac_key_has_32_octets (z eph : List UInt8) :
    (FiveGLean.Crypto.Ecies.macKey z eph).length = 32 := by
  have two : List.range ((64 + 31) / 32) = [0, 1] := rfl
  simp [FiveGLean.Crypto.Ecies.macKey, FiveGLean.Crypto.Ecies.keyingData,
    FiveGLean.Crypto.Ecies.x963Kdf, two, sha256_length]

/-- The KDF of Annex B.2 of TS 33.220 gives 256 bits. -/
theorem kdf_length (k fc : List UInt8) (ps : List (List UInt8)) : (kdf k fc ps).length = 32 :=
  hmacSha256_length _ _

theorem lsb_length (n : Nat) (bs : List UInt8) : (lsb n bs).length = min n bs.length := by
  simp [lsb]
  omega

/-- The keys for NAS, RRC and user plane algorithms have 128 bits (clause 5.1.3). -/
theorem algKey_has_128_bits (key : List UInt8) (t : AlgType) (a : UInt8) :
    (algKey key t a 128).length = 16 := by
  simp [algKey, lsb_length, kdf_length]

/-- The keys of the hierarchy that the network interfaces carry have 256 bits. -/
theorem derived_keys_have_256_bits (kausf snn kseaf' supi abba kamf' pci arfcn sync : List UInt8)
    (count : UInt32) (t : AccessType) :
    (Crypto.Kdf.kseaf kausf snn).length = 32 ∧ (Crypto.Kdf.kamf kseaf' supi abba).length = 32 ∧
      (kgnb kamf' count t).length = 32 ∧ (nextHop kamf' sync).length = 32 ∧
      (kngranStarNr kamf' pci arfcn).length = 32 := by
  simp [Crypto.Kdf.kseaf, Crypto.Kdf.kamf, kgnb, nextHop, kngranStarNr, kdf_length]

/-! ## The algorithm key depends on the algorithm -/

/-- Two algorithm key derivations that use the same KDF input use the same algorithm type
and the same algorithm identity: the input string carries both, so a key can never be reused
with another algorithm of the same kind or with the same algorithm of another kind
(clause 5.1.3, Annex A.8). -/
@[req "REQ-33501-5.1.3-003"]
theorem algKey_input_determines_algorithm {t t' : AlgType} {a a' : UInt8}
    (h : inputString [fcAlgKey] [[t.code], [a &&& 0x0F]] =
      inputString [fcAlgKey] [[t'.code], [a' &&& 0x0F]]) :
    t = t' ∧ a &&& 0x0F = a' &&& 0x0F := by
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp) h
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨h1, h2⟩ := this
  exact ⟨algType_code_injective (by simpa using h1), by simpa using h2⟩

/-- The same key material gives different inputs for two different algorithm types. -/
theorem algKey_inputs_differ_by_type {t t' : AlgType} (a a' : UInt8) (h : t ≠ t') :
    inputString [fcAlgKey] [[t.code], [a &&& 0x0F]] ≠
      inputString [fcAlgKey] [[t'.code], [a' &&& 0x0F]] :=
  fun e => h (algKey_input_determines_algorithm e).1

/-- The keys that the network and the UE set up for the integrity and encryption algorithms of
RRC, user plane and NAS have 128 bits, including the NAS keys the AMF derives for its own
use. -/
@[req "REQ-33501-5.1.3-001"]
theorem as_and_nas_keys_have_128_bits (kamf kasme : Octets) (count : UInt32)
    (smcInt smcEnc rrcInt rrcEnc upInt upEnc : UInt8) (nh pci arfcn : Octets) (mme nas : Nat × Nat) :
    let as_ := reactivationKeys kamf count smcInt rrcInt rrcEnc upInt upEnc
    let nas_ := ueKeysFromEps kasme nh pci arfcn mme nas
    let amf_ := amfNasKeys kamf smcInt smcEnc
    as_.kRrcInt.length = 16 ∧ as_.kRrcEnc.length = 16 ∧ as_.kUpInt.length = 16 ∧
      as_.kUpEnc.length = 16 ∧ nas_.kNasInt.length = 16 ∧ nas_.kNasEnc.length = 16 ∧
      amf_.1.length = 16 ∧ amf_.2.length = 16 := by
  simp [reactivationKeys, ueKeysFromEps, amfNasKeys, algKey, lsb_length, kdf_length]

end FiveGLean.TS33501
