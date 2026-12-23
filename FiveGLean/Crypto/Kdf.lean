/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.Crypto.Bytes
import FiveGLean.Crypto.Sha256

/-!
# Key derivation function of TS 33.220 Annex B and the 5G key derivations of
# TS 33.501 Annex A

`kdf key fc params` computes `HMAC-SHA-256 (Key, S)` with
`S = FC || P0 || L0 || P1 || L1 || ...` where `Li` is the two-octet big-endian
length of `Pi` (TS 33.220 clauses B.2.0 and B.2.1). Each key derivation of
TS 33.501 Annex A is a function fixing FC, the parameters and the truncation.

Requirement links are at clause granularity: each clause of Annex A describes
exactly one derivation, which the corresponding function formalizes as a whole.

Test vectors: neither TS 33.220 nor TS 33.501 publishes numeric examples for
these functions. `KdfTests` checks CK' and IK' against the published data of
RFC 5448 and the others against values computed by an independent
implementation (Python `hmac`/`hashlib`) of the same input strings.
-/

namespace FiveGLean.Crypto.Kdf

open FiveGLean.Crypto

/-- Two-octet big-endian encoding of a length (TS 33.220 B.2.1.1). -/
def len16 (n : Nat) : List UInt8 := [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-- Big-endian octet string of exactly `w` bytes encoding `n` (TS 33.220 B.2.1.3,
used for NAS COUNT, SN counter, PCI, ARFCN, ...). -/
def natBE (w n : Nat) : List UInt8 :=
  (List.range w).map fun i => UInt8.ofNat (n / 256 ^ (w - 1 - i) % 256)

/-- UTF-8 octets of a character string such as a serving network name
(TS 33.220 B.2.1.2). The NFKC normalization step is not modelled; callers pass
already-normalized text (see `ambiguities.md`). -/
def utf8 (s : String) : List UInt8 := s.toUTF8.toList

/-- Access type distinguisher (Table A.9-1); reserved values are unrepresentable. -/
inductive AccessType | threeGpp | nonThreeGpp
  deriving DecidableEq, Repr

def AccessType.code : AccessType → UInt8 | .threeGpp => 0x01 | .nonThreeGpp => 0x02

/-- Usage type distinguisher (Table A.22-1). -/
inductive UsageType | ipsec | tnap | tnapFtRefresh
  deriving DecidableEq, Repr

def UsageType.code : UsageType → UInt8 | .ipsec => 0x01 | .tnap => 0x02 | .tnapFtRefresh => 0x03

/-- The two cases of K_AMF' derivation (A.13): handover uses DIRECTION 0x01 and the
downlink NAS COUNT, idle mode mobility uses DIRECTION 0x00 and the uplink NAS COUNT. -/
inductive Mobility | handover (dlCount : UInt32) | idle (ulCount : UInt32)
  deriving DecidableEq, Repr

/-- The input string `S = FC || P0 || L0 || ... || Pn || Ln` (clause B.2.0). -/
def inputString (fc : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  fc ++ ps.flatMap fun p => p ++ len16 p.length

/-! ### FC values of TS 33.501 Annex A

One named constant per KDF use. Clause A.1.2 allocates `0x69` to `0x79`, `0x7B` to
`0x7D` and `0x83` to `0x84` to TS 33.501. The value `0x7A` is inside the first range
but no clause of TS 33.501 uses it; it is not defined here. Every value below was
read from the text of the clause named in its comment (Rel-19 V19.7.0). -/

/-- A.2 K_AUSF -/ def fcKausf : UInt8 := 0x6A
/-- A.4 RES* and XRES* -/ def fcResStar : UInt8 := 0x6B
/-- A.6 K_SEAF -/ def fcKseaf : UInt8 := 0x6C
/-- A.7.0 K_AMF -/ def fcKamf : UInt8 := 0x6D
/-- A.8 algorithm keys (all six algorithm types share this FC) -/ def fcAlgKey : UInt8 := 0x69
/-- A.9 K_gNB, K_N3IWF, K_TNGF, K_TWIF, K_WAGF (separated by the access type distinguisher) -/
def fcKgnb : UInt8 := 0x6E
/-- A.10 NH -/ def fcNh : UInt8 := 0x6F
/-- A.11 K_NG-RAN* for a target gNB -/ def fcKngranNr : UInt8 := 0x70
/-- A.12 K_NG-RAN* for a target ng-eNB -/ def fcKngranEutra : UInt8 := 0x71
/-- A.13 K_AMF' (handover and idle mode share this FC, separated by DIRECTION) -/
def fcKamfPrime : UInt8 := 0x72
/-- A.14.1 K'_ASME at idle mode mobility -/ def fcKasmeIdle : UInt8 := 0x73
/-- A.14.2 K'_ASME at handover -/ def fcKasmeHo : UInt8 := 0x74
/-- A.15.1 K'_AMF from K_ASME at idle mode mobility -/ def fcKamfIdle : UInt8 := 0x75
/-- A.15.2 K'_AMF from K_ASME at handover -/ def fcKamfHo : UInt8 := 0x76
/-- A.17 SoR-MAC-I_AUSF -/ def fcSorAusf : UInt8 := 0x77
/-- A.18 SoR-MAC-I_UE and SoR-XMAC-I_UE -/ def fcSorUe : UInt8 := 0x78
/-- A.16 K_SN -/ def fcKsn : UInt8 := 0x79
/-- A.19 UPU-MAC-I_AUSF -/ def fcUpuAusf : UInt8 := 0x7B
/-- A.20 UPU-MAC-I_UE and UPU-XMAC-I_UE -/ def fcUpuUe : UInt8 := 0x7C
/-- A.21 K_ASME_SRVCC -/ def fcSrvcc : UInt8 := 0x7D
/-- A.23 K_IAB -/ def fcKiab : UInt8 := 0x83
/-- A.22 K_TIPSec, K_TNAP, K_FT (separated by the usage type distinguisher) -/
def fcTnap : UInt8 := 0x84

/-- TS 33.402 clause A.2 (used by A.3 of TS 33.501 for CK' and IK'): FC `0x20`, outside the
ranges allocated to TS 33.501, so it cannot clash with any value of `allFcs`. -/
def fcCkIkPrime : UInt8 := 0x20

/-- Every FC value used by TS 33.501 Annex A, one entry per distinct FC. -/
def allFcs : List UInt8 :=
  [fcKausf, fcResStar, fcKseaf, fcKamf, fcAlgKey, fcKgnb, fcNh, fcKngranNr, fcKngranEutra,
   fcKamfPrime, fcKasmeIdle, fcKasmeHo, fcKamfIdle, fcKamfHo, fcSorAusf, fcSorUe, fcKsn,
   fcUpuAusf, fcUpuUe, fcSrvcc, fcKiab, fcTnap]

/-- The FC values of Annex A are pairwise distinct: two different derivations never share
an FC, except where the clause itself separates them by a first parameter (algorithm
type, access type, usage type, DIRECTION), which the theorems below cover. -/
theorem allFcs_nodup : allFcs.Nodup := by
  simp only [allFcs, fcKausf, fcResStar, fcKseaf, fcKamf, fcAlgKey, fcKgnb, fcNh, fcKngranNr,
    fcKngranEutra, fcKamfPrime, fcKasmeIdle, fcKasmeHo, fcKamfIdle, fcKamfHo, fcSorAusf,
    fcSorUe, fcKsn, fcUpuAusf, fcUpuUe, fcSrvcc, fcKiab, fcTnap]
  decide

/-- Clause A.1.2: every FC used lies in the ranges allocated to TS 33.501. -/
theorem allFcs_allocated : ∀ fc ∈ allFcs,
    (0x69 ≤ fc ∧ fc ≤ 0x79) ∨ (0x7B ≤ fc ∧ fc ≤ 0x7D) ∨ (0x83 ≤ fc ∧ fc ≤ 0x84) := by
  simp only [allFcs, fcKausf, fcResStar, fcKseaf, fcKamf, fcAlgKey, fcKgnb, fcNh, fcKngranNr,
    fcKngranEutra, fcKamfPrime, fcKasmeIdle, fcKasmeHo, fcKamfIdle, fcKamfHo, fcSorAusf,
    fcSorUe, fcKsn, fcUpuAusf, fcUpuUe, fcSrvcc, fcKiab, fcTnap]
  decide

theorem fcCkIkPrime_not_in_allFcs : fcCkIkPrime ∉ allFcs := by
  simp only [allFcs, fcCkIkPrime, fcKausf, fcResStar, fcKseaf, fcKamf, fcAlgKey, fcKgnb, fcNh,
    fcKngranNr, fcKngranEutra, fcKamfPrime, fcKasmeIdle, fcKasmeHo, fcKamfIdle, fcKamfHo,
    fcSorAusf, fcSorUe, fcKsn, fcUpuAusf, fcUpuUe, fcSrvcc, fcKiab, fcTnap]
  decide

/-- The unallocated value `0x7A` is not used. -/
theorem fc7A_unused : (0x7A : UInt8) ∉ allFcs := by
  simp only [allFcs, fcKausf, fcResStar, fcKseaf, fcKamf, fcAlgKey, fcKgnb, fcNh, fcKngranNr,
    fcKngranEutra, fcKamfPrime, fcKasmeIdle, fcKasmeHo, fcKamfIdle, fcKamfHo, fcSorAusf,
    fcSorUe, fcKsn, fcUpuAusf, fcUpuUe, fcSrvcc, fcKiab, fcTnap]
  decide

/-- Generic KDF: `HMAC-SHA-256 (Key, S)`; the derived key has 32 bytes. -/
@[req "REQ-33220-B.2.0-001" "REQ-33220-B.2.0-002" "REQ-33220-B.2.0-003" "REQ-33220-B.2.0-004" "REQ-33220-B.2.0-005" "REQ-33220-B.2.1.1-001" "REQ-33220-B.2.1.2-001" "REQ-33220-B.2.1.3-001" "REQ-33220-B.2.1.3-002" "REQ-33220-B.2.1.3-003" "REQ-33220-B.2.1.3-004" "REQ-33220-B.2.1.3-005" "REQ-33220-B.2.2-001"]
def kdf (key : List UInt8) (fc : List UInt8) (ps : List (List UInt8)) : List UInt8 :=
  hmacSha256 key (inputString fc ps)

/-- The `n` least significant bytes (rightmost) of a byte string. -/
def lsb (n : Nat) (bs : List UInt8) : List UInt8 := bs.drop (bs.length - n)

theorem inputString_length (fc : List UInt8) (ps : List (List UInt8)) :
    (inputString fc ps).length = fc.length + (ps.map fun p => p.length + 2).sum := by
  unfold inputString
  rw [List.length_append]
  congr 1
  induction ps with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, len16]; omega

/-! ### Encoding of the input string -/

/-- The parameter part `P0 || L0 || ... || Pn || Ln` of the input string. -/
def encParams (ps : List (List UInt8)) : List UInt8 :=
  ps.flatMap fun p => p ++ len16 p.length

theorem inputString_eq (fc : List UInt8) (ps : List (List UInt8)) :
    inputString fc ps = fc ++ encParams ps := rfl

theorem len16_length (n : Nat) : (len16 n).length = 2 := rfl

/-- The two-octet length field is injective on the lengths it can represent. -/
theorem len16_injective {n m : Nat} (hn : n < 65536) (hm : m < 65536)
    (h : len16 n = len16 m) : n = m := by
  simp only [len16, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2⟩ := h
  have a := congrArg UInt8.toNat h1
  have b := congrArg UInt8.toNat h2
  simp at a b
  omega

theorem encParams_concat (qs : List (List UInt8)) (q : List UInt8) :
    encParams (qs ++ [q]) = encParams qs ++ q ++ len16 q.length := by
  simp [encParams, List.flatMap_append]

theorem encParams_cons_ne_nil (r : List UInt8) (rs : List (List UInt8)) :
    encParams (r :: rs) ≠ [] := by
  simp [encParams, len16]

private theorem encParams_inj_fuel (n : Nat) : ∀ (ps₁ ps₂ : List (List UInt8)),
    ps₁.length ≤ n → (∀ p ∈ ps₁, p.length < 65536) → (∀ p ∈ ps₂, p.length < 65536) →
    encParams ps₁ = encParams ps₂ → ps₁ = ps₂ := by
  induction n with
  | zero =>
    intro ps₁ ps₂ hl _ _ h
    have h0 : ps₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0
    rcases ps₂ with _ | ⟨r, rs⟩
    · rfl
    · exact absurd h.symm (encParams_cons_ne_nil r rs)
  | succ n ih =>
    intro ps₁ ps₂ hl h1 h2 h
    rcases List.eq_nil_or_concat ps₁ with h0 | ⟨qs, q, hq⟩
    · subst h0
      rcases ps₂ with _ | ⟨r, rs⟩
      · rfl
      · exact absurd h.symm (encParams_cons_ne_nil r rs)
    · have hq' : ps₁ = qs ++ [q] := by simpa using hq
      subst hq'
      rcases List.eq_nil_or_concat ps₂ with h0 | ⟨rs, r, hr⟩
      · subst h0
        rw [encParams_concat] at h
        simp [encParams, len16] at h
      · have hr' : ps₂ = rs ++ [r] := by simpa using hr
        subst hr'
        rw [encParams_concat, encParams_concat] at h
        have hq1 : q.length < 65536 := h1 q (by simp)
        have hr1 : r.length < 65536 := h2 r (by simp)
        obtain ⟨hA, hB⟩ := List.append_inj' h (by simp [len16])
        have hlen : q.length = r.length := len16_injective hq1 hr1 hB
        obtain ⟨hC, hD⟩ := List.append_inj' hA hlen
        have hl' : qs.length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hl
          omega
        have := ih qs rs hl' (fun p hp => h1 p (List.mem_append_left _ hp))
          (fun p hp => h2 p (List.mem_append_left _ hp)) hC
        rw [this, hD]

/-- Length-prefix correctness: with fixed parameter lengths below 65536 (the two-octet
length field of clause B.2.1.1 can represent them), the encoding `P0 || L0 || P1 || L1 ...`
is injective, so two different parameter lists never give the same input string. The
decoding runs from the end of the string, since each length field follows its value. -/
theorem encParams_injective (ps₁ ps₂ : List (List UInt8))
    (h1 : ∀ p ∈ ps₁, p.length < 65536) (h2 : ∀ p ∈ ps₂, p.length < 65536)
    (h : encParams ps₁ = encParams ps₂) : ps₁ = ps₂ :=
  encParams_inj_fuel ps₁.length ps₁ ps₂ (Nat.le_refl _) h1 h2 h

/-- The KDF input string determines the parameters once FC is fixed. -/
theorem inputString_injective (fc : List UInt8) (ps₁ ps₂ : List (List UInt8))
    (h1 : ∀ p ∈ ps₁, p.length < 65536) (h2 : ∀ p ∈ ps₂, p.length < 65536)
    (h : inputString fc ps₁ = inputString fc ps₂) : ps₁ = ps₂ := by
  rw [inputString_eq, inputString_eq] at h
  exact encParams_injective ps₁ ps₂ h1 h2 (List.append_cancel_left h)

/-- Two derivations with one-octet FCs that give the same input string have the same FC. -/
theorem inputString_fc_injective (a b : UInt8) (ps₁ ps₂ : List (List UInt8))
    (h : inputString [a] ps₁ = inputString [b] ps₂) : a = b := by
  rw [inputString_eq, inputString_eq] at h
  have := (List.append_inj h rfl).1
  simpa using this

/-- Big-endian encoding of a 32-bit value (NAS COUNT) is injective. -/
theorem natBE4_injective {n m : Nat} (hn : n < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : natBE 4 n = natBE 4 m) : n = m := by
  have e : ∀ x : Nat, natBE 4 x = [UInt8.ofNat (x / 16777216 % 256), UInt8.ofNat (x / 65536 % 256),
      UInt8.ofNat (x / 256 % 256), UInt8.ofNat (x % 256)] := fun x => by simp [natBE, List.range_succ]
  rw [e, e] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a1 := congrArg UInt8.toNat h1
  have a2 := congrArg UInt8.toNat h2
  have a3 := congrArg UInt8.toNat h3
  have a4 := congrArg UInt8.toNat h4
  simp at a1 a2 a3 a4
  omega

/-- Access type separation (A.9, Table A.9-1): the 3GPP and non-3GPP distinguishers differ,
so K_gNB and K_N3IWF/K_TNGF/K_TWIF/K_WAGF derived from the same K_AMF and NAS COUNT use
different input strings. -/
theorem accessType_code_injective : Function.Injective AccessType.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [AccessType.code]

theorem kgnb_input_separation (c : UInt32) :
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.threeGpp.code]] ≠
    inputString [fcKgnb] [natBE 4 c.toNat, [AccessType.nonThreeGpp.code]] := by
  intro h
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [natBE])
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [natBE]) h
  simp [AccessType.code] at this

/-- Usage type separation (A.22, Table A.22-1): K_TIPSec, K_TNAP and K_FT use different
input strings. -/
theorem usageType_code_injective : Function.Injective UsageType.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [UsageType.code]

/-- DIRECTION separation of K_AMF' (A.13): handover and idle mode mobility never share an
input string, even for equal COUNT values. -/
theorem kamfPrime_input_separation (c : UInt32) :
    inputString [fcKamfPrime] [[0x01], natBE 4 c.toNat] ≠
    inputString [fcKamfPrime] [[0x00], natBE 4 c.toNat] := by
  intro h
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [natBE])
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp [natBE]) h
  simp at this

/-- K_AUSF from CK, IK, SNN and SQN xor AK (A.2), 5G AKA. -/
@[req "REQ-33501-A.2-001" "REQ-33501-A.2-002" "REQ-33501-A.2-003" "REQ-33501-A.2-004" "REQ-33501-A.2-005" "REQ-33501-A.2-006" "REQ-33501-A.2-009"]
def kausf (ck ik snn sqnXorAk : List UInt8) : List UInt8 :=
  kdf (ck ++ ik) [fcKausf] [snn, sqnXorAk]

/-- SQN as it enters the derivations and AUTN: XORed with AK, where an unused AK counts as
all zeros (TS 33.102). -/
@[req "REQ-33501-A.2-007"]
def concealSqn (sqn : List UInt8) (ak : Option (List UInt8)) : List UInt8 :=
  xorBytes sqn (ak.getD (List.replicate sqn.length 0))

theorem concealSqn_no_ak (sqn : List UInt8) : concealSqn sqn none = sqn := by
  simp only [concealSqn, Option.getD_none, xorBytes]
  induction sqn with
  | nil => rfl
  | cons a t ih => simp [List.replicate_succ, ih]

/-- CK' and IK' (A.3): the KDF of TS 33.402 clause A.2 with the serving network name as the
access network identity, key `CK || IK`; CK' is the 128 most significant bits of the 256-bit
output and IK' the 128 least significant bits. -/
@[req "REQ-33501-A.3-001"]
def ckIkPrime (ck ik snn sqnXorAk : List UInt8) : List UInt8 × List UInt8 :=
  let out := kdf (ck ++ ik) [fcCkIkPrime] [snn, sqnXorAk]
  (out.take 16, out.drop 16)

/-- RES*/XRES* (A.4): 128 least significant bits of the KDF output. -/
@[req "REQ-33501-A.4-001" "REQ-33501-A.4-002"]
def resStar (ck ik snn rand res : List UInt8) : List UInt8 :=
  lsb 16 (kdf (ck ++ ik) [fcResStar] [snn, rand, res])

/-- HRES*/HXRES* (A.5): 128 least significant bits of SHA-256 (RAND || RES*). -/
@[req "REQ-33501-A.5-001" "REQ-33501-A.5-002" "REQ-33501-A.5-003" "REQ-33501-A.5-004"]
def hresStar (rand resStar : List UInt8) : List UInt8 :=
  lsb 16 (sha256 (rand ++ resStar))

/-- K_SEAF from K_AUSF and the serving network name (A.6). -/
@[req "REQ-33501-A.6-001" "REQ-33501-A.6-002" "REQ-33501-A.6-003" "REQ-33501-A.6-004" "REQ-33501-A.6-005"]
def kseaf (kausf snn : List UInt8) : List UInt8 :=
  kdf kausf [fcKseaf] [snn]

/-- K_AMF from K_SEAF, the SUPI string (IMSI or NAI, as bytes) and ABBA (A.7.0). -/
@[req "REQ-33501-A.7.0-001" "REQ-33501-A.7.0-002"]
def kamf (kseaf supi abba : List UInt8) : List UInt8 :=
  kdf kseaf [fcKamf] [supi, abba]

/-- The SUPI types that can enter the K_AMF derivation, each written as the character string
of TS 23.003 (IMSI digits, or the NAI form of an NSI, GLI or GCI). -/
inductive SupiId where
  | imsi (digits : String)
  | nai (nai : String)
  | gli (nai : String)
  | gci (nai : String)
  deriving DecidableEq, Repr

/-- P0 of the K_AMF derivation: the SUPI as a character string, encoded as TS 33.220
clause B.2.1.2 says (UTF-8 octets). -/
@[req "REQ-33501-A.7.0-003" "REQ-33501-A.7.0-004" "REQ-33501-A.7.0-005" "REQ-33501-A.7.0-006"]
def SupiId.p0 : SupiId → List UInt8
  | .imsi s => utf8 s
  | .nai s => utf8 s
  | .gli s => utf8 s
  | .gci s => utf8 s

/-- K_AMF of a SUPI of any type (A.7.0). -/
@[req "REQ-33501-A.7.0-007"]
def kamfOfSupi (kseaf : List UInt8) (supi : SupiId) (abba : List UInt8) : List UInt8 :=
  kamf kseaf supi.p0 abba

/-- The only ABBA value defined so far, set by the SEAF (A.7.1). -/
@[req "REQ-33501-A.7.1-002"]
def abbaInitial : List UInt8 := [0x00, 0x00]

/-- Algorithm type distinguishers (Table A.8-1). -/
inductive AlgType | nasEnc | nasInt | rrcEnc | rrcInt | upEnc | upInt
  deriving DecidableEq, Repr

def AlgType.code : AlgType → UInt8
  | .nasEnc => 0x01 | .nasInt => 0x02 | .rrcEnc => 0x03
  | .rrcInt => 0x04 | .upEnc => 0x05 | .upInt => 0x06

/-- Algorithm type separation (A.8, Table A.8-1). -/
theorem algType_code_injective : Function.Injective AlgType.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [AlgType.code]

/-- Algorithm key of `nBits` bits (n at most 256) from K_AMF or K_gNB/K_SN (A.8): the n least significant bits of the KDF output (`nBits` is a multiple of 8 here). -/
@[req "REQ-33501-A.8-001" "REQ-33501-A.8-002" "REQ-33501-A.8-003" "REQ-33501-A.8-004" "REQ-33501-A.8-005" "REQ-33501-A.8-008"]
def algKey (key : List UInt8) (t : AlgType) (algId : UInt8) (nBits : Nat) : List UInt8 :=
  lsb (nBits / 8) (kdf key [fcAlgKey] [[t.code], [algId &&& 0x0F]])

/-- Whether the algorithm type protects NAS, so that its key comes from K_AMF rather than
from K_gNB or K_SN. -/
def AlgType.isNas : AlgType → Bool
  | .nasEnc | .nasInt => true
  | _ => false

/-- The algorithm key with the input key of the type: K_AMF between UE and AMF, K_gNB or K_SN
between UE and gNB. -/
@[req "REQ-33501-A.8-006" "REQ-33501-A.8-007"]
def algKeyFor (kamf kgnbOrKsn : List UInt8) (t : AlgType) (algId : UInt8) (nBits : Nat) :
    List UInt8 :=
  algKey (if t.isNas then kamf else kgnbOrKsn) t algId nBits

/-- K_gNB (and K_N3IWF, K_TNGF, ...) from K_AMF, uplink NAS COUNT and access type distinguisher (A.9). -/
@[req "REQ-33501-A.9-001" "REQ-33501-A.9-004"]
def kgnb (kamf : List UInt8) (nasCount : UInt32) (accessType : AccessType) : List UInt8 :=
  kdf kamf [fcKgnb] [natBE 4 nasCount.toNat, [accessType.code]]

/-- K_gNB: access type distinguisher 3GPP (A.9). -/
@[req "REQ-33501-A.9-002"]
def kgnbThreeGpp (kamf : List UInt8) (ulCount : UInt32) : List UInt8 := kgnb kamf ulCount .threeGpp

/-- K_N3IWF, K_WAGF, K_TWIF and K_TNGF: access type distinguisher non-3GPP (A.9). -/
@[req "REQ-33501-A.9-003"]
def keyNonThreeGpp (kamf : List UInt8) (ulCount : UInt32) : List UInt8 :=
  kgnb kamf ulCount .nonThreeGpp

/-- K_TWIF for an N5CW device, which has no NAS over non-3GPP access: uplink NAS COUNT 0. -/
@[req "REQ-33501-A.9-005"]
def ktwifN5cw (kamf : List UInt8) : List UInt8 := keyNonThreeGpp kamf 0

/-- K_WAGF for an AUN3 device, which has no NAS over non-3GPP access: uplink NAS COUNT 0. -/
@[req "REQ-33501-A.9-006"]
def kwagfAun3 (kamf : List UInt8) : List UInt8 := keyNonThreeGpp kamf 0

/-- NH from K_AMF and the SYNC input (A.10). -/
@[req "REQ-33501-A.10-001" "REQ-33501-A.10-003"]
def nextHop (kamf sync : List UInt8) : List UInt8 :=
  kdf kamf [fcNh] [sync]

/-- K_NG-RAN* from K_gNB or NH, PCI (2 bytes) and ARFCN-DL (3 bytes) (A.11). -/
@[req "REQ-33501-A.11-001"]
def kngranStarNr (key pci arfcn : List UInt8) : List UInt8 :=
  kdf key [fcKngranNr] [pci, arfcn]

/-- K_NG-RAN* from K_gNB or NH, PCI and EARFCN-DL (A.12). -/
@[req "REQ-33501-A.12-001"]
def kngranStarEutra (key pci earfcn : List UInt8) : List UInt8 :=
  kdf key [fcKngranEutra] [pci, earfcn]

/-- K_AMF' on mobility (A.13): direction 0x01 for handover, 0x00 for idle mode. -/
@[req "REQ-33501-A.13-001" "REQ-33501-A.13-002"]
def kamfPrime (kamf : List UInt8) (m : Mobility) : List UInt8 :=
  match m with
  | .handover c => kdf kamf [fcKamfPrime] [[0x01], natBE 4 c.toNat]
  | .idle c => kdf kamf [fcKamfPrime] [[0x00], natBE 4 c.toNat]

/-- K_AMF' in a handover: the downlink NAS COUNT of the 3GPP access. -/
@[req "REQ-33501-A.13-003"]
def kamfPrimeInHandover (kamf : List UInt8) (downlinkCount : AccessType → UInt32) :
    List UInt8 :=
  kamfPrime kamf (.handover (downlinkCount .threeGpp))

/-- K_AMF' in idle mode mobility: the uplink NAS COUNT of the 3GPP access that the
Registration Request used. -/
@[req "REQ-33501-A.13-004"]
def kamfPrimeInIdleMobility (kamf : List UInt8)
    (registrationRequestCount : AccessType → UInt32) : List UInt8 :=
  kamfPrime kamf (.idle (registrationRequestCount .threeGpp))

/-- K'_ASME from K_AMF at idle mode mobility 5G to EPS (A.14.1). -/
@[req "REQ-33501-A.14.1-001" "REQ-33501-A.14.1-002"]
def kasmeIdle (kamf ulCount : List UInt8) : List UInt8 :=
  kdf kamf [fcKasmeIdle] [ulCount]

/-- K'_ASME from K_AMF at handover 5G to EPS (A.14.2). -/
@[req "REQ-33501-A.14.2-001" "REQ-33501-A.14.2-002"]
def kasmeHo (kamf dlCount : List UInt8) : List UInt8 :=
  kdf kamf [fcKasmeHo] [dlCount]

/-- K'_AMF from K_ASME at idle mode mobility EPS to 5G (A.15.1). -/
@[req "REQ-33501-A.15.1-001" "REQ-33501-A.15.1-002"]
def kamfFromKasmeIdle (kasme ulCount : List UInt8) : List UInt8 :=
  kdf kasme [fcKamfIdle] [ulCount]

/-- K'_AMF from K_ASME at handover EPS to 5G (A.15.2). -/
@[req "REQ-33501-A.15.2-001" "REQ-33501-A.15.2-002"]
def kamfFromKasmeHo (kasme nh : List UInt8) : List UInt8 :=
  kdf kasme [fcKamfHo] [nh]

/-- K_SN from K_eNB or K_gNB and the SN counter (2 bytes) (A.16). -/
@[req "REQ-33501-A.16-001" "REQ-33501-A.16-002"]
def ksn (key snCounter : List UInt8) : List UInt8 :=
  kdf key [fcKsn] [snCounter]

/-- SoR-MAC-I_AUSF (A.17); P2 is omitted when empty. -/
@[req "REQ-33501-A.17-001" "REQ-33501-A.17-002"]
def sorMacIAusf (kausf header counter extra : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [fcSorAusf] ([header, counter] ++ (if extra.isEmpty then [] else [extra])))

/-- SoR-MAC-I_UE / XMAC-I_UE (A.18). -/
@[req "REQ-33501-A.18-001" "REQ-33501-A.18-002"]
def sorMacIUe (kausf counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [fcSorUe] [[0x01], counter])

/-- UPU-MAC-I_AUSF (A.19). -/
@[req "REQ-33501-A.19-001" "REQ-33501-A.19-002"]
def upuMacIAusf (kausf data counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [fcUpuAusf] [data, counter])

/-- UPU-MAC-I_UE / XMAC-I_UE (A.20). -/
@[req "REQ-33501-A.20-001" "REQ-33501-A.20-002"]
def upuMacIUe (kausf counter : List UInt8) : List UInt8 :=
  lsb 16 (kdf kausf [fcUpuUe] [[0x01], counter])

/-- K_ASME_SRVCC from K_AMF and the downlink NAS COUNT (A.21). -/
@[req "REQ-33501-A.21-001" "REQ-33501-A.21-002"]
def kasmeSrvcc (kamf dlCount : List UInt8) : List UInt8 :=
  kdf kamf [fcSrvcc] [dlCount]

/-- K_TIPSec / K_TNAP / K_FT from K_TNGF or K_TWIF and the usage type (A.22). -/
@[req "REQ-33501-A.22-001" "REQ-33501-A.22-005"]
def ktnap (key : List UInt8) (usage : UsageType) : List UInt8 :=
  kdf key [fcTnap] [[usage.code]]

/-- K_TIPSec: usage type IPSec (A.22). -/
@[req "REQ-33501-A.22-002"]
def ktipsec (ktngf : List UInt8) : List UInt8 := ktnap ktngf .ipsec

/-- K_TNAP: usage type TNAP (A.22). -/
@[req "REQ-33501-A.22-003"]
def ktnapKey (key : List UInt8) : List UInt8 := ktnap key .tnap

/-- K_FT: usage type TNAP key refresh with FT (A.22). -/
@[req "REQ-33501-A.22-004"]
def kft (key : List UInt8) : List UInt8 := ktnap key .tnapFtRefresh

/-- K_IAB (A.23): the whole 256-bit output. -/
@[req "REQ-33501-A.23-001" "REQ-33501-A.23-002" "REQ-33501-A.23-003" "REQ-33501-A.23-004" "REQ-33501-A.23-005" "REQ-33501-A.23-006"]
def kiab (key cuIp duIp : List UInt8) : List UInt8 :=
  kdf key [fcKiab] [cuIp, duIp]

/-- Which key the IAB-UE and the donor CU hold, which decides the input key of K_IAB. -/
inductive IabKeyCase where
  /-- Phase 1 setup, also the MN side of NR-DC. -/
  | setup
  /-- SN in EN-DC after dual connectivity. -/
  | enDcSn
  /-- SN in NR-DC after dual connectivity. -/
  | nrDcSn
  deriving DecidableEq, Repr

/-- The input key of K_IAB: K_gNB, S-K_gNB or K_SN according to the case. -/
@[req "REQ-33501-A.23-007" "REQ-33501-A.23-008" "REQ-33501-A.23-009"]
def iabInputKey (c : IabKeyCase) (kgnbKey sKgnb ksnKey : List UInt8) : List UInt8 :=
  match c with
  | .setup => kgnbKey
  | .enDcSn => sKgnb
  | .nrDcSn => ksnKey

/-- K_IAB-CU-CP: P0 is the IP address of the donor CU control plane. -/
@[req "REQ-33501-A.23-010"]
def kiabCuCp (key cuCpIp duIp : List UInt8) : List UInt8 := kiab key cuCpIp duIp

/-- K_IAB-CU-UP: P0 is the IP address of the donor CU user plane. -/
@[req "REQ-33501-A.23-011"]
def kiabCuUp (key cuUpIp duIp : List UInt8) : List UInt8 := kiab key cuUpIp duIp

end FiveGLean.Crypto.Kdf

namespace FiveGLean.Crypto.KdfTests
open FiveGLean.Crypto FiveGLean.Crypto.Kdf

-- generic KDF: FC=0x10 with two parameters
#guard toHex (kdf (hex "000102030405060708090a0b0c0d0e0f") [0x10] [hex "aabb", []]) == "d008b0dcb802f95b84bf133a043a0f9d1d997670b39c369d22378fa1c5af896e"
#guard toHex (kausf (hex "000102030405060708090a0b0c0d0e0f") (hex "101112131415161718191a1b1c1d1e1f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267") (hex "112233445566")) == "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f"
#guard toHex (resStar (hex "000102030405060708090a0b0c0d0e0f") (hex "101112131415161718191a1b1c1d1e1f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267") (hex "404142434445464748494a4b4c4d4e4f") (hex "0102030405060708")) == "c0c562855730d06be9a38ea125d3bf84"
#guard toHex (hresStar (hex "404142434445464748494a4b4c4d4e4f") (hex "c0c562855730d06be9a38ea125d3bf84")) == "0d81c3a9dbf95ee2967b7a2a9c70fd91"
#guard toHex (kseaf (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "35473a6d6e633030312e6d63633030312e336770706e6574776f726b2e6f7267")) == "6fa5f5d6d4c6f59517809345e682f4275065e145f6681c63eec5ccdd914dc893"
#guard toHex (kamf (hex "6fa5f5d6d4c6f59517809345e682f4275065e145f6681c63eec5ccdd914dc893") (hex "303031303130303030303030303031") abbaInitial) == "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032"
#guard toHex (algKey (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") .nasEnc 2 128) == "55b672489c9182000ff870ab4769f9f8"
#guard toHex (kgnb (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") 5 .threeGpp) == "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2"
#guard toHex (nextHop (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2")) == "3ac715e6b7acf757b55d2dcf775ea96103007e526f821237262d51621e3ac1d0"
#guard toHex (kngranStarNr (hex "2ad8699bb4098442c336fe9f1a9f34971291dbd99c4c81c7044bb344426bcfa2") (hex "012c") (hex "001000")) == "77b4940caa38cf854e124e6e586002dba4a6df26a56a78ba09ff0ef641ad4b5d"
#guard toHex (kamfPrime (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (.handover 7)) == "77c7788acbd5af1678a00b14c5076a1eef803c6060ffaf0b073f81f06384beea"
#guard (inputString [0x6A] [[1,2,3]]).length == 1 + 3 + 2

#guard natBE 4 5 == [0, 0, 0, 5]
#guard utf8 "5G:mnc001" == hex "35473a6d6e63303031"

-- RFC 4231 test cases 4, 5 (first 128 bits) and 7 for the HMAC-SHA-256 primitive
#guard toHex (hmacSha256 (hex "0102030405060708090a0b0c0d0e0f10111213141516171819") (hex "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd")) == "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
#guard toHex ((hmacSha256 (hex "0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c") (hex "546573742057697468205472756e636174696f6e")).take 16) == "a3b6167473100ee06e0c796c2955552b"
#guard toHex (hmacSha256 (List.replicate 131 0xaa) (utf8 "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.")) == "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"

-- CK' and IK' (A.3), published data: RFC 5448 Appendix C, cases 1 and 2 (network names
-- "WLAN" and "HRPD"; the first six octets of AUTN are SQN xor AK)
#guard ckIkPrime (hex "5349fbe098649f948f5d2e973a81c00f") (hex "9744871ad32bf9bbd1dd5ce54e3e2e5a")
    (utf8 "WLAN") (hex "bb52e91c747a") ==
  (hex "0093962d0dd84aa5684b045c9edffa04", hex "ccfc230ca74fcc96c0a5d61164f5a76c")
#guard ckIkPrime (hex "5349fbe098649f948f5d2e973a81c00f") (hex "9744871ad32bf9bbd1dd5ce54e3e2e5a")
    (utf8 "HRPD") (hex "bb52e91c747a") ==
  (hex "3820f0277fa5f77732b1fb1d90c1a0da", hex "db94a0ab557ef6c9ab48619ca05b9a9f")

-- the remaining Annex A derivations, values from an independent Python implementation
-- of the same input strings (hmac and hashlib)
#guard toHex (kamfPrime (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (.idle 9)) == "e9f510b8bc8277374fe3df34f20775c70d1a6624a30a5e74317217804255460c"
#guard toHex (kasmeIdle (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "00000005")) == "1c1c23d3f70775f8abb326ba121dd90ed2fdc8d872e7345cd1f9a92d413dba1e"
#guard toHex (kasmeHo (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "00000006")) == "cf23fd335eb79f33dc8008a8a0944105030081cf9d2fe8f260f5b0d917658549"
#guard toHex (kamfFromKasmeIdle (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "00000005")) == "09bc801660f69a1654cf0126ac17e78e581f6adf67a427e439c58ff04854b173"
#guard toHex (kamfFromKasmeHo (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")) == "307e8133f9965a1cde21590e34378f2f01133ac4a6efc5f833e3f0435effb78b"
#guard toHex (ksn (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "0003")) == "c8c39bea1b4bca1988dbfe6d7b4f5d8996de6a07ac978e849cf3b0ca55c3b3fa"
#guard toHex (sorMacIAusf (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "80") (hex "00000001") []) == "2f4797df7eb7df2e7976d1750c91918e"
#guard toHex (sorMacIAusf (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "80") (hex "00000001") (hex "aabb")) == "ecc44d61e5e375312cf07bbdfc4e43df"
#guard toHex (sorMacIUe (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "00000001")) == "b00b6b55ee990d7a136e3d0939d363eb"
#guard toHex (upuMacIAusf (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "aabbcc") (hex "00000002")) == "028f0b9eec2d41389571cdf675710964"
#guard toHex (upuMacIUe (hex "5eb77b88d28991ed19acd7e5f26f56a0f501c9eadc493a946ff3609c944cca9f") (hex "00000002")) == "9c1fd427e3849aecf1117c1dc1493466"
#guard toHex (kasmeSrvcc (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "00000008")) == "e69d39d5b192bda94f7c5e6d173731c537902ab216b81864e872b4d99c7b1dd9"
#guard toHex (ktnap (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") .ipsec) == "159dcba4fe3916a60b4cb82586ed696970e53cfd68f7d779d09f53520b6ec573"
#guard toHex (ktnap (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") .tnap) == "1e72cc4d41dcf0507abfb4710bd23677c3a4f900162b91001857567063bf225d"
#guard toHex (ktnap (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") .tnapFtRefresh) == "344bd39308c3479b31c29b1c228328fd99cb8d6b46488e2f5a6cfcde61b98fc3"
#guard toHex (kiab (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "0a000001") (hex "0a000002")) == "d7af883448aa98b6d714c7caf606df126fbf95b5f915f43d06cc55e94a16d474"
#guard toHex (kgnb (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") 5 .nonThreeGpp) == "056552cb5a930cc8556eab675ece0596cc03a1780b8b055e523b3e2128d6353a"
#guard toHex (kngranStarEutra (hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032") (hex "012c") (hex "0186a0")) == "40d2e2d1c66d3c3f3b429e1ec31c280fdabdf6510308be1bec18bd6f41a280d0"

end FiveGLean.Crypto.KdfTests
