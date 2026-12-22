/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Kdf

/-!
# EPS key derivations of TS 33.401 Annex A

Every derivation is `kdf key [fc] params` of `FiveGLean.Crypto.Kdf` (the function of
TS 33.220 Annex B). TS 33.401 clause A.1.2 allocates the FC values `0x10` to `0x1F` to
the EPS. The value `0x14` belongs to clause A.6, which is void, so no derivation uses it.

The EPS range and the 5G range of TS 33.501 clause A.1.2 are disjoint. Two derivations of
different FCs never share an input string, so no EPS key can collide with a 5G key
derived from the same root, which matters at 4G-5G interworking.

Test vectors: TS 33.401 publishes no numeric example for these functions, so the vectors
below were computed by an independent implementation (Python `hmac`/`hashlib`) of the
input strings of Annex A.
-/

namespace FiveGLean.Crypto.KdfEps

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-! ### FC values (clause A.1.2) -/

/-- A.2 K_ASME -/ def fcKasme : UInt8 := 0x10
/-- A.3 K_eNB -/ def fcKenb : UInt8 := 0x11
/-- A.4 NH -/ def fcNh : UInt8 := 0x12
/-- A.5 K_eNB* -/ def fcKenbStar : UInt8 := 0x13
/-- A.7 algorithm keys -/ def fcAlgKey : UInt8 := 0x15
/-- A.8 CK', IK' at handover from E-UTRAN -/ def fcCkIkHo : UInt8 := 0x16
/-- A.9 NAS token -/ def fcNasToken : UInt8 := 0x17
/-- A.10 K'_ASME at handover to E-UTRAN -/ def fcKasmeHo : UInt8 := 0x18
/-- A.11 K'_ASME at idle mode mobility to E-UTRAN -/ def fcKasmeIdle : UInt8 := 0x19
/-- A.12 CK_SRVCC, IK_SRVCC -/ def fcCkIkSrvcc : UInt8 := 0x1A
/-- A.13 CK', IK' at idle mode mobility from E-UTRAN -/ def fcCkIkIdle : UInt8 := 0x1B
/-- A.15 S-K_eNB and S-K_gNB -/ def fcSkenb : UInt8 := 0x1C
/-- A.17 IOPS subscriber key separation -/ def fcIops : UInt8 := 0x1D
/-- A.16 LWIP-PSK -/ def fcLwip : UInt8 := 0x1E
/-- A.18 S-K_WT -/ def fcSkwt : UInt8 := 0x1F

/-- Every FC used by TS 33.401 Annex A, one entry per distinct FC. -/
def epsFcs : List UInt8 :=
  [fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo, fcNasToken, fcKasmeHo,
   fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip, fcSkwt]

/-- The EPS FC values are pairwise distinct. -/
@[req "REQ-33401-A.1.1-001"]
theorem epsFcs_nodup : epsFcs.Nodup := by
  simp only [epsFcs, fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo, fcNasToken,
    fcKasmeHo, fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip, fcSkwt]
  decide

/-- Clause A.1.2: every EPS FC lies in `0x10 .. 0x1F`. -/
theorem epsFcs_allocated : ∀ fc ∈ epsFcs, 0x10 ≤ fc ∧ fc ≤ 0x1F := by
  simp only [epsFcs, fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo, fcNasToken,
    fcKasmeHo, fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip, fcSkwt]
  decide

/-- The FC `0x14` is unused: its clause (A.6) is void. -/
theorem fc14_unused : (0x14 : UInt8) ∉ epsFcs := by
  simp only [epsFcs, fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo, fcNasToken,
    fcKasmeHo, fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip, fcSkwt]
  decide

/-- No EPS FC is allocated to TS 33.501 (clause A.1.2 of that specification). -/
theorem epsFcs_disjoint_5g : ∀ fc ∈ epsFcs, fc ∉ allFcs := by
  simp only [epsFcs, allFcs, fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo,
    fcNasToken, fcKasmeHo, fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip,
    fcSkwt, Kdf.fcKausf, Kdf.fcResStar, Kdf.fcKseaf, Kdf.fcKamf, Kdf.fcAlgKey, Kdf.fcKgnb,
    Kdf.fcNh, Kdf.fcKngranNr, Kdf.fcKngranEutra, Kdf.fcKamfPrime, Kdf.fcKasmeIdle,
    Kdf.fcKasmeHo, Kdf.fcKamfIdle, Kdf.fcKamfHo, Kdf.fcSorAusf, Kdf.fcSorUe, Kdf.fcKsn,
    Kdf.fcUpuAusf, Kdf.fcUpuUe, Kdf.fcSrvcc, Kdf.fcKiab, Kdf.fcTnap]
  decide

/-- Domain separation between the two systems: an EPS derivation and a 5G derivation never
share an input string, whatever their parameters. -/
theorem eps_input_ne_5g {a b : UInt8} (ha : a ∈ epsFcs) (hb : b ∈ allFcs)
    (ps₁ ps₂ : List (List UInt8)) : inputString [a] ps₁ ≠ inputString [b] ps₂ := by
  intro h
  have hab := inputString_fc_injective a b ps₁ ps₂ h
  subst hab
  exact epsFcs_disjoint_5g a ha hb

/-- The TS 33.402 FC `0x20` (CK', IK' of EPS-AKA') is outside the EPS range as well. -/
theorem fcCkIkPrime_not_eps : fcCkIkPrime ∉ epsFcs := by
  simp only [epsFcs, fcCkIkPrime, fcKasme, fcKenb, fcNh, fcKenbStar, fcAlgKey, fcCkIkHo,
    fcNasToken, fcKasmeHo, fcKasmeIdle, fcCkIkSrvcc, fcCkIkIdle, fcSkenb, fcIops, fcLwip,
    fcSkwt]
  decide

/-! ### Inputs of the key derivations -/

/-- SN id (clause A.2, Figure A.2-1): octet 1 is MCC digit 2 then digit 1, octet 2 is MNC
digit 3 then MCC digit 3, octet 3 is MNC digit 2 then digit 1. A two-digit MNC has digit 3
equal to `0xF` (coding of TS 24.301). -/
@[req "REQ-33401-A.2-003" "REQ-33401-A.2-004"]
def snId (mcc1 mcc2 mcc3 mnc1 mnc2 mnc3 : Nat) : List UInt8 :=
  [UInt8.ofNat (mcc2 % 16 * 16 + mcc1 % 16), UInt8.ofNat (mnc3 % 16 * 16 + mcc3 % 16),
   UInt8.ofNat (mnc2 % 16 * 16 + mnc1 % 16)]

/-- The SN id is three octets (`L0 = 0x00 0x03`). -/
theorem snId_length (a b c d e f : Nat) : (snId a b c d e f).length = 3 := rfl

/-- If AK is not used, it is treated as zeros (TS 33.102): SQN xor AK is then SQN. -/
@[req "REQ-33401-A.2-002"]
def sqnXorAk (sqn : List UInt8) (ak : Option (List UInt8)) : List UInt8 :=
  match ak with
  | some a => xorBytes sqn a
  | none => sqn

/-- K_ASME from CK, IK, SN id and SQN xor AK (A.2). The key is CK || IK. -/
@[req "REQ-33401-A.2-001" "REQ-33401-A.2-005" "REQ-33401-A.1.1-001"]
def kasmeAka (ck ik snid sqnAk : List UInt8) : List UInt8 :=
  kdf (ck ++ ik) [fcKasme] [snid, sqnAk]

/-- K_eNB from K_ASME and the uplink NAS COUNT (A.3). -/
@[req "REQ-33401-A.3-001" "REQ-33401-A.3-002"]
def keNB (kasme : List UInt8) (ulCount : UInt32) : List UInt8 :=
  kdf kasme [fcKenb] [natBE 4 ulCount.toNat]

/-- NH from K_ASME and the SYNC input (A.4): the new K_eNB for the first derivation, the
previous NH afterwards. -/
@[req "REQ-33401-A.4-001" "REQ-33401-A.4-002" "REQ-33401-A.4-003"]
def nextHopEps (kasme sync : List UInt8) : List UInt8 :=
  kdf kasme [fcNh] [sync]

/-- The EARFCN-DL is coded on two octets below 65536 and on three octets from 65536
(clause A.5). -/
@[req "REQ-33401-A.5-001"]
def earfcnBytes (earfcn : Nat) : List UInt8 :=
  if earfcn < 65536 then natBE 2 earfcn else natBE 3 earfcn

/-- Backward compatibility with Rel-8 (note of A.5): below 65536 the EARFCN-DL has the two
octet encoding a Rel-8 entity assumes. -/
theorem earfcnBytes_rel8 {n : Nat} (h : n < 65536) : earfcnBytes n = natBE 2 n := by
  simp [earfcnBytes, h]

/-- The length field `L1` matches the encoding: 2 or 3. -/
theorem earfcnBytes_length (n : Nat) : (earfcnBytes n).length = if n < 65536 then 2 else 3 := by
  unfold earfcnBytes
  split <;> simp [natBE]

/-- K_eNB* from the current K_eNB (horizontal) or a fresh NH (vertical), the target PCI and
the target EARFCN-DL (A.5). -/
@[req "REQ-33401-A.5-001" "REQ-33401-A.5-002"]
def keNBStar (key : List UInt8) (pci earfcn : Nat) : List UInt8 :=
  kdf key [fcKenbStar] [natBE 2 pci, earfcnBytes earfcn]

/-- Algorithm key of `nBits` bits from K_ASME (NAS) or K_eNB (RRC, UP) (A.7). The algorithm
identity occupies the four least significant bits of its octet, the other bits are zero;
the key is the least significant `nBits` bits of the KDF output. -/
@[req "REQ-33401-A.7-001" "REQ-33401-A.7-004" "REQ-33401-A.7-005" "REQ-33401-A.7-007"]
def epsAlgKey (key : List UInt8) (t : AlgType) (algId : UInt8) (nBits : Nat) : List UInt8 :=
  lsb (nBits / 8) (kdf key [fcAlgKey] [[t.code], [algId &&& 0x0F]])

/-- The algorithm identity octet has its four most significant bits at zero. -/
theorem algId_octet_high_nibble (a : UInt8) : (a &&& 0x0F) &&& 0xF0 = 0 := by
  revert a
  decide

/-- NAS keys use K_ASME, RRC and UP keys use K_eNB as input key (A.7, A.6 of the hierarchy):
the two are separated by the algorithm type distinguisher of Table A.7-1. -/
@[req "REQ-33401-A.7-002" "REQ-33401-A.7-003" "REQ-33401-A.7-006"]
theorem algType_separation (t u : AlgType) (a b : UInt8) (h : t ≠ u) :
    inputString [fcAlgKey] [[t.code], [a &&& 0x0F]] ≠ inputString [fcAlgKey] [[u.code], [b &&& 0x0F]] := by
  intro e
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp) e
  simp only [List.cons.injEq, and_true] at this
  exact h (algType_code_injective this.1)

/-- CK' || IK' from K_ASME at handover from E-UTRAN, with the downlink NAS COUNT (A.8). -/
@[req "REQ-33401-A.8-001" "REQ-33401-A.8-002"]
def ckIkHandover (kasme : List UInt8) (dlCount : UInt32) : List UInt8 :=
  kdf kasme [fcCkIkHo] [natBE 4 dlCount.toNat]

/-- NAS token for E-UTRAN to UTRAN/GERAN idle mode mobility (A.9): uplink NAS COUNT. -/
@[req "REQ-33401-A.9-001" "REQ-33401-A.9-002"]
def nasToken (kasme : List UInt8) (ulCount : UInt32) : List UInt8 :=
  kdf kasme [fcNasToken] [natBE 4 ulCount.toNat]

/-- The truncated NAS-token is its 16 least significant bits (clause 9.1.1). -/
def nasTokenTruncated (kasme : List UInt8) (ulCount : UInt32) : List UInt8 :=
  lsb 2 (nasToken kasme ulCount)

/-- K'_ASME from CK || IK and NONCE_MME at handover to E-UTRAN (A.10). -/
@[req "REQ-33401-A.10-001" "REQ-33401-A.10-002"]
def kasmePrimeHandover (ck ik nonceMme : List UInt8) : List UInt8 :=
  kdf (ck ++ ik) [fcKasmeHo] [nonceMme]

/-- K'_ASME from CK || IK, NONCE_UE and NONCE_MME at idle mode mobility (A.11). -/
@[req "REQ-33401-A.11-001" "REQ-33401-A.11-002" "REQ-33401-A.11-004"]
def kasmePrimeIdle (ck ik nonceUe nonceMme : List UInt8) : List UInt8 :=
  kdf (ck ++ ik) [fcKasmeIdle] [nonceUe, nonceMme]

/-- CK_SRVCC || IK_SRVCC from K_ASME, or from K_ASME_SRVCC at SRVCC from 5G (A.12). -/
@[req "REQ-33401-A.12-001"]
def ckIkSrvcc (key : List UInt8) (dlCount : UInt32) : List UInt8 :=
  kdf key [fcCkIkSrvcc] [natBE 4 dlCount.toNat]

/-- CK' || IK' from K_ASME at idle mode mobility from E-UTRAN (A.13). -/
@[req "REQ-33401-A.13-001" "REQ-33401-A.13-002"]
def ckIkIdle (kasme : List UInt8) (ulCount : UInt32) : List UInt8 :=
  kdf kasme [fcCkIkIdle] [natBE 4 ulCount.toNat]

/-- S-K_eNB, or S-K_gNB at an SgNB, from the K_eNB of the MeNB and the 16-bit SCG Counter
(A.15). -/
@[req "REQ-33401-A.15-001" "REQ-33401-A.15-002" "REQ-33401-A.15-003" "REQ-33401-A.15-004"]
def skeNB (keNB : List UInt8) (scgCounter : Nat) : List UInt8 :=
  kdf keNB [fcSkenb] [natBE 2 scgCounter]

/-- The input key of the S-K_eNB derivation is the K_eNB of the MeNB (A.15). -/
@[req "REQ-33401-A.15-005"]
theorem skeNB_input_key (k : List UInt8) (c : Nat) :
    skeNB k c = kdf k [fcSkenb] [natBE 2 c] := rfl

/-- LWIP-PSK from K_eNB and the LWIP Counter (A.16). -/
@[req "REQ-33401-A.16-001" "REQ-33401-A.16-002" "REQ-33401-A.16-003" "REQ-33401-A.16-004"]
def lwipPsk (keNB : List UInt8) (lwipCounter : Nat) : List UInt8 :=
  kdf keNB [fcLwip] [natBE 2 lwipCounter]

/-- S-K_WT from K_eNB and the WT Counter (A.18). -/
@[req "REQ-33401-A.18-001" "REQ-33401-A.18-002" "REQ-33401-A.18-003" "REQ-33401-A.18-004"]
def skWt (keNB : List UInt8) (wtCounter : Nat) : List UInt8 :=
  kdf keNB [fcSkwt] [natBE 2 wtCounter]

/-- Kn for IOPS subscriber key separation (A.17): P0 is the proprietary f(n), P1 the IMSI. -/
def iopsKey (mk fn imsi : List UInt8) : List UInt8 :=
  kdf mk [fcIops] [fn, imsi]

/-- Keys derived from S-K_gNB in the SgNB and the UE use the function of TS 33.501 A.8
(clause A.19), that is the 5G FC, not the EPS one. -/
@[req "REQ-33401-A.19-001"]
def sgnbAlgKey (skgnb : List UInt8) (t : AlgType) (algId : UInt8) (nBits : Nat) : List UInt8 :=
  Kdf.algKey skgnb t algId nBits

/-- The SgNB keys (A.19) and the EPS algorithm keys (A.7) derived from the same input key use
different input strings, so an SgNB key is never an LTE key of the MeNB. -/
theorem sgnbAlgKey_ne_epsAlgKey (t u : AlgType) (a b : UInt8) :
    inputString [Kdf.fcAlgKey] [[t.code], [a &&& 0x0F]] ≠
      inputString [fcAlgKey] [[u.code], [b &&& 0x0F]] := by
  intro h
  have hab := inputString_fc_injective _ _ _ _ h
  exact absurd hab (by decide)

/-- A 16-bit counter parameter is injective below 65536: the KDF input of a counter-based key
(S-K_eNB, LWIP-PSK, S-K_WT) determines the counter. -/
theorem counter_input_injective (fc : UInt8) {c d : Nat} (hc : c < 65536) (hd : d < 65536)
    (h : inputString [fc] [natBE 2 c] = inputString [fc] [natBE 2 d]) : c = d := by
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; subst hp; simp [natBE])
    (by intro p hp; simp at hp; subst hp; simp [natBE]) h
  simp only [List.cons.injEq, and_true] at this
  have e : ∀ x : Nat, natBE 2 x = [UInt8.ofNat (x / 256 % 256), UInt8.ofNat (x % 256)] :=
    fun x => by simp [natBE, List.range_succ]
  rw [e, e] at this
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨h1, h2⟩ := this
  have a1 := congrArg UInt8.toNat h1
  have a2 := congrArg UInt8.toNat h2
  simp at a1 a2
  omega

/-- Distinct SCG Counter values give distinct S-K_eNB inputs. -/
theorem skeNB_input_injective {c d : Nat} (hc : c < 65536) (hd : d < 65536)
    (h : inputString [fcSkenb] [natBE 2 c] = inputString [fcSkenb] [natBE 2 d]) : c = d :=
  counter_input_injective fcSkenb hc hd h

/-- Distinct LWIP Counter values give distinct LWIP-PSK inputs. -/
theorem lwipPsk_input_injective {c d : Nat} (hc : c < 65536) (hd : d < 65536)
    (h : inputString [fcLwip] [natBE 2 c] = inputString [fcLwip] [natBE 2 d]) : c = d :=
  counter_input_injective fcLwip hc hd h

/-- Distinct WT Counter values give distinct S-K_WT inputs. -/
theorem skWt_input_injective {c d : Nat} (hc : c < 65536) (hd : d < 65536)
    (h : inputString [fcSkwt] [natBE 2 c] = inputString [fcSkwt] [natBE 2 d]) : c = d :=
  counter_input_injective fcSkwt hc hd h

/-- The three counter-based keys never share an input: they have different function codes. -/
theorem counter_keys_domain_separated (c d : Nat) :
    inputString [fcSkenb] [natBE 2 c] ≠ inputString [fcLwip] [natBE 2 d] ∧
    inputString [fcSkenb] [natBE 2 c] ≠ inputString [fcSkwt] [natBE 2 d] ∧
    inputString [fcLwip] [natBE 2 c] ≠ inputString [fcSkwt] [natBE 2 d] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := inputString_fc_injective _ _ _ _ h <;> revert this <;>
    decide

end FiveGLean.Crypto.KdfEps

namespace FiveGLean.Crypto.KdfEpsTests
open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps

private def kA : List UInt8 :=
  hex "9f1b22b0014ac6e447395083286fd8327e93fab208edf3aceefce9b940ab9032"
private def ck : List UInt8 := hex "000102030405060708090a0b0c0d0e0f"
private def ik : List UInt8 := hex "101112131415161718191a1b1c1d1e1f"
private def kE : List UInt8 := keNB kA 5

#guard snId 3 1 0 4 1 0 == hex "130014"
#guard snId 0 0 1 0 1 15 == hex "00f110"
#guard sqnXorAk (hex "112233445566") none == hex "112233445566"
#guard toHex (kasmeAka ck ik (hex "130014") (hex "112233445566")) == "970c5b0d89f2e1b0eb135cba7e97f1c703bcf569d6e7689fb0e24b9a775bfa4c"
#guard toHex kE == "efc2bf674e3b6811b31c264f4eebbfe145e74106a90b260f3347365b98c2378a"
#guard toHex (nextHopEps kA kE) == "3cd467e6646d76820aaf90ee66fb694244480f381181ce8abb0b810dfbf4fc99"
#guard toHex (nextHopEps kA (nextHopEps kA kE)) == "c8a6107f6a7d280c95ccec2a8318bfffebf1e59d1e5076dbfbe9a17170672699"
#guard toHex (keNBStar kE 300 1850) == "ef8de9e9abb1859906e216ae91a62ef8b1f2841802f1e17d1fe706ccc17c6a98"
#guard toHex (keNBStar kE 300 100000) == "f64dcc2883a589ca299e61651251802671f43e1389d8451ac1b81c9794bbfcbb"
#guard toHex (keNBStar (nextHopEps kA kE) 300 1850) == "fd9acd4877f1325609675441de84fca5cabec55875672d21f82dec3ab23ebcb3"
#guard toHex (epsAlgKey kA .nasEnc 2 128) == "f10a359fbcf09ad293470b3e9ce80353"
#guard toHex (epsAlgKey kA .nasInt 2 128) == "6e995a56a6c4c2b8ebbc0f03f60db246"
#guard toHex (epsAlgKey kA .rrcEnc 2 128) == "6ec27a12eaa0e7dc56c57e68fb111196"
#guard toHex (epsAlgKey kA .rrcInt 2 128) == "1738ec753ca8826eec16afb1e1e58234"
#guard toHex (epsAlgKey kA .upEnc 2 128) == "97e6acc5feedc6e74a6365f560063918"
#guard toHex (epsAlgKey kA .upInt 2 128) == "8259a27cd0b52d59d1621c0ffbe62095"
#guard toHex (epsAlgKey kA .nasEnc 1 256) == "bb1c7801cfc6dea59175bc4f8504bf78363a63b6fc74fc8cd6bd97b0f55a9002"
#guard toHex (ckIkHandover kA 7) == "cc7fdeb17f2ec333d7548156e7f666e4beaf7b7289b7b4bbeb063c1f8a672c02"
#guard toHex (nasToken kA 9) == "b8d2bee3b4f81f6ccc3c34c33af7b42f9d6dd9a07debe3c29e4a8582f12521f0"
#guard toHex (nasTokenTruncated kA 9) == "21f0"
#guard toHex (kasmePrimeHandover ck ik (hex "01020304")) == "75e0cb5870c1cb62d498f5f114b1236097bdd24bbf5d50a58f247bde83029aac"
#guard toHex (kasmePrimeIdle ck ik (hex "01020304") (hex "a1a2a3a4")) == "c6a9f6b26cde2490175324e4d6887e309bc3c888a19a37fbbc78e138f8dc3674"
#guard toHex (ckIkSrvcc kA 8) == "19b52fab31a4fadb1078e5453f4ca15f342ab88c73c4a7634471d947a305c4e1"
#guard toHex (ckIkIdle kA 11) == "bff3e0e4f688c9613016f782f18ddd1783cfd76be6d77ef5c78f90c2bbd26761"
#guard toHex (skeNB kE 0) == "a32c419c61376c519517c8c0013c1951d40667d897197d036481a7d33056452f"
#guard toHex (skeNB kE 1) == "47c19a5ca06e4d7a057ba05efeb2e9b6ed7a6fc24e7e31ae336a89ecc3efe2ec"
#guard toHex (lwipPsk kE 3) == "f555aefd26edd9287e6196cf399433fa7624f41263d8436406d1e1f5d999be5b"
#guard toHex (skWt kE 3) == "11f834fa39b76f04942f2df386a88b120b865c73042318df78c7eabfef32c18f"
#guard toHex (iopsKey kA (hex "aabb") (hex "0102030405060708")) == "735b67d6fa5f54fdcda89031743a09433b3c17cf274fa247dc8466dde0bf93fb"
#guard (kasmeAka ck ik (hex "130014") (hex "112233445566")).length == 32
#guard (keNB kA 5).length == 32

end FiveGLean.Crypto.KdfEpsTests
