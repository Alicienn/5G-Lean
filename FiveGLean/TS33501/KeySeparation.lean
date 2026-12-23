/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AsKeyChaining
import FiveGLean.TS33501.DualConnectivity

/-!
# Key freshness and key separation (TS 33.501 clauses 6.2, 6.9, 6.10 and Annex A)

Every derivation of Annex A is `HMAC-SHA-256 (Key, FC || P0 || L0 || ...)`
(`FiveGLean.Crypto.Kdf.kdf`). Two things follow from the shape of the input string
alone, when HMAC-SHA-256 does not collide on the two input strings compared:

* **separation**: derivations with different FC values never give the same key from
  the same parent key (K_gNB, NH, K_NG-RAN*, K_AMF', K_SN, algorithm keys);
* **freshness**: with the same FC, different parameters (NAS COUNT, access type,
  direction, SN Counter, SYNC input) never give the same key.

Collision resistance is not provable in Lean, so each theorem assumes it for the
two input strings it compares (`KdfSeparates`). It cannot be assumed for all
strings at once: HMAC-SHA-256 has outputs of 32 octets, so that statement is
false and every theorem resting on it would hold vacuously. The checks at the end
of the file show the assumption holding on concrete values.
Without any hypothesis, `Chain.advance_ncc_ne` shows that the NCC of the NH chain
never repeats within eight steps.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-- HMAC-SHA-256 under `k` does not give the same output for the input strings
of these two derivations, unless the input strings are equal. A hypothesis of the
theorems below, not an axiom, and about these two inputs only. -/
def KdfSeparates (k fc : List UInt8) (ps : List (List UInt8)) (fc' : List UInt8)
    (qs : List (List UInt8)) : Prop :=
  hmacSha256 k (inputString fc ps) = hmacSha256 k (inputString fc' qs) →
    inputString fc ps = inputString fc' qs

theorem kdf_inputs_eq {k fc fc' : List UInt8} {ps qs : List (List UInt8)}
    (hc : KdfSeparates k fc ps fc' qs) (h : kdf k fc ps = kdf k fc' qs) :
    inputString fc ps = inputString fc' qs := hc h

/-- Different FC values give different keys. -/
theorem kdf_fc_inj {k : List UInt8} {a b : UInt8} {ps qs : List (List UInt8)}
    (hc : KdfSeparates k [a] ps [b] qs) (h : kdf k [a] ps = kdf k [b] qs) : a = b := by
  have := kdf_inputs_eq hc h
  simp [inputString] at this
  exact this.1

/-- The parameters of the K_gNB derivation (A.9). -/
def kgnbParams (c : UInt32) (t : AccessType) : List (List UInt8) := [natBE 4 c.toNat, [t.code]]

/-- The parameters of the K_AMF' derivation (A.13). -/
def kamfPrimeParams : Mobility → List (List UInt8)
  | .handover c => [[0x01], natBE 4 c.toNat]
  | .idle c => [[0x00], natBE 4 c.toNat]

theorem kamfPrime_eq_kdf (k : Octets) (m : Mobility) :
    kamfPrime k m = kdf k [fcKamfPrime] (kamfPrimeParams m) := by
  cases m <;> rfl

theorem natBE_length (w n : Nat) : (natBE w n).length = w := by simp [natBE]

theorem natBE4_inj {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : natBE 4 a = natBE 4 b) : a = b := by
  simp [natBE, List.range_succ] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e0 := congrArg UInt8.toNat h0
  have e1 := congrArg UInt8.toNat h1
  have e2 := congrArg UInt8.toNat h2
  have e3 := congrArg UInt8.toNat h3
  simp at e0 e1 e2 e3
  omega

/-- A fresh uplink NAS COUNT or another access type gives a different K_gNB (clause
A.9; the reserved COUNT `2^32 - 1` of clauses 6.9.2.3.3 and 6.9.3 gives a key no
ordinary COUNT can give, since ordinary COUNTs stay below `2^24`). -/
theorem kgnb_fresh (k : Octets) (c c' : UInt32) (t t' : AccessType)
    (hc : KdfSeparates k [fcKgnb] (kgnbParams c t) [fcKgnb] (kgnbParams c' t'))
    (h : kgnb k c t = kgnb k c' t') : c = c' ∧ t = t' := by
  have := kdf_inputs_eq hc h
  simp [inputString, kgnbParams, natBE, len16, List.range_succ] at this
  obtain ⟨h0, h1, h2, h3, h4⟩ := this
  have e0 := congrArg UInt8.toNat h0
  have e1 := congrArg UInt8.toNat h1
  have e2 := congrArg UInt8.toNat h2
  have e3 := congrArg UInt8.toNat h3
  simp at e0 e1 e2 e3
  have hl := c.toNat_lt
  have hl' := c'.toNat_lt
  refine ⟨UInt32.toNat_inj.mp (by omega), ?_⟩
  cases t <;> cases t' <;> simp_all [AccessType.code]

/-- The K_gNB derivation and the NH derivation use different FC values, so one
never yields the other from the same K_AMF. -/
theorem kgnb_ne_nextHop (k : Octets) (c : UInt32) (t : AccessType) (s : Octets)
    (hc : KdfSeparates k [fcKgnb] (kgnbParams c t) [fcNh] [s]) : kgnb k c t ≠ nextHop k s :=
  fun h => absurd (kdf_fc_inj hc h) (by decide)

/-- Vertical and horizontal K_NG-RAN* derivations differ from the NH and K_gNB
derivations of the parent. -/
theorem kngranStar_ne_kgnb (k pci arfcn : Octets) (c : UInt32) (t : AccessType)
    (hc : KdfSeparates k [fcKngranNr] [pci, arfcn] [fcKgnb] (kgnbParams c t)) :
    kngranStarNr k pci arfcn ≠ kgnb k c t :=
  fun h => absurd (kdf_fc_inj hc h) (by decide)

theorem kngranStar_ne_nextHop (k pci arfcn s : Octets)
    (hc : KdfSeparates k [fcKngranNr] [pci, arfcn] [fcNh] [s]) :
    kngranStarNr k pci arfcn ≠ nextHop k s :=
  fun h => absurd (kdf_fc_inj hc h) (by decide)

/-- NR and E-UTRA target cell derivations are separated. -/
theorem kngranStar_nr_ne_eutra (k a b c d : Octets)
    (hc : KdfSeparates k [fcKngranNr] [a, b] [fcKngranEutra] [c, d]) :
    kngranStarNr k a b ≠ kngranStarEutra k c d :=
  fun h => absurd (kdf_fc_inj hc h) (by decide)

/-- K_AMF' differs from the K_gNB of the same K_AMF. -/
theorem kamfPrime_ne_kgnb (k : Octets) (m : Mobility) (c : UInt32) (t : AccessType)
    (hc : KdfSeparates k [fcKamfPrime] (kamfPrimeParams m) [fcKgnb] (kgnbParams c t)) :
    kamfPrime k m ≠ kgnb k c t := by
  intro h
  rw [kamfPrime_eq_kdf] at h
  exact absurd (kdf_fc_inj hc h) (by decide)

/-- A K_AMF' derived at handover (DIRECTION 1) is never one derived at idle mode
mobility (DIRECTION 0), whatever the COUNTs: the downlink COUNT of a handover and
the uplink COUNT of a registration cannot be confused (clause A.13). -/
theorem kamfPrime_direction (k : Octets) (c c' : UInt32)
    (hc : KdfSeparates k [fcKamfPrime] (kamfPrimeParams (.handover c))
      [fcKamfPrime] (kamfPrimeParams (.idle c'))) :
    kamfPrime k (.handover c) ≠ kamfPrime k (.idle c') := by
  intro h
  rw [kamfPrime_eq_kdf, kamfPrime_eq_kdf] at h
  have := kdf_inputs_eq hc h
  simp [inputString, kamfPrimeParams] at this

/-- A fresh NAS COUNT gives a fresh K_AMF' (horizontal derivation). -/
theorem kamfPrime_fresh_idle (k : Octets) (c c' : UInt32)
    (hc : KdfSeparates k [fcKamfPrime] (kamfPrimeParams (.idle c))
      [fcKamfPrime] (kamfPrimeParams (.idle c')))
    (h : kamfPrime k (.idle c) = kamfPrime k (.idle c')) : c = c' := by
  rw [kamfPrime_eq_kdf, kamfPrime_eq_kdf] at h
  have := kdf_inputs_eq hc h
  simp [inputString, kamfPrimeParams, natBE_length] at this
  have h4 := natBE4_inj (by have := c.toNat_lt; omega) (by have := c'.toNat_lt; omega)
    (by simpa using this)
  exact UInt32.toNat_inj.mp h4

theorem kamfPrime_fresh_handover (k : Octets) (c c' : UInt32)
    (hc : KdfSeparates k [fcKamfPrime] (kamfPrimeParams (.handover c))
      [fcKamfPrime] (kamfPrimeParams (.handover c')))
    (h : kamfPrime k (.handover c) = kamfPrime k (.handover c')) : c = c' := by
  rw [kamfPrime_eq_kdf, kamfPrime_eq_kdf] at h
  have := kdf_inputs_eq hc h
  simp [inputString, kamfPrimeParams, natBE_length] at this
  have h4 := natBE4_inj (by have := c.toNat_lt; omega) (by have := c'.toNat_lt; omega)
    (by simpa using this)
  exact UInt32.toNat_inj.mp h4

/-- The next NH is fresh with respect to its SYNC input: two NH values computed
from the same K_AMF coincide only when their SYNC inputs do (all SYNC inputs have
32 octets). -/
theorem nextHop_inj (k s s' : Octets) (hc : KdfSeparates k [fcNh] [s] [fcNh] [s'])
    (hl : s.length = s'.length) (h : nextHop k s = nextHop k s') : s = s' := by
  have := kdf_inputs_eq hc h
  simp [inputString, hl] at this
  exact this

/-- Along the NH chain, one step is injective on the previous key. -/
theorem Chain.next_inj (k : Octets) (c c' : Chain)
    (hc : KdfSeparates k [fcNh] [c.key] [fcNh] [c'.key])
    (hl : c.key.length = c'.key.length) (h : c.next k = c'.next k) : c.key = c'.key := by
  have h1 : nextHop k c.key = nextHop k c'.key := by
    have := congrArg Chain.key h
    simpa [Chain.next] using this
  exact nextHop_inj k _ _ hc hl h1

/-- NCC never repeats within eight steps of the chain. -/
theorem Chain.advance_ncc_ne (k : Octets) (c : Chain) (d : Nat) (h0 : 0 < d) (h8 : d < 8) :
    (c.advance k d).ncc ≠ c.ncc := by
  intro h
  have e := Chain.ncc_advance k d c
  have := congrArg Fin.val h
  have := c.ncc.isLt
  omega

/-- K_SN: different SN Counter values give different keys (clause A.16). -/
theorem deriveKsn_fresh (k : Octets) (v v' : Nat)
    (hc : KdfSeparates k [fcKsn] [natBE 2 v] [fcKsn] [natBE 2 v']) (hv : v < 2 ^ 16)
    (hv' : v' < 2 ^ 16) (h : deriveKsn k v = deriveKsn k v') : v = v' := by
  have := kdf_inputs_eq hc h
  simp [inputString, natBE, len16, List.range_succ] at this
  obtain ⟨h0, h1⟩ := this
  have e0 := congrArg UInt8.toNat h0
  have e1 := congrArg UInt8.toNat h1
  simp at e0 e1
  omega

theorem SnCounter.take_lt {c c' : SnCounter} {a : Nat} (h : c.take = some (a, c')) :
    a < 2 ^ 16 := by
  unfold SnCounter.take at h
  split at h <;> simp at h
  obtain ⟨rfl, _⟩ := h
  assumption

/-- Two K_SN derived by the MN from the same K_gNB with successive counter values are
different: no K_SN is derived twice for one K_gNB. -/
theorem successive_ksn_differ {c c' c'' : SnCounter} {a b : Nat} (k : Octets)
    (hc : KdfSeparates k [fcKsn] [natBE 2 a] [fcKsn] [natBE 2 b])
    (h : c.take = some (a, c')) (h' : c'.take = some (b, c'')) :
    deriveKsn k a ≠ deriveKsn k b := by
  intro e
  have := deriveKsn_fresh k a b hc (SnCounter.take_lt h) (SnCounter.take_lt h') e
  exact Nat.ne_of_lt (SnCounter.take_increases h h') this

/-! The hypothesis holds on concrete derivations: the compared keys differ. -/

#guard kgnb (List.replicate 32 7) 0 .threeGpp != kgnb (List.replicate 32 7) 1 .threeGpp
#guard kamfPrime (List.replicate 32 7) (.handover 3) != kamfPrime (List.replicate 32 7) (.idle 3)
#guard deriveKsn (List.replicate 32 7) 0 != deriveKsn (List.replicate 32 7) 1

end FiveGLean.TS33501
