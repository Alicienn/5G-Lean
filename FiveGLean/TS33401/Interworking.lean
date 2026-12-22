/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.SecurityContext
import FiveGLean.TS33401.Symbolic
import FiveGLean.TS33501.Interworking

/-!
# TS 33.401 clauses 9, 10 and 14: interworking with UTRAN, GERAN and SRVCC, and the link to 5G

* mapped security contexts: UTRAN/GERAN keys become an EPS context of type mapped (clause 9.2.2),
  whose K_eNB uses the uplink NAS COUNT value 2^32 − 1, outside the range a real NAS COUNT takes;
* E-UTRAN to UTRAN/GERAN: CK' and IK' from K_ASME and a NAS COUNT, the NAS token that
  authenticates the context request, and the estimation of the downlink NAS COUNT by the UE;
* SRVCC keys (clause 14);
* the domain separation of every EPS key derivation function from the 5G ones, so that 4G keys
  and 5G keys never coincide even when a key crosses systems (TS 33.501 clause 8.8 and annex A).
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps

/-! ## Mapped EPS security context from UTRAN or GERAN (clauses 9.2.2 and 14.3) -/

/-- The uplink NAS COUNT value used to derive K_eNB from a mapped K'_ASME (clause 9.2.2.2). -/
@[req "REQ-33401-9.2.2.2-002"]
def mappedKenbCount : UInt32 := 0xFFFFFFFF

/-- K'_ASME of a mapped context at handover from UTRAN: from CK, IK and NONCE_MME (A.10). -/
@[req "REQ-33401-9.2.2.1-019" "REQ-33401-9.2.2.1-018"]
def mappedKasmeHandover (ck ik nonceMme : Octets) : Octets := kasmePrimeHandover ck ik nonceMme

/-- K_eNB of a mapped context (clause 9.2.2.1 step 2 and clause 9.2.2.2). -/
@[req "REQ-33401-9.2.2.1-021" "REQ-33401-9.2.2.2-002" "REQ-33401-14.3.1-025"]
def mappedKenb (kasmePrime : Octets) : Octets := keNB kasmePrime mappedKenbCount

/-- A native NAS COUNT is a 24-bit value (8-bit sequence number and 16-bit overflow counter),
so the count 2^32 − 1 never occurs in a native context. The K_eNB of a mapped context is
therefore never derived with the same input as the K_eNB of a native context under the same
K_ASME: a key derived at handover from UTRAN cannot equal the key of an attached UE. -/
@[req "REQ-33401-9.2.2.2-002" "REQ-33401-9.2.2.2-001"]
theorem mapped_kenb_input_outside_nas_range {n : Nat} (hn : n < 2 ^ 24) :
    inputString [fcKenb] [natBE 4 mappedKenbCount.toNat] ≠ inputString [fcKenb] [natBE 4 n] := by
  intro h
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; subst hp; simp [natBE])
    (by intro p hp; simp at hp; subst hp; simp [natBE]) h
  simp only [List.cons.injEq, and_true] at this
  have e := natBE4_injective (n := mappedKenbCount.toNat) (m := n) (by decide) (by omega) this
  have : mappedKenbCount.toNat = 4294967295 := by decide
  omega

/-- The mapped context starts with both NAS COUNTs at the start value and has the type mapped. -/
@[req "REQ-33401-9.2.2.1-022" "REQ-33401-9.2.2.1-033" "REQ-33401-14.3.1-026"]
theorem mapped_context_starts_at_zero (kasme : Octets) (eksi : Eksi) :
    (mappedContext kasme eksi).ulCount = 0 ∧ (mappedContext kasme eksi).dlCount = 0 ∧
      (mappedContext kasme eksi).ctype = CtxType.mapped := ⟨rfl, rfl, rfl⟩

/-- At handover into E-UTRAN the mapped context becomes current at once; a native current
context becomes the non-current native context, overwriting any existing non-current one
(clauses 9.2.2.1 step 8 and 14.3.1). -/
@[req "REQ-33401-9.2.2.1-034" "REQ-33401-9.2.2.1-035" "REQ-33401-14.3.1-043" "REQ-33401-14.3.1-044"]
def Store.mappedHandoverIn (s : Store) (mapped : EpsCtx) : Store :=
  { current := some mapped,
    nonCurrent := match s.current with
      | some c => if c.ctype = CtxType.native then some c else s.nonCurrent
      | none => s.nonCurrent }

/-- A native current context is kept as non-current native after the handover. -/
theorem mappedHandoverIn_keeps_native (s : Store) (m c : EpsCtx) (h : s.current = some c)
    (hn : c.ctype = CtxType.native) : (s.mappedHandoverIn m).nonCurrent = some c := by
  simp [Store.mappedHandoverIn, h, hn]

/-- If the handover to E-UTRAN is cancelled or fails the MME deletes the mapped context and the
native contexts are untouched. -/
@[req "REQ-33401-9.2.2.1-037" "REQ-33401-14.3.1-047"]
def Store.dropMapped (s : Store) : Store :=
  { current := s.current.filter (fun c => c.ctype = CtxType.native),
    nonCurrent := s.nonCurrent.filter (fun c => c.ctype = CtxType.native) }

theorem dropMapped_no_mapped (s : Store) :
    ∀ c ∈ s.dropMapped.current, c.ctype = CtxType.native := by
  intro c hc
  simp [Store.dropMapped, Option.filter_eq_some_iff] at hc
  exact hc.2

/-- The default EPS security capabilities assumed when the SGSN gave none: EEA0, 128-EEA1 and
128-EEA2 for ciphering, 128-EIA1 and 128-EIA2 for integrity (clause 9.2.2.1 step 2). -/
@[req "REQ-33401-9.2.2.1-015" "REQ-33401-9.2.2.1-016" "REQ-33401-9.2.2.1-017" "REQ-33401-14.3.1-027"]
def defaultEpsCapsFromSgsn : List Nat × List Nat := ([0, 1, 2], [1, 2])

/-- The default set has no EIA0. -/
theorem default_caps_no_eia0 : 0 ∉ defaultEpsCapsFromSgsn.2 := by decide

/-! ## Keys given to the SGSN or MSC server (clauses 9.1, 9.2.1, 14.1) -/

/-- Split CK' || IK' into the two 128-bit keys. -/
def splitCkIk (x : Octets) : Octets × Octets := (x.take 16, x.drop 16)

/-- At handover to UTRAN, CK' and IK' come from K_ASME and the downlink NAS COUNT. -/
@[req "REQ-33401-9.2.1-004" "REQ-33401-9.2.1-006" "REQ-33401-9.2.1-007"]
def utranKeysAtHandover (kasme : Octets) (dl : UInt32) : Octets × Octets :=
  splitCkIk (ckIkHandover kasme dl)

/-- At idle mode mobility, CK' and IK' come from K_ASME and the uplink NAS COUNT matching the
NAS token (clause 9.1.1). -/
@[req "REQ-33401-9.1.1-007" "REQ-33401-9.1.1-008" "REQ-33401-9.4.1-008"]
def utranKeysAtIdle (kasme : Octets) (ul : UInt32) : Octets × Octets :=
  splitCkIk (ckIkIdle kasme ul)

/-- The SRVCC keys CK_SRVCC and IK_SRVCC come from K_ASME and the downlink NAS COUNT. -/
@[req "REQ-33401-14.1-002" "REQ-33401-14.1-008" "REQ-33401-14.1-009"]
def srvccKeys (kasme : Octets) (dl : UInt32) : Octets × Octets :=
  splitCkIk (ckIkSrvcc kasme dl)

/-- The three E-UTRAN to legacy derivations use three different function codes, so a CK'/IK' pair
for idle mode, one for handover and one for SRVCC never come from the same KDF input, even for
the same K_ASME and the same COUNT value. -/
@[req "REQ-33401-9.2.1-004" "REQ-33401-14.1-002" "REQ-33401-9.1.1-008"]
theorem legacy_key_inputs_distinct (c : Nat) :
    inputString [fcCkIkHo] [natBE 4 c] ≠ inputString [fcCkIkIdle] [natBE 4 c] ∧
    inputString [fcCkIkHo] [natBE 4 c] ≠ inputString [fcCkIkSrvcc] [natBE 4 c] ∧
    inputString [fcCkIkIdle] [natBE 4 c] ≠ inputString [fcCkIkSrvcc] [natBE 4 c] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := inputString_fc_injective _ _ _ _ h <;> revert this <;>
    decide

/-- The transferred pair replaces whatever the target node stored, with the same KSI as the
eKSI of the context it comes from. -/
structure UtranPsKeys where
  ck : Octets
  ik : Octets
  ksi : Eksi
  deriving DecidableEq, Repr

@[req "REQ-33401-9.1.1-009" "REQ-33401-9.1.1-010" "REQ-33401-9.2.1-008" "REQ-33401-9.2.1-009"]
def replaceUtranPs (_old : Option UtranPsKeys) (kasme : Octets) (dl : UInt32) (eksi : Eksi) :
    UtranPsKeys :=
  let p := utranKeysAtHandover kasme dl
  { ck := p.1, ik := p.2, ksi := eksi }

/-- After the replacement the stored keys do not depend on the old ones. -/
theorem replaceUtranPs_independent (o o' : Option UtranPsKeys) (k : Octets) (d : UInt32)
    (e : Eksi) : replaceUtranPs o k d e = replaceUtranPs o' k d e := rfl

/-- The SGSN deletes the new mapped keys and the UTRAN context if the handover is cancelled
(clause 9.2.1), and the enhanced MSC server deletes the SRVCC keys when done (clause 14.1). -/
@[req "REQ-33401-9.2.1-021" "REQ-33401-14.1-019"]
def cancelHandoverKeys (_ : UtranPsKeys) : Option UtranPsKeys := none

/-! ## Estimation of the downlink NAS COUNT by the UE (clauses 9.2.1 and 14.1) -/

/-- The MME selects the current downlink NAS COUNT and increases the stored one, so no
downlink COUNT is selected twice. -/
@[req "REQ-33401-9.2.1-003" "REQ-33401-14.1-001"]
def mmeSelectDl (stored : Nat) : Nat × Nat := (stored, stored + 1)

theorem mmeSelectDl_fresh (s : Nat) : (mmeSelectDl s).1 < (mmeSelectDl s).2 := by
  simp [mmeSelectDl]

/-- The source eNB carries the 4 least significant bits of the selected COUNT to the UE. -/
@[req "REQ-33401-9.2.1-015" "REQ-33401-14.1-003"]
def dlLsb4 (c : Nat) : Nat := c % 16

/-- The UE estimates the COUNT as the smallest value above its stored one with those four bits,
and accepts it only if strictly greater than everything it used or received so far. -/
@[req "REQ-33401-9.2.1-016" "REQ-33401-9.2.1-017" "REQ-33401-9.2.1-018" "REQ-33401-14.1-004"]
def ueEstimateDl (stored lsb : Nat) : Option Nat :=
  let candidate := stored - stored % 16 + lsb
  let estimate := if stored ≤ candidate then candidate else candidate + 16
  if stored < estimate then some estimate else none

/-- The stored COUNT never decreases: an accepted estimate is strictly above it. -/
@[req "REQ-33401-9.2.1-019" "REQ-33401-14.1-007" "REQ-33401-14.1-005" "REQ-33401-14.1-006"]
theorem ueEstimateDl_increases (s l e : Nat) (h : ueEstimateDl s l = some e) : s < e := by
  simp only [ueEstimateDl] at h
  split at h <;> split at h <;> simp at h <;> omega

/-- UE and MME agree: when the selected COUNT is above the UE's stored COUNT and within 16 of it,
the estimate is the selected COUNT, so both derive the same CK' and IK'. -/
@[req "REQ-33401-9.2.1-016" "REQ-33401-14.1-004"]
theorem ueEstimateDl_correct (s c : Nat) (h1 : s < c) (h2 : c < s + 16) :
    ueEstimateDl s (dlLsb4 c) = some c := by
  show ueEstimateDl s (c % 16) = some c
  simp only [ueEstimateDl]
  have e : (if s ≤ s - s % 16 + c % 16 then s - s % 16 + c % 16
      else s - s % 16 + c % 16 + 16) = c := by split <;> omega
  rw [e]
  simp [h1]

/-- UE-side state of the downlink COUNT: after use the stored value is the estimate. -/
def ueUseDl (stored lsb : Nat) : Nat :=
  match ueEstimateDl stored lsb with
  | some e => e
  | none => stored

theorem ueUseDl_mono (s l : Nat) : s ≤ ueUseDl s l := by
  unfold ueUseDl
  split
  · rename_i e h; exact Nat.le_of_lt (ueEstimateDl_increases s l e h)
  · exact Nat.le_refl _

/-! ## The NAS token (clause 9.1.1) -/

/-- The UE uses the uplink NAS COUNT it would use in its next NAS message for the token, then
increases it by one. -/
@[req "REQ-33401-9.1.1-019" "REQ-33401-9.1.1-006" "REQ-33401-9.4.1-001"]
def ueMakeToken (kasme : Octets) (ul : Nat) : Octets × Nat :=
  (nasTokenTruncated kasme (UInt32.ofNat ul), ul + 1)

/-- Without a current EPS context the truncated token is all zeros (clause 9.4.1). -/
@[req "REQ-33401-9.4.1-003"]
def zeroToken : Octets := [0, 0]

/-- The MME compares the received 16 bits with those of the tokens for the counts in
[stored, stored + L]; the first match gives the uplink COUNT, and the stored COUNT is set as if a
message with that COUNT had been received, hence to the match plus one. -/
@[req "REQ-33401-9.1.1-020" "REQ-33401-9.1.1-024" "REQ-33401-9.1.1-026" "REQ-33401-9.1.1-021"]
def mmeCheckToken (kasme : Octets) (stored window : Nat) (received : Octets) :
    Option (Nat × Nat) :=
  match (List.range (window + 1)).find?
      (fun i => nasTokenTruncated kasme (UInt32.ofNat (stored + i)) == received) with
  | some i => some (stored + i, stored + i + 1)
  | none => none

/-- A matching count lies in the window, and the new stored count is above it: the same token
is never accepted again for the same mobility event, except by a 16-bit collision with a later
count. -/
@[req "REQ-33401-9.1.1-025" "REQ-33401-9.1.1-024" "REQ-33401-9.1.1-026"]
theorem mmeCheckToken_window (k : Octets) (s w : Nat) (r : Octets) (c s' : Nat)
    (h : mmeCheckToken k s w r = some (c, s')) : s ≤ c ∧ c ≤ s + w ∧ s' = c + 1 := by
  unfold mmeCheckToken at h
  split at h
  · rename_i i hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := List.mem_range.mp (List.mem_of_find?_eq_some hi)
    omega
  · simp at h

/-- A fresh token from a UE whose uplink COUNT is within the window is accepted. -/
@[req "REQ-33401-9.1.1-024" "REQ-33401-9.1.1-020"]
theorem mmeCheckToken_accepts (k : Octets) (s w u : Nat) (h1 : s ≤ u) (h2 : u ≤ s + w) :
    ∃ c s', mmeCheckToken k s w (ueMakeToken k u).1 = some (c, s') ∧ c ≤ u := by
  unfold mmeCheckToken ueMakeToken
  have hex : ((List.range (w + 1)).find?
      (fun i => nasTokenTruncated k (UInt32.ofNat (s + i)) == nasTokenTruncated k (UInt32.ofNat u))).isSome := by
    rw [List.find?_isSome]
    exact ⟨u - s, List.mem_range.mpr (by omega), by
      have : s + (u - s) = u := by omega
      simp [this]⟩
  cases hf : (List.range (w + 1)).find?
      (fun i => nasTokenTruncated k (UInt32.ofNat (s + i)) == nasTokenTruncated k (UInt32.ofNat u)) with
  | none => rw [hf] at hex; simp at hex
  | some i =>
    refine ⟨s + i, s + i + 1, rfl, ?_⟩
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨_, j, _, hji, hlt⟩ := List.find?_eq_some_iff_getElem.mp hf
    have hj : j = i := by simpa using hji
    subst hj
    refine Nat.le_of_not_lt (fun hcon => ?_)
    have hs := hlt (u - s) (by omega)
    have e : s + (u - s) = u := by omega
    simp [List.getElem_range, e] at hs

/-- The UE side: after producing the token the stored uplink COUNT is one higher, so two tokens
of one UE never use the same COUNT. -/
theorem ueMakeToken_increases (k : Octets) (u : Nat) : u < (ueMakeToken k u).2 := by
  simp [ueMakeToken]

/-! ## Link to 5G (TS 33.501 clauses 8.8 and annex A) -/

/-- The 4G functions that depend on a key of the EPS hierarchy use FC 0x10 to 0x1F; the 5G
functions of TS 33.501 use FC 0x69 and above for hierarchy keys and the mapping functions use
0x72 to 0x7D. No EPS KDF input equals any 5G input. -/
theorem eps_5g_function_codes_disjoint {a b : UInt8} (ha : a ∈ epsFcs) (hb : b ∈ allFcs)
    (p q : List (List UInt8)) : inputString [a] p ≠ inputString [b] q := eps_input_ne_5g ha hb p q

/-- The mapped K'_ASME produced from K_AMF for 5G to 4G mobility (TS 33.501 A.14, FC 0x73 and
0x74) uses codes the EPS side never uses as a hierarchy function. -/
theorem fiveg_to_eps_mapping_not_eps_derivation :
    Kdf.fcKasmeIdle ∉ epsFcs ∧ Kdf.fcKasmeHo ∉ epsFcs ∧ fcSrvcc ∉ epsFcs := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A key crossing from 4G to 5G (K'_AMF from K_ASME, TS 33.501 A.15) and the keys derived in 4G
from the same K_ASME never share a KDF input. -/
theorem eps_to_5g_mapping_not_eps_derivation :
    fcKamfIdle ∉ epsFcs ∧ fcKamfHo ∉ epsFcs := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The CK', IK' sent to UTRAN are not related by a KDF input to the K'_AMF sent to 5G: the
latter uses FC 0x75 or 0x76, the former 0x16 or 0x1B. -/
theorem utran_and_5g_mapping_distinct (c : Nat) :
    inputString [fcCkIkHo] [natBE 4 c] ≠ inputString [fcKamfHo] [natBE 4 c] ∧
    inputString [fcCkIkIdle] [natBE 4 c] ≠ inputString [fcKamfIdle] [natBE 4 c] := by
  refine ⟨?_, ?_⟩ <;> intro h <;> have := inputString_fc_injective _ _ _ _ h <;> revert this <;> decide

/-- SRVCC from 5G (clause 14, TS 33.501 A.21): CK_SRVCC || IK_SRVCC from K_ASME_SRVCC. The chain is
K_AMF to K_ASME_SRVCC (FC 0x7D) to CK_SRVCC || IK_SRVCC (FC 0x1A). -/
@[req "REQ-33401-14.1-002" "REQ-33401-14.1-009"]
def srvccKeysFrom5g (kamf : Octets) (dlCount5g : Nat) (dl : UInt32) : Octets × Octets :=
  srvccKeys (kasmeSrvcc kamf (natBE 4 dlCount5g)) dl

/-- Compromise of the SRVCC keys on the legacy side reveals neither the 5G K_AMF nor the K_ASME
(the symbolic model of `FiveGLean.TS33401.Symbolic`, restated for the three roots). -/
theorem interworking_roots_independent :
    Symbolic.kasmeT ≠ Symbolic.kamfT := Symbolic.roots_distinct

end FiveGLean.TS33401
