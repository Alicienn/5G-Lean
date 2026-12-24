/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.EapAka
import FiveGLean.Crypto.Milenage
import FiveGLean.Crypto.Snow3G

/-!
# A concrete USIM for 5G AKA: Milenage, sequence number check and AUTS

TS 33.501 clause 6.1.3.2 leaves the USIM to TS 33.102: it verifies the MAC of AUTN, checks
the freshness of SQN and either returns RES, CK and IK, or an authentication failure with
cause MAC failure or synch failure carrying an AUTS. This module gives that behaviour with
the Milenage functions (TS 35.206) so that `ueAuthenticate` runs end to end.

The freshness rule is the simple one of TS 33.102 Annex C.1.1 (accept SQN if
`SQN_MS < SQN <= SQN_MS + delta`; written from knowledge, see `docs/FROM_MEMORY.md`).
AUTS is `(SQN_MS xor AK*) || MAC-S` with `MAC-S = f1* (K, SQN_MS, RAND, AMF = 0x0000)`
(TS 33.102 clause 6.3.3).
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Milenage

/-- Big-endian value of a byte string. -/
def octetsToNat (bs : Octets) : Nat := bs.foldl (fun a b => a * 256 + b.toNat) 0

/-- The USIM data that matters here: subscriber key, OPc and the highest accepted SQN. -/
structure MilenageUsim where
  k : Octets
  opc : Octets
  sqnMs : Nat

/-- A subscription as provisioned: the long-term key held by the ARPF and the USIM. -/
structure Subscription where
  arpfKey : Octets
  usim : MilenageUsim

/-- Provisioning stores the same long-term key K in the ARPF and in the USIM. -/
@[req "REQ-33501-6.2.2.2-001"]
def provisionSubscription (k opc : Octets) : Subscription :=
  { arpfKey := k, usim := { k, opc, sqnMs := 0 } }

/-- SQN of an AUTN: the first six octets xor the anonymity key. -/
def autnSqn (st : MilenageUsim) (rand autn : Octets) : Octets :=
  xorBytes (autn.take 6) (f5 st.k st.opc rand)

def autnAmf (autn : Octets) : Octets := (autn.drop 6).take 2

def autnMac (autn : Octets) : Octets := autn.drop 8

/-- The MAC of AUTN verifies (`XMAC-A = MAC-A`). -/
def macOk (st : MilenageUsim) (rand autn : Octets) : Bool :=
  f1 st.k st.opc rand (autnSqn st rand autn) (autnAmf autn) == autnMac autn

/-- The resynchronisation token: `SQN_MS xor AK*` then `MAC-S` (AMF is `0000`). -/
def autsOf (st : MilenageUsim) (rand : Octets) : Octets :=
  xorBytes (Kdf.natBE 6 st.sqnMs) (f5star st.k st.opc rand) ++
    f1star st.k st.opc rand (Kdf.natBE 6 st.sqnMs) [0, 0]

/-- The USIM: answer and new state. A malformed or forged AUTN gives a MAC failure, a
correct MAC with a stale or too large SQN gives a synch failure with AUTS and leaves the state
unchanged. -/
@[req "REQ-33501-6.1.3.1-012" "REQ-33501-6.1.3.2.0-014"]
def usimRun (delta : Nat) (st : MilenageUsim) (rand autn : Octets) : UsimAnswer × MilenageUsim :=
  if autn.length ≠ 16 then (.macFailure, st)
  else if !macOk st rand autn then (.macFailure, st)
  else
    let n := octetsToNat (autnSqn st rand autn)
    if st.sqnMs < n ∧ n ≤ st.sqnMs + delta then
      (.ok (f2 st.k st.opc rand) (f3 st.k st.opc rand) (f4 st.k st.opc rand),
        { st with sqnMs := n })
    else (.syncFailure (autsOf st rand), st)

/-- The state-free view used by `ueAuthenticate`. -/
def usimOf (delta : Nat) (st : MilenageUsim) : Usim := fun rand autn => (usimRun delta st rand autn).1

/-- A successful USIM run means: well-formed AUTN, verified MAC, and a fresh SQN that becomes
the new `SQN_MS`; the key material is unchanged. -/
theorem usimRun_ok (delta : Nat) (st : MilenageUsim) (rand autn res ck ik : Octets)
    (h : (usimRun delta st rand autn).1 = .ok res ck ik) :
    autn.length = 16 ∧ macOk st rand autn = true ∧ st.sqnMs < octetsToNat (autnSqn st rand autn) ∧
      (usimRun delta st rand autn).2.sqnMs = octetsToNat (autnSqn st rand autn) ∧
      (usimRun delta st rand autn).2.k = st.k ∧ (usimRun delta st rand autn).2.opc = st.opc := by
  by_cases h1 : autn.length = 16
  · by_cases h2 : macOk st rand autn = true
    · by_cases h3 : st.sqnMs < octetsToNat (autnSqn st rand autn) ∧
          octetsToNat (autnSqn st rand autn) ≤ st.sqnMs + delta
      · simp [usimRun, h1, h2, h3]
      · have c1 : ¬ (autn.length ≠ 16) := by simpa using h1
        have c2 : ¬ ((!macOk st rand autn) = true) := by simpa using h2
        unfold usimRun at h
        dsimp only at h
        rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right h3] at h
        simp at h
    · have c1 : ¬ (autn.length ≠ 16) := by simpa using h1
      have c2 : ((!macOk st rand autn) = true) := by simpa using h2
      unfold usimRun at h
      rw [ite_eq_right c1, ite_eq_left c2] at h
      simp at h
  · have c1 : autn.length ≠ 16 := h1
    unfold usimRun at h
    rw [ite_eq_left c1] at h
    simp at h

/-- A replayed AUTN is refused: once accepted, the same (RAND, AUTN) never gives RES again. -/
theorem usim_replay_refused (delta : Nat) (st : MilenageUsim) (rand autn res ck ik : Octets)
    (h : (usimRun delta st rand autn).1 = .ok res ck ik) :
    ∀ r c i, (usimRun delta (usimRun delta st rand autn).2 rand autn).1 ≠ .ok r c i := by
  intro r c i h'
  obtain ⟨_, _, h3, h4, hk, ho⟩ := usimRun_ok delta st rand autn res ck ik h
  obtain ⟨_, _, h3', _⟩ := usimRun_ok delta (usimRun delta st rand autn).2 rand autn r c i h'
  have e : autnSqn (usimRun delta st rand autn).2 rand autn = autnSqn st rand autn := by
    simp [autnSqn, hk, ho]
  rw [e, h4] at h3'
  exact Nat.lt_irrefl _ h3'

/-- Whatever the ME gets as RES* from a successful run, the USIM has verified the MAC and the
freshness of SQN: a forged or replayed AUTN never yields a RES* and a K_AUSF. -/
theorem ue_response_implies_fresh (delta : Nat) (st : MilenageUsim) (rand autn snn r kA kS : Octets)
    (h : ueAuthenticate (usimOf delta st) rand autn snn = .response r kA kS) :
    macOk st rand autn = true ∧ st.sqnMs < octetsToNat (autnSqn st rand autn) := by
  obtain ⟨res, ck, ik, hu, -, -⟩ := ue_keys (usimOf delta st) rand autn snn r kA kS h
  obtain ⟨_, h2, h3, _⟩ := usimRun_ok delta st rand autn res ck ik hu
  exact ⟨h2, h3⟩

/-- A wrong MAC is a MAC failure, whatever the SQN. -/
theorem forged_autn_mac_failure (delta : Nat) (st : MilenageUsim) (rand autn snn : Octets)
    (h : macOk st rand autn = false) :
    ueAuthenticate (usimOf delta st) rand autn snn = .failure .macFailure := by
  by_cases h1 : autn.length = 16
  · simp [ueAuthenticate, usimOf, usimRun, h1, h]
  · simp [ueAuthenticate, usimOf, usimRun, h1]

/-! ## The vector of the ARPF for the same key -/

/-- The values the ARPF computes from K for one vector. -/
structure ArpfQuintet where
  autn : Octets
  xres : Octets
  ck : Octets
  ik : Octets

/-- The ARPF builds `AUTN = (SQN xor AK) || AMF || MAC` and XRES, CK, IK from K. -/
def arpfAv (k opc rand sqn amf : Octets) : ArpfQuintet :=
  { autn := xorBytes sqn (f5 k opc rand) ++ amf ++ f1 k opc rand sqn amf
    xres := f2 k opc rand
    ck := f3 k opc rand
    ik := f4 k opc rand }

/-- The AMF field with its separation bit set to 1. -/
def setSeparationBit (amf : Octets) : Octets := (amf.headD 0 ||| 0x80) :: amf.drop 1

/-- A vector for EAP-AKA' or 5G AKA has an AUTN whose separation bit is 1. -/
theorem arpfAv_separation_bit (k opc rand sqn amf : Octets) (hs : sqn.length = 6)
    (h5 : (f5 k opc rand).length = 6) :
    separationBit (arpfAv k opc rand sqn (setSeparationBit amf)).autn = true := by
  have hx : (xorBytes sqn (f5 k opc rand)).length = 6 := by
    have := Snow3G.xorBytes_length sqn (f5 k opc rand)
    omega
  have hd : (arpfAv k opc rand sqn (setSeparationBit amf)).autn.drop 6 =
      setSeparationBit amf ++ f1 k opc rand sqn (setSeparationBit amf) := by
    simp only [arpfAv, List.append_assoc]
    exact List.drop_left' hx
  have hb : ∀ b : UInt8, (b ||| 0x80) &&& 0x80 != 0 := by
    intro b
    revert b
    decide
  unfold separationBit
  rw [hd]
  simpa [setSeparationBit] using hb (amf.headD 0)

/-- 5G AKA: the UDM/ARPF derives K_AUSF from the CK and IK it computes from K. -/
@[req "REQ-33501-6.2.2.1-006"]
def arpfHeAv (k opc rand sqn amf snn : Octets) : HeAv :=
  let v := arpfAv k opc rand sqn (setSeparationBit amf)
  udmHeAv rand v.autn v.xres v.ck v.ik snn

/-- EAP-AKA': the ARPF first generates a vector whose AMF has the separation bit set, then
derives CK' and IK' from the CK and IK it computes from K. -/
@[req "REQ-33501-6.1.3.1-001"]
def arpfAvPrime (k opc rand sqn amf snn : Octets) : Option AvPrime :=
  let v := arpfAv k opc rand sqn (setSeparationBit amf)
  udmAvPrime rand v.autn v.xres v.ck v.ik snn

/-- The ARPF derives from K: CK' and IK' for EAP-AKA', K_AUSF for 5G AKA. -/
@[req "REQ-33501-6.2.2.1-003"]
theorem arpf_derives_from_k (k opc rand sqn amf snn : Octets) (hs : sqn.length = 6)
    (h5 : (f5 k opc rand).length = 6) :
    let autn := (arpfAv k opc rand sqn (setSeparationBit amf)).autn
    (arpfHeAv k opc rand sqn amf snn).kausf =
        Kdf.kausf (f3 k opc rand) (f4 k opc rand) snn (sqnXorAk autn) ∧
      ∃ av, arpfAvPrime k opc rand sqn amf snn = some av ∧
        (av.ck', av.ik') = Kdf.ckIkPrime (f3 k opc rand) (f4 k opc rand) snn (sqnXorAk autn) := by
  have hb := arpfAv_separation_bit k opc rand sqn amf hs h5
  refine ⟨rfl, ?_⟩
  unfold arpfAvPrime udmAvPrime
  simp only [hb, ite_true]
  exact ⟨_, rfl, rfl⟩

/-- The USIM holds the same K as the ARPF: it accepts a fresh vector of the ARPF and
computes from K the CK, IK and RES the network expects, which it hands to the ME. -/
@[req "REQ-33501-6.2.2.2-002" "REQ-33501-6.1.3.2.0-015" "REQ-33501-6.1.3.1-013"]
theorem usim_accepts_arpfAv (delta : Nat) (st : MilenageUsim) (rand sqn amf : Octets)
    (hs : sqn.length = 6) (ha : amf.length = 2) (h5 : (f5 st.k st.opc rand).length = 6)
    (h1 : (f1 st.k st.opc rand sqn amf).length = 8)
    (hfresh : st.sqnMs < octetsToNat sqn ∧ octetsToNat sqn ≤ st.sqnMs + delta) :
    let v := arpfAv st.k st.opc rand sqn amf
    (usimRun delta st rand v.autn).1 = .ok v.xres v.ck v.ik := by
  have hx : (xorBytes sqn (f5 st.k st.opc rand)).length = 6 := by
    have := Snow3G.xorBytes_length sqn (f5 st.k st.opc rand)
    omega
  have hlen : (arpfAv st.k st.opc rand sqn amf).autn.length = 16 := by
    simp only [arpfAv, List.length_append]
    omega
  have htake : (arpfAv st.k st.opc rand sqn amf).autn.take 6 =
      xorBytes sqn (f5 st.k st.opc rand) := by
    simp only [arpfAv, List.append_assoc]
    exact List.take_left' hx
  have hsqn : autnSqn st rand (arpfAv st.k st.opc rand sqn amf).autn = sqn := by
    unfold autnSqn
    rw [htake]
    exact Snow3G.xorBytes_xorBytes _ _ (by omega)
  have hamf : autnAmf (arpfAv st.k st.opc rand sqn amf).autn = amf := by
    unfold autnAmf
    simp only [arpfAv, List.append_assoc]
    rw [List.drop_left' hx]
    exact List.take_left' ha
  have hmac : autnMac (arpfAv st.k st.opc rand sqn amf).autn = f1 st.k st.opc rand sqn amf := by
    unfold autnMac
    simp only [arpfAv]
    refine List.drop_left' ?_
    simp only [List.length_append]
    omega
  have hok : macOk st rand (arpfAv st.k st.opc rand sqn amf).autn = true := by
    simp [macOk, hsqn, hamf, hmac]
  change (usimRun delta st rand (arpfAv st.k st.opc rand sqn amf).autn).1 =
    .ok (f2 st.k st.opc rand) (f3 st.k st.opc rand) (f4 st.k st.opc rand)
  unfold usimRun
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by simp [hok]), ite_eq_left (by rw [hsqn]; exact hfresh)]

/-! ## Resynchronisation at the home network -/

/-- The UDM/ARPF verifies `MAC-S` and recovers `SQN_MS` from an AUTS (TS 33.102 clause 6.3.5). -/
def udmResync (k opc rand auts : Octets) : Option Octets :=
  let sqnMs := xorBytes (auts.take 6) (f5star k opc rand)
  if auts.length = 14 ∧ f1star k opc rand sqnMs [0, 0] = auts.drop 6 then some sqnMs else none

/-- A genuine AUTS lets the home network recover exactly the USIM's `SQN_MS`. -/
theorem udmResync_autsOf (st : MilenageUsim) (rand : Octets)
    (hl : (f5star st.k st.opc rand).length = 6)
    (hm : (f1star st.k st.opc rand (Kdf.natBE 6 st.sqnMs) [0, 0]).length = 8) :
    udmResync st.k st.opc rand (autsOf st rand) = some (Kdf.natBE 6 st.sqnMs) := by
  have hs : (Kdf.natBE 6 st.sqnMs).length = 6 := by simp [Kdf.natBE]
  have hx : (xorBytes (Kdf.natBE 6 st.sqnMs) (f5star st.k st.opc rand)).length = 6 := by
    have := Snow3G.xorBytes_length (Kdf.natBE 6 st.sqnMs) (f5star st.k st.opc rand)
    omega
  have e1 : (autsOf st rand).take 6 =
      xorBytes (Kdf.natBE 6 st.sqnMs) (f5star st.k st.opc rand) := by
    unfold autsOf
    exact List.take_left' hx
  have e2 : (autsOf st rand).drop 6 =
      f1star st.k st.opc rand (Kdf.natBE 6 st.sqnMs) [0, 0] := by
    unfold autsOf
    exact List.drop_left' hx
  have e3 : xorBytes (xorBytes (Kdf.natBE 6 st.sqnMs) (f5star st.k st.opc rand))
      (f5star st.k st.opc rand) = Kdf.natBE 6 st.sqnMs :=
    Snow3G.xorBytes_xorBytes _ _ (by omega)
  have hl14 : (autsOf st rand).length = 14 := by
    unfold autsOf
    rw [List.length_append]
    omega
  unfold udmResync
  rw [e1, e3, e2]
  simp [hl14]

end FiveGLean.TS33501
