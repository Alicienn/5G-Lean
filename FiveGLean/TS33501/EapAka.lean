/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Initiation

/-!
# TS 33.501 clause 6.1.3.1: authentication procedure for EAP-AKA'

The AUSF is the EAP server, the SEAF a pass-through, the ME and the USIM the
peer. The EAP-AKA' packet format and key schedule (RFC 4187, RFC 5448) and the
CK'/IK' derivation (Annex A.3, delegated to TS 33.402) are parameters, so the
model records the order of the steps and what each party learns.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- Derivations that live outside TS 33.501. -/
structure EapKeys where
  /-- CK' and IK' from CK, IK, the serving network name and SQN xor AK. -/
  ckik' : Octets → Octets → Octets → Octets → Octets × Octets
  /-- K_AUSF from CK' and IK' (EMSK of the EAP-AKA' key schedule). -/
  kausf : Octets → Octets → Octets

/-- The transformed authentication vector AV'. -/
structure AvPrime where
  rand : Octets
  autn : Octets
  xres : Octets
  ck' : Octets
  ik' : Octets
  deriving DecidableEq, Repr

/-- The AMF separation bit is set by the UDM/ARPF; CK and IK are replaced by CK'
and IK', and AV' is what the AUSF receives. -/
@[req "REQ-33501-6.1.3.1-001" "REQ-33501-6.1.3.1-002" "REQ-33501-6.1.3.1-003"]
def udmAvPrime (k : EapKeys) (rand autn res ck ik snn : Octets) : Option AvPrime :=
  if separationBit autn then
    let (c, i) := k.ckik' ck ik snn (sqnXorAk autn)
    some { rand, autn, xres := res, ck' := c, ik' := i }
  else none

theorem avPrime_separation_bit (k : EapKeys) (rand autn res ck ik snn : Octets) (av : AvPrime)
    (h : udmAvPrime k rand autn res ck ik snn = some av) : separationBit autn = true := by
  unfold udmAvPrime at h
  split at h
  · assumption
  · simp at h

/-- The parameters that the SEAF puts in every EAP Authentication Request. -/
structure SeafEapSession where
  ngKsi : Nat
  abba : Octets
  deriving DecidableEq, Repr

/-- The NAS Authentication Request carrying an EAP packet. -/
structure EapNas where
  ngKsi : Nat
  abba : Octets
  eap : Octets
  deriving DecidableEq, Repr

/-- The SEAF forwards EAP packets unchanged and adds ngKSI and ABBA to each. -/
@[req "REQ-33501-6.1.3.1-006" "REQ-33501-6.1.3.1-008" "REQ-33501-6.1.3.1-009" "REQ-33501-6.1.3.1-011"]
def seafForward (s : SeafEapSession) (eap : Octets) : EapNas :=
  { ngKsi := s.ngKsi, abba := s.abba, eap }

/-- ngKSI and ABBA are the same in every message of one exchange. -/
theorem ngKsi_abba_constant (s : SeafEapSession) (a b : Octets) :
    (seafForward s a).ngKsi = (seafForward s b).ngKsi ∧
      (seafForward s a).abba = (seafForward s b).abba := ⟨rfl, rfl⟩

/-- The SEAF sets the ABBA parameter of Annex A.7.1. -/
@[req "REQ-33501-6.1.3.1-010" "REQ-33501-6.1.3.1-027" "REQ-33501-6.1.3.2.0-012"]
def seafAbba : Octets := abbaInitial

/-- The USIM verifies freshness of AV' and returns RES, CK and IK to the ME; a
GPRS Kc it may also send is ignored by the ME (it is not part of the answer). The
ME derives CK' and IK' and answers with RES. -/
@[req "REQ-33501-6.1.3.1-012" "REQ-33501-6.1.3.1-013" "REQ-33501-6.1.3.1-015" "REQ-33501-6.1.3.1-007"]
def uePeer (k : EapKeys) (usim : Usim) (rand autn snn : Octets) :
    Except FailureCause (Octets × Octets) :=
  match usim rand autn with
  | .macFailure => .error .macFailure
  | .syncFailure a => .error (.syncFailure a)
  | .ok res ck ik =>
    let (c, i) := k.ckik' ck ik snn (sqnXorAk autn)
    .ok (res, k.kausf c i)

/-- What the AUSF returns to the SEAF after the challenge response. -/
inductive EapOutcome where
  | success (kseaf : Octets) (supi : Option Octets)
  | error
  deriving DecidableEq, Repr

/-- The AUSF compares XRES with RES; on success it derives K_SEAF from K_AUSF and
includes the SUPI when the request had carried a SUCI. -/
@[req "REQ-33501-6.1.3.1-019" "REQ-33501-6.1.3.1-023" "REQ-33501-6.1.3.1-024" "REQ-33501-6.1.3.1-028"]
def ausfEapVerify (k : EapKeys) (av : AvPrime) (snn supi : Octets) (fromSuci : Bool)
    (res : Octets) : EapOutcome :=
  if res == av.xres then
    .success (kseaf (k.kausf av.ck' av.ik') snn) (if fromSuci then some supi else none)
  else .error

theorem eap_success_iff (k : EapKeys) (av : AvPrime) (snn supi : Octets) (b : Bool)
    (res : Octets) : (∃ a s, ausfEapVerify k av snn supi b res = .success a s) ↔ res = av.xres := by
  unfold ausfEapVerify
  split <;> rename_i h <;> simp_all

/-- The SEAF turns an EAP outcome into the AMF context (Annex A.7). -/
@[req "REQ-33501-6.1.3.1-029"]
def seafEapHandOver (s : SeafEapSession) (knownSupi : Option Octets) :
    EapOutcome → Option AmfContext
  | .error => none
  | .success k su => seafHandOver s.ngKsi s.abba knownSupi (.success k su)

/-- An honest EAP-AKA' run ends with the UE and the AMF holding the same K_AMF. -/
theorem honest_eap_run (k : EapKeys) (usim : Usim) (rand autn res ck ik snn supi : Octets)
    (sess : SeafEapSession) (hu : usim rand autn = .ok res ck ik)
    (hb : separationBit autn = true) :
    ∃ av r kA, udmAvPrime k rand autn res ck ik snn = some av ∧
      uePeer k usim rand autn snn = .ok (r, kA) ∧
      seafEapHandOver sess none (ausfEapVerify k av snn supi true r) =
        some { ngKsi := sess.ngKsi, kamf := ueKamf (kseaf kA snn) supi sess.abba, supi } := by
  obtain ⟨c, i, e⟩ : ∃ c i, k.ckik' ck ik snn (sqnXorAk autn) = (c, i) := ⟨_, _, rfl⟩
  refine ⟨{ rand, autn, xres := res, ck' := c, ik' := i }, res, k.kausf c i, ?_, ?_, ?_⟩
  · simp [udmAvPrime, hb, e]
  · simp [uePeer, hu, e]
  · simp [ausfEapVerify, seafEapHandOver, seafHandOver, ueKamf]

end FiveGLean.TS33501
