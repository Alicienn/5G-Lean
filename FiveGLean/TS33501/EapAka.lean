/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Initiation

/-!
# TS 33.501 clause 6.1.3.1: authentication procedure for EAP-AKA'

The AUSF is the EAP server, the SEAF a pass-through, the ME and the USIM the
peer. The EAP-AKA' packet format and key schedule (RFC 4187, RFC 5448) are
parameters, so the model records the order of the steps and what each party
learns. CK' and IK' are derived as in Annex A.3.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- The derivation of the EAP-AKA' key schedule (RFC 5448), outside TS 33.501. -/
structure EapKeys where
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

/-- The UDM/ARPF computes CK' and IK' (Annex A.3) and replaces CK and IK by them; the result
AV' is only built from an AUTN whose AMF separation bit is set. -/
@[req "REQ-33501-6.1.3.1-002"]
def udmAvPrime (rand autn res ck ik snn : Octets) : Option AvPrime :=
  if separationBit autn then
    let (c, i) := ckIkPrime ck ik snn (sqnXorAk autn)
    some { rand, autn, xres := res, ck' := c, ik' := i }
  else none

theorem avPrime_separation_bit (rand autn res ck ik snn : Octets) (av : AvPrime)
    (h : udmAvPrime rand autn res ck ik snn = some av) : separationBit autn = true := by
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

/-- The parameters of an EAP exchange of the SEAF: the ngKSI and the ABBA of Annex A.7.1. -/
@[req "REQ-33501-6.1.3.1-010" "REQ-33501-6.1.3.1-027"]
def seafEapSession (ngKsi : Nat) : SeafEapSession := { ngKsi, abba := abbaInitial }

/-- The SEAF forwards EAP packets unchanged and adds ngKSI and ABBA to each. -/
@[req "REQ-33501-6.1.3.1-006" "REQ-33501-6.1.3.1-008" "REQ-33501-6.1.3.1-009" "REQ-33501-6.1.3.1-011"]
def seafForward (s : SeafEapSession) (eap : Octets) : EapNas :=
  { ngKsi := s.ngKsi, abba := s.abba, eap }

/-- The messages of the Nausf_UEAuthentication_Authenticate Response of EAP-AKA'. -/
inductive NausfResponse where
  | eapChallenge (eap : Octets)
  | eapNotification (eap : Octets)
  | eapSuccess (eap : Octets) (kseaf : Octets) (supi : Option Octets)
  | error
  deriving DecidableEq, Repr

/-- What the EAP-Request/AKA'-Challenge takes from AV': the RAND and the AUTN. -/
structure AkaPrimeChallenge where
  rand : Octets
  autn : Octets
  deriving DecidableEq, Repr

/-- The AUSF builds the EAP-Request/AKA'-Challenge with the RAND and AUTN of AV' and sends it
to the SEAF in the response. `encode` is the packet format of RFC 5448. -/
@[req "REQ-33501-6.1.3.1-005"]
def ausfEapStart (encode : AkaPrimeChallenge → Octets) (av : AvPrime) : NausfResponse :=
  .eapChallenge (encode ⟨av.rand, av.autn⟩)

/-- What the SEAF sends to the UE on a response of the AUSF: the EAP packet, unchanged, in a
NAS message with ngKSI and ABBA. -/
def seafOnNausfResponse (s : SeafEapSession) : NausfResponse → Option EapNas
  | .eapChallenge p | .eapNotification p | .eapSuccess p _ _ => some (seafForward s p)
  | .error => none

/-- The NAS Authentication Response that carries an EAP packet of the UE. -/
structure NasEapResponse where
  eap : Octets
  deriving DecidableEq, Repr

/-- The Nausf_UEAuthentication_Authenticate Request that carries it to the AUSF. -/
structure NausfEapRequest where
  eap : Octets
  deriving DecidableEq, Repr

/-- The SEAF puts the EAP packet of the UE, unchanged, in the request to the AUSF. -/
@[req "REQ-33501-6.1.3.1-018"]
def seafForwardUplink (m : NasEapResponse) : NausfEapRequest := { eap := m.eap }

/-- The notification messages pass the SEAF unchanged in both directions. -/
@[req "REQ-33501-6.1.3.1-022"]
theorem seaf_notifications_transparent (s : SeafEapSession) (request response : Octets) :
    seafOnNausfResponse s (.eapNotification request) =
        some { ngKsi := s.ngKsi, abba := s.abba, eap := request } ∧
      (seafForwardUplink ⟨response⟩).eap = response := ⟨rfl, rfl⟩

/-- The SEAF sends the EAP Success of the AUSF to the UE in a NAS message that also carries
ngKSI and ABBA. -/
@[req "REQ-33501-6.1.3.1-025" "REQ-33501-6.1.3.1-026"]
theorem seaf_success_to_ue (s : SeafEapSession) (p k : Octets) (supi : Option Octets) :
    seafOnNausfResponse s (.eapSuccess p k supi) =
      some { ngKsi := s.ngKsi, abba := s.abba, eap := p } := rfl

/-- ngKSI and ABBA are the same in every message of one exchange. -/
theorem ngKsi_abba_constant (s : SeafEapSession) (a b : Octets) :
    (seafForward s a).ngKsi = (seafForward s b).ngKsi ∧
      (seafForward s a).abba = (seafForward s b).abba := ⟨rfl, rfl⟩

/-- The SEAF sets the ABBA parameter of Annex A.7.1. -/
def seafAbba : Octets := abbaInitial

/-- The ME forwards RAND and AUTN to the USIM, derives CK' and IK' (Annex A.3) from its
CK and IK, and answers with RES. -/
@[req "REQ-33501-6.1.3.1-007" "REQ-33501-6.1.3.1-015"]
def uePeer (k : EapKeys) (usim : Usim) (rand autn snn : Octets) :
    Except FailureCause (Octets × Octets) :=
  match usim rand autn with
  | .macFailure => .error .macFailure
  | .syncFailure a => .error (.syncFailure a)
  | .ok res ck ik =>
    let (c, i) := ckIkPrime ck ik snn (sqnXorAk autn)
    .ok (res, k.kausf c i)

/-- What the AUSF returns to the SEAF after the challenge response. -/
inductive EapOutcome where
  | success (kseaf : Octets) (supi : Option Octets)
  | error
  deriving DecidableEq, Repr

/-- The AUSF compares XRES with RES; on success it derives K_SEAF from K_AUSF and
includes the SUPI when the identity received at initiation was a SUCI. -/
@[req "REQ-33501-6.1.3.1-019" "REQ-33501-6.1.3.1-024" "REQ-33501-6.2.2.1-005"]
def ausfEapVerify (k : EapKeys) (av : AvPrime) (snn supi : Octets) (received : SubscriberId)
    (res : Octets) : EapOutcome :=
  if res == av.xres then
    .success (kseaf (k.kausf av.ck' av.ik') snn)
      (match received with
        | .suci _ => some supi
        | .supi _ => none)
  else .error

theorem eap_success_iff (k : EapKeys) (av : AvPrime) (snn supi : Octets) (b : SubscriberId)
    (res : Octets) : (∃ a s, ausfEapVerify k av snn supi b res = .success a s) ↔ res = av.xres := by
  unfold ausfEapVerify
  split <;> rename_i h <;> simp_all

/-- The answer of the AUSF to the EAP-Response/AKA'-Challenge: an EAP Success packet with the
keys, or an error. -/
def ausfEapRespond (k : EapKeys) (av : AvPrime) (snn supi : Octets) (received : SubscriberId)
    (successPacket res : Octets) : NausfResponse :=
  match ausfEapVerify k av snn supi received res with
  | .success kseaf su => .eapSuccess successPacket kseaf su
  | .error => .error

/-- After a verified response the AUSF sends an EAP Success inside the Authenticate Response,
whether the authentication was initiated with a SUCI or a SUPI, and the SEAF forwards it
unchanged to the UE. -/
@[req "REQ-33501-6.1.3.1-023"]
theorem eap_success_reaches_ue (k : EapKeys) (av : AvPrime) (snn supi p : Octets)
    (received : SubscriberId) (s : SeafEapSession) :
    (∃ sent, ausfEapRespond k av snn supi received p av.xres =
        .eapSuccess p (kseaf (k.kausf av.ck' av.ik') snn) sent) ∧
      seafOnNausfResponse s (ausfEapRespond k av snn supi received p av.xres) =
        some { ngKsi := s.ngKsi, abba := s.abba, eap := p } := by
  cases received <;>
    simp [ausfEapRespond, ausfEapVerify, seafOnNausfResponse, seafForward]

/-- The AUSF generates the anchor key K_SEAF from the key material of the ARPF with both
methods: from the K_AUSF of the 5G HE AV with 5G AKA, and from the K_AUSF of CK' and IK' with
EAP-AKA'. -/
@[req "REQ-33501-6.2.2.1-010"]
theorem ausf_generates_anchor_key (he : HeAv) (k : EapKeys) (av : AvPrime)
    (snn supi identity : Octets) (fromSuci : Bool) (received : SubscriberId) :
    (ausfChallenge he snn supi fromSuci identity).2.kseaf = kseaf he.kausf snn ∧
      ∃ sent, ausfEapVerify k av snn supi received av.xres =
        .success (kseaf (k.kausf av.ck' av.ik') snn) sent := by
  refine ⟨rfl, ?_⟩
  cases received <;> simp [ausfEapVerify]

/-- The ME generates K_AUSF from the CK and IK of the USIM in the way of the method: directly
(Annex A.2) with 5G AKA, and through CK' and IK' (Annex A.3) with EAP-AKA'. -/
@[req "REQ-33501-6.2.2.2-004"]
theorem me_generates_kausf (k : EapKeys) (usim : Usim) (rand autn snn res ck ik : Octets)
    (hu : usim rand autn = .ok res ck ik) (hb : separationBit autn = true) :
    (∃ answer anchor, ueAuthenticate usim rand autn snn =
        .response answer (kausf ck ik snn (sqnXorAk autn)) anchor) ∧
      uePeer k usim rand autn snn =
        .ok (res, k.kausf (ckIkPrime ck ik snn (sqnXorAk autn)).1
          (ckIkPrime ck ik snn (sqnXorAk autn)).2) := by
  refine ⟨⟨_, _, ue_computes_keys usim rand autn snn res ck ik hu hb⟩, ?_⟩
  simp [uePeer, hu]

/-- The SEAF turns an EAP outcome into the AMF context (Annex A.7). -/
@[req "REQ-33501-6.1.3.1-029"]
def seafEapHandOver (s : SeafEapSession) (knownSupi : Option Octets) :
    EapOutcome → Option AmfContext
  | .error => none
  | .success k su => seafHandOver s.ngKsi s.abba knownSupi (.success k su)

/-- The key in the response that carries the EAP Success is the anchor key: it is the K_SEAF
from which the SEAF derives K_AMF. The SEAF has the SUPI from the response when the UE used a
SUCI, and otherwise already holds it. -/
@[req "REQ-33501-6.1.3.1-028"]
theorem received_key_is_anchor (k : EapKeys) (av : AvPrime) (snn supi p : Octets)
    (received : SubscriberId) (knownSupi : Option Octets) (s : SeafEapSession)
    (held : (∃ concealed, received = .suci concealed) ∨ knownSupi = some supi) :
    ∃ key, (∃ sent, ausfEapRespond k av snn supi received p av.xres = .eapSuccess p key sent) ∧
      seafEapHandOver s knownSupi (ausfEapVerify k av snn supi received av.xres) =
        some { ngKsi := s.ngKsi, kamf := ueKamf key supi s.abba, supi } := by
  refine ⟨kseaf (k.kausf av.ck' av.ik') snn, ?_, ?_⟩
  · cases received <;> simp [ausfEapRespond, ausfEapVerify]
  · rcases held with ⟨concealed, rfl⟩ | rfl
    · simp [ausfEapVerify, seafEapHandOver, seafHandOver, ueKamf]
    · cases received <;> simp [ausfEapVerify, seafEapHandOver, seafHandOver, ueKamf]

/-- An honest EAP-AKA' run ends with the UE and the AMF holding the same K_AMF. -/
theorem honest_eap_run (k : EapKeys) (usim : Usim) (rand autn res ck ik snn supi : Octets)
    (sess : SeafEapSession) (hu : usim rand autn = .ok res ck ik)
    (hb : separationBit autn = true) :
    ∃ av r kA, udmAvPrime rand autn res ck ik snn = some av ∧
      uePeer k usim rand autn snn = .ok (r, kA) ∧
      seafEapHandOver sess none (ausfEapVerify k av snn supi (.suci []) r) =
        some { ngKsi := sess.ngKsi, kamf := ueKamf (kseaf kA snn) supi sess.abba, supi } := by
  obtain ⟨c, i, e⟩ : ∃ c i, ckIkPrime ck ik snn (sqnXorAk autn) = (c, i) := ⟨_, _, rfl⟩
  refine ⟨{ rand, autn, xres := res, ck' := c, ik' := i }, res, k.kausf c i, ?_, ?_, ?_⟩
  · simp [udmAvPrime, hb, e]
  · simp [uePeer, hu, e]
  · simp [ausfEapVerify, seafEapHandOver, seafHandOver, ueKamf]

/-- The UE and the serving network run whichever method the home network selected, for a UE
registering with a SUCI: the UE's K_AMF and the context handed to the AMF. -/
def runAuthentication (m : AuthMethod) (k : EapKeys) (usim : Usim)
    (rand autn res ck ik snn supi : Octets) (sess : SeafEapSession) :
    Option (Octets × AmfContext) :=
  match m with
  | .fiveGAka =>
    let (se, pending) := ausfChallenge (udmHeAv rand autn res ck ik snn) snn supi true
    match ueAuthenticate usim se.rand se.autn snn with
    | .response r _ kS =>
      if seafCheck se r then
        (seafHandOver sess.ngKsi sess.abba none (ausfConfirm false pending r)).map
          fun c => (ueKamf kS supi sess.abba, c)
      else none
    | _ => none
  | .eapAkaPrime =>
    (udmAvPrime rand autn res ck ik snn).bind fun av =>
      match uePeer k usim rand autn snn with
      | .ok (r, kA) =>
        (seafEapHandOver sess none (ausfEapVerify k av snn supi (.suci []) r)).map
          fun c => (ueKamf (kseaf kA snn) supi sess.abba, c)
      | .error _ => none

/-- The UE and the serving network support both 5G AKA and EAP-AKA': when the USIM and the
ARPF agree, a run of either method ends with the same K_AMF on both sides. -/
@[req "REQ-33501-6.1.1.1-002"]
theorem both_methods_complete (m : AuthMethod) (k : EapKeys) (usim : Usim)
    (rand autn res ck ik snn supi : Octets) (sess : SeafEapSession)
    (hu : usim rand autn = .ok res ck ik) (hb : separationBit autn = true) :
    ∃ kUe ctx, runAuthentication m k usim rand autn res ck ik snn supi sess = some (kUe, ctx) ∧
      ctx.kamf = kUe := by
  cases m with
  | eapAkaPrime =>
    obtain ⟨av, r, kA, h1, h2, h3⟩ :=
      honest_eap_run k usim rand autn res ck ik snn supi sess hu hb
    exact ⟨_, _, by simp [runAuthentication, h1, h2, h3]; exact ⟨rfl, rfl⟩, rfl⟩
  | fiveGAka =>
    simp [runAuthentication, ausfChallenge, ausfAv, udmHeAv, ueAuthenticate, hu, hb,
      seafCheck, ausfConfirm, seafHandOver, ueKamf]
    exact ⟨_, _, ⟨rfl, rfl⟩, rfl⟩

/-- The ME generates K_SEAF from K_AUSF whichever method is used: in a 5G AKA run it holds it in
its answer, and after an EAP-AKA' run its K_AMF comes from the K_SEAF of its K_AUSF. -/
@[req "REQ-33501-6.2.2.2-011"]
theorem me_generates_kseaf (k : EapKeys) (usim : Usim) (rand autn res ck ik snn supi : Octets)
    (sess : SeafEapSession) (hu : usim rand autn = .ok res ck ik)
    (hb : separationBit autn = true) :
    (∃ answer, ueAuthenticate usim rand autn snn =
        .response answer (kausf ck ik snn (sqnXorAk autn))
          (kseaf (kausf ck ik snn (sqnXorAk autn)) snn)) ∧
      ∃ ctx, runAuthentication .eapAkaPrime k usim rand autn res ck ik snn supi sess =
        some (ueKamf (kseaf (k.kausf (ckIkPrime ck ik snn (sqnXorAk autn)).1
          (ckIkPrime ck ik snn (sqnXorAk autn)).2) snn) supi sess.abba, ctx) := by
  refine ⟨⟨_, ue_computes_keys usim rand autn snn res ck ik hu hb⟩, ?_⟩
  simp [runAuthentication, udmAvPrime, hb, uePeer, hu, ausfEapVerify, seafEapHandOver,
    seafHandOver]

/-- A successful primary authentication creates K_AUSF and K_SEAF with both methods, in the UE
and in the AUSF. -/
@[req "REQ-33501-6.2.3.3-001"]
theorem primary_authentication_creates_kausf_kseaf (k : EapKeys) (usim : Usim)
    (rand autn res ck ik snn supi identity : Octets) (fromSuci : Bool)
    (received : SubscriberId) (he : HeAv) (av : AvPrime) (sess : SeafEapSession)
    (hu : usim rand autn = .ok res ck ik) (hb : separationBit autn = true) :
    ((∃ answer, ueAuthenticate usim rand autn snn =
          .response answer (kausf ck ik snn (sqnXorAk autn))
            (kseaf (kausf ck ik snn (sqnXorAk autn)) snn)) ∧
      uePeer k usim rand autn snn =
        .ok (res, k.kausf (ckIkPrime ck ik snn (sqnXorAk autn)).1
          (ckIkPrime ck ik snn (sqnXorAk autn)).2) ∧
      ∃ ctx, runAuthentication .eapAkaPrime k usim rand autn res ck ik snn supi sess =
        some (ueKamf (kseaf (k.kausf (ckIkPrime ck ik snn (sqnXorAk autn)).1
          (ckIkPrime ck ik snn (sqnXorAk autn)).2) snn) supi sess.abba, ctx)) ∧
    ((ausfChallenge he snn supi fromSuci identity).2.kseaf = kseaf he.kausf snn ∧
      ∃ sent, ausfEapVerify k av snn supi received av.xres =
        .success (kseaf (k.kausf av.ck' av.ik') snn) sent) := by
  have generated := me_generates_kseaf k usim rand autn res ck ik snn supi sess hu hb
  exact ⟨⟨generated.1, (me_generates_kausf k usim rand autn snn res ck ik hu hb).2,
    generated.2⟩, ausf_generates_anchor_key he k av snn supi identity fromSuci received⟩

end FiveGLean.TS33501
