/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.ServingNetwork

/-!
# TS 33.501 clause 6.1.3.2: the 5G AKA procedure

An executable model of the four parties: the UDM/ARPF builds the 5G HE AV, the
AUSF turns it into the 5G SE AV and keeps XRES*, the SEAF checks HRES*, the ME
computes RES* from what its USIM returns. The USIM (TS 33.102) is a parameter,
`Usim`: it maps (RAND, AUTN) to RES, CK and IK, or to a failure. The KDFs are
those of Annex A (`FiveGLean.Crypto.Kdf`), so every run can be evaluated.

`honest_run` shows that when the USIM and the home network agree, every check
succeeds and UE and serving network hold the same K_SEAF and K_AMF.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto FiveGLean.Crypto.Kdf

/-- Byte string. -/
abbrev Octets := List UInt8

/-- The authentication data vector of the UDM/ARPF. -/
structure HeAv where
  rand : Octets
  autn : Octets
  xresStar : Octets
  kausf : Octets
  deriving DecidableEq, Repr

/-- The vector the SEAF receives. -/
structure SeAv where
  rand : Octets
  autn : Octets
  hxresStar : Octets
  deriving DecidableEq, Repr

/-- `SQN xor AK`: the first six octets of AUTN (TS 33.102). -/
def sqnXorAk (autn : Octets) : Octets := autn.take 6

/-- The AMF "separation bit": the most significant bit of the first octet of the
AMF field, octets 7 and 8 of AUTN (TS 33.102; written from knowledge, see
`docs/FROM_MEMORY.md`). -/
def separationBit (autn : Octets) : Bool :=
  match autn.drop 6 with
  | b :: _ => b &&& 0x80 != 0
  | [] => false

/-- The UDM/ARPF builds the 5G HE AV: K_AUSF (Annex A.2), XRES* (Annex A.4). -/
@[req "REQ-33501-6.1.3.2.0-002" "REQ-33501-6.1.3.2.0-003"]
def udmHeAv (rand autn res ck ik snn : Octets) : HeAv :=
  { rand, autn,
    xresStar := resStar ck ik snn rand res,
    kausf := kausf ck ik snn (sqnXorAk autn) }

/-- The 5G AV of the AUSF: HXRES* replaces XRES*, K_SEAF replaces K_AUSF
(Annexes A.5 and A.6). -/
structure FiveGAv where
  se : SeAv
  kseaf : Octets
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-007"]
def ausfAv (he : HeAv) (snn : Octets) : FiveGAv :=
  { se := { rand := he.rand, autn := he.autn, hxresStar := hresStar he.rand he.xresStar },
    kseaf := kseaf he.kausf snn }

/-- What the AUSF keeps between the challenge and the confirmation. -/
structure AusfPending where
  xresStar : Octets
  kausf : Octets
  kseaf : Octets
  /-- The request carried a SUCI (otherwise a SUPI). -/
  fromSuci : Bool
  /-- The SUCI or SUPI exactly as received in the request. -/
  received : Octets
  supi : Octets
  expired : Bool := false
  deriving DecidableEq, Repr

/-- The AUSF keeps XRES* and returns only the SE AV to the SEAF: the 5G SE AV
has no field for K_SEAF. -/
@[req "REQ-33501-6.1.3.2.0-006" "REQ-33501-6.1.3.2.0-008"]
def ausfChallenge (he : HeAv) (snn supi : Octets) (fromSuci : Bool) (received : Octets := supi) :
    SeAv × AusfPending :=
  let av := ausfAv he snn
  (av.se, { xresStar := he.xresStar, kausf := he.kausf, kseaf := av.kseaf, fromSuci, received,
            supi })

/-- What is stored with XRES* is the identity of the request. -/
theorem ausfChallenge_stores_received (he : HeAv) (snn supi r : Octets) (b : Bool) :
    (ausfChallenge he snn supi b r).2.received = r ∧
      (ausfChallenge he snn supi b r).2.xresStar = he.xresStar := ⟨rfl, rfl⟩

/-- What the USIM answers to (RAND, AUTN). -/
inductive UsimAnswer where
  | ok (res ck ik : Octets)
  | macFailure
  | syncFailure (auts : Octets)
  deriving DecidableEq, Repr

abbrev Usim := Octets → Octets → UsimAnswer

/-- Cause of the NAS Authentication Failure message. -/
inductive FailureCause where
  | macFailure
  | syncFailure (auts : Octets)
  | non5gAuthenticationUnacceptable
  deriving DecidableEq, Repr

/-- What the UE sends back to an Authentication Request. -/
inductive UeAnswer where
  | response (resStar kausf kseaf : Octets)
  | failure (cause : FailureCause)
  deriving DecidableEq, Repr

/-- The ME forwards (RAND, AUTN) to the USIM, checks the separation bit, then
computes RES*, K_AUSF and K_SEAF. A USIM failure or a missing separation bit
produces an Authentication Failure with a cause. -/
@[req "REQ-33501-6.1.3.2.0-013" "REQ-33501-6.1.3.2.0-017" "REQ-33501-6.1.3.2.0-020" "REQ-33501-6.2.2.2-005"]
def ueAuthenticate (usim : Usim) (rand autn snn : Octets) : UeAnswer :=
  match usim rand autn with
  | .macFailure => .failure .macFailure
  | .syncFailure a => .failure (.syncFailure a)
  | .ok res ck ik =>
    if separationBit autn then
      let kAusf := kausf ck ik snn (sqnXorAk autn)
      .response (resStar ck ik snn rand res) kAusf (kseaf kAusf snn)
    else .failure .non5gAuthenticationUnacceptable

/-- The NAS message the UE sends back on an Authentication Request. -/
inductive UeNasMessage where
  | authenticationResponse (resStar : Octets)
  | authenticationFailure (cause : FailureCause)
  deriving DecidableEq, Repr

/-- The NAS message of an answer of the ME: the keys stay in the ME. -/
def UeAnswer.nas : UeAnswer → UeNasMessage
  | .response r _ _ => .authenticationResponse r
  | .failure c => .authenticationFailure c

/-- After a successful USIM run on an AUTN with the separation bit set, the UE returns the
RES* it computed in an Authentication Response. -/
@[req "REQ-33501-6.1.3.2.0-021"]
theorem ue_returns_res_star (usim : Usim) (rand autn snn res ck ik : Octets)
    (h : usim rand autn = .ok res ck ik) (hs : separationBit autn = true) :
    (ueAuthenticate usim rand autn snn).nas =
      .authenticationResponse (resStar ck ik snn rand res) := by
  simp [ueAuthenticate, h, hs, UeAnswer.nas]

/-- In 5G AKA the ME answers a failed check with an Authentication Failure whose cause tells
the reason: a wrong MAC, a stale sequence number or a clear separation bit. -/
@[req "REQ-33501-6.1.3.3.1-001"]
theorem me_reports_failure_cause (usim : Usim) (rand autn snn : Octets) :
    (usim rand autn = .macFailure →
      (ueAuthenticate usim rand autn snn).nas = .authenticationFailure .macFailure) ∧
    (∀ auts, usim rand autn = .syncFailure auts →
      (ueAuthenticate usim rand autn snn).nas = .authenticationFailure (.syncFailure auts)) ∧
    (∀ res ck ik, usim rand autn = .ok res ck ik → separationBit autn = false →
      (ueAuthenticate usim rand autn snn).nas =
        .authenticationFailure .non5gAuthenticationUnacceptable) := by
  refine ⟨fun h => ?_, fun auts h => ?_, fun res ck ik h hs => ?_⟩
  · simp [ueAuthenticate, h, UeAnswer.nas]
  · simp [ueAuthenticate, h, UeAnswer.nas]
  · simp [ueAuthenticate, h, hs, UeAnswer.nas]

/-- After a successful USIM run on an AUTN with the separation bit set, the ME computes K_AUSF
from CK and IK (Annex A.2) and K_SEAF from K_AUSF (Annex A.6). -/
@[req "REQ-33501-6.1.3.2.0-018" "REQ-33501-6.1.3.2.0-019" "REQ-33501-6.2.2.2-004" "REQ-33501-6.2.2.2-011"]
theorem ue_computes_keys (usim : Usim) (rand autn snn res ck ik : Octets)
    (hu : usim rand autn = .ok res ck ik) (hb : separationBit autn = true) :
    ueAuthenticate usim rand autn snn =
      .response (resStar ck ik snn rand res) (kausf ck ik snn (sqnXorAk autn))
        (kseaf (kausf ck ik snn (sqnXorAk autn)) snn) := by
  simp [ueAuthenticate, hu, hb]

/-- Whenever the ME answers, the keys are those of a successful USIM run. -/
theorem ue_keys (usim : Usim) (rand autn snn r kA kS : Octets)
    (h : ueAuthenticate usim rand autn snn = .response r kA kS) :
    ∃ res ck ik, usim rand autn = .ok res ck ik ∧ r = resStar ck ik snn rand res ∧
      kA = kausf ck ik snn (sqnXorAk autn) ∧ kS = kseaf kA snn := by
  unfold ueAuthenticate at h
  split at h <;> try simp at h
  rename_i res ck ik e
  split at h
  · simp only [UeAnswer.response.injEq] at h
    exact ⟨res, ck, ik, e, h.1.symm, h.2.1.symm, by rw [← h.2.2, h.2.1]⟩
  · simp at h

/-- A response is only sent when the separation bit is 1. -/
theorem ue_response_needs_separation_bit (usim : Usim) (rand autn snn r kA kS : Octets)
    (h : ueAuthenticate usim rand autn snn = .response r kA kS) : separationBit autn = true := by
  unfold ueAuthenticate at h
  split at h <;> try simp at h
  split at h
  · assumption
  · simp at h

/-- The SEAF compares HRES* (Annex A.5) with HXRES*. -/
@[req "REQ-33501-6.1.3.2.0-022" "REQ-33501-6.1.3.2.0-023" "REQ-33501-6.1.3.2.2-002" "REQ-33501-6.1.3.2.2-003"]
def seafCheck (av : SeAv) (resStar : Octets) : Bool := hresStar av.rand resStar == av.hxresStar

/-- The serving network that a UE authenticates to. -/
structure ServingNetwork where
  snId : String

/-- A 5G AKA challenge between a UE and the serving network it authenticates to: the AUSF
sends the authentication data to the SEAF of that network, and the SEAF and the UE each build
the serving network name from that network's SN Id. -/
@[req "REQ-33501-6.1.1.4.2-003" "REQ-33501-6.1.1.4.3-003"]
def challengeWith (network : ServingNetwork) (usim : Usim) (rand autn res ck ik supi : Octets) :
    SeAv × UeAnswer :=
  let atSeaf := utf8 (seafServingNetworkName network.snId)
  let se := (ausfChallenge (udmHeAv rand autn res ck ik atSeaf) atSeaf supi true).1
  (se, ueAuthenticate usim se.rand se.autn (utf8 (ueServingNetworkName network.snId)))

/-- The Nausf_UEAuthentication_Authenticate Request that confirms a 5G AKA
authentication. -/
structure NausfConfirmRequest where
  resStar : Octets
  deriving DecidableEq, Repr

/-- On an Authentication Response the SEAF compares with HXRES* (the first component) and puts
the RES* it received, unchanged, in the request to the AUSF, whatever the outcome of the
comparison (6.1.3.2.2). -/
@[req "REQ-33501-6.1.3.2.0-025"]
def seafOnResponse (av : SeAv) : UeNasMessage → Option (Bool × NausfConfirmRequest)
  | .authenticationResponse r => some (seafCheck av r, { resStar := r })
  | .authenticationFailure _ => none

/-- The identity the UE used in the initial NAS message. -/
inductive InitialIdentity where
  | suci
  | guti
  deriving DecidableEq, Repr

/-- What the serving network does when authentication fails. -/
inductive FailureAction where
  | authenticationReject
  | identificationProcedure
  deriving DecidableEq, Repr

/-- After a failed HRES* comparison or a missing AUSF answer: reject when a SUCI
was used, identify the UE when a 5G-GUTI was used. -/
def onSeafFailure : InitialIdentity → FailureAction
  | .suci => .authenticationReject
  | .guti => .identificationProcedure

/-- What the SEAF knows of the AUSF after sending RES*. -/
inductive AusfAnswer where
  | confirmed
  | notConfirmed
  | noResponse
  deriving DecidableEq, Repr

/-- What the SEAF does when an authentication does not succeed. -/
structure SeafFailure where
  action : FailureAction
  /-- An additional authentication attempt follows the Identification procedure. -/
  authenticateAgain : Bool
  deriving DecidableEq, Repr

/-- The serving network fails the authentication if its own check or the AUSF one fails, or if
no answer comes. After an answer of the AUSF it rejects a UE that used a SUCI and identifies
one that used a 5G-GUTI; without an answer it does either, as the SEAF chooses
(`whenSilent`). It may then authenticate an identified UE again (`again`). `none` means
success. -/
@[req "REQ-33501-6.1.3.2.2-005" "REQ-33501-6.1.3.2.2-006"]
def seafOutcome (seafOk : Bool) (ausf : AusfAnswer) (id : InitialIdentity)
    (whenSilent : FailureAction) (again : Bool) : Option SeafFailure :=
  if seafOk && ausf == .confirmed then none
  else
    let action := if ausf == .noResponse then whenSilent else onSeafFailure id
    some { action, authenticateAgain := again && action == .identificationProcedure }

/-- A RES* refused by either side never succeeds, and neither does a silent AUSF. -/
theorem seafOutcome_success_iff (b : Bool) (a : AusfAnswer) (id : InitialIdentity)
    (whenSilent : FailureAction) (again : Bool) :
    seafOutcome b a id whenSilent again = none ↔ b = true ∧ a = .confirmed := by
  unfold seafOutcome
  cases b <;> cases a <;> simp

/-- The AUSF's answer to the confirmation request. -/
inductive Confirmation where
  | success (kseaf : Octets) (supi : Option Octets)
  | failure
  deriving DecidableEq, Repr

/-- The AUSF may refuse an expired AV (`rejectExpired` is its policy), else it
compares RES* with XRES*; on success it releases K_SEAF, and the SUPI when the
request had carried a SUCI. -/
@[req "REQ-33501-6.1.3.2.0-026" "REQ-33501-6.1.3.2.0-027" "REQ-33501-6.1.3.2.0-028" "REQ-33501-6.1.3.2.0-029"]
def ausfConfirm (rejectExpired : Bool) (p : AusfPending) (res : Octets) : Confirmation :=
  if p.expired && rejectExpired then .failure
  else if res == p.xresStar then
    .success p.kseaf (if p.fromSuci then some p.supi else none)
  else .failure

/-- The answer of the AUSF tells the SEAF whether the authentication succeeded: success
exactly when the AV is usable and RES* equals XRES*. -/
theorem ausfConfirm_indication (b : Bool) (p : AusfPending) (res : Octets) :
    ausfConfirm b p res = .failure ↔ (p.expired && b) = true ∨ (res == p.xresStar) = false := by
  unfold ausfConfirm
  cases h1 : p.expired && b <;> cases h2 : res == p.xresStar <;> simp

/-- The Nausf_UEAuthentication_Authenticate Response: whether the authentication succeeded
from the home network point of view, and what a success releases. -/
structure AuthenticateResponse where
  authenticationSucceeded : Bool
  confirmation : Confirmation
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.3.2.0-031"]
def ausfAuthenticateResponse (rejectExpired : Bool) (p : AusfPending) (res : Octets) :
    AuthenticateResponse :=
  let c := ausfConfirm rejectExpired p res
  { authenticationSucceeded := match c with | .success .. => true | .failure => false,
    confirmation := c }

/-- K_SEAF leaves the AUSF only after a successful comparison. -/
@[req "REQ-33501-6.1.3.2.0-032"]
theorem kseaf_only_on_success (b : Bool) (p : AusfPending) (res k : Octets) (s : Option Octets)
    (h : ausfConfirm b p res = .success k s) : res = p.xresStar ∧ k = p.kseaf := by
  unfold ausfConfirm at h
  split at h
  · simp at h
  split at h
  · rename_i e
    simp only [Confirmation.success.injEq] at h
    exact ⟨by simpa using e, h.1.symm⟩
  · simp at h

/-- A pending authentication marked as started with a SUCI carries the SUPI back. -/
theorem supi_returned_for_suci (b : Bool) (p : AusfPending) (res k : Octets) (s : Option Octets)
    (hs : p.fromSuci = true) (h : ausfConfirm b p res = .success k s) : s = some p.supi := by
  unfold ausfConfirm at h
  split at h
  · simp at h
  split at h
  · simp only [Confirmation.success.injEq] at h; simpa using h.2.symm
  · simp at h

/-- With a SUCI, the SUPI is released only once the authentication is confirmed. -/
theorem supi_released_only_on_success (b : Bool) (p : AusfPending) (res k x : Octets)
    (h : ausfConfirm b p res = .success k (some x)) :
    res = p.xresStar ∧ p.fromSuci = true ∧ x = p.supi := by
  unfold ausfConfirm at h
  split at h
  · simp at h
  split at h
  · rename_i e
    simp only [Confirmation.success.injEq] at h
    obtain ⟨_, h2⟩ := h
    cases hs : p.fromSuci <;> simp [hs] at h2
    exact ⟨by simpa using e, rfl, h2.symm⟩
  · simp at h

/-- What the SEAF hands to the AMF: ngKSI and K_AMF, plus the SUPI. -/
structure AmfContext where
  ngKsi : Nat
  kamf : Octets
  supi : Octets
  deriving DecidableEq, Repr

/-- The SEAF derives K_AMF (Annex A.7) and hands it to the AMF together with
ngKSI. When the UE used a SUCI, nothing is handed over before the AUSF
answer with the SUPI. `knownSupi` is the SUPI the SEAF already holds (5G-GUTI
case). -/
@[req "REQ-33501-6.1.3.2.0-034" "REQ-33501-6.1.3.2.0-035" "REQ-33501-6.1.3.2.0-036"]
def seafHandOver (ngKsi : Nat) (abba : Octets) (knownSupi : Option Octets) :
    Confirmation → Option AmfContext
  | .failure => none
  | .success k s =>
    match s.or knownSupi with
    | none => none
    | some supi => some { ngKsi, kamf := kamf k supi abba, supi }

/-- As soon as the AUSF confirms the authentication and the SEAF has the SUPI, from the answer
or from the 5G-GUTI case, it derives K_AMF from K_SEAF and hands it to the AMF. -/
@[req "REQ-33501-6.2.2.1-013"]
theorem kamf_handed_over_on_success (ksi : Nat) (abba k supi : Octets)
    (knownSupi s : Option Octets) (h : s.or knownSupi = some supi) :
    seafHandOver ksi abba knownSupi (.success k s) =
      some { ngKsi := ksi, kamf := kamf k supi abba, supi } := by
  simp [seafHandOver, h]

/-- No context reaches the AMF after a failed authentication. -/
theorem no_context_on_failure (ksi : Nat) (abba : Octets) (s : Option Octets) :
    seafHandOver ksi abba s .failure = none := rfl

/-- Without any SUPI, no context reaches the AMF. -/
theorem no_context_without_supi (ksi : Nat) (abba k : Octets) :
    seafHandOver ksi abba none (.success k none) = none := rfl

/-- The serving network only serves a SUPI that the authentication and key agreement
authenticated: a context reaches the AMF only after a successful confirmation, and its K_AMF
is bound to the SUPI, so a UE with another SUPI does not share it. -/
@[req "REQ-33501-5.1.2-002"]
theorem context_needs_authenticated_supi (ksi : Nat) (abba : Octets)
    (knownSupi : Option Octets) (c : Confirmation) (ctx : AmfContext)
    (h : seafHandOver ksi abba knownSupi c = some ctx) :
    ∃ kseaf s, c = .success kseaf s ∧ ctx.kamf = kamf kseaf ctx.supi abba := by
  cases c with
  | failure => cases h
  | success k s =>
    refine ⟨k, s, rfl, ?_⟩
    unfold seafHandOver at h
    cases hs : s.or knownSupi with
    | none => simp [hs] at h
    | some supi =>
      simp only [hs, Option.some.injEq] at h
      rw [← h]

/-- With a SUCI the SEAF holds no SUPI of its own, so a context reaches the AMF only with the
SUPI and K_SEAF of the AUSF answer. -/
theorem suci_context_needs_ausf_supi (ksi : Nat) (abba : Octets) (c : Confirmation)
    (ctx : AmfContext) (h : seafHandOver ksi abba none c = some ctx) :
    ∃ kseaf, c = .success kseaf (some ctx.supi) := by
  cases c with
  | failure => cases h
  | success k s =>
    cases s with
    | none => cases h
    | some supi =>
      simp only [seafHandOver, Option.or_none, Option.some.injEq] at h
      exact ⟨k, by rw [← h]⟩

/-- The serving network provides a communication service to the UE only on a context of the
UE, which names its SUPI. -/
def provideCommunicationService {α : Type} (context : Option AmfContext) (service : α) :
    Option α :=
  context.map fun _ => service

/-- With a SUCI, ngKSI and K_AMF reach the AMF only after the AUSF answer with K_SEAF and the
SUPI, and a communication service is provided exactly when that answer has given the SUPI. -/
@[req "REQ-33501-6.1.3.2.0-039"]
theorem suci_waits_for_supi {α : Type} (ksi : Nat) (abba : Octets) (c : Confirmation)
    (service : α) :
    (∀ ctx, seafHandOver ksi abba none c = some ctx →
        ∃ kseaf, c = .success kseaf (some ctx.supi)) ∧
      (provideCommunicationService (seafHandOver ksi abba none c) service = some service ↔
        ∃ kseaf supi, c = .success kseaf (some supi)) := by
  refine ⟨fun ctx h => suci_context_needs_ausf_supi ksi abba c ctx h, ?_⟩
  cases c with
  | failure => simp [provideCommunicationService, seafHandOver]
  | success k s => cases s <;> simp [provideCommunicationService, seafHandOver]

/-- The UE derives its K_AMF from its own K_SEAF (Annex A.7). -/
@[req "REQ-33501-6.1.3.1-030" "REQ-33501-6.2.2.2-014"]
def ueKamf (kseafUe supi abba : Octets) : Octets := kamf kseafUe supi abba

/-- A run in which the USIM and the UDM/ARPF agree succeeds at every step, and
the UE and the AMF end with the same K_AMF. -/
theorem honest_run (usim : Usim) (rand autn res ck ik snn supi abba : Octets) (ksi : Nat)
    (fromSuci reject : Bool) (hu : usim rand autn = .ok res ck ik)
    (hb : separationBit autn = true) :
    let he := udmHeAv rand autn res ck ik snn
    let (se, pending) := ausfChallenge he snn supi fromSuci
    ∃ r kA kS, ueAuthenticate usim se.rand se.autn snn = .response r kA kS ∧
      seafCheck se r = true ∧
      seafHandOver ksi abba (if fromSuci then none else some supi)
          (ausfConfirm reject pending r) =
        some { ngKsi := ksi, kamf := ueKamf kS supi abba, supi } := by
  refine ⟨resStar ck ik snn rand res, kausf ck ik snn (sqnXorAk autn),
    kseaf (kausf ck ik snn (sqnXorAk autn)) snn, ?_, ?_, ?_⟩
  · simp [ausfAv, udmHeAv, ueAuthenticate, hu, hb]
  · simp [seafCheck, ausfAv, udmHeAv]
  · cases fromSuci <;>
      simp [ausfAv, udmHeAv, ausfConfirm, seafHandOver, ueKamf]

/-- The UE considers the authentication successful when it receives a valid NAS
Security Mode Command; only then does the new K_AUSF become the latest one. -/
structure UeKausf where
  latest : Option Octets := none
  pending : Option Octets := none
  deriving DecidableEq, Repr

def UeKausf.onSecurityModeCommand (valid : Bool) (s : UeKausf) : UeKausf :=
  match valid, s.pending with
  | true, some k => { latest := some k, pending := none }
  | _, _ => s

/-- Without a valid Security Mode Command the latest K_AUSF is unchanged. -/
theorem UeKausf.latest_kept (s : UeKausf) :
    (s.onSecurityModeCommand false).latest = s.latest := by
  cases h : s.pending <;> simp [UeKausf.onSecurityModeCommand]

/-- After a successful authentication the AMF starts the NAS security mode
control procedure. -/
def amfStartsSmc (c : Option AmfContext) : Bool := c.isSome

/-- The AMF starts NAS security mode control exactly after a successful authentication with a
known SUPI. -/
theorem smc_iff_authenticated (ksi : Nat) (abba : Octets) (known : Option Octets)
    (c : Confirmation) :
    amfStartsSmc (seafHandOver ksi abba known c) = true ↔
      ∃ kseaf s, c = .success kseaf s ∧ (s.or known).isSome = true := by
  have key : ∀ k s, amfStartsSmc (seafHandOver ksi abba known (.success k s)) =
      (s.or known).isSome := by
    intro k s
    cases h : s.or known <;> simp [amfStartsSmc, seafHandOver, h]
  cases c with
  | failure => simp [amfStartsSmc, seafHandOver]
  | success k s =>
    rw [key]
    constructor
    · exact fun h => ⟨k, s, rfl, h⟩
    · rintro ⟨k', s', e, h⟩
      cases e
      exact h

end FiveGLean.TS33501
