/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.UeAuth

/-!
# TS 29.509: FN-RG authentication (clause 5.2.2.2.4) and EAP-TLS (Annex B)

An FN-RG is already authenticated by the W-AGF: the AUSF only resolves the SUCI
at the UDM and performs no authentication. EAP-TLS (RFC 5216) is modelled as a
server parameter that produces the next request, success with its EMSK, or
failure.
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS33501
open FiveGLean.Crypto.Kdf

/-! ## FN-RG -/

/-- `RgAuthenticationInfo` (Table 6.1.6.2.9-1). -/
@[req "REQ-29509-6.1.6.2.9-001" "REQ-29509-6.1.6.2.9-002"]
structure RgAuthenticationInfo where
  suci : String
  /-- False (default): not authenticated by the W-AGF. -/
  authenticatedInd : Bool := false
  supportedFeatures : Option FiveGLean.TS29571.SupportedFeatures := none

/-- `RgAuthCtx` (Table 6.1.6.2.10-1); `authInd` true means authentication is not
required. -/
@[req "REQ-29509-6.1.6.2.10-002"]
structure RgAuthCtx where
  authResult : AuthResult
  supi : Option Octets := none
  authInd : Option Bool := none
  deriving DecidableEq, Repr

structure RgUdmData where
  supi : Octets
  authNotRequired : Bool

/-- `POST /rg-authentications`. The UDM gives the SUPI and that authentication
is not required; no challenge is ever sent. -/
@[req "REQ-29509-5.2.2.2.1-002" "REQ-29509-5.2.2.2.4-001" "REQ-29509-5.2.2.2.4-002" "REQ-29509-5.2.2.2.4-003"]
def rgAuthenticate (apiRoot : String) (ctxId : Nat) (i : RgAuthenticationInfo)
    (udm : Except UdmError RgUdmData) : Reply RgAuthCtx :=
  match udm with
  | .error e => fail e
  | .ok d =>
    if d.authNotRequired && i.authenticatedInd then
      .ok 201 (some (resourceUri apiRoot ueAuthApi ("/rg-authentications/" ++ toString ctxId)))
        { authResult := .success, supi := some d.supi, authInd := some true }
    else fail .rejected

/-- A successful FN-RG answer carries the SUPI and the `Location`. -/
@[req "REQ-29509-5.2.2.2.4-004" "REQ-29509-6.1.6.2.10-001" "REQ-29509-6.1.3.5.3.1-003"]
theorem rg_created (root : String) (n : Nat) (i : RgAuthenticationInfo)
    (udm : Except UdmError RgUdmData) (st : Nat) (l : Option String) (b : RgAuthCtx)
    (h : rgAuthenticate root n i udm = .ok st l b) :
    st = 201 ∧ l.isSome = true ∧ b.supi.isSome = true ∧ b.authInd = some true := by
  unfold rgAuthenticate at h
  split at h
  · simp [fail] at h
  · split at h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · simp [fail] at h

/-! ## EAP-TLS (Annex B) -/

/-- What the TLS server does with an EAP-Response. -/
inductive TlsStep where
  | request (packet : Octets) (state : Nat)
  | success (emsk : Octets)
  | failure

structure TlsEnv where
  apiRoot : String
  /-- EAP-Request/EAP-Type=EAP-TLS (TLS Start). -/
  start : Octets
  server : Nat → Octets → TlsStep
  eapSuccess : Octets
  eapFailure : Octets

/-- K_AUSF is the first 256 bits of the EMSK (TS 33.501 annex B). -/
def tlsKausf (emsk : Octets) : Octets := emsk.take 32

structure TlsCtx where
  snn : String
  supi : Octets
  fromSuci : Bool
  /-- `none` once the exchange has ended. -/
  state : Option Nat

def TlsEnv.link (env : TlsEnv) (id : Nat) : Link :=
  { rel := .eapSession,
    href := resourceUri env.apiRoot ueAuthApi
      ("/ue-authentications/" ++ toString id ++ "/eap-session") }

/-- `POST /ue-authentications` for EAP-TLS: the answer is 201 with the TLS Start
request and the `eap-session` link. -/
@[req "REQ-29509-B.2-001" "REQ-29509-B.2-002" "REQ-29509-B.2-003" "REQ-29509-B.2-004"]
def tlsStart (env : TlsEnv) (id : Nat) (snn : String) (udm : Except UdmError (Octets × Bool)) :
    Reply (UEAuthenticationCtx × TlsCtx) :=
  match udm with
  | .error e => fail e
  | .ok (supi, fromSuci) =>
    .ok 201 (some (resourceUri env.apiRoot ueAuthApi
        ("/ue-authentications/" ++ toString id ++ "/eap-session")))
      ({ authType := .eapTls, fiveGAuthData := .eap env.start, link := env.link id,
         servingNetworkName := some snn }, ⟨snn, supi, fromSuci, some 0⟩)

/-- The first answer carries the TLS Start packet and the link, and an
unauthorized serving network is answered with its cause. -/
@[req "REQ-29509-B.2-005" "REQ-29509-B.2-006" "REQ-29509-B.2-007" "REQ-29509-B.2-008"]
theorem tls_start_shape (env : TlsEnv) (id : Nat) (snn : String) (s : Octets × Bool) :
    (∃ l c, tlsStart env id snn (.ok s) = .ok 201 l c ∧ c.1.fiveGAuthData = .eap env.start ∧
        c.1.link.rel = .eapSession) ∧
      (tlsStart env id snn (.error .servingNetworkNotAuthorized)).status = 403 := by
  refine ⟨?_, rfl⟩
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- One EAP-TLS round (Annex B.2.1 of TS 33.501). Success returns EAP-Success,
K_SEAF and, after a SUCI, the SUPI. -/
@[req "REQ-29509-B.2-009" "REQ-29509-B.2-010" "REQ-29509-B.2-012" "REQ-29509-B.2-013"]
def tlsSession (env : TlsEnv) (id : Nat) (c : TlsCtx) (payload : Octets) :
    TlsCtx × Reply EapSession :=
  match c.state with
  | none => (c, contextNotFound)
  | some n =>
    match env.server n payload with
    | .request p n' =>
      ({ c with state := some n' },
        .ok 200 none { eapPayload := p, authResult := some .ongoing, link := some (env.link id) })
    | .success emsk =>
      ({ c with state := none },
        .ok 200 none { eapPayload := env.eapSuccess, authResult := some .success,
                       kSeaf := some (kseaf (tlsKausf emsk) (utf8 c.snn)),
                       supi := if c.fromSuci then some c.supi else none })
    | .failure =>
      ({ c with state := none },
        .ok 200 none { eapPayload := env.eapFailure, authResult := some .failure })

/-- K_SEAF is only sent with a successful EAP-TLS result, after which the session
is closed. -/
@[req "REQ-29509-B.2-015" "REQ-29509-B.2-016" "REQ-29509-B.2-017"]
theorem tls_keys_only_on_success (env : TlsEnv) (id : Nat) (c : TlsCtx) (p : Octets)
    (st : Nat) (l : Option String) (b : EapSession)
    (h : (tlsSession env id c p).2 = .ok st l b) (hk : b.kSeaf.isSome = true) :
    b.authResult = some .success ∧ (tlsSession env id c p).1.state = none := by
  unfold tlsSession at h ⊢
  cases hs : c.state with
  | none => simp [hs, contextNotFound] at h
  | some n =>
    simp only [hs] at h ⊢
    split <;> rename_i he <;> simp only [he] at h <;> injection h with _ _ hb <;> subst hb <;>
      simp at hk ⊢

/-- A failed round is answered in the Problem Details form with a cause of Table
6.1.7.3-1, or with EAP-Failure. -/
@[req "REQ-29509-B.2-011" "REQ-29509-B.2-014" "REQ-29509-B.2-018"]
theorem tls_errors_in_table (env : TlsEnv) (id : Nat) (c : TlsCtx) (p : Octets)
    (st : Nat) (cause : String) (h : (tlsSession env id c p).2 = .problem st cause) :
    causeOk ueAuthApi st cause = true := by
  unfold tlsSession at h
  cases hs : c.state with
  | none => simp [hs, contextNotFound] at h; obtain ⟨rfl, rfl⟩ := h; decide
  | some n =>
    simp only [hs] at h
    split at h <;> simp at h

end FiveGLean.TS29509
