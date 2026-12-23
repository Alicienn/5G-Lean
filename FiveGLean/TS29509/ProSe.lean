/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.UeAuth

/-!
# TS 29.509: ProSe authentication (clauses 5.2.2.4 and 6.1.3.6 to 6.1.3.7)

The 5G ProSe Remote UE (or End UE) is authenticated through its relay. A request
with a SUCI starts an EAP-AKA' exchange with the UDM's data; a request with a
CP-PRUK ID is answered at once from the PAnF. The keys (KNR_ProSe, CP-PRUK)
are derived outside TS 29.509 and are parameters here.
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS33501

/-- `ProSeAuthenticationInfo` (Table 6.1.6.2.12-1): a SUCI or a CP-PRUK ID. -/
@[req "REQ-29509-6.1.6.2.12-001" "REQ-29509-6.1.6.2.12-002" "REQ-29509-6.1.6.2.12-003" "REQ-29509-6.1.6.2.12-004"]
structure ProSeAuthenticationInfo where
  supiOrSuci : Option String := none
  fiveGPrukId : Option String := none
  relayServiceCode : Nat
  nonce1 : Octets
  servingNetworkName : String
  supportedFeatures : Option FiveGLean.TS29571.SupportedFeatures := none

/-- The content has the relay service code and nonce, and exactly one identity: a
SUCI from the UE, else the CP-PRUK ID it holds. -/
@[req "REQ-29509-5.2.2.4.1-004" "REQ-29509-6.1.6.2.12-005" "REQ-29509-A.2-001"]
def proSeInfoOk (consumerHasFeatures : Bool) (i : ProSeAuthenticationInfo) : Bool :=
  (i.supiOrSuci.isSome != i.fiveGPrukId.isSome) && !i.nonce1.isEmpty &&
    requestFeaturesOk ueAuthApi "ProSeAuthentication" i.supportedFeatures consumerHasFeatures

/-- The result of a CP-PRUK ID request (Table 6.1.6.2.16-1) and of an accepted
EAP exchange: KNR_ProSe and Nonce_2. -/
@[req "REQ-29509-6.1.6.2.16-001" "REQ-29509-6.1.6.2.16-002" "REQ-29509-6.1.6.2.16-003"]
structure ProSeAuthenticationResult where
  knrProSe : Octets
  nonce2 : Octets
  supportedFeatures : Option FiveGLean.TS29571.SupportedFeatures := none
  deriving DecidableEq, Repr

/-- `ProSeAuthenticationCtx` (Table 6.1.6.2.13-1): one `prose-auth` link. -/
@[req "REQ-29509-6.1.6.2.13-001" "REQ-29509-6.1.6.2.13-002"]
structure ProSeAuthenticationCtx where
  authType : AuthType
  link : Link
  proSeAuthData : Octets
  /-- Present when a feature of clause 6.1.9 is supported (`featuresAttribute`). -/
  supportedFeatures : Option String := none

/-- `ProSeEapSession` (Table 6.1.6.2.14-1). -/
@[req "REQ-29509-6.1.6.2.14-008"]
structure ProSeEapSession where
  eapPayload : Octets
  knrProSe : Option Octets := none
  link : Option Link := none
  authResult : Option AuthResult := none
  nonce2 : Option Octets := none
  fiveGPrukId : Option String := none
  /-- Present when a feature of clause 6.1.9 is supported (`featuresAttribute`). -/
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- One `prose-authentications/{authCtxId}` resource. -/
structure ProSeCtx where
  id : Nat
  supiOrSuci : String
  snn : String
  state : Pending

structure ProSeAusf where
  next : Nat := 0
  ctxs : List ProSeCtx := []

def ProSeAusf.find (s : ProSeAusf) (id : Nat) : Option ProSeCtx := s.ctxs.find? (·.id == id)

/-- At most one `prose-auth` sub-resource per UE: an older one is dropped. -/
@[req "REQ-29509-5.2.2.4.1-007"]
def ProSeAusf.add (s : ProSeAusf) (ue snn : String) (p : Pending) : ProSeAusf × Nat :=
  ({ next := s.next + 1,
     ctxs := ⟨s.next, ue, snn, p⟩ :: s.ctxs.filter (fun c => c.supiOrSuci != ue) }, s.next)

theorem ProSeAusf.add_unique (s : ProSeAusf) (ue snn : String) (p : Pending) :
    ((s.add ue snn p).1.ctxs.filter (fun c => c.supiOrSuci == ue)).map (·.id) = [(s.add ue snn p).2] := by
  have : (s.ctxs.filter (fun c => c.supiOrSuci != ue)).filter (fun c => c.supiOrSuci == ue) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    simpa using (List.mem_filter.1 hc).2
  simp [ProSeAusf.add, this]

/-- Data from the UDM (EAP-AKA' vector and SUPI) or from the PAnF (CP-PRUK). -/
structure ProSeEnv where
  base : Env
  /-- KNR_ProSe from the key material, the relay service code and both nonces. -/
  knr : Octets → Nat → Octets → Octets → Octets
  /-- CP-PRUK ID assigned after a successful EAP authentication. -/
  prukIdOf : Octets → String
  nonce2 : Octets

def ProSeEnv.link (env : ProSeEnv) (id : Nat) : Link :=
  { rel := .proseAuth,
    href := resourceUri env.base.apiRoot ueAuthApi
      ("/prose-authentications/" ++ toString id ++ "/prose-auth") }

/-- What the UDM (SUCI) or PAnF (CP-PRUK ID) answered. -/
inductive ProSeSource where
  | udm (answer : Except UdmError UdmData)
  | panf (cpPruk : Except UdmError Octets)

/-- The SUCI is resolved by the UDM, the CP-PRUK ID by the PAnF. -/
@[req "REQ-29509-5.2.2.4.1-001"]
def sourceOk (i : ProSeAuthenticationInfo) : ProSeSource → Bool
  | .udm _ => i.supiOrSuci.isSome
  | .panf _ => i.fiveGPrukId.isSome

inductive ProSeBody where
  | ctx (c : ProSeAuthenticationCtx)
  | result (r : ProSeAuthenticationResult)

/-- `POST /prose-authentications`: a SUCI request creates the resource and
returns 201 with the EAP-Request/AKA'-Challenge; a CP-PRUK ID request returns
200 with KNR_ProSe and Nonce_2. A 5G AKA vector is not acceptable for ProSe. -/
@[req "REQ-29509-5.2.2.4.1-003" "REQ-29509-5.2.2.4.1-005" "REQ-29509-5.2.2.4.1-010" "REQ-29509-5.2.2.4.1-011"]
def proSeAuthenticate (env : ProSeEnv) (i : ProSeAuthenticationInfo) (src : ProSeSource)
    (s : ProSeAusf) : ProSeAusf × Reply ProSeBody :=
  match src with
  | .udm (.ok d) =>
    match d.vector with
    | .eap av =>
      let (s', id) := s.add (i.supiOrSuci.getD "") i.servingNetworkName
        (.eap av d.supi true d.notify)
      (s', .ok 201 (some (resourceUri env.base.apiRoot ueAuthApi
          ("/prose-authentications/" ++ toString id)))
        (.ctx { authType := .eapAkaPrime, link := env.link id,
                proSeAuthData := env.base.eapChallenge av }))
    | .aka _ => (s, fail .rejected)
  | .udm (.error e) => (s, fail e)
  | .panf (.ok cp) =>
    (s, .ok 200 none (.result
      { knrProSe := env.knr cp i.relayServiceCode i.nonce1 env.nonce2, nonce2 := env.nonce2 }))
  | .panf (.error e) => (s, fail e)

/-- A created ProSe resource carries the link and the challenge. -/
@[req "REQ-29509-5.2.2.4.1-006" "REQ-29509-5.2.2.4.1-008" "REQ-29509-5.2.2.4.1-009"]
theorem proSe_created (env : ProSeEnv) (i : ProSeAuthenticationInfo) (d : UdmData) (av : AvPrime)
    (hv : d.vector = .eap av) (s : ProSeAusf) :
    ∃ loc c, (proSeAuthenticate env i (.udm (.ok d)) s).2 = .ok 201 (some loc) (.ctx c) ∧
      c.link.rel = .proseAuth ∧ c.proSeAuthData = env.base.eapChallenge av := by
  unfold proSeAuthenticate
  simp only [hv]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- `POST .../prose-auth`: as the EAP session of clause 5.2.2.2.3, with KNR_ProSe,
Nonce_2 and CP-PRUK ID on success. -/
@[req "REQ-29509-5.2.2.4.1-015" "REQ-29509-5.2.2.4.1-019" "REQ-29509-5.2.2.4.1-020" "REQ-29509-5.2.2.4.1-021"]
def proSeEapSession (env : ProSeEnv) (i : ProSeAuthenticationInfo) (id : Nat) (r : EapRequest)
    (s : ProSeAusf) : ProSeAusf × Reply ProSeEapSession × List UdmRequest :=
  match s.find id with
  | some c =>
    let update (p : Pending) : ProSeAusf :=
      { s with ctxs := s.ctxs.map fun d => if d.id == id then { d with state := p } else d }
    let failed (supi : Octets) :=
      (update (.done supi false),
        Reply.ok 200 none
          ({ eapPayload := env.base.eapFailure, authResult := some .failure } : ProSeEapSession),
        [UdmRequest.resultConfirmation supi false])
    let succeeded (av : AvPrime) (supi : Octets) :=
      let kausf := env.base.keys.kausf av.ck' av.ik'
      (update (.done supi true),
        Reply.ok 200 none
          ({ eapPayload := env.base.eapSuccess, authResult := some .success,
             knrProSe := some (env.knr kausf i.relayServiceCode i.nonce1 env.nonce2),
             nonce2 := some env.nonce2,
             fiveGPrukId := some (env.prukIdOf kausf) } : ProSeEapSession),
        [UdmRequest.resultConfirmation supi true])
    match c.state with
    | .eap av supi _ notify =>
      if r.isNotificationResponse then failed supi
      else match r.payload.bind env.base.eapRes with
        | some res =>
          if res == av.xres then
            if notify then
              (update (.eapNotify av supi true),
                .ok 200 none { eapPayload := env.base.eapNotification, link := some (env.link id),
                               authResult := some .ongoing }, [])
            else succeeded av supi
          else failed supi
        | none => failed supi
    | .eapNotify av supi _ =>
      if r.isNotificationResponse then succeeded av supi else failed supi
    | _ => (s, contextNotFound, [])
  | none => (s, contextNotFound, [])

/-- While the exchange is open the body carries the EAP packet and the link; at
its end success or failure, with KNR_ProSe on success, after which only the
removal of the result remains.
KNR_ProSe, Nonce_2 and CP-PRUK ID appear exactly on success, the link only
while the exchange continues, and failure reports AUTHENTICATION_FAILURE. -/
@[req "REQ-29509-6.1.3.7.3.1-003" "REQ-29509-6.1.3.7.3.1-004" "REQ-29509-6.1.3.7.1-001"]
def proSeBodyOk (b : ProSeEapSession) : Bool :=
  match b.authResult with
  | some .success => b.knrProSe.isSome && b.nonce2.isSome && b.fiveGPrukId.isSome && b.link.isNone
  | some .failure => b.knrProSe.isNone && b.nonce2.isNone && b.fiveGPrukId.isNone && b.link.isNone
  | some .ongoing => b.link.isSome && b.knrProSe.isNone && b.nonce2.isNone && b.fiveGPrukId.isNone
  | none => false

@[req "REQ-29509-5.2.2.4.1-022" "REQ-29509-6.1.6.2.14-001" "REQ-29509-6.1.6.2.14-002" "REQ-29509-6.1.6.2.14-005"]
theorem proSeEapSession_body_ok (env : ProSeEnv) (i : ProSeAuthenticationInfo) (id : Nat)
    (r : EapRequest) (s : ProSeAusf) (st : Nat) (l : Option String) (b : ProSeEapSession)
    (h : (proSeEapSession env i id r s).2.1 = .ok st l b) : proSeBodyOk b = true := by
  unfold proSeEapSession at h
  dsimp only at h
  repeat' split at h
  all_goals simp [contextNotFound] at h
  all_goals obtain ⟨_, _, rfl⟩ := h
  all_goals simp [proSeBodyOk]

/-- The authentication result and the CP-PRUK ID are present when no EAP packet
was provided by the UE: the CP-PRUK ID case, answered from the PAnF. -/
@[req "REQ-29509-6.1.6.2.14-003" "REQ-29509-6.1.6.2.14-004" "REQ-29509-6.1.6.2.14-006" "REQ-29509-6.1.6.2.14-007"]
def proSeNoPacketOk (packetFromUe : Bool) (b : ProSeEapSession) : Bool :=
  packetFromUe ||
    (b.authResult.isSome && (b.authResult != some .success || (b.fiveGPrukId.isSome && b.nonce2.isSome)))

@[req "REQ-29509-6.1.6.2.14-008"]
def proSeFeaturesOk (consumerHasFeatures : Bool) (sf : Option FiveGLean.TS29571.SupportedFeatures) : Bool :=
  requestFeaturesOk ueAuthApi "ProSeEapSession" sf consumerHasFeatures

/-- `DELETE .../prose-auth`: drop the resource and ask the UDM to delete the
result. -/
@[req "REQ-29509-5.2.2.4.2-001" "REQ-29509-5.2.2.4.2-002" "REQ-29509-5.2.2.4.2-003" "REQ-29509-5.2.2.4.2-004"]
def deleteProSeResult (id : Nat) (s : ProSeAusf) : ProSeAusf × Reply Unit × List UdmRequest :=
  match s.find id with
  | some c =>
    match c.state with
    | .done supi _ =>
      ({ s with ctxs := s.ctxs.filter (·.id != id) }, .noContent, [.deleteAuthResult supi])
    | _ => (s, contextNotFound, [])
  | none => (s, contextNotFound, [])

/-- The AMF forwards the UE's EAP responses on the `prose-auth` link. -/
@[req "REQ-29509-5.2.2.4.1-002" "REQ-29509-5.2.2.4.1-014" "REQ-29509-5.2.2.4.1-018"]
def proSeConsumerStep : Rel := .proseAuth

end FiveGLean.TS29509
