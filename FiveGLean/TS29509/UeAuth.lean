/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.Common
import FiveGLean.TS33501.Aka
import FiveGLean.TS33501.EapAka

/-!
# TS 29.509: the `Nausf_UEAuthentication` service (5G AKA and EAP-AKA')

An executable AUSF: each operation is a function from the AUSF state and a
request to a new state, a reply and the requests it sends to the UDM. The
authentication itself is the TS 33.501 model (`ausfChallenge`, `ausfConfirm`,
`ausfEapVerify`); the UDM and the EAP message format are parameters.
-/

namespace FiveGLean.TS29509

open FiveGLean.Spec FiveGLean.TS29500 FiveGLean.TS29518.Api
open FiveGLean.TS33501
open FiveGLean.Crypto.Kdf
open FiveGLean.TS29571 (SupportedFeatures)

/-! ## Data types (clause 6.1.6) -/

/-- `AuthType` (Table 6.1.6.3.3-1). -/
inductive AuthType where
  | fiveGAka
  | eapAkaPrime
  | eapTls
  | eapTtls
  deriving DecidableEq, Repr

def AuthType.wire : AuthType → String
  | .fiveGAka => "5G_AKA"
  | .eapAkaPrime => "EAP_AKA_PRIME"
  | .eapTls => "EAP_TLS"
  | .eapTtls => "EAP_TTLS"

/-- `AuthResult` (Table 6.1.6.3.4-1). -/
inductive AuthResult where
  | success
  | failure
  | ongoing
  deriving DecidableEq, Repr

def AuthResult.wire : AuthResult → String
  | .success => "AUTHENTICATION_SUCCESS"
  | .failure => "AUTHENTICATION_FAILURE"
  | .ongoing => "AUTHENTICATION_ONGOING"

/-- `AuthenticationInfo` (Table 6.1.6.2.2-1). The indicators default to false. -/
@[req "REQ-29509-6.1.6.2.2-001" "REQ-29509-6.1.6.2.2-002" "REQ-29509-6.1.6.2.2-003" "REQ-29509-6.1.6.2.2-004"]
structure AuthenticationInfo where
  supiOrSuci : String
  servingNetworkName : String
  resynchronizationInfo : Option (Octets × Octets) := none
  pei : Option String := none
  udmGroupId : Option String := none
  routingIndicator : Option String := none
  cellCagInfo : List String := []
  n5gcInd : Bool := false
  supportedFeatures : Option SupportedFeatures := none
  nswoInd : Bool := false
  disasterRoamingInd : Bool := false
  onboardingInd : Bool := false
  aun3Ind : Bool := false

/-- A routing indicator is one to four decimal digits. -/
def routingIndicatorOk (s : String) : Bool :=
  1 ≤ s.length && s.length ≤ 4 && s.all (·.isDigit)

/-- The indicators left out of a request mean "not applied", and `supportedFeatures`
is present when the consumer supports a feature. -/
@[req "REQ-29509-6.1.6.2.2-005" "REQ-29509-6.1.6.2.2-006" "REQ-29509-6.1.6.2.2-007"]
def infoOk (consumerHasFeatures : Bool) (i : AuthenticationInfo) : Bool :=
  requestFeaturesOk ueAuthApi "UEAuthentication" i.supportedFeatures consumerHasFeatures &&
    i.routingIndicator.all routingIndicatorOk

/-- The name of a hypermedia link (`_links` member). -/
inductive Rel where
  | akaConfirmation
  | eapSession
  | proseAuth
  deriving DecidableEq, Repr

def Rel.wire : Rel → String
  | .akaConfirmation => "5g-aka"
  | .eapSession => "eap-session"
  | .proseAuth => "prose-auth"

/-- The HTTP method the consumer uses on a link. -/
@[req "REQ-29509-6.1.6.3.5.2-001" "REQ-29509-6.1.6.3.5.3-001"]
def Rel.method : Rel → HttpMethod
  | .akaConfirmation => .put
  | .eapSession => .post
  | .proseAuth => .post

theorem aka_link_is_put : Rel.method .akaConfirmation = .put ∧ Rel.method .eapSession = .post :=
  ⟨rfl, rfl⟩

structure Link where
  rel : Rel
  href : String
  deriving DecidableEq, Repr

/-! ## State -/

/-- The security material of an authentication in progress. -/
inductive Pending where
  | aka (p : AusfPending)
  /-- EAP-AKA' challenge sent; `notify` for protected result indications. -/
  | eap (av : AvPrime) (supi : Octets) (fromSuci notify : Bool)
  /-- RES verified, EAP-Request/AKA'-Notification sent. -/
  | eapNotify (av : AvPrime) (supi : Octets) (fromSuci : Bool)
  /-- The result has been delivered; only the removal operations remain. -/
  | done (supi : Octets) (success : Bool)

/-- One `ue-authentications/{authCtxId}` resource. -/
structure AuthCtx where
  id : Nat
  supiOrSuci : String
  snn : String
  method : AuthType
  nswo : Bool
  /-- The UDM asked for the MSK. -/
  mskInd : Bool
  /-- The AMF provisioning servers of an onboarding SNPN. -/
  onboarding : Bool
  /-- N5GC devices get no K_SEAF. -/
  n5gc : Bool
  pending : Pending

structure Ausf where
  next : Nat := 0
  ctxs : List AuthCtx := []

def Ausf.find (s : Ausf) (id : Nat) : Option AuthCtx := s.ctxs.find? (·.id == id)

def Ausf.remove (s : Ausf) (id : Nat) : Ausf := { s with ctxs := s.ctxs.filter (·.id != id) }

def Ausf.replace (s : Ausf) (c : AuthCtx) : Ausf :=
  { s with ctxs := s.ctxs.map fun d => if d.id == c.id then c else d }

/-- Same UE, serving network and method, hence the same sub-resource. -/
def AuthCtx.sameSlot (a b : AuthCtx) : Bool :=
  a.supiOrSuci == b.supiOrSuci && a.snn == b.snn && a.method == b.method

/-- Add a new authentication; an earlier one for the same slot is discarded, so
there is at most one sub-resource per UE and serving network. -/
@[req "REQ-29509-5.2.2.2.2-006" "REQ-29509-5.2.2.2.3.2-006"]
def Ausf.add (s : Ausf) (c : AuthCtx) : Ausf × AuthCtx :=
  let c := { c with id := s.next }
  ({ next := s.next + 1, ctxs := c :: s.ctxs.filter (fun d => !d.sameSlot c) }, c)

theorem filter_fresh {α} (p : α → Bool) (x : α) (l : List α) (h : p x = true) :
    (x :: l.filter (fun d => !p d)).filter p = [x] := by
  rw [List.filter_cons_of_pos h]
  congr 1
  rw [List.filter_eq_nil_iff]
  intro a ha
  simpa using (List.mem_filter.1 ha).2

theorem Ausf.add_unique (s : Ausf) (c : AuthCtx) :
    ((s.add c).1.ctxs.filter (fun d => d.sameSlot (s.add c).2)) = [(s.add c).2] :=
  filter_fresh (fun d => d.sameSlot { c with id := s.next }) _ s.ctxs (by simp [AuthCtx.sameSlot])

/-! ## UDM -/

/-- Errors of the UDM (and of the path to it). -/
inductive UdmError where
  | servingNetworkNotAuthorized
  | rejected
  | badKeyId
  | badSchemeOutput
  | userNotFound
  | unsupportedScheme
  | avGeneration
  | noAnswer
  | network
  deriving DecidableEq, Repr

/-- The vector returned by `Nudm_UEAuthentication_Get`. -/
inductive UdmVector where
  | aka (he : HeAv)
  | eap (av : AvPrime)

structure UdmData where
  supi : Octets
  vector : UdmVector
  mskInd : Bool := false
  /-- EAP-AKA' protected result indications (RFC 9048). -/
  notify : Bool := false

/-- The status and cause of each UDM error (Table 6.1.7.3-1). -/
def UdmError.problem : UdmError → Nat × String
  | .servingNetworkNotAuthorized => (403, "SERVING_NETWORK_NOT_AUTHORIZED")
  | .rejected => (403, "AUTHENTICATION_REJECTED")
  | .badKeyId => (403, "INVALID_HN_PUBLIC_KEY_IDENTIFIER")
  | .badSchemeOutput => (403, "INVALID_SCHEME_OUTPUT")
  | .userNotFound => (404, "USER_NOT_FOUND")
  | .unsupportedScheme => (501, "UNSUPPORTED_PROTECTION_SCHEME")
  | .avGeneration => (500, "AV_GENERATION_PROBLEM")
  | .noAnswer => (504, "UPSTREAM_SERVER_ERROR")
  | .network => (504, "NETWORK_FAILURE")

/-- Every error cause sent for a UDM failure is in the API table with its status;
in particular an unauthorized serving network gives SERVING_NETWORK_NOT_AUTHORIZED
and a UDM unable to build the vector AV_GENERATION_PROBLEM. -/
@[req "REQ-29509-5.2.2.2.2-010" "REQ-29509-5.2.2.2.3.2-011" "REQ-29509-6.1.3.2.3.1-007"]
theorem udm_causes_in_table (e : UdmError) :
    causeOk ueAuthApi e.problem.1 e.problem.2 = true := by cases e <;> decide

/-- A 501 answer is not cached. -/
@[req "REQ-29509-6.1.3.2.3.1-009"]
def cacheable (status : Nat) : Bool := status != 501

/-! ## Replies -/

/-- Replies of the AUSF. -/
inductive Reply (α : Type) where
  | ok (status : Nat) (location : Option String) (body : α)
  | noContent
  | problem (status : Nat) (cause : String)
  deriving Repr

def Reply.status {α} : Reply α → Nat
  | .ok s _ _ => s
  | .noContent => 204
  | .problem s _ => s

def fail {α} (e : UdmError) : Reply α := .problem e.problem.1 e.problem.2

def contextNotFound {α} : Reply α := .problem 404 "CONTEXT_NOT_FOUND"

/-- A request the AUSF sends to the UDM. -/
inductive UdmRequest where
  /-- `Nudm_UEAuthentication_ResultConfirmation` delete (clause 5.2.2.2.5). -/
  | deleteAuthResult (supi : Octets)
  /-- Report the result (TS 33.501 clause 6.1.4.1). -/
  | resultConfirmation (supi : Octets) (success : Bool)
  deriving DecidableEq, Repr

structure Env where
  apiRoot : String
  keys : EapKeys
  /-- The EAP-Request/AKA'-Challenge for a vector. -/
  eapChallenge : AvPrime → Octets
  /-- Parse the RES of an EAP-Response/AKA'-Challenge. -/
  eapRes : Octets → Option Octets
  eapSuccess : Octets
  eapFailure : Octets
  /-- EAP-Request/AKA'-Notification. -/
  eapNotification : Octets
  /-- MSK from CK' and IK' (TS 33.501 annex S). -/
  msk : Octets → Octets → Octets

def Env.ctxUri (env : Env) (id : Nat) : String :=
  resourceUri env.apiRoot ueAuthApi ("/ue-authentications/" ++ toString id)

def Env.link (env : Env) (id : Nat) (r : Rel) : Link :=
  { rel := r, href := env.ctxUri id ++ "/" ++ (if r = .akaConfirmation then "5g-aka-confirmation" else r.wire) }

/-- `UEAuthenticationCtx.5gAuthData`: the SE AV for 5G AKA, an EAP packet else. -/
inductive AuthData where
  | aka (av : SeAv)
  | eap (packet : Octets)
  deriving DecidableEq, Repr

/-- `UEAuthenticationCtx` (Table 6.1.6.2.3-1); one link only. -/
@[req "REQ-29509-6.1.6.2.3-001" "REQ-29509-6.1.6.2.3-002"]
structure UEAuthenticationCtx where
  authType : AuthType
  fiveGAuthData : AuthData
  link : Link
  servingNetworkName : Option String

/-! ## `POST /ue-authentications` -/

/-- Start an authentication: ask the UDM for a vector, store the material and
return 201 with the `Location` of the new resource and the link for the next step.
A pure function of the request and the UDM answer: the authentication method is
chosen by the UDM. -/
@[req "REQ-29509-5.2.2.2.2-002" "REQ-29509-5.2.2.2.2-004" "REQ-29509-5.2.2.2.2-005" "REQ-29509-5.2.2.2.2-007"]
def authenticate (env : Env) (i : AuthenticationInfo) (fromSuci : Bool)
    (udm : Except UdmError UdmData) (s : Ausf) : Ausf × Reply UEAuthenticationCtx :=
  match udm with
  | .error e => (s, fail e)
  | .ok d =>
    let snn := i.servingNetworkName
    let base (m : AuthType) (p : Pending) : AuthCtx :=
      { id := 0, supiOrSuci := i.supiOrSuci, snn, method := m, nswo := i.nswoInd,
        mskInd := d.mskInd, onboarding := i.onboardingInd, n5gc := i.n5gcInd, pending := p }
    match d.vector with
    | .aka he =>
      let (se, p) := ausfChallenge he (utf8 snn) d.supi fromSuci (utf8 i.supiOrSuci)
      let (s', c) := s.add (base .fiveGAka (.aka p))
      (s', .ok 201 (some (env.ctxUri c.id))
        { authType := .fiveGAka, fiveGAuthData := .aka se, link := env.link c.id .akaConfirmation,
          servingNetworkName := some snn })
    | .eap av =>
      let (s', c) := s.add (base .eapAkaPrime (.eap av d.supi fromSuci d.notify))
      (s', .ok 201 (some (env.ctxUri c.id))
        { authType := .eapAkaPrime, fiveGAuthData := .eap (env.eapChallenge av),
          link := env.link c.id .eapSession, servingNetworkName := some snn })

/-- The request content carries the UE identity and the serving network name,
and a successful answer is `201 Created` with a `Location`. -/
@[req "REQ-29509-5.2.2.2.2-003" "REQ-29509-5.2.2.2.3.2-002" "REQ-29509-5.2.2.2.3.2-004" "REQ-29509-5.2.2.2.3.2-005"]
theorem authenticate_created (env : Env) (i : AuthenticationInfo) (f : Bool) (d : UdmData)
    (s : Ausf) : ∃ loc body, (authenticate env i f (.ok d) s).2 = .ok 201 (some loc) body := by
  cases hv : d.vector <;> simp [authenticate, hv]

/-- The content of a 5G AKA or EAP-AKA' answer carries the matching link, and an
EAP answer carries the challenge packet. -/
@[req "REQ-29509-5.2.2.2.3.2-007" "REQ-29509-5.2.2.2.3.2-008" "REQ-29509-6.1.3.2.3.1-004" "REQ-29509-5.2.2.2.2-011"]
theorem authenticate_links (env : Env) (i : AuthenticationInfo) (f : Bool)
    (d : UdmData) (s : Ausf) (st : Nat) (l : Option String) (body : UEAuthenticationCtx)
    (h : (authenticate env i f (.ok d) s).2 = .ok st l body) :
    l.isSome = true ∧
      match d.vector with
      | .aka _ => body.link.rel = .akaConfirmation
      | .eap av => body.link.rel = .eapSession ∧ body.fiveGAuthData = .eap (env.eapChallenge av) := by
  unfold authenticate at h
  cases hv : d.vector <;> simp only [hv] at h <;> injection h with _ hl hb <;> subst hb <;>
    simp [← hl, Env.link]

/-! ## `PUT .../5g-aka-confirmation` -/

/-- `ConfirmationDataResponse` (Table 6.1.6.2.8-1). -/
structure ConfirmationDataResponse where
  authResult : AuthResult
  supi : Option Octets := none
  kseaf : Option Octets := none
  pvsInfo : List String := []
  deriving DecidableEq, Repr

/-- The consumer sends RES*, or null when the HRES* comparison or the UE
authentication failed. -/
@[req "REQ-29509-5.2.2.2.2-001" "REQ-29509-5.2.2.2.2-012" "REQ-29509-5.2.2.2.2-013" "REQ-29509-5.2.2.2.2-014"]
def confirmationBody (hresOk : Bool) (resStar : Option Octets) : Option Octets :=
  if hresOk then resStar else none

/-- Check RES*, report the result to the UDM, drop the secrets. Success releases
K_SEAF and, for a SUCI request, the SUPI; a null or wrong RES* gives
AUTHENTICATION_FAILURE. `pvs` are the provisioning servers of an onboarding SNPN. -/
@[req "REQ-29509-5.2.2.2.2-015" "REQ-29509-5.2.2.2.2-016" "REQ-29509-5.2.2.2.2-017" "REQ-29509-6.1.3.3.1-001"]
def confirm (rejectExpired : Bool) (pvs : List String) (id : Nat) (res : Option Octets)
    (s : Ausf) : Ausf × Reply ConfirmationDataResponse × List UdmRequest :=
  match s.find id with
  | some c =>
    match c.pending with
    | .aka p =>
      let out := match res with
        | some r => ausfConfirm rejectExpired p r
        | none => .failure
      match out with
      | .success k su =>
        (s.replace { c with pending := .done p.supi true },
          .ok 200 none { authResult := .success, supi := su, kseaf := some k,
                         pvsInfo := if c.onboarding then pvs else [] },
          [.resultConfirmation p.supi true])
      | .failure =>
        (s.replace { c with pending := .done p.supi false },
          .ok 200 none { authResult := .failure }, [.resultConfirmation p.supi false])
    | _ => (s, contextNotFound, [])
  | none => (s, contextNotFound, [])

/-- K_SEAF and the SUPI are only returned with a successful result. -/
@[req "REQ-29509-6.1.6.2.8-001" "REQ-29509-6.1.3.3.3.1-003"]
theorem confirm_keys_only_on_success (re : Bool) (pvs : List String) (id : Nat)
    (res : Option Octets) (s : Ausf) (st : Nat) (l : Option String) (b : ConfirmationDataResponse)
    (h : (confirm re pvs id res s).2.1 = .ok st l b) :
    b.kseaf.isSome = true ↔ b.authResult = .success := by
  unfold confirm at h
  split at h
  · split at h
    · rename_i p _
      generalize (match res with
        | some r => ausfConfirm re p r
        | none => .failure) = out at h
      cases out <;> simp at h <;> obtain ⟨_, _, rfl⟩ := h <;> simp
    · simp [contextNotFound] at h
  · simp [contextNotFound] at h

/-- A null RES* never authenticates the UE. -/
theorem confirm_null_fails (re : Bool) (pvs : List String) (id : Nat) (s : Ausf)
    (st : Nat) (l : Option String) (b : ConfirmationDataResponse)
    (h : (confirm re pvs id none s).2.1 = .ok st l b) : b.authResult = .failure := by
  unfold confirm at h
  split at h
  · split at h
    · simp at h; obtain ⟨_, _, rfl⟩ := h; rfl
    · simp [contextNotFound] at h
  · simp [contextNotFound] at h

/-! ## `POST .../eap-session` -/

/-- What the consumer posts to an EAP session. -/
structure EapRequest where
  /-- The EAP packet; null when the UE sent none. -/
  payload : Option Octets
  /-- The packet is the EAP-Response/AKA'-Notification. -/
  isNotificationResponse : Bool := false

/-- `EapSession` (Table 6.1.6.2.7-1). -/
structure EapSession where
  eapPayload : Octets
  kSeaf : Option Octets := none
  link : Option Link := none
  authResult : Option AuthResult := none
  supi : Option Octets := none
  msk : Option Octets := none
  pvsInfo : List String := []
  supportedFeatures : Option String := none
  deriving DecidableEq, Repr

/-- `supportedFeatures` is present when at least one feature of clause 6.1.9 is supported. -/
@[req "REQ-29509-6.1.6.2.7-004"]
def featuresAttribute (supported : List Nat) (encode : List Nat → String) : Option String :=
  if supported.isEmpty then none else some (encode supported)

theorem featuresAttribute_isSome (s : List Nat) (e : List Nat → String) :
    (featuresAttribute s e).isSome = !s.isEmpty := by
  cases s <;> rfl

/-- The final answer of a successful EAP exchange: EAP-Success, K_SEAF for an AMF
(none for an N5GC device or for NSWO), MSK for an NSWOF or when the UDM asked,
SUPI after a SUCI. -/
@[req "REQ-29509-6.1.6.2.7-001" "REQ-29509-6.1.6.2.7-003" "REQ-29509-6.1.6.2.7-005" "REQ-29509-6.1.6.2.7-006"]
def eapSuccessSession (env : Env) (c : AuthCtx) (av : AvPrime) (supi : Octets)
    (fromSuci : Bool) (pvs : List String) : EapSession :=
  { eapPayload := env.eapSuccess,
    kSeaf := if c.nswo || c.n5gc then none
      else some (kseaf (env.keys.kausf av.ck' av.ik') (utf8 c.snn)),
    authResult := some .success,
    supi := if fromSuci then some supi else none,
    msk := if c.nswo || c.mskInd then some (env.msk av.ck' av.ik') else none,
    pvsInfo := if c.onboarding then pvs else [] }

/-- One EAP round. A correct RES either succeeds at once, or, with protected
result indications, first returns the EAP-Request/AKA'-Notification and the
`eap-session` link; the notification response then completes the exchange. A
wrong or absent response yields EAP-Failure and AUTHENTICATION_FAILURE. -/
@[req "REQ-29509-5.2.2.2.3.2-013" "REQ-29509-5.2.2.2.3.2-017" "REQ-29509-5.2.2.2.3.2-019" "REQ-29509-5.2.2.2.3.2-020"]
def eapSession (env : Env) (pvs : List String) (id : Nat) (r : EapRequest)
    (s : Ausf) : Ausf × Reply EapSession × List UdmRequest :=
  match s.find id with
  | some c =>
    let failed (supi : Octets) : Ausf × Reply EapSession × List UdmRequest :=
      (s.replace { c with pending := .done supi false },
        .ok 200 none { eapPayload := env.eapFailure, authResult := some .failure },
        [.resultConfirmation supi false])
    let succeeded (av : AvPrime) (supi : Octets) (fromSuci : Bool) :
        Ausf × Reply EapSession × List UdmRequest :=
      (s.replace { c with pending := .done supi true },
        .ok 200 none (eapSuccessSession env c av supi fromSuci pvs),
        [.resultConfirmation supi true])
    match c.pending with
    | .eap av supi fromSuci notify =>
      -- a notification response is not acceptable before the RES has been verified
      if r.isNotificationResponse then failed supi
      else match r.payload.bind env.eapRes with
        | some res =>
          if res == av.xres then
            if notify then
              (s.replace { c with pending := .eapNotify av supi fromSuci },
                .ok 200 none { eapPayload := env.eapNotification, authResult := some .ongoing,
                               link := some (env.link id .eapSession) }, [])
            else succeeded av supi fromSuci
          else failed supi
        | none => failed supi
    | .eapNotify av supi fromSuci =>
      if r.isNotificationResponse then succeeded av supi fromSuci else failed supi
    | _ => (s, contextNotFound, [])
  | none => (s, contextNotFound, [])

/-- A first-round success needs the expected RES. -/
theorem eapSession_needs_xres (env : Env) (pvs : List String) (id : Nat) (r : EapRequest) (s : Ausf)
    (c : AuthCtx) (av : AvPrime) (supi : Octets) (f n : Bool) (hc : s.find id = some c)
    (hp : c.pending = .eap av supi f n) (hr : r.payload.bind env.eapRes ≠ some av.xres) :
    (eapSession env pvs id r s).2.1 =
      .ok 200 none { eapPayload := env.eapFailure, authResult := some .failure } := by
  unfold eapSession
  simp only [hc, hp]
  split
  · rfl
  · split
    · rename_i res hres
      have : (res == av.xres) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hr (e ▸ hres)
      simp [this]
    · rfl

/-- While the exchange is open the answer carries an EAP request and one link; at
its end an EAP success or failure packet and no link. -/
@[req "REQ-29509-6.1.3.4.3.1-003" "REQ-29509-6.1.3.4.3.1-004" "REQ-29509-6.1.6.2.7-002" "REQ-29509-6.1.3.4.1-001"]
def eapBodyOk (env : Env) (b : EapSession) : Bool :=
  match b.authResult with
  | some .ongoing => b.eapPayload == env.eapNotification && b.link.isSome
  | some .success => b.eapPayload == env.eapSuccess && b.link.isNone
  | some .failure => b.eapPayload == env.eapFailure && b.link.isNone
  | none => false

/-- Every answer of `eapSession` is well formed. -/
@[req "REQ-29509-5.2.2.2.3.2-018"]
theorem eapSession_body_ok (env : Env) (pvs : List String) (id : Nat) (r : EapRequest) (s : Ausf)
    (st : Nat) (l : Option String) (b : EapSession)
    (h : (eapSession env pvs id r s).2.1 = .ok st l b) : eapBodyOk env b = true := by
  unfold eapSession at h
  dsimp only at h
  repeat' split at h
  all_goals simp [contextNotFound] at h
  all_goals obtain ⟨_, _, rfl⟩ := h
  all_goals simp [eapBodyOk, eapSuccessSession]

/-! ## Result removal and UE deregistration -/

/-- `DELETE` on `5g-aka-confirmation` or `eap-session` of an authentication of the
given method: the AUSF forwards the removal to the UDM and answers 204. -/
def removeResult (m : AuthType) (id : Nat) (s : Ausf) :
    Ausf × Reply Unit × List UdmRequest :=
  match s.find id with
  | some c =>
    match c.pending with
    | .done supi _ =>
      if c.method == m then (s.remove id, .noContent, [.deleteAuthResult supi])
      else (s, contextNotFound, [])
    | _ => (s, contextNotFound, [])
  | none => (s, contextNotFound, [])

@[req "REQ-29509-5.2.2.2.5-001" "REQ-29509-5.2.2.2.5-002" "REQ-29509-5.2.2.2.5-003" "REQ-29509-5.2.2.2.5-004"]
def deleteAkaResult := removeResult .fiveGAka

@[req "REQ-29509-5.2.2.2.6-001" "REQ-29509-5.2.2.2.6-002" "REQ-29509-5.2.2.2.6-003" "REQ-29509-5.2.2.2.6-004"]
def deleteEapResult := removeResult .eapAkaPrime

/-- A 204 removal always asks the UDM to delete the result. -/
theorem removeResult_deletes (m : AuthType) (id : Nat) (s : Ausf)
    (h : (removeResult m id s).2.1 = .noContent) :
    ∃ supi, (removeResult m id s).2.2 = [.deleteAuthResult supi] := by
  unfold removeResult at h ⊢
  split at h
  · split at h
    · split at h
      · rename_i supi _ _ hm
        exact ⟨supi, by simp [hm]⟩
      · simp [contextNotFound] at h
    · simp [contextNotFound] at h
  · simp [contextNotFound] at h

def Pending.supi : Pending → Octets
  | .aka p => p.supi
  | .eap _ supi _ _ => supi
  | .eapNotify _ supi _ => supi
  | .done supi _ => supi

/-- `POST /ue-authentications/deregister`: clear the security context of the SUPI. -/
@[req "REQ-29509-5.2.2.3.1-001" "REQ-29509-5.2.2.3.1-002" "REQ-29509-5.2.2.3.1-003" "REQ-29509-5.2.2.3.1-004"]
def deregister (supi : Octets) (s : Ausf) : Ausf × Reply Unit :=
  if s.ctxs.any (fun c => c.pending.supi == supi) then
    ({ s with ctxs := s.ctxs.filter (fun c => c.pending.supi != supi) }, .noContent)
  else (s, contextNotFound)

theorem deregister_clears (supi : Octets) (s : Ausf) :
    ((deregister supi s).1.ctxs.any (fun c => c.pending.supi == supi)) = false := by
  unfold deregister
  split
  · simp [List.any_filter]
  · rename_i h; simpa using h

/-! ## Methods, error responses and the Indirect Network Sharing rule -/

/-- Indirect Network Sharing: the hosting AMF puts the PLMN selected by the UE in
the serving network name. -/
@[req "REQ-29509-5.2.2.2.1-001"]
def servingNetworkPlmn {α} (indirectSharing : Bool) (selectedByUe own : α) : α :=
  if indirectSharing then selectedByUe else own

/-- The consumer side of the three steps: POST to start, PUT for 5G AKA, POST for
the EAP responses. -/
@[req "REQ-29509-5.2.2.2.3.2-001" "REQ-29509-5.2.2.2.3.2-012" "REQ-29509-5.2.2.2.3.2-016"]
def consumerStep : AuthType → Rel
  | .fiveGAka => .akaConfirmation
  | _ => .eapSession

/-- An NSWOF request carries the NSWO indicator. -/
@[req "REQ-29509-5.2.2.2.3.2-003"]
def nswofRequestOk (consumerIsNswof : Bool) (i : AuthenticationInfo) : Bool :=
  !consumerIsNswof || i.nswoInd

end FiveGLean.TS29509
