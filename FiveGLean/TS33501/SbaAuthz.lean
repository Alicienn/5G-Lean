/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.N32f

/-!
# TS 33.501 clauses 13.3 to 13.5: authentication and authorization in the
service based architecture

The NRF is the OAuth 2.0 authorization server. The model covers how the NRF
grants an access token and how a producer verifies it; signatures and MACs are
abstract predicates. The main theorems say that a producer only serves a token
that is authentic, from an allowed issuer, unexpired and bound to it and to the
consumer.
-/

namespace FiveGLean.TS33501

/-! ## Authentication between network functions (clause 13.3) -/

/-- How two SBA entities authenticate. -/
inductive PeerAuth where
  | transportLayer
  | implicit
  | clientAssertion
  deriving DecidableEq, Repr

/-- With transport layer protection its authentication is used; without it,
authentication may be implicit (NDS/IP or physical security). -/
@[req "REQ-33501-13.3.1.1-001" "REQ-33501-13.3.1.1-002" "REQ-33501-13.3.1.1-003" "REQ-33501-13.3.1.1-004"]
def directAuth (transportProtection : Bool) : PeerAuth :=
  if transportProtection then .transportLayer else .implicit

@[req "REQ-33501-13.3.2.1-001" "REQ-33501-13.3.2.1-002" "REQ-33501-13.3.2.1-003"]
def nfNfAuth (transportProtection : Bool) : PeerAuth := directAuth transportProtection

/-- Token based authorization requires transport layer protection. -/
@[req "REQ-33501-13.3.2.1-004"]
def validDeployment (tokenBased transportProtection : Bool) : Bool :=
  !tokenBased || transportProtection

theorem tokens_need_tls (p : Bool) (h : validDeployment true p = true) : p = true := by
  simpa [validDeployment] using h

@[req "REQ-33501-13.3.1.2-001" "REQ-33501-13.3.1.2-002" "REQ-33501-13.3.1.2-003"]
def nrfAuthIndirect : List PeerAuth := [.transportLayer, .clientAssertion]

@[req "REQ-33501-13.3.2.2-001"]
def indirectNfAuth : PeerAuth := .implicit

@[req "REQ-33501-13.3.3-001" "REQ-33501-13.3.3-002" "REQ-33501-13.3.3-003" "REQ-33501-13.3.3-004"]
def seppForwards (authenticated : Bool) : Bool := authenticated

@[req "REQ-33501-13.3.4-001" "REQ-33501-13.3.4-002" "REQ-33501-13.3.4-003" "REQ-33501-13.3.4-004"]
def seppScpAuth (transportProtection : Bool) : PeerAuth := directAuth transportProtection

@[req "REQ-33501-13.3.6-001" "REQ-33501-13.3.6-002" "REQ-33501-13.3.6-003" "REQ-33501-13.3.6-004"]
def scpNfAuth (transportProtection coLocated : Bool) : PeerAuth :=
  if coLocated then .implicit else directAuth transportProtection

@[req "REQ-33501-13.3.7-001" "REQ-33501-13.3.7-002" "REQ-33501-13.3.7-003"]
def scpScpAuth (transportProtection : Bool) : PeerAuth := directAuth transportProtection

/-- An unauthenticated sender gets error handling, possibly an error message. -/
@[req "REQ-33501-13.3.2.4-001"]
def onMessage {α : Type} (authenticated : Bool) (handle : α) (error : α) : α :=
  if authenticated then handle else error

@[req "REQ-33501-13.3.1.3-001" "REQ-33501-13.3.1.3-002" "REQ-33501-13.3.1.3-003"]
def nrfHandles (authenticated authorized : Bool) : Bool := authenticated && authorized

/-- Discovery returns only the producer instances the consumer may discover, by
the authorization parameters of their profiles. -/
@[req "REQ-33501-13.3.1.3-004" "REQ-33501-13.3.1.3-005" "REQ-33501-13.3.1.3-006" "REQ-33501-13.3.1.3-007"]
def nrfDiscovery {α : Type} (authorized : α → Bool) (instances : List α) : List α :=
  instances.filter authorized

theorem discovery_only_authorized {α : Type} (f : α → Bool) (l : List α) (x : α)
    (h : x ∈ nrfDiscovery f l) : f x = true := (List.mem_filter.mp h).2

/-- Without tokens the producer checks its local authorization policy. -/
@[req "REQ-33501-13.3.0-001" "REQ-33501-13.3.0-002"]
def staticAuthorize (policy : String → String → Bool) (consumer service : String) : Bool :=
  policy consumer service

/-! ## Client credentials assertion (clause 13.3.8) -/

structure Cca where
  subject : String
  issuedAt : Nat
  expiresAt : Nat
  audience : List String
  certificateRef : String
  signature : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-33501-13.3.8.2-001" "REQ-33501-13.3.8.2-002" "REQ-33501-13.3.8.2-003" "REQ-33501-13.3.8.2-004"]
def makeCca (nfInstance : String) (now lifetime : Nat) (audience : List String)
    (x5 : String) (sign : String → List UInt8) : Cca :=
  ⟨nfInstance, now, now + lifetime, audience, x5, sign nfInstance⟩

/-- The audience names the NRF and/or the producer NF type, and the certificate
is given by reference (x5u) or chain (x5c). -/
@[req "REQ-33501-13.3.8.2-005" "REQ-33501-13.3.8.2-006" "REQ-33501-13.3.8.2-007" "REQ-33501-13.3.8.2-008"]
def ccaWellFormed (c : Cca) : Bool := !c.audience.isEmpty && c.certificateRef != ""

@[req "REQ-33501-13.3.8.2-009"]
def certificateFields : List String := ["x5u", "x5c"]

/-- The receiver checks signature, expiry and that it is among the audience. -/
@[req "REQ-33501-13.3.8.3-001" "REQ-33501-13.3.8.3-002" "REQ-33501-13.3.8.3-003" "REQ-33501-13.3.8.3-004"]
def verifyCca (signatureOk : Cca → Bool) (now : Nat) (myType : String) (c : Cca) : Bool :=
  signatureOk c && now < c.expiresAt && c.audience.contains myType

/-! ## OAuth 2.0 roles and grant (clause 13.4.1) -/

inductive OAuthRole where
  | authorizationServer
  | client
  | resourceServer
  deriving DecidableEq, Repr

inductive NfRole where
  | nrf
  | consumer
  | producer
  deriving DecidableEq, Repr

@[req "REQ-33501-13.4.1.1.1-001" "REQ-33501-13.4.1.1.1-002" "REQ-33501-13.4.1.1.1-003" "REQ-33501-13.4.1.1.1-004"]
def oauthRole : NfRole → OAuthRole
  | .nrf => .authorizationServer
  | .consumer => .client
  | .producer => .resourceServer

@[req "REQ-33501-13.4.1.0-001" "REQ-33501-13.4.1.0-002" "REQ-33501-13.4.1.0-003"]
def grantType : String × String := ("client_credentials", "JWT secured with JWS")

/-- A registered NF: its instance ID is the OAuth client id; a producer's profile
may add scopes per consumer type or instance. -/
structure NfRegistration where
  instanceId : String
  nfType : String
  additionalScope : List (String × String) := []
  deriving DecidableEq, Repr

@[req "REQ-33501-13.4.1.1.1-005" "REQ-33501-13.4.1.1.1-006" "REQ-33501-13.4.1.1.1-007" "REQ-33501-13.4.1.1.1-008"]
def clientId (n : NfRegistration) : String := n.instanceId

@[req "REQ-33501-13.4.1.1.1-009" "REQ-33501-13.4.1.1.1-010" "REQ-33501-13.4.1.1.1-011"]
def scopesFor (producer : NfRegistration) (consumerTypeOrId : String) : List String :=
  (producer.additionalScope.filter fun s => s.1 == consumerTypeOrId).map (·.2)

/-! ## Token request (clauses 13.4.1.1.2 and 13.4.1.2.2) -/

structure TokenRequest where
  consumerId : String
  consumerType : String
  scope : List String
  producerType : String
  producerIds : List String := []
  slices : List String := []
  nfSetId : Option String := none
  consumerPlmn : Option String := none
  producerPlmn : Option String := none
  deriving DecidableEq, Repr

structure AccessToken where
  issuer : String
  subject : String
  audienceType : String
  audienceIds : List String
  scope : List String
  expiry : Nat
  slices : List String
  nfSetId : Option String
  consumerPlmn : Option String
  producerPlmn : Option String
  /-- "additional scope": allowed (resource, action) pairs; empty when absent. -/
  additionalScope : List (String × String) := []
  /-- the optional "issued at" claim -/
  issuedAt : Option Nat := none
  deriving DecidableEq, Repr

/-- The identity in the consumer's certificate. -/
structure NfCertificate where
  instanceId : String
  nfType : String
  plmns : List String
  deriving DecidableEq, Repr

/-- Request parameters must match the certificate. -/
@[req "REQ-33501-13.4.1.1.2-001" "REQ-33501-13.4.1.1.2-002" "REQ-33501-13.4.1.1.2-003" "REQ-33501-13.4.1.1.2-007"]
def matchesCertificate (c : NfCertificate) (q : TokenRequest) : Bool :=
  c.instanceId == q.consumerId && c.nfType == q.consumerType &&
    (q.consumerPlmn.map c.plmns.contains).getD true

/-- A request may carry slice lists, NF set identifiers and the consumer PLMN. -/
@[req "REQ-33501-13.4.1.1.2-004" "REQ-33501-13.4.1.1.2-005" "REQ-33501-13.4.1.1.2-006" "REQ-33501-13.4.1.1.2-008"]
def sliceAllowed (allowedForProducer requested : List String) : Bool :=
  requested.isEmpty || requested.any allowedForProducer.contains

/-- The NRF issues a token only to an authorized consumer whose parameters match
its certificate. -/
@[req "REQ-33501-13.4.1.1.2-009" "REQ-33501-13.4.1.1.2-010" "REQ-33501-13.4.1.1.2-011" "REQ-33501-13.4.1.1.2-012"]
def nrfGrant (nrfId : String) (now lifetime : Nat) (authorized : TokenRequest → Bool)
    (cert : NfCertificate) (q : TokenRequest) : Option AccessToken :=
  if matchesCertificate cert q && authorized q then
    some { issuer := nrfId, subject := q.consumerId, audienceType := q.producerType,
           audienceIds := q.producerIds, scope := q.scope, expiry := now + lifetime,
           slices := q.slices, nfSetId := q.nfSetId, consumerPlmn := q.consumerPlmn,
           producerPlmn := q.producerPlmn }
  else none

@[req "REQ-33501-13.4.1.1.2-013" "REQ-33501-13.4.1.1.2-014" "REQ-33501-13.4.1.1.2-015" "REQ-33501-13.4.1.1.2-016"]
theorem token_claims (n : String) (now l : Nat) (a : TokenRequest → Bool) (c : NfCertificate)
    (q : TokenRequest) (t : AccessToken) (h : nrfGrant n now l a c q = some t) :
    t.issuer = n ∧ t.subject = c.instanceId ∧ t.scope = q.scope ∧ a q = true := by
  unfold nrfGrant at h
  split at h
  · rename_i hc
    simp only [matchesCertificate, Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, hc.1.1.1.symm, rfl, hc.2⟩
  · simp at h

/-- A stored token may be reused while valid for what its claims cover. -/
@[req "REQ-33501-13.4.1.1.2-017" "REQ-33501-13.4.1.1.2-018" "REQ-33501-13.4.1.1.2-030" "REQ-33501-13.4.1.1.2-031"]
def reusable (now : Nat) (t : AccessToken) (producerType service : String) : Bool :=
  now < t.expiry && t.audienceType == producerType && t.scope.contains service

/-- A request for specific producer instances names them, and the token lists
them as audience. -/
@[req "REQ-33501-13.4.1.1.2-019" "REQ-33501-13.4.1.1.2-020" "REQ-33501-13.4.1.1.2-021" "REQ-33501-13.4.1.1.2-022"]
def instanceRequest (q : TokenRequest) (producers : List String) : TokenRequest :=
  { q with producerIds := producers }

@[req "REQ-33501-13.4.1.1.2-023" "REQ-33501-13.4.1.1.2-024" "REQ-33501-13.4.1.1.2-025" "REQ-33501-13.4.1.1.2-026"]
theorem refused_gets_nothing (n : String) (now l : Nat) (c : NfCertificate) (q : TokenRequest) :
    nrfGrant n now l (fun _ => false) c q = none := by
  simp [nrfGrant]

@[req "REQ-33501-13.4.1.1.2-027" "REQ-33501-13.4.1.1.2-028" "REQ-33501-13.4.1.1.2-029" "REQ-33501-13.4.1.1.2-032"]
def tokenAudience (t : AccessToken) : String ⊕ List String :=
  if t.audienceIds.isEmpty then .inl t.audienceType else .inr t.audienceIds

/-! ## Token verification by the producer (clause 13.4.1.1.2) -/

/-- What the producer knows about itself. -/
structure Producer where
  instanceId : String
  nfType : String
  allowedIssuers : List String
  slices : List String
  nfSetId : Option String
  plmn : Option String := none
  deriving DecidableEq, Repr

/-- The claim checks, after integrity. In direct communication the subject must
equal the instance ID of the consumer's TLS certificate (`peerId`). -/
@[req "REQ-33501-13.4.1.1.2-039" "REQ-33501-13.4.1.1.2-040" "REQ-33501-13.4.1.1.2-041" "REQ-33501-13.4.1.1.2-042"]
def claimsOk (p : Producer) (peerId : Option String) (service : String) (t : AccessToken) : Bool :=
  (peerId.map (t.subject == ·)).getD true &&
  (t.slices.isEmpty || t.slices.any p.slices.contains) &&
  (t.nfSetId.map fun s => p.nfSetId == some s).getD true &&
  t.scope.contains service &&
  (t.audienceIds.contains p.instanceId || (t.audienceIds.isEmpty && t.audienceType == p.nfType)) &&
  (t.producerPlmn.map fun x => p.plmn == some x).getD true

@[req "REQ-33501-13.4.1.1.2-035" "REQ-33501-13.4.1.1.2-036" "REQ-33501-13.4.1.1.2-037" "REQ-33501-13.4.1.1.2-038"]
def producerAccepts (p : Producer) (integrityOk : AccessToken → Bool) (now : Nat)
    (peerId : Option String) (service : String) (t : AccessToken) : Bool :=
  p.allowedIssuers.contains t.issuer && integrityOk t && claimsOk p peerId service t &&
    now < t.expiry

@[req "REQ-33501-13.4.1.1.2-043" "REQ-33501-13.4.1.1.2-044" "REQ-33501-13.4.1.1.2-045" "REQ-33501-13.4.1.1.2-046"]
theorem accepted_is_authentic (p : Producer) (ok : AccessToken → Bool) (now : Nat)
    (peer : Option String) (s : String) (t : AccessToken)
    (h : producerAccepts p ok now peer s t = true) :
    t.issuer ∈ p.allowedIssuers ∧ ok t = true ∧ now < t.expiry ∧ s ∈ t.scope := by
  simp only [producerAccepts, claimsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi, hk⟩, hc⟩, he⟩ := h
  exact ⟨by simpa using hi, hk, he, by simpa using hc.1.1.2⟩

@[req "REQ-33501-13.4.1.1.2-047" "REQ-33501-13.4.1.1.2-033" "REQ-33501-13.4.1.1.2-034"]
def serviceResponse (accepted : Bool) : String := if accepted then "200" else "OAuth 2.0 error"

theorem direct_binds_consumer (p : Producer) (ok : AccessToken → Bool) (now : Nat)
    (peer s : String) (t : AccessToken) (h : producerAccepts p ok now (some peer) s t = true) :
    t.subject = peer := by
  simp only [producerAccepts, claimsOk, Bool.and_eq_true, Option.map_some,
    Option.getD_some, beq_iff_eq] at h
  exact h.1.2.1.1.1.1.1

/-! ## Executable token validation (clause 13.4.1.1.2, step 2)

Every check of the producer is a named predicate. `tokenValid` is the
conjunction over `allChecks`, so that a token is accepted only if each check
passes and a failing check always rejects it. -/

/-- The checks of the producer, in the order of the clause. -/
inductive TokenCheck where
  | issuer
  | integrity
  | subject
  | audience
  | slice
  | nfSet
  | scope
  | additionalScope
  | expiry
  | issuedAt
  | cca
  deriving DecidableEq, Repr

def allChecks : List TokenCheck :=
  [.issuer, .integrity, .subject, .audience, .slice, .nfSet, .scope, .additionalScope,
    .expiry, .issuedAt, .cca]

/-- Everything the producer needs to judge one service request. -/
structure VerifyEnv where
  producer : Producer
  integrityOk : AccessToken → Bool
  ccaSignatureOk : Cca → Bool := fun _ => false
  now : Nat
  /-- instance ID of the TLS client certificate (direct communication) -/
  peerId : Option String := none
  service : String
  /-- the requested (resource, action) pair, matched against the additional scope -/
  operation : String × String := ("", "")
  /-- local policy on the "issued at" claim: maximal age of a token -/
  maxAge : Option Nat := none
  cca : Option Cca := none
  /-- the producer may verify a CCA present in the request -/
  checkCca : Bool := false

def issuerOk (p : Producer) (t : AccessToken) : Bool := p.allowedIssuers.contains t.issuer

def subjectOk (peerId : Option String) (t : AccessToken) : Bool :=
  (peerId.map (t.subject == ·)).getD true

def sliceOk (p : Producer) (t : AccessToken) : Bool :=
  t.slices.isEmpty || t.slices.any p.slices.contains

def nfSetOk (p : Producer) (t : AccessToken) : Bool :=
  (t.nfSetId.map fun s => p.nfSetId == some s).getD true

def scopeOk (service : String) (t : AccessToken) : Bool := t.scope.contains service

/-- The audience matches the producer's own identity or its NF type. -/
def audienceOk (p : Producer) (t : AccessToken) : Bool :=
  t.audienceIds.contains p.instanceId || (t.audienceIds.isEmpty && t.audienceType == p.nfType)

def additionalScopeOk (op : String × String) (t : AccessToken) : Bool :=
  t.additionalScope.isEmpty || t.additionalScope.contains op

def expiryOk (now : Nat) (t : AccessToken) : Bool := decide (now < t.expiry)

/-- Local policy on the "issued at" claim: when a maximal age is configured and
the claim is present, the token must not come from the future nor be older. -/
def issuedAtOk (now : Nat) (maxAge : Option Nat) (t : AccessToken) : Bool :=
  match maxAge, t.issuedAt with
  | some m, some i => decide (i ≤ now) && decide (now ≤ i + m)
  | _, _ => true

def ccaOk (e : VerifyEnv) (t : AccessToken) : Bool :=
  if e.checkCca then
    match e.cca with
    | none => true
    | some c => verifyCca e.ccaSignatureOk e.now e.producer.nfType c && c.subject == t.subject
  else true

def checkResult (e : VerifyEnv) (t : AccessToken) : TokenCheck → Bool
  | .issuer => issuerOk e.producer t
  | .integrity => e.integrityOk t
  | .subject => subjectOk e.peerId t
  | .audience => audienceOk e.producer t
  | .slice => sliceOk e.producer t
  | .nfSet => nfSetOk e.producer t
  | .scope => scopeOk e.service t
  | .additionalScope => additionalScopeOk e.operation t
  | .expiry => expiryOk e.now t
  | .issuedAt => issuedAtOk e.now e.maxAge t
  | .cca => ccaOk e t

@[req "REQ-33501-13.4.1.1.2-035" "REQ-33501-13.4.1.1.2-036" "REQ-33501-13.4.1.1.2-037" "REQ-33501-13.4.1.1.2-038"]
def tokenValid (e : VerifyEnv) (t : AccessToken) : Bool :=
  allChecks.all (checkResult e t)

/-- The checks of `producerAccepts` are the same atoms. -/
theorem producerAccepts_atoms (p : Producer) (ok : AccessToken → Bool) (now : Nat)
    (peer : Option String) (s : String) (t : AccessToken) :
    producerAccepts p ok now peer s t =
      (issuerOk p t && ok t &&
        (subjectOk peer t && sliceOk p t && nfSetOk p t && scopeOk s t && audienceOk p t &&
          (t.producerPlmn.map fun x => p.plmn == some x).getD true) &&
        expiryOk now t) := rfl

theorem check_mem (c : TokenCheck) : c ∈ allChecks := by
  cases c <;> simp [allChecks]

theorem valid_implies_check (e : VerifyEnv) (t : AccessToken) (h : tokenValid e t = true)
    (c : TokenCheck) : checkResult e t c = true :=
  List.all_eq_true.mp h c (check_mem c)

/-- A token is rejected as soon as one check fails. -/
theorem invalid_if_check_fails (e : VerifyEnv) (t : AccessToken) (c : TokenCheck)
    (h : checkResult e t c = false) : tokenValid e t = false := by
  cases hv : tokenValid e t
  · rfl
  · have := valid_implies_check e t hv c
    rw [h] at this
    simp at this

/-- An accepted token passed every individual check. -/
theorem accepted_implies_all_checks (e : VerifyEnv) (t : AccessToken)
    (h : tokenValid e t = true) :
    issuerOk e.producer t = true ∧ e.integrityOk t = true ∧ subjectOk e.peerId t = true ∧
    audienceOk e.producer t = true ∧ sliceOk e.producer t = true ∧ nfSetOk e.producer t = true ∧
    scopeOk e.service t = true ∧ additionalScopeOk e.operation t = true ∧
    expiryOk e.now t = true ∧ issuedAtOk e.now e.maxAge t = true ∧ ccaOk e t = true :=
  ⟨valid_implies_check e t h .issuer, valid_implies_check e t h .integrity,
   valid_implies_check e t h .subject, valid_implies_check e t h .audience,
   valid_implies_check e t h .slice, valid_implies_check e t h .nfSet,
   valid_implies_check e t h .scope, valid_implies_check e t h .additionalScope,
   valid_implies_check e t h .expiry, valid_implies_check e t h .issuedAt,
   valid_implies_check e t h .cca⟩

/-- A token whose audience is neither the producer's instance ID nor, when no
instance is named, its NF type, is rejected. -/
theorem wrong_audience_rejected (e : VerifyEnv) (t : AccessToken)
    (h : audienceOk e.producer t = false) : tokenValid e t = false :=
  invalid_if_check_fails e t .audience h

theorem audience_ok_iff (p : Producer) (t : AccessToken) :
    audienceOk p t = true ↔
      p.instanceId ∈ t.audienceIds ∨ (t.audienceIds = [] ∧ t.audienceType = p.nfType) := by
  unfold audienceOk
  cases hl : t.audienceIds <;> simp

theorem expired_rejected (e : VerifyEnv) (t : AccessToken) (h : t.expiry ≤ e.now) :
    tokenValid e t = false := by
  apply invalid_if_check_fails e t .expiry
  simp [checkResult, expiryOk, h]

theorem scope_missing_rejected (e : VerifyEnv) (t : AccessToken) (h : e.service ∉ t.scope) :
    tokenValid e t = false := by
  apply invalid_if_check_fails e t .scope
  simp [checkResult, scopeOk, h]

theorem unknown_issuer_rejected (e : VerifyEnv) (t : AccessToken)
    (h : t.issuer ∉ e.producer.allowedIssuers) : tokenValid e t = false := by
  apply invalid_if_check_fails e t .issuer
  simp [checkResult, issuerOk, h]

theorem bad_integrity_rejected (e : VerifyEnv) (t : AccessToken) (h : e.integrityOk t = false) :
    tokenValid e t = false :=
  invalid_if_check_fails e t .integrity h

/-- In the direct case the subject must be the TLS peer. -/
theorem subject_mismatch_rejected (e : VerifyEnv) (t : AccessToken) (peer : String)
    (hp : e.peerId = some peer) (h : t.subject ≠ peer) : tokenValid e t = false := by
  apply invalid_if_check_fails e t .subject
  simp [checkResult, subjectOk, hp, h]

theorem additional_scope_mismatch_rejected (e : VerifyEnv) (t : AccessToken)
    (hne : t.additionalScope ≠ []) (h : e.operation ∉ t.additionalScope) :
    tokenValid e t = false := by
  apply invalid_if_check_fails e t .additionalScope
  have h1 : t.additionalScope.isEmpty = false := by
    cases hl : t.additionalScope with
    | nil => exact absurd hl hne
    | cons a l => rfl
  simp [checkResult, additionalScopeOk, h1, h]

theorem accepted_subject_is_peer (e : VerifyEnv) (t : AccessToken) (peer : String)
    (hp : e.peerId = some peer) (h : tokenValid e t = true) : t.subject = peer := by
  have := valid_implies_check e t h .subject
  simpa [checkResult, subjectOk, hp] using this

/-! ### Consumer side token cache (clause 13.4.1.1.2, steps 1a.3 and 1b.3) -/

/-- Tokens stored by a consumer. A stored token is reused only while valid, for
the producer type (or instance) and the service in its claims. -/
abbrev TokenCache := List AccessToken

def reusableForInstance (now : Nat) (t : AccessToken) (producerId service : String) : Bool :=
  now < t.expiry && t.audienceIds.contains producerId && t.scope.contains service

def cacheLookup (now : Nat) (cache : TokenCache) (producerType service : String) :
    Option AccessToken :=
  cache.find? fun t => reusable now t producerType service

def cacheInstanceLookup (now : Nat) (cache : TokenCache) (producerId service : String) :
    Option AccessToken :=
  cache.find? fun t => reusableForInstance now t producerId service

def pruneExpired (now : Nat) (cache : TokenCache) : TokenCache :=
  cache.filter fun t => decide (now < t.expiry)

theorem cache_hit_is_valid (now : Nat) (c : TokenCache) (pt s : String) (t : AccessToken)
    (h : cacheLookup now c pt s = some t) :
    t ∈ c ∧ now < t.expiry ∧ t.scope.contains s = true := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have h2 := List.find?_some h
  simp only [reusable, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, h2.2⟩

theorem cache_instance_hit_is_valid (now : Nat) (c : TokenCache) (pid s : String)
    (t : AccessToken) (h : cacheInstanceLookup now c pid s = some t) :
    t ∈ c ∧ now < t.expiry ∧ t.audienceIds.contains pid = true := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have h2 := List.find?_some h
  simp only [reusableForInstance, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, h2.1.2⟩

theorem expired_never_reused (now : Nat) (t : AccessToken) (pt s : String)
    (h : t.expiry ≤ now) : reusable now t pt s = false := by
  have hn : ¬ now < t.expiry := Nat.not_lt.mpr h
  simp [reusable, hn]

theorem pruned_all_valid (now : Nat) (c : TokenCache) (t : AccessToken)
    (h : t ∈ pruneExpired now c) : now < t.expiry := by
  have := (List.mem_filter.mp h).2
  simpa using this


/-! ## Several NRFs and roaming (clauses 13.4.1.1.3 to 13.4.1.2.2) -/

@[req "REQ-33501-13.4.1.1.3-001" "REQ-33501-13.4.1.1.3-002" "REQ-33501-13.4.1.1.3-003"]
def forwardToNrf (verified : Bool) (next : Option String) : Option String :=
  if verified then next else none

/-- In roaming and interconnect the consumer's NRF authenticates the consumer and
the producer's NRF generates the token. -/
structure InterPlmnRoles where
  authenticates : String := "consumer PLMN NRF"
  generates : String := "producer PLMN NRF"
  deriving DecidableEq, Repr

@[req "REQ-33501-13.4.1.1A-001" "REQ-33501-13.4.1.1A-002" "REQ-33501-13.4.1.1A-003" "REQ-33501-13.4.1.1A-004"]
def interconnectRoles : InterPlmnRoles := {}

@[req "REQ-33501-13.4.1.2.1-001" "REQ-33501-13.4.1.2.1-002" "REQ-33501-13.4.1.2.1-003" "REQ-33501-13.4.1.2.1-004"]
def roamingRoles : InterPlmnRoles := { authenticates := "vNRF", generates := "hNRF" }

@[req "REQ-33501-13.4.1.1A-005" "REQ-33501-13.4.1.1A-006"]
def consumerNrfAccepts (cert : NfCertificate) (q : TokenRequest) : Bool :=
  matchesCertificate cert q

/-- The vNRF verifies, then forwards the request with what it got to the hNRF. -/
@[req "REQ-33501-13.4.1.2.2-001" "REQ-33501-13.4.1.2.2-002" "REQ-33501-13.4.1.2.2-003" "REQ-33501-13.4.1.2.2-004"]
def vnrfForward (cert : NfCertificate) (q : TokenRequest) : Option TokenRequest :=
  if matchesCertificate cert q then some q else none

@[req "REQ-33501-13.4.1.2.2-005" "REQ-33501-13.4.1.2.2-006" "REQ-33501-13.4.1.2.2-007" "REQ-33501-13.4.1.2.2-008"]
def hnrfGrant (nrfId : String) (now lifetime : Nat) (authorized : TokenRequest → Bool)
    (q : TokenRequest) : Option AccessToken :=
  nrfGrant nrfId now lifetime authorized ⟨q.consumerId, q.consumerType, q.consumerPlmn.toList⟩ q

@[req "REQ-33501-13.4.1.2.2-009" "REQ-33501-13.4.1.2.2-010" "REQ-33501-13.4.1.2.2-011" "REQ-33501-13.4.1.2.2-012"]
def withPlmnIds (supported : Bool) (consumer producer : String) (q : TokenRequest) : TokenRequest :=
  if supported then { q with consumerPlmn := some consumer, producerPlmn := some producer } else q

@[req "REQ-33501-13.4.1.2.2-013" "REQ-33501-13.4.1.2.2-014" "REQ-33501-13.4.1.2.2-015" "REQ-33501-13.4.1.2.2-016"]
def vnrfRelay (response : Option AccessToken) : Option AccessToken := response

@[req "REQ-33501-13.4.1.2.2-017" "REQ-33501-13.4.1.2.2-018" "REQ-33501-13.4.1.2.2-019" "REQ-33501-13.4.1.2.2-020"]
def roamingInstanceRequest (q : TokenRequest) (producer targetPlmn requesterPlmn : String) :
    TokenRequest :=
  { q with producerIds := [producer], producerPlmn := some targetPlmn,
           consumerPlmn := some requesterPlmn }

@[req "REQ-33501-13.4.1.2.2-021" "REQ-33501-13.4.1.2.2-022" "REQ-33501-13.4.1.2.2-023" "REQ-33501-13.4.1.2.2-024"]
def hnrfInstanceGrant (nrfId : String) (now lifetime : Nat) (authorized : TokenRequest → Bool)
    (q : TokenRequest) : Option AccessToken := hnrfGrant nrfId now lifetime authorized q

@[req "REQ-33501-13.4.1.2.2-025" "REQ-33501-13.4.1.2.2-026" "REQ-33501-13.4.1.2.2-027" "REQ-33501-13.4.1.2.2-028"]
def relayInstanceToken (response : Option AccessToken) : Option AccessToken := vnrfRelay response

/-- The producer checks the producer PLMN claim (in `claimsOk`); the pSEPP
checks the consumer PLMN or SNPN claim against the remote peer. -/
@[req "REQ-33501-13.4.1.2.2-029" "REQ-33501-13.4.1.2.2-030" "REQ-33501-13.4.1.2.2-031" "REQ-33501-13.4.1.2.2-032"]
def pSeppAccepts (remotePlmn : String) (t : AccessToken) : Bool :=
  (t.consumerPlmn.map (· == remotePlmn)).getD true

@[req "REQ-33501-13.4.1.2.2-033"]
def pSeppAcceptsSnpn (remoteSnpn : String) (t : AccessToken) : Bool := pSeppAccepts remoteSnpn t

theorem foreign_consumer_rejected (r x : String) (t : AccessToken) (h : t.consumerPlmn = some x)
    (ne : x ≠ r) : pSeppAccepts r t = false := by
  simp [pSeppAccepts, h, ne]

/-! ## Service requests with tokens and assertions (clause 13.4.1.3) -/

/-- The audience a CCA must carry: the producer type on a service request, plus
"NRF" when the SCP may reselect or must fetch the token itself. -/
@[req "REQ-33501-13.4.1.3.1.1-001" "REQ-33501-13.4.1.3.1.1-002" "REQ-33501-13.4.1.3.1.1-003" "REQ-33501-13.4.1.3.1.1-004"]
def ccaAudience (producerType : String) (scpMayUseNrf : Bool) : List String :=
  if scpMayUseNrf then [producerType, "NRF"] else [producerType]

@[req "REQ-33501-13.4.1.3.1.1-005" "REQ-33501-13.4.1.3.1.1-006"]
theorem reselection_adds_nrf (p : String) : "NRF" ∈ ccaAudience p true := by simp [ccaAudience]

structure ServiceRequest where
  token : Option AccessToken
  cca : Option Cca
  discovery : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-33501-13.4.1.3.1.2-001" "REQ-33501-13.4.1.3.1.2-002" "REQ-33501-13.4.1.3.1.2-003" "REQ-33501-13.4.1.3.1.2-004"]
def tokenRequestCca (cca : Option Cca) : List String :=
  (cca.map (·.audience)).getD []

@[req "REQ-33501-13.4.1.3.1.2-005" "REQ-33501-13.4.1.3.1.2-006" "REQ-33501-13.4.1.3.1.2-007" "REQ-33501-13.4.1.3.1.2-008"]
def serviceRequest (token : AccessToken) (cca : Option Cca) : ServiceRequest := ⟨some token, cca, none⟩

/-- With delegated discovery the consumer may send no token, or discovery
parameters when its token expired. -/
@[req "REQ-33501-13.4.1.3.2-001" "REQ-33501-13.4.1.3.2-002" "REQ-33501-13.4.1.3.2-003" "REQ-33501-13.4.1.3.2-004"]
def delegatedRequest (now : Nat) (cached : Option AccessToken) (cca : Option Cca)
    (params : String) : ServiceRequest :=
  match cached with
  | some t => if now < t.expiry then ⟨some t, cca, none⟩ else ⟨none, cca, some params⟩
  | none => ⟨none, cca, some params⟩

theorem expired_token_not_sent (now : Nat) (t : AccessToken) (c p) (h : t.expiry ≤ now) :
    (delegatedRequest now (some t) c p).token = none := by
  simp [delegatedRequest, Nat.not_lt.mpr h]

/-- The SCP reuses a supplied or cached token, else asks the NRF with the CCA,
and may return the token for reuse. -/
@[req "REQ-33501-13.4.1.3.2-005" "REQ-33501-13.4.1.3.2-006" "REQ-33501-13.4.1.3.2-007" "REQ-33501-13.4.1.3.2-008"]
def scpToken (r : ServiceRequest) (cached : Option AccessToken)
    (fetch : Option Cca → Option AccessToken) : Option AccessToken :=
  (r.token.or cached).or (fetch r.cca)

/-- A source NF passes its token with the subscriptions it hands over. -/
@[req "REQ-33501-13.4.1.4-001" "REQ-33501-13.4.1.4-002"]
def transferContext {α : Type} (subscriptions : α) (token : Option AccessToken) :
    α × Option AccessToken := (subscriptions, token)

/-! ## Security capability negotiation between SEPPs (clause 13.5) -/

inductive N32Mechanism where
  | tls
  | prins
  | other
  deriving DecidableEq, Repr

/-- Negotiation is needed before any N32-f signalling and after an update. -/
@[req "REQ-33501-13.5-001" "REQ-33501-13.5-002"]
def needsNegotiation (agreed : Option N32Mechanism) (updated : Bool) : Bool :=
  agreed.isNone || updated

@[req "REQ-33501-13.5-003" "REQ-33501-13.5-004" "REQ-33501-13.5-005"]
def n32cChannel : Protection := .full

/-- The responder selects, by local policy, a mechanism both support; here the
first of the initiator's priority order. -/
@[req "REQ-33501-13.5-006" "REQ-33501-13.5-007" "REQ-33501-13.5-008" "REQ-33501-13.5-009"]
def negotiate (mine theirs : List N32Mechanism) : Option N32Mechanism :=
  theirs.find? mine.contains

inductive AfterNegotiation where
  | prinsContext
  | tlsForwarding
  | terminate
  deriving DecidableEq, Repr

@[req "REQ-33501-13.5-010" "REQ-33501-13.5-011" "REQ-33501-13.5-012"]
def afterNegotiation : N32Mechanism → AfterNegotiation
  | .prins => .prinsContext
  | .tls => .tlsForwarding
  | .other => .terminate

theorem negotiated_is_common (m t : List N32Mechanism) (x : N32Mechanism)
    (h : negotiate m t = some x) : x ∈ t ∧ x ∈ m := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

end FiveGLean.TS33501
