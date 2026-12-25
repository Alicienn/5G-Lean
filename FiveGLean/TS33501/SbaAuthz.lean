/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.N32f

/-!
# TS 33.501 clauses 13.3 to 13.5: authentication and authorization in the
service based architecture

The NRF is the OAuth 2.0 authorization server. The model covers peer
authentication, client credentials assertions, how an NRF verifies a token
request and grants a token, directly or through a second NRF, how a producer
verifies the token, the service requests through an SCP and the security
capability negotiation between SEPPs. Signatures and MACs are parameters.

The JWS profile and the certificate profile of TS 33.210 [3] are not modelled.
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
def directAuth (transportProtection : Bool) : PeerAuth :=
  if transportProtection then .transportLayer else .implicit

/-- The pairs of entities of clause 13.3 inside one PLMN. -/
inductive SbaPair where
  | nfNrf | nfNf | seppNf | seppScp | scpNf | scpScp
  deriving DecidableEq, Repr

/-- The method used between a pair in direct communication; an SCP and a
co-located NF may rely on the co-location. -/
def peerAuth (pair : SbaPair) (transportProtection coLocated : Bool) : PeerAuth :=
  if pair == .scpNf && coLocated then .implicit else directAuth transportProtection

/-- A service layer message is taken on an interface only after the two ends authenticated
each other: by the transport layer when it is the method, implicitly otherwise. -/
def serviceMessageAccepted (method : PeerAuth) (transportAuthenticated : Bool) : Bool :=
  match method with
  | .transportLayer => transportAuthenticated
  | .implicit => true
  | .clientAssertion => false

#guard !serviceMessageAccepted (directAuth true) false
#guard serviceMessageAccepted (directAuth false) false

/-- A service layer message is exchanged only once the two ends have mutually authenticated: with
transport layer protection by that layer, before the message; without it the authentication is
implicit. -/
@[req "REQ-33501-13.3.6-001" "REQ-33501-13.3.7-001"]
theorem service_messages_only_after_mutual_authentication
    (transportProtection transportAuthenticated : Bool) :
    serviceMessageAccepted (directAuth transportProtection) transportAuthenticated = true ↔
      (transportProtection = true → transportAuthenticated = true) := by
  cases transportProtection <;> cases transportAuthenticated <;> decide

/-- What may authenticate an SCP and a network function: the method of the transport
protection, and, when they are co-located, the co-location. -/
def scpNfAllows (transportProtection coLocated : Bool) (method : PeerAuth) : Bool :=
  method == directAuth transportProtection || (coLocated && method == .implicit)

/-- Co-location allows implicit authentication and does not exclude that of the transport
layer. -/
theorem co_location_allows_implicit :
    scpNfAllows true true .implicit = true ∧ scpNfAllows true true .transportLayer = true ∧
      scpNfAllows true false .implicit = false := by
  decide

/-- A co-located SCP and network function may rely on the co-location as implicit authentication,
and may still use the authentication of the transport layer. -/
@[req "REQ-33501-13.3.6-004"]
theorem co_located_scp_and_nf_may_authenticate_implicitly (transportProtection : Bool) :
    scpNfAllows (transportProtection := transportProtection) (coLocated := true)
        (method := .implicit) = true ∧
      scpNfAllows (transportProtection := true) (coLocated := true)
        (method := .transportLayer) = true := by
  cases transportProtection <;> decide

/-- The two requirements between an SCP and a network function, mutual authentication and
protection of the communication, are met by the transport layer or by co-location. -/
def scpNfRequirementsMet (coLocated mutuallyAuthenticated secured : Bool) : Bool :=
  coLocated || (mutuallyAuthenticated && secured)

/-- Co-location satisfies both requirements; without it each has to be met. -/
@[req "REQ-33501-5.9.2.4-004"]
theorem co_location_satisfies_both (mutuallyAuthenticated secured : Bool) :
    scpNfRequirementsMet true mutuallyAuthenticated secured = true ∧
      (scpNfRequirementsMet false mutuallyAuthenticated secured = true ↔
        mutuallyAuthenticated = true ∧ secured = true) := by
  simp [scpNfRequirementsMet]

/-- Between an NF and the NRF in direct communication: the authentication of the transport layer
protection when it is used, else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.1.1-003" "REQ-33501-13.3.1.1-004"]
theorem nf_and_nrf_authentication_method (coLocated : Bool) :
    peerAuth (pair := .nfNrf) (transportProtection := true) (coLocated := coLocated) =
        .transportLayer ∧
      peerAuth (pair := .nfNrf) (transportProtection := false) (coLocated := coLocated) =
        .implicit := by
  cases coLocated <;> decide

/-- Between two network functions in direct communication: the authentication of the transport layer
protection when it is used, else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.2.1-002" "REQ-33501-13.3.2.1-003"]
theorem nfs_authentication_method (coLocated : Bool) :
    peerAuth (pair := .nfNf) (transportProtection := true) (coLocated := coLocated) =
        .transportLayer ∧
      peerAuth (pair := .nfNf) (transportProtection := false) (coLocated := coLocated) =
        .implicit := by
  cases coLocated <;> decide

/-- Between the SEPP and a network function in direct communication: the authentication of the transport layer
protection when it is used, else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.3-002" "REQ-33501-13.3.3-003"]
theorem sepp_and_nf_authentication_method (coLocated : Bool) :
    peerAuth (pair := .seppNf) (transportProtection := true) (coLocated := coLocated) =
        .transportLayer ∧
      peerAuth (pair := .seppNf) (transportProtection := false) (coLocated := coLocated) =
        .implicit := by
  cases coLocated <;> decide

/-- Between the SEPP and the SCP in direct communication: the authentication of the transport layer
protection when it is used, else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.4-002" "REQ-33501-13.3.4-003"]
theorem sepp_and_scp_authentication_method (coLocated : Bool) :
    peerAuth (pair := .seppScp) (transportProtection := true) (coLocated := coLocated) =
        .transportLayer ∧
      peerAuth (pair := .seppScp) (transportProtection := false) (coLocated := coLocated) =
        .implicit := by
  cases coLocated <;> decide

/-- Between an SCP and a network function that are not co-located: the authentication of the
transport layer protection when it is used, else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.6-002" "REQ-33501-13.3.6-003"]
theorem scp_and_nf_authentication_method :
    peerAuth (pair := .scpNf) (transportProtection := true) (coLocated := false) =
        .transportLayer ∧
      peerAuth (pair := .scpNf) (transportProtection := false) (coLocated := false) =
        .implicit := by
  decide

/-- Between two SCPs: the authentication of the transport layer protection when it is used,
else implicit, by NDS/IP or physical security. -/
@[req "REQ-33501-13.3.7-002" "REQ-33501-13.3.7-003"]
theorem two_scps_authentication_method (coLocated : Bool) :
    peerAuth (pair := .scpScp) (transportProtection := true) (coLocated := coLocated) =
        .transportLayer ∧
      peerAuth (pair := .scpScp) (transportProtection := false) (coLocated := coLocated) =
        .implicit := by
  cases coLocated <;> decide

/-- Token based authorization requires transport layer protection. -/
@[req "REQ-33501-13.3.2.1-004"]
def validDeployment (tokenBased transportProtection : Bool) : Bool :=
  !tokenBased || transportProtection

theorem tokens_need_tls (p : Bool) (h : validDeployment true p = true) : p = true := by
  simpa [validDeployment] using h

/-- How the pairs of entities authenticate in indirect communication between two NFs. -/
structure IndirectNfAuthentication where
  consumerAndProducer : PeerAuth
  consumerAndScp : PeerAuth
  scpAndProducer : PeerAuth
  deriving DecidableEq, Repr

/-- The consumer and the producer authenticate implicitly. They rely on the two hops through the
SCP, each authenticated by the transport layer protection where it is used, else implicitly, by
NDS/IP or physical security. -/
@[req "REQ-33501-13.3.2.2-001"]
def indirectNfAuthentication (protectionToScp protectionToProducer : Bool) :
    IndirectNfAuthentication where
  consumerAndProducer := .implicit
  consumerAndScp := if protectionToScp then .transportLayer else .implicit
  scpAndProducer := if protectionToProducer then .transportLayer else .implicit

/-- What a receiver does with a message: an unauthenticated sender gets error
handling, possibly an error message, whichever side it is. -/
def onMessage {α : Type} (authenticated : Bool) (handle : α) (error : α) : α :=
  if authenticated then handle else error

/-- What a receiver did with a message of a peer. -/
inductive Handled (β : Type) where
  | processed (result : β)
  /-- error handling, with or without an error message sent back -/
  | rejected (errorMessageSent : Bool)

/-- A message of an unauthenticated peer, NF or NRF, is not processed: the receiver does its
error handling and sends an error message or not, as it chooses. -/
@[req "REQ-33501-13.3.2.4-001" "REQ-33501-13.3.1.3-001" "REQ-33501-13.3.1.3-002"]
def receiveFromPeer {α β : Type} (peerAuthenticated sendsError : Bool) (process : α → β)
    (message : α) : Handled β :=
  if peerAuthenticated then .processed (process message) else .rejected sendsError

/-- Which of the SEPP and an SCP has authenticated the other. -/
structure SeppScpAuthentication where
  seppAuthenticatedScp : Bool
  scpAuthenticatedSepp : Bool

/-- The two ways a request goes between an SCP and the SEPP. -/
inductive RequestDirection where
  | incoming
  | outgoing
  deriving DecidableEq, Repr

/-- A request is forwarded between the SCP and the SEPP, either way, once the two have
authenticated each other. -/
def forwardBetweenScpAndSepp {α : Type} (auth : SeppScpAuthentication)
    (direction : RequestDirection) (request : α) : Option (RequestDirection × α) :=
  if auth.seppAuthenticatedScp && auth.scpAuthenticatedSepp then some (direction, request)
  else none

/-- The SCP and the SEPP have mutually authenticated whenever an incoming or an outgoing request
is forwarded. -/
@[req "REQ-33501-13.3.4-004"]
theorem scp_and_sepp_forward_only_after_mutual_authentication {α : Type}
    (auth : SeppScpAuthentication) (request : α) :
    ∀ direction ∈ [RequestDirection.incoming, .outgoing],
      ((forwardBetweenScpAndSepp auth direction request).isSome = true ↔
        auth.seppAuthenticatedScp = true ∧ auth.scpAuthenticatedSepp = true) := by
  intro direction _
  obtain ⟨a, b⟩ := auth
  cases a <;> cases b <;> simp [forwardBetweenScpAndSepp]

/-- Which of the SEPP and a network function has authenticated the other. -/
structure SeppNfAuthentication where
  seppAuthenticatedNf : Bool
  nfAuthenticatedSepp : Bool

/-- The two ways a message goes through the SEPP. -/
inductive SeppRelay where
  | fromNfToOtherPlmn
  | fromOtherPlmnToNf
  deriving DecidableEq, Repr

/-- The SEPP forwards a message, either way, once it and the network function have authenticated
each other. -/
def seppForwards {α : Type} (auth : SeppNfAuthentication) (relay : SeppRelay) (message : α) :
    Option (SeppRelay × α) :=
  if auth.seppAuthenticatedNf && auth.nfAuthenticatedSepp then some (relay, message) else none

/-- The network function and the SEPP have mutually authenticated whenever a message of the
network function goes to another PLMN, or a message from another PLMN goes to it. -/
@[req "REQ-33501-13.3.3-004"]
theorem sepp_forwards_either_way_only_after_mutual_authentication {α : Type}
    (auth : SeppNfAuthentication) (message : α) :
    ∀ relay ∈ [SeppRelay.fromNfToOtherPlmn, .fromOtherPlmnToNf],
      ((seppForwards auth relay message).isSome = true ↔
        auth.seppAuthenticatedNf = true ∧ auth.nfAuthenticatedSepp = true) := by
  intro relay _
  obtain ⟨a, b⟩ := auth
  cases a <;> cases b <;> simp [seppForwards]

inductive NrfOp where
  | discovery | registration | accessToken
  deriving DecidableEq, Repr

/-- The NRF serves discovery, registration and token requests only of an
authenticated NF that is authorized for the operation. -/
@[req "REQ-33501-13.3.1.3-003" "REQ-33501-5.9.2.1-002"]
def nrfProcess {α : Type} (authenticated : Bool) (authorized : NrfOp → Bool) (op : NrfOp)
    (handle error : α) : α :=
  if authenticated && authorized op then handle else error

/-- Which of the NRF and an NF has authenticated the other. -/
structure NfNrfAuthentication where
  nrfAuthenticatedNf : Bool
  nfAuthenticatedNrf : Bool

/-- Whether a discovery, registration or access token exchange of an NF with the NRF takes
place. -/
def nfNrfExchangeProceeds (auth : NfNrfAuthentication) (_operation : NrfOp) : Bool :=
  auth.nrfAuthenticatedNf && auth.nfAuthenticatedNrf

/-- During discovery, registration and access token request the NRF and the NF have
authenticated each other. -/
@[req "REQ-33501-13.3.1.1-001"]
theorem nrf_and_nf_authenticate_each_other (auth : NfNrfAuthentication) :
    ∀ operation ∈ [NrfOp.discovery, .registration, .accessToken],
      (nfNrfExchangeProceeds auth operation = true ↔
        auth.nrfAuthenticatedNf = true ∧ auth.nfAuthenticatedNrf = true) := by
  intro operation _
  simp [nfNrfExchangeProceeds]

/-! ### NF profiles and discovery (clause 13.3.1.3) -/

/-- What the NRF stores of a registered NF. The additional scope gives, per
consumer NF type or NF instance ID, allowed (resource, action) pairs. -/
structure NfProfile where
  instanceId : String
  nfType : String
  plmns : List String := []
  allowedNfTypes : List String := []
  allowedPlmns : List String := []
  allowedSlices : List String := []
  nfSetId : Option String := none
  additionalScope : List (String × (String × String)) := []
  deriving DecidableEq, Repr

/-- The authorization parameters of a producer profile: the consumer's NF type
and, when roaming, its serving network. -/
@[req "REQ-33501-13.3.1.3-006"]
def discoveryAllowed (p : NfProfile) (consumerType : String) (servingPlmn : Option String) :
    Bool :=
  (p.allowedNfTypes.isEmpty || p.allowedNfTypes.contains consumerType) &&
    (servingPlmn.map fun s => p.allowedPlmns.isEmpty || p.allowedPlmns.contains s).getD true

/-- Discovery: the instances the consumer may discover, or an error when there
is none. -/
def nrfDiscovery (profiles : List NfProfile) (producerType consumerType : String)
    (servingPlmn : Option String) : Option (List NfProfile) :=
  let found := profiles.filter fun p =>
    p.nfType == producerType && discoveryAllowed p consumerType servingPlmn
  if found.isEmpty then none else some found

@[req "REQ-33501-13.3.1.3-004" "REQ-33501-13.3.1.3-005"]
theorem discovery_only_authorized (profiles : List NfProfile) (pt ct : String)
    (s : Option String) :
    (∀ l, nrfDiscovery profiles pt ct s = some l →
      ∀ p ∈ l, p ∈ profiles ∧ discoveryAllowed p ct s = true) ∧
    ((∀ p ∈ profiles, discoveryAllowed p ct s = false) →
      nrfDiscovery profiles pt ct s = none) := by
  constructor
  · intro l h p hp
    simp only [nrfDiscovery] at h
    split at h
    · simp at h
    · obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      simp only [Bool.and_eq_true] at h2
      exact ⟨h1, h2.2⟩
  · intro h
    have : profiles.filter (fun p => p.nfType == pt && discoveryAllowed p ct s) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      simp [h p hp]
    simp [nrfDiscovery, this]

/-- What the NRF sends back to a discovery request. -/
inductive DiscoveryAnswer where
  | authorizedInstances (profiles : List NfProfile)
  | errorMessage
  deriving DecidableEq, Repr

def discoveryAnswer (profiles : List NfProfile) (producerType consumerType : String)
    (servingPlmn : Option String) : DiscoveryAnswer :=
  match nrfDiscovery profiles producerType consumerType servingPlmn with
  | some found => .authorizedInstances found
  | none => .errorMessage

/-- A consumer that may discover none of the expected instances gets an error message. -/
@[req "REQ-33501-13.3.1.3-007"]
theorem discovery_of_no_authorized_instance_gets_error (profiles : List NfProfile)
    (producerType consumerType : String) (servingPlmn : Option String)
    (notAllowed : ∀ p ∈ profiles, p.nfType = producerType →
      discoveryAllowed p consumerType servingPlmn = false) :
    discoveryAnswer profiles producerType consumerType servingPlmn = .errorMessage := by
  have : profiles.filter (fun p =>
      p.nfType == producerType && discoveryAllowed p consumerType servingPlmn) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [Bool.and_eq_true, beq_iff_eq, not_and, Bool.not_eq_true]
    exact notAllowed p hp
  simp [discoveryAnswer, nrfDiscovery, this]

/-- A local authorization policy: the (consumer, service) pairs that a producer authorizes. -/
structure LocalAuthorizationPolicy where
  authorized : List (String × String)

/-- What an NF Service Producer does with a service request. -/
inductive LocalPolicyAnswer where
  | accessToServiceApiGranted
  | refused
  deriving DecidableEq, Repr

/-- Without token based authorization the producer checks the consumer against its local policy;
with it, the token decides. -/
def producerAnswer (tokenBasedAuthorization : Bool) (localPolicy : LocalAuthorizationPolicy)
    (consumer service : String) (tokenAccepted : Bool) : LocalPolicyAnswer :=
  if tokenBasedAuthorization then
    (if tokenAccepted then .accessToServiceApiGranted else .refused)
  else if localPolicy.authorized.contains (consumer, service) then .accessToServiceApiGranted
  else .refused

/-- Without token based authorization, a consumer is granted access to the service API exactly
when the local policy of the producer authorizes it for that service. -/
@[req "REQ-33501-13.3.0-001" "REQ-33501-13.3.0-002"]
theorem without_tokens_producer_checks_its_local_policy (localPolicy : LocalAuthorizationPolicy)
    (consumer service : String) (tokenAccepted : Bool) :
    producerAnswer (tokenBasedAuthorization := false) localPolicy consumer service tokenAccepted =
        .accessToServiceApiGranted ↔
      (consumer, service) ∈ localPolicy.authorized := by
  simp [producerAnswer]

/-- An SCP co-located with the NF relies on the co-location. -/
theorem scp_colocation_suffices (transportProtection : Bool) :
    peerAuth .scpNf transportProtection true = .implicit := by
  cases transportProtection <;> rfl

/-! ## Client credentials assertion (clause 13.3.8) -/

structure CcaClaims where
  subject : String
  issuedAt : Nat
  expiresAt : Nat
  audience : List String
  deriving DecidableEq, Repr

/-- The certificate by reference (`x5u`) or as a chain (`x5c`). -/
inductive CertRef where
  | x5u (url : String)
  | x5c (chain : List (List UInt8))
  deriving DecidableEq, Repr

/-- A JWT of the claims with its JWS signature. -/
structure Cca where
  claims : CcaClaims
  certificate : CertRef
  signature : List UInt8
  deriving DecidableEq, Repr

/-- The NF signs with its private key. A JWT is a JWS in compact serialization (RFC 7519),
so the signature covers the protected header, hence `x5u` or `x5c`, as well as the claims
(RFC 7515). -/
@[req "REQ-33501-13.3.8.2-001" "REQ-33501-13.3.8.2-006"]
def makeCca (sign : CertRef → CcaClaims → List UInt8) (certificate : CertRef)
    (nfInstance : String)
    (now lifetime : Nat) (audience : List String) : Cca :=
  let c : CcaClaims := ⟨nfInstance, now, now + lifetime, audience⟩
  ⟨c, certificate, sign certificate c⟩

/-- The signed CCA carries the certificate used for signing, by URL (`x5u`) or as a chain
(`x5c`). -/
@[req "REQ-33501-13.3.8.2-007" "REQ-33501-13.3.8.2-008" "REQ-33501-13.3.8.2-009"]
theorem makeCca_certificate (sign : CertRef → CcaClaims → List UInt8) (cert : CertRef)
    (nf : String) (now life : Nat) (aud : List String) :
    let c := makeCca sign cert nf now life aud
    ((∃ url, c.certificate = .x5u url) ∨ ∃ chain, c.certificate = .x5c chain) ∧
      c.signature = sign c.certificate c.claims := by
  cases cert with
  | x5u url => exact ⟨.inl ⟨url, rfl⟩, rfl⟩
  | x5c chain => exact ⟨.inr ⟨chain, rfl⟩, rfl⟩

/-- The CCA names the consumer instance, its issue and expiry times and the NF
types of the audience. -/
@[req "REQ-33501-13.3.8.2-002"]
theorem makeCca_claims (sign : CertRef → CcaClaims → List UInt8) (cert : CertRef) (nf : String)
    (now life : Nat) (aud : List String) :
    (makeCca sign cert nf now life aud).claims = ⟨nf, now, now + life, aud⟩ := rfl

/-- The claims of a CCA: the NF instance ID of the consumer as subject, the timestamp `iat`, the
expiration time `exp` and the expected audience. -/
@[req "REQ-33501-13.3.8.2-003" "REQ-33501-13.3.8.2-004" "REQ-33501-13.3.8.2-005"]
theorem makeCca_subject_times_audience (sign : CertRef → CcaClaims → List UInt8)
    (cert : CertRef) (nfInstance : String) (now lifetime : Nat) (audience : List String) :
    let claims := (makeCca sign cert nfInstance now lifetime audience).claims
    claims.subject = nfInstance ∧ claims.issuedAt = now ∧
      claims.expiresAt = now + lifetime ∧ claims.audience = audience :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Who verifies a CCA: the NRF, or a producer, which may or may not also check
the issue time. -/
inductive CcaReceiver where
  | nrf
  | producer (nfType : String) (checksIssuedAt : Bool)
  deriving DecidableEq, Repr

def CcaReceiver.nfType : CcaReceiver → String
  | .nrf => "NRF"
  | .producer t _ => t

def CcaReceiver.checksIssuedAt : CcaReceiver → Bool
  | .nrf => true
  | .producer _ b => b

/-- What a receiver knows about certificates: signature verification and the NF
instance ID in the certificate. -/
structure CertStore where
  verify : CertRef → CcaClaims → List UInt8 → Bool
  instanceId : CertRef → String

/-- The receiver validates the signature and the expiry time, the issue time
(the NRF always), its own type in the audience and the instance ID against the
certificate. -/
@[req "REQ-33501-13.3.8.3-001" "REQ-33501-13.3.8.3-002" "REQ-33501-13.3.8.3-003"
  "REQ-33501-13.3.8.3-004"]
def verifyCca (certs : CertStore) (receiver : CcaReceiver) (now : Nat) (c : Cca) : Bool :=
  certs.verify c.certificate c.claims c.signature && decide (now < c.claims.expiresAt) &&
    (!receiver.checksIssuedAt || decide (c.claims.issuedAt ≤ now)) &&
    c.claims.audience.contains receiver.nfType &&
    certs.instanceId c.certificate == c.claims.subject

/-- How the NRF authenticates an NF in indirect communication: by the mutual authentication of
the transport layer protection, or else by a client credentials assertion that it verifies.
Nothing else authenticates the NF. -/
@[req "REQ-33501-13.3.1.2-002" "REQ-33501-13.3.1.2-003"]
def indirectNrfMethod (certs : CertStore) (now : Nat)
    (transportLayerMutuallyAuthenticated : Bool) (assertion : Option Cca) : Option PeerAuth :=
  if transportLayerMutuallyAuthenticated then some .transportLayer
  else if assertion.any (verifyCca certs .nrf now) then some .clientAssertion
  else none

/-- In indirect communication an NF and the NRF use one of the two listed methods. -/
@[req "REQ-33501-13.3.1.2-001"]
theorem indirect_nrf_method_is_transport_layer_or_client_assertion (certs : CertStore)
    (now : Nat) (transportLayerMutuallyAuthenticated : Bool) (assertion : Option Cca)
    (method : PeerAuth)
    (used : indirectNrfMethod certs now transportLayerMutuallyAuthenticated assertion =
      some method) :
    method = .transportLayer ∨ method = .clientAssertion := by
  unfold indirectNrfMethod at used
  split at used
  · exact .inl (Option.some.inj used).symm
  · split at used
    · exact .inr (Option.some.inj used).symm
    · simp at used

/-! ## OAuth 2.0 roles and tokens (clause 13.4.1) -/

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

@[req "REQ-33501-13.4.1.1.1-001" "REQ-33501-13.4.1.1.1-002" "REQ-33501-13.4.1.1.1-003"
]
def oauthRole : NfRole → OAuthRole
  | .nrf => .authorizationServer
  | .consumer => .client
  | .producer => .resourceServer

/-- The OAuth 2.0 role of an NF of PLMN `plmn` when a consumer in `cPlmn` (the
visited PLMN when roaming) uses a service of a producer in `pPlmn` (the home
PLMN). An NF of another PLMN has no consumer or producer role in the access. -/
@[req "REQ-33501-13.4.1.1A-003" "REQ-33501-13.4.1.1A-004" "REQ-33501-13.4.1.2.1-003"
  "REQ-33501-13.4.1.2.1-004"]
def interPlmnRole (cPlmn pPlmn plmn : String) : NfRole → Option OAuthRole
  | .consumer => if plmn == cPlmn then some .client else none
  | .producer => if plmn == pPlmn then some .resourceServer else none
  | .nrf => some .authorizationServer

/-- The parameters of `Nnrf_AccessToken_Get`. `producerIds` is empty for a
request for an NF type and names the producers for a request for instances. -/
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
  additionalScope : List (String × String) := []
  nfServiceSetId : Option String := none
  consumerSlices : List String := []
  consumerSnpn : Option String := none
  grantType : String := "client_credentials"
  deriving DecidableEq, Repr

/-- The `Nnrf_AccessToken_Get` request a consumer sends for services of an NF
type: its instance ID and NF type, the expected producer NF type, the service
names and, optionally, additional scope. -/
@[req "REQ-33501-13.4.1.1.2-002" "REQ-33501-13.4.1.1.2-003"]
def tokenRequestForType (me : NfProfile) (producerType : String) (services : List String)
    (additional : List (String × String) := []) : TokenRequest :=
  { consumerId := me.instanceId, consumerType := me.nfType, scope := services,
    producerType := producerType, additionalScope := additional }

/-- The request for specific producer instances names them, the service and the
consumer instance. -/
def tokenRequestForInstances (me : NfProfile) (producerIds : List String)
    (producerType : String) (services : List String)
    (additional : List (String × String) := []) : TokenRequest :=
  { tokenRequestForType me producerType services additional with producerIds := producerIds }

/-- The request for specific producer instances includes their NF instance IDs, the expected NF
service names, the additional scope if any, and the NF instance ID of the consumer. -/
@[req "REQ-33501-13.4.1.1.2-020"]
theorem instance_request_names_producers_services_and_consumer (me : NfProfile)
    (producerIds : List String) (producerType : String) (services : List String)
    (additional : List (String × String)) :
    let q := tokenRequestForInstances me producerIds producerType services additional
    q.producerIds = producerIds ∧ q.scope = services ∧ q.additionalScope = additional ∧
      q.consumerId = me.instanceId :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The optional parameters of a request: S-NSSAIs or NSI IDs, NF set and NF
service set of the expected producers, S-NSSAIs and PLMN ID of the consumer. -/
structure TokenRequestOptions where
  producerSlices : List String := []
  nfSetId : Option String := none
  nfServiceSetId : Option String := none
  consumerSlices : List String := []
  consumerPlmn : Option String := none

/-- The consumer adds any of the optional parameters to its request. -/
@[req "REQ-33501-13.4.1.1.2-004" "REQ-33501-13.4.1.1.2-005" "REQ-33501-13.4.1.1.2-006"
  "REQ-33501-13.4.1.1.2-021"]
def withTokenOptions (q : TokenRequest) (o : TokenRequestOptions) : TokenRequest :=
  { q with slices := o.producerSlices, nfSetId := o.nfSetId,
           nfServiceSetId := o.nfServiceSetId, consumerSlices := o.consumerSlices,
           consumerPlmn := o.consumerPlmn }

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
  nfServiceSetId : Option String := none
  consumerSnpn : Option String := none
  deriving DecidableEq, Repr

/-- The identity of an NF, from its certificate or its profile. -/
structure NfCertificate where
  instanceId : String
  nfType : String
  plmns : List String
  deriving DecidableEq, Repr

/-- Instance ID, NF type and, if the request has it, PLMN ID match. -/
def matchesCertificate (c : NfCertificate) (q : TokenRequest) : Bool :=
  c.instanceId == q.consumerId && c.nfType == q.consumerType &&
    (q.consumerPlmn.map c.plmns.contains).getD true

def profileIdentity (p : NfProfile) : NfCertificate := ⟨p.instanceId, p.nfType, p.plmns⟩

/-- The parameters are verified against the certificate, or else the NF profile
of the consumer. If neither matches the request goes no further. -/
def verifiedIdentity (cert : NfCertificate) (profile : Option NfProfile) (q : TokenRequest) :
    Option NfCertificate :=
  if matchesCertificate cert q then some cert
  else (profile.map profileIdentity).filter (matchesCertificate · q)

/-- The NRF accepts the parameters of a request only when the NF instance ID, the NF type and, if
given, the PLMN ID match those of the consumer's certificate or those of its NF profile. -/
@[req "REQ-33501-13.4.1.1.2-007" "REQ-33501-13.4.1.1.2-022"]
theorem verified_parameters_match_certificate_or_profile (cert identity : NfCertificate)
    (profile : Option NfProfile) (q : TokenRequest)
    (verified : verifiedIdentity cert profile q = some identity) :
    (identity = cert ∨ profile.map profileIdentity = some identity) ∧
      identity.instanceId = q.consumerId ∧ identity.nfType = q.consumerType ∧
      ∀ plmn, q.consumerPlmn = some plmn → plmn ∈ identity.plmns := by
  have matched : matchesCertificate identity q = true ∧
      (identity = cert ∨ profile.map profileIdentity = some identity) := by
    unfold verifiedIdentity at verified
    split at verified
    · rename_i certificateMatches
      cases verified
      exact ⟨certificateMatches, .inl rfl⟩
    · obtain ⟨fromProfile, profileMatches⟩ := Option.filter_eq_some_iff.mp verified
      exact ⟨profileMatches, .inr fromProfile⟩
  simp only [matchesCertificate, Bool.and_eq_true, beq_iff_eq] at matched
  obtain ⟨⟨⟨sameId, sameType⟩, samePlmn⟩, source⟩ := matched
  refine ⟨source, sameId, sameType, fun plmn requested => ?_⟩
  simpa [requested] using samePlmn

theorem verifiedIdentity_matches (cert : NfCertificate) (p : Option NfProfile)
    (q : TokenRequest) (c : NfCertificate) (h : verifiedIdentity cert p q = some c) :
    matchesCertificate c q = true := by
  unfold verifiedIdentity at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    exact hc
  · exact (Option.filter_eq_some_iff.mp h).2

theorem instance_mismatch_not_processed (cert : NfCertificate) (p : Option NfProfile)
    (q : TokenRequest) (ids : List String) (h : cert.instanceId ≠ q.consumerId)
    (hp : ∀ x, p = some x → x.instanceId ≠ q.consumerId) :
    verifiedIdentity cert p { q with producerIds := ids } = none := by
  have h1 : matchesCertificate cert { q with producerIds := ids } = false := by
    simp [matchesCertificate, h]
  cases p with
  | none => simp [verifiedIdentity, h1]
  | some x =>
    have h2 : matchesCertificate (profileIdentity x) { q with producerIds := ids } = false := by
      simp [matchesCertificate, profileIdentity, hp x rfl]
    simp [verifiedIdentity, h1, h2, Option.filter]

/-- The producers a request is about: the named instances or those of the NF
type, narrowed by the requested slices and NF set. -/
def producersConsidered (producers : List NfProfile) (q : TokenRequest) : List NfProfile :=
  producers.filter fun p =>
    p.nfType == q.producerType &&
    (q.producerIds.isEmpty || q.producerIds.contains p.instanceId) &&
    (q.slices.isEmpty || p.allowedSlices.isEmpty || q.slices.any p.allowedSlices.contains) &&
    (q.nfSetId.map fun s => p.nfSetId == some s).getD true

/-- A producer restricted to slices is open only to a consumer serving one of
them. -/
@[req "REQ-33501-13.4.1.1.2-008" "REQ-33501-13.4.1.1.2-009" "REQ-33501-13.4.1.1.2-024"]
def sliceAllowed (p : NfProfile) (consumerSlices : List String) : Bool :=
  p.allowedSlices.isEmpty || consumerSlices.any p.allowedSlices.contains

/-- The NRF's authorization decision: its policy allows the services, and some
producer considered accepts the consumer's NF type and slices. -/
@[req "REQ-33501-13.4.1.1.2-023"]
def nrfAuthorize (producers : List NfProfile) (policy : TokenRequest → Bool)
    (q : TokenRequest) : Bool :=
  policy q && (producersConsidered producers q).any fun p =>
    sliceAllowed p q.consumerSlices &&
      (p.allowedNfTypes.isEmpty || p.allowedNfTypes.contains q.consumerType)

theorem authorization_checks_slices (producers : List NfProfile) (policy : TokenRequest → Bool)
    (q : TokenRequest) (h : nrfAuthorize producers policy q = true) :
    ∃ p ∈ producers, sliceAllowed p q.consumerSlices = true := by
  simp only [nrfAuthorize, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, p, hp, hs, _⟩ := h
  exact ⟨p, (List.mem_filter.mp hp).1, hs⟩

/-- A token is generated only for an authorized consumer whose parameters match
its identity. The token carries the claims: the NRF (issuer), the consumer (subject), the
producer type and instances (audience), the service names (scope), issue and expiry times, the
additional scope, slices, NF set and PLMN IDs. -/
@[req "REQ-33501-14.3.2-001"]
def nrfGrant (nrfId : String) (now lifetime : Nat) (authorized : TokenRequest → Bool)
    (cert : NfCertificate) (q : TokenRequest) : Option AccessToken :=
  if matchesCertificate cert q && authorized q then
    some { issuer := nrfId, subject := q.consumerId, audienceType := q.producerType,
           audienceIds := q.producerIds, scope := q.scope, expiry := now + lifetime,
           slices := q.slices, nfSetId := q.nfSetId, consumerPlmn := q.consumerPlmn,
           producerPlmn := q.producerPlmn, additionalScope := q.additionalScope,
           issuedAt := some now, nfServiceSetId := q.nfServiceSetId,
           consumerSnpn := q.consumerSnpn }
  else none

theorem nrfGrant_some (n : String) (now l : Nat) (a : TokenRequest → Bool) (c : NfCertificate)
    (q : TokenRequest) (t : AccessToken) (h : nrfGrant n now l a c q = some t) :
    a q = true ∧ t = AccessToken.mk n q.consumerId q.producerType q.producerIds q.scope
      (now + l) q.slices q.nfSetId q.consumerPlmn q.producerPlmn q.additionalScope (some now)
      q.nfServiceSetId q.consumerSnpn := by
  unfold nrfGrant at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨hc.2, (Option.some.inj h).symm⟩
  · simp at h

/-- Issuer, subject, audience, scope, expiry, issue time and additional scope;
possibly slices, NF set and NF service set. -/
@[req "REQ-33501-13.4.1.1.2-013" "REQ-33501-13.4.1.1.2-014" "REQ-33501-13.4.1.1.2-015"]
theorem token_claims (n : String) (now l : Nat) (a : TokenRequest → Bool) (c : NfCertificate)
    (q : TokenRequest) (t : AccessToken) (h : nrfGrant n now l a c q = some t) :
    t.issuer = n ∧ t.subject = q.consumerId ∧ t.audienceType = q.producerType ∧
      t.scope = q.scope ∧ t.expiry = now + l ∧ t.issuedAt = some now ∧
      t.additionalScope = q.additionalScope ∧ t.slices = q.slices ∧ t.nfSetId = q.nfSetId ∧
      t.nfServiceSetId = q.nfServiceSetId := by
  obtain ⟨_, rfl⟩ := nrfGrant_some n now l a c q t h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A token for specific producer instances has them as audience. -/
def instanceRequest (q : TokenRequest) (producers : List String) : TokenRequest :=
  { q with producerIds := producers }

@[req "REQ-33501-13.4.1.1.2-027" "REQ-33501-13.4.1.1.2-028"]
theorem instance_token_claims (n : String) (now l : Nat) (a : TokenRequest → Bool)
    (c : NfCertificate) (q : TokenRequest) (ids : List String) (t : AccessToken)
    (h : nrfGrant n now l a c (instanceRequest q ids) = some t) :
    t.issuer = n ∧ t.subject = q.consumerId ∧ t.audienceIds = ids ∧ t.scope = q.scope ∧
      t.slices = q.slices ∧ t.expiry = now + l ∧ t.issuedAt = some now ∧
      t.additionalScope = q.additionalScope := by
  obtain ⟨_, rfl⟩ := nrfGrant_some n now l a c _ t h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Digital signature or MAC over the claims (JWS). -/
structure TokenProtector where
  protect : AccessToken → List UInt8
  verify : AccessToken → List UInt8 → Bool
  verify_protect : ∀ t, verify t (protect t) = true

structure SignedToken where
  claims : AccessToken
  value : List UInt8
  deriving DecidableEq, Repr

@[req "REQ-33501-13.4.1.1.2-011" "REQ-33501-13.4.1.1.2-025"]
def protectToken (p : TokenProtector) (t : AccessToken) : SignedToken := ⟨t, p.protect t⟩

/-- An access token as a JSON Web Token: the JWS compact serialization
`header.payload.signature` of the claims, the signature or MAC covering
`header.payload`. `header` and `payload` are base64url encodings and `sign`
returns the encoded signature or MAC. -/
@[req "REQ-33501-13.4.1.0-002"]
def accessTokenJwt (header : String) (payload : AccessToken → String) (sign : String → String)
    (t : AccessToken) : String :=
  let input := header ++ "." ++ payload t
  input ++ "." ++ sign input

/-- The `Nnrf_AccessToken_Get` response. -/
inductive TokenResponse where
  | token (t : SignedToken)
  | error (code : String)
  deriving DecidableEq, Repr

/-- An NRF with its registered clients and producers. -/
structure Nrf where
  id : String
  plmn : String
  clients : List NfProfile := []
  producers : List NfProfile := []
  policy : TokenRequest → Bool
  protector : TokenProtector

/-- A registered client is found under its client ID, which is its NF instance
ID. -/
@[req "REQ-33501-13.4.1.1.1-005"]
def Nrf.profile (n : Nrf) (id : String) : Option NfProfile :=
  n.clients.find? (·.instanceId == id)

/-- Registration of an OAuth client by the NF registration procedure. -/
@[req "REQ-33501-13.4.1.1.1-004"]
def registerClient (n : Nrf) (p : NfProfile) : Nrf := { n with clients := p :: n.clients }

/-- Operations and maintenance adds clients to the NRF without the registration
procedure. -/
@[req "REQ-33501-13.4.1.1.1-006"]
def registerClientsByOam (n : Nrf) (configured : List NfProfile) : Nrf :=
  { n with clients := configured ++ n.clients }

/-- Registration of a resource server with its NF profile, additional scope
included. -/
@[req "REQ-33501-13.4.1.1.1-008"]
def registerProducer (n : Nrf) (p : NfProfile) : Nrf := { n with producers := p :: n.producers }

theorem registered_client_found (n : Nrf) (p : NfProfile) :
    (registerClient n p).profile p.instanceId = some p := by
  simp [registerClient, Nrf.profile]

/-- The additional scope of a consumer: what is listed for its NF type or for
its instance ID. -/
@[req "REQ-33501-13.4.1.1.1-009" "REQ-33501-13.4.1.1.1-010" "REQ-33501-13.4.1.1.1-011"]
def scopesFor (producer : NfProfile) (consumerType consumerId : String) :
    List (String × String) :=
  (producer.additionalScope.filter fun s => s.1 == consumerType || s.1 == consumerId).map (·.2)

/-- The NRF's answer to a token request: the client credentials grant only, the
parameters verified, the consumer authorized; then a protected token, else an
OAuth 2.0 error. -/
@[req "REQ-33501-13.4.1.0-001" "REQ-33501-13.4.1.1.2-016" "REQ-33501-13.4.1.1.2-029"
  "REQ-33501-13.4.1.1.2-010"]
def nrfRespond (n : Nrf) (now lifetime : Nat) (cert : NfCertificate) (q : TokenRequest) :
    TokenResponse :=
  if q.grantType != "client_credentials" then .error "unsupported_grant_type"
  else match verifiedIdentity cert (n.profile q.consumerId) q with
    | none => .error "invalid_client"
    | some c =>
      match nrfGrant n.id now lifetime (nrfAuthorize n.producers n.policy) c q with
      | some t => .token (protectToken n.protector t)
      | none => .error "unauthorized_client"

/-- A token is issued only to an authorized consumer, and protected. -/
@[req "REQ-33501-13.4.1.1.2-012" "REQ-33501-13.4.1.1.2-026"]
theorem token_only_if_authorized (n : Nrf) (now l : Nat) (cert : NfCertificate)
    (q : TokenRequest) (s : SignedToken) (h : nrfRespond n now l cert q = .token s) :
    nrfAuthorize n.producers n.policy q = true ∧ s.claims.issuer = n.id ∧
      s.claims.subject = q.consumerId ∧
      n.protector.verify s.claims s.value = true := by
  unfold nrfRespond at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · rename_i t ht
        simp only [TokenResponse.token.injEq] at h
        subst h
        obtain ⟨ha, rfl⟩ := nrfGrant_some _ _ _ _ _ _ _ ht
        exact ⟨ha, rfl, rfl, n.protector.verify_protect _⟩
      · simp at h

/-- The NRF acts as authorization server: to a token request of a verified consumer it answers
with a protected token for that consumer when it is authorized, and with `unauthorized_client`
when it is not. -/
@[req "REQ-33501-5.9.2.2-001"]
theorem nrf_acts_as_authorization_server (n : Nrf) (now l : Nat) (cert c : NfCertificate)
    (q : TokenRequest) (hg : q.grantType = "client_credentials")
    (hv : verifiedIdentity cert (n.profile q.consumerId) q = some c) :
    (nrfAuthorize n.producers n.policy q = true →
      ∃ token : AccessToken, nrfRespond n now l cert q = .token (protectToken n.protector token) ∧
        token.issuer = n.id ∧ token.subject = q.consumerId) ∧
    (nrfAuthorize n.producers n.policy q = false →
      nrfRespond n now l cert q = .error "unauthorized_client") := by
  have hm : matchesCertificate c q = true := by
    unfold verifiedIdentity at hv
    split at hv
    · rename_i h
      cases hv
      exact h
    · exact (Option.filter_eq_some_iff.1 hv).2
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hgrant : ∃ token, nrfGrant n.id now l (nrfAuthorize n.producers n.policy) c q = some token ∧
        token.issuer = n.id ∧ token.subject = q.consumerId := by
      simp [nrfGrant, hm, ha]
    obtain ⟨token, ht, hi, hs⟩ := hgrant
    exact ⟨token, by simp [nrfRespond, hg, hv, ht], hi, hs⟩
  · simp [nrfRespond, hg, hv, nrfGrant, ha]

/-- A consumer that did not register can get a token, provided it is
authenticated (certificate) and authorized. -/
@[req "REQ-33501-13.4.1.1.1-007"]
theorem unregistered_gets_token (n : Nrf) (now l : Nat) (cert : NfCertificate)
    (q : TokenRequest) (hg : q.grantType = "client_credentials")
    (hc : matchesCertificate cert q = true)
    (ha : nrfAuthorize n.producers n.policy q = true) :
    ∃ s, nrfRespond { n with clients := [] } now l cert q = .token s := by
  simp [nrfRespond, hg, verifiedIdentity, hc, nrfGrant, ha]

/-- The consumer asks the NRF of its own PLMN. -/
def localNrf (nrfs : List Nrf) (consumerPlmn : String) : Option Nrf :=
  nrfs.find? (·.plmn == consumerPlmn)

theorem localNrf_same_plmn (nrfs : List Nrf) (p : String) (n : Nrf)
    (h : localNrf nrfs p = some n) : n ∈ nrfs ∧ n.plmn = p := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-- The consumer asks the NRF of its own PLMN for a token with
`Nnrf_AccessToken_Get`. -/
@[req "REQ-33501-13.4.1.1.2-001"]
def requestToken (nrfs : List Nrf) (consumerPlmn : String) (now lifetime : Nat)
    (cert : NfCertificate) (q : TokenRequest) : Option TokenResponse :=
  (localNrf nrfs consumerPlmn).map fun n => nrfRespond n now lifetime cert q

/-- The consumer asks that NRF for a token for specific producer instances. -/
@[req "REQ-33501-13.4.1.1.2-019"]
def requestInstanceToken (nrfs : List Nrf) (consumerPlmn : String) (now lifetime : Nat)
    (cert : NfCertificate) (me : NfProfile) (producerIds : List String) (producerType : String)
    (services : List String) : Option TokenResponse :=
  requestToken nrfs consumerPlmn now lifetime cert
    (tokenRequestForInstances me producerIds producerType services)

/-! ### Several NRFs in one PLMN (clause 13.4.1.1.3) -/

/-- The NRF a consumer sends its requests to: one where it is registered as
client. -/
@[req "REQ-33501-13.4.1.1.3-001"]
def registeredNrf (nrfs : List Nrf) (consumerId : String) : Option Nrf :=
  nrfs.find? fun n => (n.profile consumerId).isSome

/-- The consumer sends the request to the NRF where it is registered; that NRF
verifies it and, when the producer type is not registered there, forwards it to
the NRF where it is. -/
def routeTokenRequest (home : Nrf) (others : List Nrf) (cert : NfCertificate)
    (q : TokenRequest) : Option Nrf :=
  (home.profile q.consumerId).bind fun profile =>
    (verifiedIdentity cert (some profile) q).bind fun _ =>
      if home.producers.any (·.nfType == q.producerType) then some home
      else others.find? fun n => n.producers.any (·.nfType == q.producerType)

/-- The NRF where the consumer is registered routes its access token request only once it has
authenticated the consumer. -/
def forwardTokenRequest (consumerAuthenticated : Bool) (home : Nrf) (others : List Nrf)
    (cert : NfCertificate) (q : TokenRequest) : Option Nrf :=
  if consumerAuthenticated then routeTokenRequest home others cert q else none

/-- A request goes on to an NRF only after the consumer was authenticated and the input parameters
of the request were verified against its certificate or its profile. -/
@[req "REQ-33501-13.4.1.1.3-002" "REQ-33501-13.4.1.1.3-003"]
theorem token_request_forwarded_after_authentication_and_verification
    (consumerAuthenticated : Bool) (home next : Nrf) (others : List Nrf) (cert : NfCertificate)
    (q : TokenRequest)
    (forwarded : forwardTokenRequest consumerAuthenticated home others cert q = some next) :
    consumerAuthenticated = true ∧
      ∃ profile, home.profile q.consumerId = some profile ∧
        (verifiedIdentity cert (some profile) q).isSome = true := by
  unfold forwardTokenRequest at forwarded
  split at forwarded
  · rename_i authenticated
    unfold routeTokenRequest at forwarded
    obtain ⟨profile, hasProfile, rest⟩ := Option.bind_eq_some_iff.mp forwarded
    obtain ⟨identity, verified, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨authenticated, profile, hasProfile, by simp [verified]⟩
  · simp at forwarded

theorem unverified_not_forwarded (home : Nrf) (others : List Nrf) (cert : NfCertificate)
    (q : TokenRequest) (h : ∀ p, verifiedIdentity cert p q = none) :
    routeTokenRequest home others cert q = none := by
  unfold routeTokenRequest
  cases home.profile q.consumerId <;> simp [h]

/-! ### Between PLMNs, roaming included (clauses 13.4.1.1A and 13.4.1.2.2) -/

/-- The consumer's NRF verifies the request and forwards it unchanged to the NRF
of the producer's PLMN, which decides and generates the token; the response
goes back through the first NRF. -/
@[req "REQ-33501-13.4.1.2.2-002" "REQ-33501-13.4.1.2.2-003" "REQ-33501-13.4.1.2.2-004"
  "REQ-33501-13.4.1.2.2-014"]
def interPlmnToken (consumerNrf : Nrf) (nrfs : List Nrf) (now lifetime : Nat)
    (cert : NfCertificate) (q : TokenRequest) : TokenResponse :=
  match verifiedIdentity cert (consumerNrf.profile q.consumerId) q with
  | none => .error "invalid_client"
  | some c =>
    match q.producerPlmn.bind (localNrf nrfs) with
    | none => .error "invalid_request"
    | some home =>
      match nrfGrant home.id now lifetime (nrfAuthorize home.producers home.policy) c q with
      | some t => .token (protectToken home.protector t)
      | none => .error "unauthorized_client"

/-- The request for a service in another PLMN carries the serving and the home
PLMN IDs besides the parameters of a request for an NF type and any optional
ones. -/
def roamingTokenRequest (me : NfProfile) (producerType : String) (services : List String)
    (additional : List (String × String)) (servingPlmn homePlmn : String)
    (o : TokenRequestOptions) : TokenRequest :=
  { withTokenOptions (tokenRequestForType me producerType services additional) o with
    consumerPlmn := some servingPlmn, producerPlmn := some homePlmn }

/-- The roaming consumer sends that request to the NRF of its serving PLMN. -/
@[req "REQ-33501-13.4.1.2.2-001"]
def requestRoamingToken (nrfs : List Nrf) (now lifetime : Nat) (cert : NfCertificate)
    (me : NfProfile) (producerType : String) (services : List String)
    (additional : List (String × String)) (servingPlmn homePlmn : String)
    (o : TokenRequestOptions) : Option TokenResponse :=
  (localNrf nrfs servingPlmn).map fun v => interPlmnToken v nrfs now lifetime cert
    (roamingTokenRequest me producerType services additional servingPlmn homePlmn o)

/-- Between PLMNs the consumer sends its requests to an NRF of its own PLMN where
it is registered as client. -/
@[req "REQ-33501-13.4.1.1A-005"]
def registeredNrfIn (nrfs : List Nrf) (consumerPlmn consumerId : String) : Option Nrf :=
  nrfs.find? fun n => n.plmn == consumerPlmn && (n.profile consumerId).isSome

/-- A request that fails verification at the consumer's NRF is not processed
further. -/
@[req "REQ-33501-13.4.1.2.2-019"]
theorem interPlmn_unverified (v : Nrf) (nrfs : List Nrf) (now l : Nat) (cert : NfCertificate)
    (q : TokenRequest) (h : verifiedIdentity cert (v.profile q.consumerId) q = none) :
    interPlmnToken v nrfs now l cert q = .error "invalid_client" := by
  simp [interPlmnToken, h]

/-- The NRF of the consumer PLMN takes an access token request further only once it has
authenticated the consumer. -/
def interconnectTokenRequest (consumerAuthenticated : Bool) (v : Nrf) (nrfs : List Nrf)
    (now l : Nat) (cert : NfCertificate) (q : TokenRequest) : Option TokenResponse :=
  if consumerAuthenticated then some (interPlmnToken v nrfs now l cert q) else none

/-- A token is obtained through the NRF of the consumer PLMN only after that NRF authenticated
the consumer and verified the input parameters of the request. -/
@[req "REQ-33501-13.4.1.1A-006"]
theorem interconnect_token_needs_authentication_and_verification (consumerAuthenticated : Bool)
    (v : Nrf) (nrfs : List Nrf) (now l : Nat) (cert : NfCertificate) (q : TokenRequest)
    (s : SignedToken)
    (issued : interconnectTokenRequest consumerAuthenticated v nrfs now l cert q =
      some (.token s)) :
    consumerAuthenticated = true ∧
      (verifiedIdentity cert (v.profile q.consumerId) q).isSome = true := by
  unfold interconnectTokenRequest at issued
  split at issued
  · rename_i authenticated
    refine ⟨authenticated, ?_⟩
    cases verified : verifiedIdentity cert (v.profile q.consumerId) q with
    | none => simp [interPlmnToken, verified] at issued
    | some identity => rfl
  · simp at issued

/-- The two NRFs of an access token request in the roaming scenario. -/
inductive RoamingNrf where
  | visited
  | home
  deriving DecidableEq, Repr

/-- The PLMNs of the roaming scenario. -/
inductive RoamingPlmn where
  | vPLMN
  | hPLMN
  deriving DecidableEq, Repr

/-- What an NRF does in the roaming scenario. -/
structure RoamingNrfRole where
  oauthRole : OAuthRole
  forPlmn : RoamingPlmn
  authenticatesConsumer : Bool
  generatesAccessToken : Bool
  deriving DecidableEq, Repr

/-- The visited NRF is the authorization server for the vPLMN and authenticates the consumer; the
home NRF is the authorization server for the hPLMN and generates the access token. -/
@[req "REQ-33501-13.4.1.2.1-001"]
def roamingNrfRole : RoamingNrf → RoamingNrfRole
  | .visited =>
    { oauthRole := .authorizationServer, forPlmn := .vPLMN,
      authenticatesConsumer := true, generatesAccessToken := false }
  | .home =>
    { oauthRole := .authorizationServer, forPlmn := .hPLMN,
      authenticatesConsumer := false, generatesAccessToken := true }

/-- The two NRFs of an inter-PLMN interconnect. -/
inductive InterconnectNrf where
  | cNRF
  | pNRF
  deriving DecidableEq, Repr

/-- The PLMNs of an inter-PLMN interconnect. -/
inductive InterconnectPlmn where
  | cPLMN
  | pPLMN
  deriving DecidableEq, Repr

/-- What an NRF does in an inter-PLMN interconnect. -/
structure InterconnectNrfRole where
  oauthRole : OAuthRole
  forPlmn : InterconnectPlmn
  authenticatesConsumer : Bool
  generatesAccessToken : Bool
  deriving DecidableEq, Repr

/-- The NRF of the consumer is the authorization server for the consumer PLMN and authenticates
the consumer; the NRF of the producer is the authorization server for the producer PLMN and
generates the access token. -/
@[req "REQ-33501-13.4.1.1A-001"]
def interconnectNrfRole : InterconnectNrf → InterconnectNrfRole
  | .cNRF =>
    { oauthRole := .authorizationServer, forPlmn := .cPLMN,
      authenticatesConsumer := true, generatesAccessToken := false }
  | .pNRF =>
    { oauthRole := .authorizationServer, forPlmn := .pPLMN,
      authenticatesConsumer := false, generatesAccessToken := true }

/-- A token comes from the NRF of the producer's PLMN: it is the authorization
server there, after the consumer's NRF authenticated the consumer. -/
@[req "REQ-33501-13.4.1.1A-002" "REQ-33501-13.4.1.2.1-002"]
theorem interPlmn_issued_by_home (v : Nrf) (nrfs : List Nrf) (now l : Nat)
    (cert : NfCertificate) (q : TokenRequest) (s : SignedToken)
    (h : interPlmnToken v nrfs now l cert q = .token s) :
    (verifiedIdentity cert (v.profile q.consumerId) q).isSome = true ∧
      ∃ home ∈ nrfs, q.producerPlmn = some home.plmn ∧ s.claims.issuer = home.id ∧
        nrfAuthorize home.producers home.policy q = true ∧
        home.protector.verify s.claims s.value = true := by
  unfold interPlmnToken at h
  split at h
  · simp at h
  rename_i c hc
  refine ⟨by simp [hc], ?_⟩
  split at h
  · simp at h
  rename_i home hh
  split at h
  · rename_i t ht
    simp only [TokenResponse.token.injEq] at h
    subst h
    obtain ⟨p, hp, hl⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨hm, hpl⟩ := localNrf_same_plmn nrfs p home hl
    obtain ⟨ha, rfl⟩ := nrfGrant_some _ _ _ _ _ _ _ ht
    exact ⟨home, hm, by rw [hp, hpl], rfl, ha, home.protector.verify_protect _⟩
  · simp at h

/-- A refusal of the home NRF reaches the consumer, through the visited NRF, as
an OAuth 2.0 error. -/
@[req "REQ-33501-13.4.1.2.2-007" "REQ-33501-13.4.1.2.2-013"]
theorem interPlmn_refusal_relayed (v : Nrf) (nrfs : List Nrf) (now l : Nat)
    (cert : NfCertificate) (q : TokenRequest) (home : Nrf) (p : String)
    (hv : matchesCertificate cert q = true) (hp : q.producerPlmn = some p)
    (hl : localNrf nrfs p = some home)
    (ha : nrfAuthorize home.producers home.policy q = false) :
    interPlmnToken v nrfs now l cert q = .error "unauthorized_client" := by
  simp [interPlmnToken, verifiedIdentity, hv, hp, hl, nrfGrant, ha]

/-- When the consumer is authorized, the home NRF generates and signs a token with the claims of
the request, and it is sent back to the visited NRF. -/
@[req "REQ-33501-13.4.1.2.2-005" "REQ-33501-13.4.1.2.2-012"]
theorem authorized_consumer_gets_signed_token_from_home_nrf (v : Nrf) (nrfs : List Nrf)
    (now l : Nat) (cert : NfCertificate) (q : TokenRequest) (home : Nrf) (p : String)
    (parameters : matchesCertificate cert q = true) (homePlmn : q.producerPlmn = some p)
    (found : localNrf nrfs p = some home)
    (authorized : nrfAuthorize home.producers home.policy q = true) :
    ∃ token : AccessToken,
      interPlmnToken v nrfs now l cert q = .token (protectToken home.protector token) ∧
        token.issuer = home.id ∧ token.subject = q.consumerId ∧
        token.audienceType = q.producerType ∧ token.scope = q.scope := by
  simp [interPlmnToken, verifiedIdentity, parameters, homePlmn, found, nrfGrant, authorized]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The producer's NRF signs a token with both PLMN IDs, the slice list and the
NF sets of the request; it issues none without authorization. -/
@[req "REQ-33501-13.4.1.2.2-006"]
theorem home_grant (v : Nrf) (nrfs : List Nrf) (now l : Nat) (cert : NfCertificate)
    (q : TokenRequest) (home : Nrf) (p : String) (hv : matchesCertificate cert q = true)
    (hp : q.producerPlmn = some p) (hl : localNrf nrfs p = some home) :
    interPlmnToken v nrfs now l cert q =
      match nrfGrant home.id now l (nrfAuthorize home.producers home.policy) cert q with
      | some t => .token (protectToken home.protector t)
      | none => .error "unauthorized_client" := by
  simp [interPlmnToken, verifiedIdentity, hv, hp, hl]

/-- The token the home NRF grants reaches the consumer through the visited NRF
in the response. -/
@[req "REQ-33501-13.4.1.2.2-026" "REQ-33501-13.4.1.2.2-027"]
theorem interPlmn_token_forwarded (v : Nrf) (nrfs : List Nrf) (now l : Nat)
    (cert : NfCertificate) (q : TokenRequest) (home : Nrf) (p : String) (t : AccessToken)
    (hv : matchesCertificate cert q = true) (hp : q.producerPlmn = some p)
    (hl : localNrf nrfs p = some home)
    (hg : nrfGrant home.id now l (nrfAuthorize home.producers home.policy) cert q = some t) :
    interPlmnToken v nrfs now l cert q = .token (protectToken home.protector t) := by
  rw [home_grant v nrfs now l cert q home p hv hp hl, hg]

@[req "REQ-33501-13.4.1.2.2-008" "REQ-33501-13.4.1.2.2-009" "REQ-33501-13.4.1.2.2-010"
  "REQ-33501-13.4.1.2.2-011"]
theorem roaming_claims (n : String) (now l : Nat) (a : TokenRequest → Bool) (c : NfCertificate)
    (q : TokenRequest) (t : AccessToken) (h : nrfGrant n now l a c q = some t) :
    t.issuer = n ∧ t.subject = q.consumerId ∧ t.audienceType = q.producerType ∧
      t.scope = q.scope ∧ t.expiry = now + l ∧ t.slices = q.slices ∧ t.nfSetId = q.nfSetId ∧
      t.nfServiceSetId = q.nfServiceSetId ∧ t.consumerPlmn = q.consumerPlmn ∧
      t.producerPlmn = q.producerPlmn := by
  obtain ⟨_, rfl⟩ := nrfGrant_some n now l a c q t h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A request for a specific producer in another PLMN names it, its PLMN and the
requester's PLMN. -/
def roamingInstanceRequest (q : TokenRequest) (producer targetPlmn requesterPlmn : String) :
    TokenRequest :=
  { q with producerIds := [producer], producerPlmn := some targetPlmn,
           consumerPlmn := some requesterPlmn }

/-- The consumer's request for a specific producer: the producer's instance ID
and PLMN ID, the service name, its own instance ID and PLMN ID. -/
@[req "REQ-33501-13.4.1.2.2-018"]
def consumerRoamingInstanceRequest (me : NfProfile) (producerType service producer
    targetPlmn requesterPlmn : String) : TokenRequest :=
  roamingInstanceRequest (tokenRequestForInstances me [producer] producerType [service])
    producer targetPlmn requesterPlmn

/-- The consumer asks the NRF of its serving PLMN for that token. -/
@[req "REQ-33501-13.4.1.2.2-017"]
def requestRoamingInstanceToken (nrfs : List Nrf) (now lifetime : Nat) (cert : NfCertificate)
    (me : NfProfile) (producerType service producer targetPlmn requesterPlmn : String) :
    Option TokenResponse :=
  (localNrf nrfs requesterPlmn).map fun v => interPlmnToken v nrfs now lifetime cert
    (consumerRoamingInstanceRequest me producerType service producer targetPlmn requesterPlmn)

/-- Once the visited NRF has verified the input parameters of a request for a specific producer,
the request goes unchanged to the NRF of the home PLMN, which decides it. -/
@[req "REQ-33501-13.4.1.2.2-020"]
theorem verified_instance_request_goes_to_home_nrf (v : Nrf) (nrfs : List Nrf) (now l : Nat)
    (cert identity : NfCertificate) (q : TokenRequest) (producer homePlmn visitedPlmn : String)
    (home : Nrf)
    (verified : verifiedIdentity cert (v.profile q.consumerId)
      (roamingInstanceRequest q producer homePlmn visitedPlmn) = some identity)
    (found : localNrf nrfs homePlmn = some home) :
    interPlmnToken v nrfs now l cert (roamingInstanceRequest q producer homePlmn visitedPlmn) =
      match nrfGrant home.id now l (nrfAuthorize home.producers home.policy) identity
          (roamingInstanceRequest q producer homePlmn visitedPlmn) with
      | some token => .token (protectToken home.protector token)
      | none => .error "unauthorized_client" := by
  have consumer : (roamingInstanceRequest q producer homePlmn visitedPlmn).consumerId =
      q.consumerId := rfl
  have target : (roamingInstanceRequest q producer homePlmn visitedPlmn).producerPlmn =
      some homePlmn := rfl
  simp only [interPlmnToken, consumer, verified, target, Option.bind_some, found]

/-- For a specific producer the home NRF decides, and the token names that
producer and both PLMNs. -/
@[req "REQ-33501-13.4.1.2.2-022"]
theorem roaming_instance_token (v : Nrf) (nrfs : List Nrf) (now l : Nat) (cert : NfCertificate)
    (q : TokenRequest) (x t r : String) (s : SignedToken)
    (h : interPlmnToken v nrfs now l cert (roamingInstanceRequest q x t r) = .token s) :
    ∃ home ∈ nrfs, home.plmn = t ∧
      nrfAuthorize home.producers home.policy (roamingInstanceRequest q x t r) = true := by
  obtain ⟨_, home, hm, hp, _, ha, _⟩ := interPlmn_issued_by_home v nrfs now l cert _ s h
  exact ⟨home, hm, (Option.some.inj hp).symm, ha⟩

/-- A consumer whose parameters are verified and whom the home NRF authorizes for
the producer it names gets a token. -/
@[req "REQ-33501-13.4.1.2.2-021"]
theorem authorized_instance_gets_token (v : Nrf) (nrfs : List Nrf) (now l : Nat)
    (cert : NfCertificate) (q : TokenRequest) (x t r : String) (home : Nrf)
    (hv : matchesCertificate cert (roamingInstanceRequest q x t r) = true)
    (hl : localNrf nrfs t = some home)
    (ha : nrfAuthorize home.producers home.policy (roamingInstanceRequest q x t r) = true) :
    ∃ s, interPlmnToken v nrfs now l cert (roamingInstanceRequest q x t r) = .token s := by
  rw [home_grant v nrfs now l cert _ home t hv rfl hl]
  simp [nrfGrant, hv, ha]

@[req "REQ-33501-13.4.1.2.2-023" "REQ-33501-13.4.1.2.2-024" "REQ-33501-13.4.1.2.2-025"]
theorem roaming_instance_claims (n : String) (now l : Nat) (a : TokenRequest → Bool)
    (c : NfCertificate) (q : TokenRequest) (x t r : String) (tok : AccessToken)
    (h : nrfGrant n now l a c (roamingInstanceRequest q x t r) = some tok) :
    tok.issuer = n ∧ tok.subject = q.consumerId ∧ tok.audienceIds = [x] ∧
      tok.scope = q.scope ∧ tok.expiry = now + l ∧ tok.slices = q.slices ∧
      tok.consumerPlmn = some r ∧ tok.producerPlmn = some t := by
  obtain ⟨_, rfl⟩ := nrfGrant_some n now l a c _ tok h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Token verification by the producer (clause 13.4.1.1.2, step 2) -/

/-- What the producer knows about itself. -/
structure Producer where
  instanceId : String
  nfType : String
  allowedIssuers : List String
  slices : List String
  nfSetId : Option String
  plmn : Option String := none
  /-- NF Service Set IDs through which each consumer may be served -/
  serviceSets : List (String × String) := []
  deriving DecidableEq, Repr

/-- Everything the producer needs to judge one service request. -/
structure VerifyEnv where
  producer : Producer
  integrityOk : AccessToken → Bool
  certs : CertStore := ⟨fun _ _ _ => false, fun _ => ""⟩
  now : Nat
  /-- instance ID in the TLS client certificate (direct communication) -/
  peerId : Option String := none
  service : String
  /-- the requested (resource, action) pair, matched against the additional scope -/
  operation : String × String := ("", "")
  /-- local policy on the "issued at" claim: maximal age of a token -/
  maxAge : Option Nat := none
  cca : Option Cca := none
  /-- the producer may verify a CCA present in the request -/
  checkCca : Bool := false
  /-- PLMN ID contained in the API request -/
  requestPlmn : Option String := none
  /-- allowed NSSAI of the UE the request is about, when the producer checks it -/
  ueSlices : Option (List String) := none

@[req "REQ-33501-13.4.1.1.2-036"]
def issuerOk (p : Producer) (t : AccessToken) : Bool := p.allowedIssuers.contains t.issuer

def subjectOk (peerId : Option String) (t : AccessToken) : Bool :=
  (peerId.map (t.subject == ·)).getD true

/-- In direct communication the NF Instance ID in the subject claim is the one in the
subjectAltName of the TLS client certificate of the consumer. -/
@[req "REQ-33501-13.4.1.1.2-039"]
theorem direct_communication_subject_matches_client_certificate
    (tlsClientCertificate : NfCertificate) (t : AccessToken) :
    subjectOk (peerId := some tlsClientCertificate.instanceId) t = true ↔
      t.subject = tlsClientCertificate.instanceId := by
  simp [subjectOk]

@[req "REQ-33501-13.4.1.1.2-040"]
def sliceOk (p : Producer) (t : AccessToken) : Bool :=
  t.slices.isEmpty || t.slices.any p.slices.contains

/-- The consumer may access a slice the UE is registered to. -/
@[req "REQ-33501-13.4.1.1.2-041"]
def ueSliceOk (ueSlices : Option (List String)) (t : AccessToken) : Bool :=
  (ueSlices.map fun u => u.any t.slices.contains).getD true

@[req "REQ-33501-13.4.1.1.2-042"]
def nfSetOk (p : Producer) (t : AccessToken) : Bool :=
  (t.nfSetId.map fun s => p.nfSetId == some s).getD true

@[req "REQ-33501-13.4.1.1.2-043"]
def serviceSetOk (p : Producer) (t : AccessToken) : Bool :=
  (t.nfServiceSetId.map fun s => p.serviceSets.contains (t.subject, s)).getD true

def scopeOk (service : String) (t : AccessToken) : Bool := t.scope.contains service

/-- The audience matches the producer's own identity or its NF type. -/
@[req "REQ-33501-13.4.1.1.2-048"]
def audienceOk (p : Producer) (t : AccessToken) : Bool :=
  t.audienceIds.contains p.instanceId || (t.audienceIds.isEmpty && t.audienceType == p.nfType)

def additionalScopeOk (op : String × String) (t : AccessToken) : Bool :=
  t.additionalScope.isEmpty || t.additionalScope.contains op

/-- Not expired; local policy may also reject by the "issued at" claim. -/
@[req "REQ-33501-13.4.1.1.2-044"]
def timeOk (now : Nat) (maxAge : Option Nat) (t : AccessToken) : Bool :=
  decide (now < t.expiry) &&
    match maxAge, t.issuedAt with
    | some m, some i => decide (i ≤ now) && decide (now ≤ i + m)
    | _, _ => true

/-- A CCA in the request may be verified; its subject is the token's. -/
@[req "REQ-33501-13.4.1.1.2-045"]
def ccaOk (e : VerifyEnv) (t : AccessToken) : Bool :=
  if e.checkCca then
    match e.cca with
    | none => true
    | some c => verifyCca e.certs (.producer e.producer.nfType false) e.now c &&
        c.claims.subject == t.subject
  else true

/-- A request forwarded by an intermediate consumer carries the CCA of the source
consumer. The producer authenticates the source with it, and its subject is the
source NF instance ID claim of the access token when the claim is present. -/
@[req "REQ-33501-X.1-006"]
def sourceCcaOk (certs : CertStore) (producerType : String) (now : Nat)
    (sourceClaim : Option String) (cca : Cca) : Bool :=
  verifyCca certs (.producer producerType false) now cca &&
    (sourceClaim.map (cca.claims.subject == ·)).getD true

/-- The producer PLMN claim equals the PLMN ID of the API request. -/
@[req "REQ-33501-13.4.1.2.2-030"]
def requestPlmnOk (requestPlmn : Option String) (t : AccessToken) : Bool :=
  (t.producerPlmn.map fun x => requestPlmn == some x).getD true

/-- The producer PLMN claim is the producer's own PLMN. -/
@[req "REQ-33501-13.4.1.2.2-031"]
def ownPlmnOk (p : Producer) (t : AccessToken) : Bool :=
  (t.producerPlmn.map fun x => p.plmn == some x).getD true

/-- The checks of the producer. -/
inductive TokenCheck where
  | issuer | integrity | subject | audience | slice | ueSlice | nfSet | serviceSet
  | scope | additionalScope | time | cca | requestPlmn | ownPlmn
  deriving DecidableEq, Repr

def allChecks : List TokenCheck :=
  [.issuer, .integrity, .subject, .audience, .slice, .ueSlice, .nfSet, .serviceSet, .scope,
    .additionalScope, .time, .cca, .requestPlmn, .ownPlmn]

def checkResult (e : VerifyEnv) (t : AccessToken) : TokenCheck → Bool
  | .issuer => issuerOk e.producer t
  | .integrity => e.integrityOk t
  | .subject => subjectOk e.peerId t
  | .audience => audienceOk e.producer t
  | .slice => sliceOk e.producer t
  | .ueSlice => ueSliceOk e.ueSlices t
  | .nfSet => nfSetOk e.producer t
  | .serviceSet => serviceSetOk e.producer t
  | .scope => scopeOk e.service t
  | .additionalScope => additionalScopeOk e.operation t
  | .time => timeOk e.now e.maxAge t
  | .cca => ccaOk e t
  | .requestPlmn => requestPlmnOk e.requestPlmn t
  | .ownPlmn => ownPlmnOk e.producer t

/-- The token is accepted when its integrity and every claim check pass. -/
@[req "REQ-33501-13.4.1.1.2-035"]
def tokenValid (e : VerifyEnv) (t : AccessToken) : Bool :=
  allChecks.all (checkResult e t)

/-- The producer verifies the claims once the integrity check is successful: an accepted token has
passed the integrity check and then every claim check. -/
@[req "REQ-33501-13.4.1.1.2-038"]
theorem token_passes_integrity_check_then_claim_checks (e : VerifyEnv) (t : AccessToken) :
    tokenValid e t =
      (e.integrityOk t &&
        (issuerOk e.producer t && subjectOk e.peerId t && audienceOk e.producer t &&
          sliceOk e.producer t && ueSliceOk e.ueSlices t && nfSetOk e.producer t &&
          serviceSetOk e.producer t && scopeOk e.service t && additionalScopeOk e.operation t &&
          timeOk e.now e.maxAge t && ccaOk e t && requestPlmnOk e.requestPlmn t &&
          ownPlmnOk e.producer t)) := by
  simp only [tokenValid, allChecks, checkResult, List.all_cons, List.all_nil, Bool.and_true]
  ac_rfl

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

theorem audience_ok_iff (p : Producer) (t : AccessToken) :
    audienceOk p t = true ↔
      p.instanceId ∈ t.audienceIds ∨ (t.audienceIds = [] ∧ t.audienceType = p.nfType) := by
  unfold audienceOk
  cases hl : t.audienceIds <;> simp

/-- A token whose signature or MAC does not verify is rejected. -/
theorem bad_integrity_rejected (e : VerifyEnv) (t : AccessToken) (h : e.integrityOk t = false) :
    tokenValid e t = false :=
  invalid_if_check_fails e t .integrity h

theorem accepted_subject_is_peer (e : VerifyEnv) (t : AccessToken) (peer : String)
    (hp : e.peerId = some peer) (h : tokenValid e t = true) : t.subject = peer := by
  have := valid_implies_check e t h .subject
  simpa [checkResult, subjectOk, hp] using this

/-! ### The service request (clause 13.4.1.1.2, step 2) -/

/-- A service request with its access token, from a peer that was or was not
authenticated as of clause 13.3. -/
structure AuthorizedRequest where
  token : SignedToken
  peerAuthenticated : Bool

inductive ServiceAnswer where
  | executed
  | oauthError
  deriving DecidableEq, Repr

/-- The producer serves an authenticated consumer whose token verifies; else it
answers with an OAuth 2.0 error. -/
@[req "REQ-33501-13.4.1.1.2-046" "REQ-33501-13.4.1.1.2-047"
  "REQ-33501-X.1-004"]
def serveRequest (p : TokenProtector) (e : VerifyEnv) (r : AuthorizedRequest) : ServiceAnswer :=
  if r.peerAuthenticated &&
      tokenValid { e with integrityOk := fun t => p.verify t r.token.value } r.token.claims then
    .executed
  else .oauthError

/-- What protects a token of the NRF: its signature, checked with the NRF's public key, or a
MAC computed with a shared secret. -/
inductive NrfTokenKey where
  | nrfPublicKey (key : List UInt8)
  | sharedSecret (key : List UInt8)

/-- The producer serves a request only when the token is intact: its signature verifies with the
NRF's public key, or its MAC equals the one computed with the shared secret. -/
@[req "REQ-33501-13.4.1.1.2-037"]
def serveWithTokenIntegrity
    (verifySignature : List UInt8 → AccessToken → List UInt8 → Bool)
    (macOf : List UInt8 → AccessToken → List UInt8) (key : NrfTokenKey) (e : VerifyEnv)
    (r : AuthorizedRequest) : ServiceAnswer :=
  if r.peerAuthenticated &&
      tokenValid { e with integrityOk := fun t =>
        match key with
        | .nrfPublicKey publicKey => verifySignature publicKey t r.token.value
        | .sharedSecret secret => macOf secret t == r.token.value } r.token.claims then
    .executed
  else .oauthError

theorem unauthenticated_not_served (p : TokenProtector) (e : VerifyEnv) (t : SignedToken) :
    serveRequest p e ⟨t, false⟩ = .oauthError := rfl

/-- A request is executed only if the signature or MAC of its token verifies with
the NRF's public key or the shared secret. -/
theorem served_token_verifies (p : TokenProtector) (e : VerifyEnv) (r : AuthorizedRequest)
    (h : serveRequest p e r = .executed) : p.verify r.token.claims r.token.value = true := by
  unfold serveRequest at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have := valid_implies_check _ _ hc.2 .integrity
    simpa [checkResult] using this
  · simp at h

/-- The consumer, having authenticated the producer, sends its service request
with the access token it got. -/
@[req "REQ-33501-13.4.1.1.2-033"]
def tokenServiceRequest (producerAuthenticated : Bool) (response : TokenResponse)
    (consumerAuthenticated : Bool) : Option AuthorizedRequest :=
  match response with
  | .token t => if producerAuthenticated then some ⟨t, consumerAuthenticated⟩ else none
  | .error _ => none

/-- A service is executed only after the consumer authenticated the producer and
the producer the consumer. -/
@[req "REQ-33501-13.4.1.1.2-034"]
theorem executed_only_mutually_authenticated (p : TokenProtector) (e : VerifyEnv)
    (response : TokenResponse) (producerAuthenticated consumerAuthenticated : Bool)
    (r : AuthorizedRequest)
    (hr : tokenServiceRequest producerAuthenticated response consumerAuthenticated = some r)
    (h : serveRequest p e r = .executed) :
    producerAuthenticated = true ∧ consumerAuthenticated = true := by
  unfold tokenServiceRequest at hr
  split at hr
  · split at hr
    · rename_i hp
      cases hr
      unfold serveRequest at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact ⟨hp, hc.1⟩
      · simp at h
    · simp at hr
  · simp at hr

/-- Before asking for service the consumer may select, among the discovered
producers, those whose additional scope covers what it needs. -/
@[req "REQ-33501-13.4.1.1.2-032"]
def selectProducers (found : List NfProfile) (consumerType consumerId : String)
    (wanted : List (String × String)) : List NfProfile :=
  found.filter fun p => wanted.all (scopesFor p consumerType consumerId).contains

/-! ### Consumer side token cache -/

/-- Tokens stored by a consumer. -/
abbrev TokenCache := List AccessToken

def reusable (now : Nat) (t : AccessToken) (producerType service : String) : Bool :=
  now < t.expiry && t.audienceType == producerType && t.scope.contains service

def reusableForInstance (now : Nat) (t : AccessToken) (producerId service : String) : Bool :=
  now < t.expiry && t.audienceIds.contains producerId && t.scope.contains service

def cacheLookup (now : Nat) (cache : TokenCache) (producerType service : String) :
    Option AccessToken :=
  cache.find? fun t => reusable now t producerType service

def cacheInstanceLookup (now : Nat) (cache : TokenCache) (producerId service : String) :
    Option AccessToken :=
  cache.find? fun t => reusableForInstance now t producerId service

/-- The consumer may keep a token it received. -/
@[req "REQ-33501-13.4.1.1.2-017" "REQ-33501-13.4.1.1.2-030" "REQ-33501-13.4.1.2.2-015"
  "REQ-33501-13.4.1.2.2-028"]
def storeToken (keep : Bool) (c : TokenCache) (t : AccessToken) : TokenCache :=
  if keep then t :: c else c

/-- A stored token is reused during its validity for the producer type and
service of its claims. -/
@[req "REQ-33501-13.4.1.1.2-018" "REQ-33501-13.4.1.2.2-016"]
theorem stored_token_reused (now : Nat) (c : TokenCache) (t : AccessToken) (s : String)
    (he : now < t.expiry) (hs : s ∈ t.scope) :
    cacheLookup now (t :: c) t.audienceType s = some t := by
  simp [cacheLookup, reusable, he, hs]

/-- The same for the producer instances of the claims. -/
@[req "REQ-33501-13.4.1.1.2-031" "REQ-33501-13.4.1.2.2-029"]
theorem stored_instance_token_reused (now : Nat) (c : TokenCache) (t : AccessToken)
    (pid s : String) (he : now < t.expiry) (hp : pid ∈ t.audienceIds) (hs : s ∈ t.scope) :
    cacheInstanceLookup now (t :: c) pid s = some t := by
  simp [cacheInstanceLookup, reusableForInstance, he, hp, hs]

theorem expired_never_reused (now : Nat) (t : AccessToken) (pt s : String)
    (h : t.expiry ≤ now) : reusable now t pt s = false := by
  have hn : ¬ now < t.expiry := Nat.not_lt.mpr h
  simp [reusable, hn]

/-! ### pSEPP check of the consumer's network -/

/-- The consumer PLMN ID of the token is that of the remote PLMN. -/
@[req "REQ-33501-13.4.1.2.2-032"]
def pSeppAccepts (remotePlmn : String) (t : AccessToken) : Bool :=
  (t.consumerPlmn.map (· == remotePlmn)).getD true

/-- The consumer SNPN ID of the token is that of the peer network. -/
@[req "REQ-33501-13.4.1.2.2-033"]
def pSeppAcceptsSnpn (remoteSnpn : String) (t : AccessToken) : Bool :=
  (t.consumerSnpn.map (· == remoteSnpn)).getD true

theorem foreign_consumer_rejected (r x : String) (t : AccessToken) (h : t.consumerPlmn = some x)
    (ne : x ≠ r) : pSeppAccepts r t = false := by
  simp [pSeppAccepts, h, ne]

/-! ## Service requests through an SCP (clause 13.4.1.3) -/

/-- The NF types a CCA of a service request names: the producer's, and "NRF" when
the SCP may reselect the producer. -/
@[req "REQ-33501-13.4.1.3.1.1-004" "REQ-33501-13.4.1.3.1.1-005" "REQ-33501-13.4.1.3.1.2-006"
  "REQ-33501-13.4.1.3.1.2-007"]
def ccaAudience (producerType : String) (scpMayReselect : Bool) : List String :=
  if scpMayReselect then [producerType, "NRF"] else [producerType]

structure ServiceMessage where
  apiRoot : String
  token : Option SignedToken
  cca : Option Cca
  discovery : Option String := none
  deriving DecidableEq, Repr

/-- The service request to the SCP carries the token and may carry the CCA. -/
@[req "REQ-33501-13.4.1.3.1.1-003" "REQ-33501-13.4.1.3.1.2-005"]
def consumerServiceRequest (apiRoot : String) (token : SignedToken) (cca : Option Cca) :
    ServiceMessage :=
  { apiRoot, token := some token, cca }

/-- The SCP puts the apiRoot of the selected producer and forwards. -/
def scpForward (producerApiRoot : String) (m : ServiceMessage) : ServiceMessage :=
  { m with apiRoot := producerApiRoot }

@[req "REQ-33501-13.4.1.3.1.1-006" "REQ-33501-13.4.1.3.1.2-008"]
theorem scpForward_keeps (root : String) (m : ServiceMessage) :
    (scpForward root m).token = m.token ∧ (scpForward root m).cca = m.cca ∧
      (scpForward root m).apiRoot = root := ⟨rfl, rfl, rfl⟩

/-- Discovery before the authorization is optional: with discovered producers
the token is asked for those instances, else for the NF type. -/
@[req "REQ-33501-13.4.1.3.1.1-001" "REQ-33501-13.4.1.3.1.2-001"]
def tokenRequestAfterDiscovery (discovered : List String) (q : TokenRequest) : TokenRequest :=
  if discovered.isEmpty then q else instanceRequest q discovered

/-- A consumer that has not yet discovered the producer may run discovery. -/
@[req "REQ-33501-13.4.1.3.1.1-002"]
def discoverIfNeeded (run : Bool) (known : List String) (profiles : List NfProfile)
    (producerType consumerType : String) (servingPlmn : Option String) : List String :=
  if known.isEmpty && run then
    ((nrfDiscovery profiles producerType consumerType servingPlmn).getD []).map (·.instanceId)
  else known

/-- A token request sent through the SCP, with the CCA of the consumer if any. -/
structure ScpTokenRequest where
  request : TokenRequest
  cca : Option Cca

/-- The consumer may add its CCA to the token request it sends to the SCP; the
CCA then names the NRF as audience. -/
@[req "REQ-33501-13.4.1.3.1.2-002" "REQ-33501-13.4.1.3.1.2-003"]
def consumerScpTokenRequest (sign : CertRef → CcaClaims → List UInt8) (q : TokenRequest)
    (certificate : Option CertRef) (now life : Nat) : ScpTokenRequest :=
  { request := q, cca := certificate.map fun c => makeCca sign c q.consumerId now life ["NRF"] }

/-- The SCP forwards the request to the NRF with the CCA it received, if any. -/
@[req "REQ-33501-13.4.1.3.1.2-004"]
def scpForwardTokenRequest (r : ScpTokenRequest) : TokenRequest × Option Cca :=
  (r.request, r.cca)

/-- The NRF accepts a CCA only with "NRF" in its audience. -/
theorem nrf_cca_names_nrf (certs : CertStore) (now : Nat) (c : Cca)
    (h : verifyCca certs .nrf now c = true) : "NRF" ∈ c.claims.audience := by
  simp only [verifyCca, Bool.and_eq_true, CcaReceiver.nfType] at h
  simpa using h.1.2

/-- Delegated discovery: a token still valid is sent again; an expired or absent
one is not, and the request may carry discovery parameters instead. -/
@[req "REQ-33501-13.4.1.3.2-001" "REQ-33501-13.4.1.3.2-002"]
def delegatedRequest (now : Nat) (apiRoot : String) (cached : Option SignedToken)
    (cca : Option Cca) (params : Option String) : ServiceMessage :=
  match cached.filter fun t => now < t.claims.expiry with
  | some t => { apiRoot, token := some t, cca }
  | none => { apiRoot, token := none, cca, discovery := params }

theorem expired_token_not_sent (now : Nat) (root : String) (t : SignedToken) (c p)
    (h : t.claims.expiry ≤ now) : (delegatedRequest now root (some t) c p).token = none := by
  simp [delegatedRequest, Option.filter, Nat.not_lt.mpr h]

/-- With delegated discovery the consumer's CCA, if it sends one, names both the
NRF and the producer type as audience. -/
@[req "REQ-33501-13.4.1.3.2-003"]
def delegatedCca (sign : CertRef → CcaClaims → List UInt8) (certificate : Option CertRef)
    (consumer producerType : String) (now life : Nat) : Option Cca :=
  certificate.map fun c => makeCca sign c consumer now life ["NRF", producerType]

theorem delegated_cca_audience (pt : String) :
    "NRF" ∈ ccaAudience pt true ∧ pt ∈ ccaAudience pt true := by
  simp [ccaAudience]

/-- The SCP may reuse the token of the request or a cached one, and otherwise
asks the NRF. It may pass the received CCA on to the NRF and to the producer. -/
@[req "REQ-33501-13.4.1.3.2-005" "REQ-33501-13.4.1.3.2-006" "REQ-33501-13.4.1.3.2-007"]
def scpServiceRequest (producerApiRoot : String) (m : ServiceMessage)
    (cached : Option SignedToken) (fetch : Option Cca → Option SignedToken)
    (reuse ccaToNrf ccaToProducer : Bool) : ServiceMessage :=
  { scpForward producerApiRoot m with
    token := (if reuse then m.token.or cached else none).or
      (fetch (if ccaToNrf then m.cca else none))
    cca := if ccaToProducer then m.cca else none }

structure ScpResponse where
  status : Nat
  token : Option SignedToken
  deriving DecidableEq, Repr

/-- The SCP may hand the token back for reuse. -/
@[req "REQ-33501-13.4.1.3.2-008"]
def scpResponse (status : Nat) (used : Option SignedToken) (includeToken : Bool) : ScpResponse :=
  ⟨status, if includeToken then used else none⟩

/-! ### Context transfer (clause 13.4.1.4) -/

structure NfContext where
  subscriptions : List String
  token : Option SignedToken
  deriving DecidableEq, Repr

/-- The source NF may send the stored token with the subscriptions. -/
@[req "REQ-33501-13.4.1.4-001"]
def sourceContext (subscriptions : List String) (stored : Option SignedToken) (forward : Bool) :
    NfContext :=
  ⟨subscriptions, if forward then stored else none⟩

/-- The target authorizes a subscription by its local policy, and may also use
the received token for it. -/
@[req "REQ-33501-13.4.1.4-002"]
def targetAuthorizes (localPolicy : String → Bool) (tokenOk : SignedToken → Bool)
    (c : NfContext) (subscription : String) (useToken : Bool) : Bool :=
  localPolicy subscription || (useToken && c.token.any tokenOk)

/-! ## Security capability negotiation between SEPPs (clause 13.5) -/

inductive N32Mechanism where
  | prins
  | tls
  | reserved (n : Nat)
  deriving DecidableEq, Repr

/-- Nothing is conveyed over N32-f without an agreed mechanism. -/
@[req "REQ-33501-13.5-001"]
def mayConvey {α : Type} (agreed : Option N32Mechanism) (message : α) : Option α :=
  agreed.map fun _ => message

/-- Negotiation is needed without an agreed mechanism and after an update of the
capabilities. -/
def needsNegotiation (agreed : Option N32Mechanism) (updated : Bool) : Bool :=
  agreed.isNone || updated

/-- The POST to the `exchange-capability` resource. -/
structure CapabilityRequest where
  method : String
  resource : String
  mechanisms : List N32Mechanism
  deriving DecidableEq, Repr

/-- The mechanisms are listed in the initiating SEPP's priority order. -/
@[req "REQ-33501-13.5-006"]
def capabilityRequest (mine : List N32Mechanism) : CapabilityRequest :=
  ⟨"POST", "exchange-capability", mine⟩

/-- The request of a SEPP that supports the given mechanisms, listed in its order of priority:
a smaller rank is a higher priority. -/
@[req "REQ-33501-13.5-007"]
def capabilityRequestInPriorityOrder (supported : List N32Mechanism)
    (priorityRank : N32Mechanism → Nat) : CapabilityRequest :=
  capabilityRequest
    (supported.mergeSort fun a b => decide (priorityRank a ≤ priorityRank b))

/-- The N32-c TLS connection. -/
structure N32cTls where
  mutualAuth : Bool
  protection : Protection
  deriving DecidableEq, Repr

/-- A SEPP that needs a mechanism starts the negotiation over N32-c with its
request. -/
def negotiationToPerform (agreed : Option N32Mechanism) (updated : Bool)
    (mine : List N32Mechanism) : Option CapabilityRequest :=
  if needsNegotiation agreed updated then some (capabilityRequest mine) else none

/-- The negotiation over N32-c is performed exactly when there is no agreed mechanism or the
security capabilities have been updated. -/
@[req "REQ-33501-13.5-002"]
theorem negotiation_performed_when (agreed : Option N32Mechanism) (updated : Bool)
    (mine : List N32Mechanism) :
    negotiationToPerform agreed updated mine =
      if agreed = none ∨ updated = true then some (capabilityRequest mine) else none := by
  unfold negotiationToPerform needsNegotiation
  cases agreed <;> cases updated <;> simp

/-- Over a mutually authenticated TLS connection with integrity, confidentiality
and replay protection, the responder selects by local policy a mechanism both
support, and answers with it. -/
@[req "REQ-33501-13.5-004" "REQ-33501-13.5-008" "REQ-33501-13.5-009"]
def respondCapability (tls : N32cTls) (supported : List N32Mechanism) (r : CapabilityRequest)
    (localPolicy : List N32Mechanism → Option N32Mechanism := List.head?) :
    Option N32Mechanism :=
  if tls.mutualAuth && tls.protection == .full then
    let common := r.mechanisms.filter supported.contains
    (localPolicy common).filter common.contains
  else none

theorem selected_mechanism_common (tls : N32cTls) (s : List N32Mechanism)
    (r : CapabilityRequest) (x : N32Mechanism)
    (localPolicy : List N32Mechanism → Option N32Mechanism)
    (h : respondCapability tls s r localPolicy = some x) :
    x ∈ r.mechanisms ∧ x ∈ s ∧ tls.mutualAuth = true ∧ tls.protection = .full := by
  unfold respondCapability at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hx := (Option.filter_eq_some_iff.mp h).2
    have := List.mem_filter.mp (List.contains_iff_mem.mp hx)
    exact ⟨this.1, by simpa using this.2, hc.1, hc.2⟩
  · simp at h

/-- The N32-c TLS connection of two SEPPs: it is mutually authenticated when each of them
accepts the certificate of the other. -/
def n32cConnect (allowed allowedByPeer : List String) (ownCert peerCert : PeerCheck)
    (protection : Protection) : N32cTls :=
  ⟨mutualAuthentication allowed allowedByPeer ownCert peerCert, protection⟩

/-- The SEPP answers over N32-c only a peer whose certificate it accepts and that accepts its
own. -/
@[req "REQ-33501-5.9.3.2-005"]
theorem sepps_authenticate_each_other (allowed allowedByPeer : List String)
    (ownCert peerCert : PeerCheck) (protection : Protection) (s : List N32Mechanism)
    (r : CapabilityRequest) (x : N32Mechanism)
    (localPolicy : List N32Mechanism → Option N32Mechanism)
    (h : respondCapability (n32cConnect allowed allowedByPeer ownCert peerCert protection) s r
      localPolicy = some x) :
    acceptPeer allowed peerCert = true ∧ acceptPeer allowedByPeer ownCert = true := by
  have auth := (selected_mechanism_common _ s r x localPolicy h).2.2.1
  simp only [n32cConnect, mutualAuthentication, Bool.and_eq_true] at auth
  exact ⟨auth.2, auth.1⟩

/-- The negotiation of algorithms runs over the N32-c TLS connection only when that connection
protects the offered list against a bidding down attack. -/
def negotiateN32cOverTls (tls : N32cTls) (initiator responder : SeppConfig) :
    Option (N32cState × N32cState) :=
  if tls.mutualAuth && tls.protection == .full then negotiateN32c initiator responder else none

/-- A negotiated cipher suite is one that both SEPPs listed, and it was negotiated only over
a mutually authenticated connection with integrity and replay protection. -/
@[req "REQ-33501-5.9.3.1-012"]
theorem negotiation_resists_bidding_down (tls : N32cTls) (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32cOverTls tls i r = some (a, b)) :
    (a.suite = b.suite ∧ a.suite ∈ i.cipherSuites ∧ a.suite ∈ r.cipherSuites) ∧
      tls.mutualAuth = true ∧ tls.protection = .full := by
  unfold negotiateN32cOverTls at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨n32c_suite i r a b h, hc⟩
  · cases h

/-- The state of the two connections once a mechanism is selected. -/
structure AfterNegotiation where
  n32cOpen : Bool
  n32f : Option N32Security
  deriving DecidableEq, Repr

/-- PRINS keeps N32-c for the procedures of clause 13.2; TLS tears it down and uses TLS on
N32-f; any other mechanism terminates the connection, and nothing is used on N32-f. -/
@[req "REQ-33501-13.5-010" "REQ-33501-13.5-011" "REQ-33501-13.5-012"]
def stateAfterNegotiation : N32Mechanism → AfterNegotiation
  | .prins => { n32cOpen := true, n32f := some .prins }
  | .tls => { n32cOpen := false, n32f := some .tls }
  | .reserved _ => { n32cOpen := false, n32f := none }

/-- The TLS connection over which the responder selects a mechanism provides integrity,
confidentiality and replay protection. -/
@[req "REQ-33501-13.5-005"]
theorem n32c_tls_protection (tls : N32cTls) (supported : List N32Mechanism)
    (r : CapabilityRequest) (localPolicy : List N32Mechanism → Option N32Mechanism)
    (selected : N32Mechanism)
    (h : respondCapability tls supported r localPolicy = some selected) :
    tls.protection.integrity = true ∧ tls.protection.confidentiality = true ∧
      tls.protection.antiReplay = true := by
  unfold respondCapability at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [hc.2]
    exact ⟨rfl, rfl, rfl⟩
  · simp at h

end FiveGLean.TS33501
