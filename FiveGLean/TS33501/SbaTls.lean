/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Non3gpp

/-!
# TS 33.501 clauses 13.1 to 13.2.3: transport security of the service based
architecture, between SEPPs, and the protection policies

The model records which transport protection applies on each leg, how a SEPP
picks its trust anchor from the peer PLMN ID, the N32-c negotiation and the
application layer protection policies.
-/

namespace FiveGLean.TS33501

/-! ## TLS between network functions (clause 13.1) -/

/-- What an SBA endpoint supports and checks. -/
structure SbaTlsProfile where
  mutualAuth : Bool := true
  serverAndClientCerts : Bool := true
  certificateProfile : String := "TS 33.310 6.1.3c"
  tlsProfile : String := "TS 33.210 6.2"
  sni : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-33501-13.1.0-001" "REQ-33501-13.1.0-003" "REQ-33501-13.1.0-004" "REQ-33501-13.1.0-005"]
def sbaTlsProfile : SbaTlsProfile := {}

@[req "REQ-33501-13.1.0-002" "REQ-33501-13.1.0-006"]
def acceptNf (allowed : List String) (identity : String) (chainValid hasSni : Bool) : Bool :=
  chainValid && hasSni && allowed.contains identity

/-- TLS within a PLMN unless the network is secured by other means. -/
@[req "REQ-33501-13.1.0-007"]
def useTlsInPlmn (otherwiseSecured : Bool) : Bool := !otherwiseSecured

/-- A telescopic FQDN folds a foreign FQDN under the SEPP's own domain, which a
wildcard certificate covers. -/
structure Telescopic where
  label : String
  domain : String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.1.1.0-001" "REQ-33501-13.1.1.0-002" "REQ-33501-13.1.1.1-001" "REQ-33501-13.1.1.1-002"]
def toTelescopic (seppDomain : String) (encode : String → String) (foreign : String) : Telescopic :=
  ⟨encode foreign, seppDomain⟩

@[req "REQ-33501-13.1.1.1-003" "REQ-33501-13.1.1.1-004"]
def fromTelescopic (decode : String → String) (t : Telescopic) : String := decode t.label

theorem telescopic_round_trip (d : String) (enc dec : String → String)
    (h : ∀ x, dec (enc x) = x) (f : String) : fromTelescopic dec (toTelescopic d enc f) = f :=
  h f

/-- The alternative: the target apiRoot travels in a header. With PRINS it gives
the apiRoot; with TLS on N32 only the authority is replaced. -/
structure SbiRequest where
  authority : String
  targetApiRoot : String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.1.1.0-003" "REQ-33501-13.1.1.2-001" "REQ-33501-13.1.1.2-002" "REQ-33501-13.1.1.2-003"]
def seppForwardTls (receivingSepp : String) (r : SbiRequest) : SbiRequest :=
  { r with authority := receivingSepp }

theorem target_header_unchanged (s : String) (r : SbiRequest) :
    (seppForwardTls s r).targetApiRoot = r.targetApiRoot := rfl

/-! ## Protection between SEPPs (clause 13.1.2) -/

structure TrustAnchor where
  roots : List String
  plmnIds : List String
  riIds : List String := []
  deriving DecidableEq, Repr

/-- A PLMN ID or RI identifier appears in at most one trust anchor. -/
@[req "REQ-33501-13.1.2-002" "REQ-33501-13.1.2-003" "REQ-33501-13.1.2-004"]
def anchorsFor (anchors : List TrustAnchor) (ids : List String) : List TrustAnchor :=
  anchors.filter fun a => ids.any fun i => a.plmnIds.contains i || a.riIds.contains i

/-- The anchor of the certificate's PLMN IDs: rejected when none or several. -/
@[req "REQ-33501-13.1.2-005" "REQ-33501-13.1.2-007" "REQ-33501-13.1.2-019" "REQ-33501-13.1.2-020"]
def selectAnchor (anchors : List TrustAnchor) (certIds : List String) : Option TrustAnchor :=
  match anchorsFor anchors certIds with
  | [a] => some a
  | _ => none

@[req "REQ-33501-13.1.2-006"]
def verifyChain (anchors : List TrustAnchor) (certIds : List String) (root : String) : Bool :=
  match selectAnchor anchors certIds with
  | some a => a.roots.contains root
  | none => false

theorem two_anchors_rejected (a b : TrustAnchor) (l : List TrustAnchor) (anchors : List TrustAnchor)
    (ids : List String) (root : String) (h : anchorsFor anchors ids = a :: b :: l) :
    verifyChain anchors ids root = false := by
  simp [verifyChain, selectAnchor, h]

/-- What sits between the two SEPPs. -/
inductive Intermediaries where
  | none
  | ipRoutingOnly
  | modifying
  deriving DecidableEq, Repr

inductive N32Security where
  | tls
  | prins
  deriving DecidableEq, Repr

/-- N32-c always uses TLS; N32-f uses TLS without intermediaries, either with
routing-only ones, and PRINS with modifying ones. -/
@[req "REQ-33501-13.1.2-001" "REQ-33501-13.1.2-008" "REQ-33501-13.1.2-009" "REQ-33501-13.1.2-014"]
def n32fAllowed : Intermediaries → List N32Security
  | .none => [.tls]
  | .ipRoutingOnly => [.tls, .prins]
  | .modifying => [.prins]

theorem modifying_needs_prins : N32Security.tls ∉ n32fAllowed .modifying := by decide

/-- An N32-f TLS connection is correlated with its N32-c connection: it may not
introduce PLMN IDs that N32-c did not show. -/
@[req "REQ-33501-13.1.2-010" "REQ-33501-13.1.2-011"]
def correlates (n32cIds n32fIds : List String) : Bool := n32fIds.all n32cIds.contains

/-- PLMN IDs in headers and JSON fields are checked against the trust anchor;
mismatches can be logged only. -/
@[req "REQ-33501-13.1.2-012" "REQ-33501-13.1.2-013"]
def checkPlmnIds (a : TrustAnchor) (inMessage : List String) (logOnly : Bool) : Bool × Bool :=
  let ok := inMessage.all a.plmnIds.contains
  (ok || logOnly, !ok)

/-- With PRINS the hop to an intermediary also has NDS/IP or a mutually
authenticated TLS VPN, with certificate identities checked. -/
@[req "REQ-33501-13.1.2-015" "REQ-33501-13.1.2-016" "REQ-33501-13.1.2-017" "REQ-33501-13.1.2-018"]
def riHopProtections : List String := ["NDS/IP", "TLS VPN"]

/-! ## Executable TLS profile (clause 13.1.0 and TS 33.210 clause 6.2)

Clause 13.1.0 points to the TLS profile of TS 33.210 clause 6.2: SSL 2.0, SSL 3.0,
TLS 1.0 and TLS 1.1 shall not be supported; TLS 1.2 and TLS 1.3 shall be supported;
for TLS 1.3, `psk_ke` and `ffdhe2048` shall not be supported. -/

inductive TlsVersion where
  | ssl2
  | ssl3
  | tls10
  | tls11
  | tls12
  | tls13
  deriving DecidableEq, Repr

/-- Versions an endpoint shall not support. -/
def forbiddenVersions : List TlsVersion := [.ssl2, .ssl3, .tls10, .tls11]

/-- What an SBA TLS endpoint offers. -/
structure TlsEndpoint where
  versions : List TlsVersion
  mutualAuth : Bool
  serverCert : Bool
  clientCert : Bool
  /-- a client sends the SNI extension -/
  sendsSni : Bool
  pskKe : Bool
  ffdhe2048 : Bool
  deriving DecidableEq, Repr

def versionsConform (l : List TlsVersion) : Bool :=
  l.contains .tls12 && l.contains .tls13 && !(forbiddenVersions.any l.contains)

def endpointConforms (e : TlsEndpoint) : Bool :=
  versionsConform e.versions && e.mutualAuth && e.serverCert && e.clientCert &&
    e.sendsSni && !e.pskKe && !e.ffdhe2048

/-- The version of the handshake: the highest both sides support. -/
def negotiateVersion (c s : List TlsVersion) : Option TlsVersion :=
  if c.contains .tls13 && s.contains .tls13 then some .tls13
  else if c.contains .tls12 && s.contains .tls12 then some .tls12
  else none

theorem negotiated_version_modern (c s : List TlsVersion) (v : TlsVersion)
    (h : negotiateVersion c s = some v) : v = .tls12 ∨ v = .tls13 := by
  unfold negotiateVersion at h
  split at h
  · exact Or.inr (Option.some.inj h).symm
  · split at h
    · exact Or.inl (Option.some.inj h).symm
    · simp at h

theorem negotiated_version_forbidden_never (c s : List TlsVersion) (v : TlsVersion)
    (h : negotiateVersion c s = some v) : v ∉ forbiddenVersions := by
  rcases negotiated_version_modern c s v h with rfl | rfl <;> decide

theorem conforming_versions_have_tls12 (l : List TlsVersion) (h : versionsConform l = true) :
    l.contains .tls12 = true ∧ l.contains .tls13 = true := by
  simp only [versionsConform, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

/-- Two conforming endpoints always agree on a version, so the mandatory
versions guarantee interoperability. -/
theorem conforming_endpoints_negotiate (c s : TlsEndpoint) (hc : endpointConforms c = true)
    (hs : endpointConforms s = true) : (negotiateVersion c.versions s.versions).isSome = true := by
  have hc' : versionsConform c.versions = true := by
    simp only [endpointConforms, Bool.and_eq_true] at hc
    exact hc.1.1.1.1.1.1
  have hs' : versionsConform s.versions = true := by
    simp only [endpointConforms, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1
  have h12 : (c.versions.contains .tls12 && s.versions.contains .tls12) = true := by
    simp only [(conforming_versions_have_tls12 _ hc').1, (conforming_versions_have_tls12 _ hs').1,
      Bool.and_self]
  unfold negotiateVersion
  by_cases h13 : (c.versions.contains .tls13 && s.versions.contains .tls13) = true
  · simp only [ite_eq_left h13, Option.isSome_some]
  · simp only [ite_eq_right h13, ite_eq_left h12, Option.isSome_some]

/-- A conforming endpoint offers mutual authentication and neither of the
excluded TLS 1.3 features. -/
theorem conforming_endpoint_properties (e : TlsEndpoint) (h : endpointConforms e = true) :
    e.mutualAuth = true ∧ e.pskKe = false ∧ e.ffdhe2048 = false := by
  rcases e with ⟨v, m, sc, cc, sni, p, f⟩
  cases m <;> cases p <;> cases f <;> simp_all [endpointConforms]

/-- The selected anchor is one of the SEPP's anchors and lists one of the
identifiers of the certificate. -/
theorem selectAnchor_sound (anchors : List TrustAnchor) (ids : List String) (a : TrustAnchor)
    (h : selectAnchor anchors ids = some a) :
    a ∈ anchors ∧ ∃ i ∈ ids, (a.plmnIds.contains i || a.riIds.contains i) = true := by
  unfold selectAnchor at h
  split at h
  · rename_i b hf
    have hb : b = a := Option.some.inj h
    rw [← hb]
    have hm : b ∈ anchorsFor anchors ids := by rw [hf]; simp
    unfold anchorsFor at hm
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    exact ⟨h1, by simpa using h2⟩
  · simp at h

/-- Only the roots of the selected anchor are trusted. -/
theorem verifyChain_sound (anchors : List TrustAnchor) (ids : List String) (root : String)
    (h : verifyChain anchors ids root = true) :
    ∃ a, selectAnchor anchors ids = some a ∧ root ∈ a.roots := by
  unfold verifyChain at h
  split at h
  · rename_i a ha
    exact ⟨a, ha, by simpa using h⟩
  · simp at h

theorem correlates_sound (c f : List String) (h : correlates c f = true) (x : String)
    (hx : x ∈ f) : x ∈ c := by
  simp only [correlates, List.all_eq_true] at h
  simpa using h x hx

/-- An N32-f certificate with a PLMN ID absent from the N32-c certificate is rejected. -/
theorem extra_plmn_rejected (c f : List String) (x : String) (hx : x ∈ f) (hn : x ∉ c) :
    correlates c f = false := by
  cases hh : correlates c f
  · rfl
  · exact absurd (correlates_sound c f hh x hx) hn


/-! ## N32-c negotiation (clause 13.2.2) -/

@[req "REQ-33501-13.2.2.1-001"]
structure ExchangeRequest where
  cipherSuites : List Nat
  contextId : Nat
  deriving DecidableEq, Repr

/-- The responder picks, by local policy (here: the initiator's priority order),
a suite it also supports. -/
@[req "REQ-33501-13.2.2.2-001" "REQ-33501-13.2.2.2-002" "REQ-33501-13.2.2.2-003" "REQ-33501-13.2.2.2-005"]
def selectSuite (supported : List Nat) (r : ExchangeRequest) : Option Nat :=
  r.cipherSuites.find? supported.contains

theorem selected_is_common (s : List Nat) (r : ExchangeRequest) (c : Nat)
    (h : selectSuite s r = some c) : c ∈ r.cipherSuites ∧ c ∈ s := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

structure ExchangeResponse where
  suite : Nat
  contextId : Nat
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.2-004" "REQ-33501-13.2.2.2-006" "REQ-33501-13.2.2.2-007"]
def respond (supported : List Nat) (myContextId : Nat) (r : ExchangeRequest) :
    Option ExchangeResponse :=
  (selectSuite supported r).map fun s => ⟨s, myContextId⟩

/-- Policies (or a security profile) and RI security information are exchanged
and stored by both sides. -/
structure PolicyStore (α : Type) where
  peer : Option α := none

@[req "REQ-33501-13.2.2.2-008" "REQ-33501-13.2.2.2-009" "REQ-33501-13.2.2.2-010" "REQ-33501-13.2.2.2-011"]
def storePeer {α : Type} (sent : Option α) (s : PolicyStore α) : PolicyStore α :=
  { peer := sent.or s.peer }

@[req "REQ-33501-13.2.2.2-012" "REQ-33501-13.2.2.2-013" "REQ-33501-13.2.2.2-014" "REQ-33501-13.2.2.2-015"]
def exchangePolicies {α : Type} (mine theirs : Option α) : PolicyStore α × PolicyStore α :=
  (storePeer theirs {}, storePeer mine {})

/-- The N32-f master key is exported from the TLS session; the exporter depends
on the TLS version. -/
@[req "REQ-33501-13.2.2.2-016" "REQ-33501-13.2.2.2-017" "REQ-33501-13.2.2.2-018" "REQ-33501-13.2.2.2-019"]
def exporter (tls13 : Bool) : String := if tls13 then "RFC 8446 7.5" else "RFC 5705"

/-- Reverse traffic and later N32-c exchanges use new TLS sessions. -/
@[req "REQ-33501-13.2.2.2-020" "REQ-33501-13.2.2.2-021"]
def reverseNeedsNewSession (initiatorOfFirst sender : Bool) : Bool := initiatorOfFirst != sender

/-- Errors are signalled with a cause over N32-c, or over N32-f first when the
intermediaries need them, with the affected message IDs. -/
structure N32Error where
  cause : String
  messageIds : List Nat
  channels : List String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.3-001" "REQ-33501-13.2.2.3-002" "REQ-33501-13.2.2.3-003" "REQ-33501-13.2.2.3-005"]
def errorMessage (cause : String) (ids : List Nat) : N32Error := ⟨cause, ids, ["N32-c"]⟩

@[req "REQ-33501-13.2.2.3-004"]
def errorChannels (riRelevant n32fDelivered : Bool) : List String :=
  if !riRelevant then ["N32-c"] else if n32fDelivered then ["N32-f"] else ["N32-f", "N32-c"]

/-! ## N32-f context (clause 13.2.2.4) -/

/-- Each side chooses a random context ID; the sender puts the receiver's choice
in the message metadata so that the receiver finds the right keys. -/
@[req "REQ-33501-13.2.2.4.1-001" "REQ-33501-13.2.2.4.1-002" "REQ-33501-13.2.2.4.1-003" "REQ-33501-13.2.2.4.1-004"]
structure ContextIds where
  initiator : Nat
  responder : Nat
  deriving DecidableEq, Repr

structure PeerInfo where
  plmnId : String
  seppId : String
  address : String
  deriving DecidableEq, Repr

structure N32fContext where
  keys : List (List UInt8)
  suite : Nat
  encryptionPolicyIds : List Nat
  modificationPolicies : List Nat
  riProviders : List (String × List String)
  counters : List Nat
  ivs : List (List UInt8)
  peer : PeerInfo
  validity : Nat
  usage : String := "PRINS"
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.4.1-005" "REQ-33501-13.2.2.4.1-006"]
def findContext (table : List (Nat × N32fContext)) (id : Nat) : Option N32fContext :=
  table.lookup id

@[req "REQ-33501-13.2.2.4.2-001" "REQ-33501-13.2.2.4.2-002" "REQ-33501-13.2.2.4.2-003" "REQ-33501-13.2.2.4.2-004"]
def peerOf (c : N32fContext) : String × String × String :=
  (c.peer.plmnId, c.peer.seppId, c.peer.address)

@[req "REQ-33501-13.2.2.4.3-001" "REQ-33501-13.2.2.4.3-002" "REQ-33501-13.2.2.4.3-003" "REQ-33501-13.2.2.4.3-004"]
def keysOf (c : N32fContext) : List (List UInt8) × Nat × List Nat :=
  (c.keys, c.suite, c.encryptionPolicyIds)

@[req "REQ-33501-13.2.2.4.3-005" "REQ-33501-13.2.2.4.3-006" "REQ-33501-13.2.2.4.3-007" "REQ-33501-13.2.2.4.3-008"]
def policiesOf (c : N32fContext) : List Nat × List Nat := (c.modificationPolicies, c.counters)

@[req "REQ-33501-13.2.2.4.3-009" "REQ-33501-13.2.2.4.3-010" "REQ-33501-13.2.2.4.3-011" "REQ-33501-13.2.2.4.3-012"]
def riSecurityInfo (c : N32fContext) (provider : String) : Option (List String) :=
  c.riProviders.lookup provider

@[req "REQ-33501-13.2.2.4.4-001" "REQ-33501-13.2.2.4.4-002" "REQ-33501-13.2.2.4.4-003"]
def usable (now : Nat) (c : N32fContext) : Bool := now < c.validity && c.usage == "PRINS"

/-! ## Protection policies (clause 13.2.3) -/

/-- Data types that a policy can require to be encrypted. -/
@[req "REQ-33501-13.2.3.3-005" "REQ-33501-13.2.3.3-006"]
inductive DataType where
  | supiOrNai
  | authenticationVector
  | location
  | cryptographicMaterial
  | authorizationToken
  | other
  deriving DecidableEq, Repr

structure EncryptionPolicy where
  id : Nat
  release : Nat
  encrypt : List DataType
  deriving DecidableEq, Repr

/-- Which IEs (JSON paths) of one API hold which data type. -/
structure PlacementMapping where
  api : String
  ies : List (String × DataType)
  deriving DecidableEq, Repr

structure ModificationPolicy where
  provider : String
  allowedPaths : List String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.3.1-001" "REQ-33501-13.2.3.1-002" "REQ-33501-13.2.3.2-001" "REQ-33501-13.2.3.2-003"]
def mustEncrypt (p : EncryptionPolicy) (m : PlacementMapping) : List String :=
  (m.ies.filter fun x => p.encrypt.contains x.2).map (·.1)

/-- Policies are per roaming partner and the two sides' encryption policies must
be equal. -/
@[req "REQ-33501-13.2.3.2-002" "REQ-33501-13.2.3.2-004"]
def policiesConsistent (mine theirs : EncryptionPolicy) : Bool := mine.encrypt == theirs.encrypt

@[req "REQ-33501-13.2.3.3-001" "REQ-33501-13.2.3.3-002" "REQ-33501-13.2.3.3-003" "REQ-33501-13.2.3.3-004"]
def iesOfType (m : PlacementMapping) (t : DataType) : List String :=
  (m.ies.filter fun x => x.2 == t).map (·.1)

@[req "REQ-33501-13.2.3.3-007" "REQ-33501-13.2.3.3-008"]
def mappingFor (stored : List PlacementMapping) (api : String) : Option PlacementMapping :=
  stored.find? (·.api == api)

/-- An intermediary may modify only the listed paths (`covers` handles the
wildcards), never one that holds encrypted data. -/
@[req "REQ-33501-13.2.3.4-001" "REQ-33501-13.2.3.4-004" "REQ-33501-13.2.3.4-005" "REQ-33501-13.2.3.4-010"]
def modificationAllowed (covers : String → String → Bool) (p : ModificationPolicy)
    (encrypted : List String) (path : String) : Bool :=
  p.allowedPaths.any (covers · path) && !encrypted.contains path

theorem encrypted_never_modifiable (c : String → String → Bool) (p : ModificationPolicy)
    (e : List String) (x : String) (h : x ∈ e) : modificationAllowed c p e x = false := by
  simp [modificationAllowed, h]

/-- Agreed with each intermediary beforehand, exchanged by both partners, stored
per partner and provider, and resident in the SEPP. -/
@[req "REQ-33501-13.2.3.4-002" "REQ-33501-13.2.3.4-003" "REQ-33501-13.2.3.4-006" "REQ-33501-13.2.3.4-007"]
def policyFor (stored : List (String × ModificationPolicy)) (partner provider : String) :
    Option ModificationPolicy :=
  (stored.find? fun x => x.1 == partner && x.2.provider == provider).map (·.2)

structure SeppPolicies where
  generic : EncryptionPolicy
  perPartner : List (String × EncryptionPolicy)
  mappings : List PlacementMapping
  modifications : List (String × ModificationPolicy)

/-- A partner specific encryption policy takes precedence over the generic one. -/
@[req "REQ-33501-13.2.3.5-001" "REQ-33501-13.2.3.5-002" "REQ-33501-13.2.3.5-003" "REQ-33501-13.2.3.5-004"]
def effectivePolicy (s : SeppPolicies) (partner : String) : EncryptionPolicy :=
  (s.perPartner.lookup partner).getD s.generic

@[req "REQ-33501-13.2.3.5-005" "REQ-33501-13.2.3.5-006" "REQ-33501-13.2.3.5-007" "REQ-33501-13.2.3.5-008"]
def outgoingMappings (s : SeppPolicies) (api : String) : Option PlacementMapping :=
  mappingFor s.mappings api

@[req "REQ-33501-13.2.3.5-009" "REQ-33501-13.2.3.4-008" "REQ-33501-13.2.3.4-009"]
def incomingModification (s : SeppPolicies) (partner provider : String) :
    Option ModificationPolicy :=
  policyFor s.modifications partner provider

/-- A received policy that differs from the configured one leads to an error
message or a local warning, as the operator chooses. -/
inductive MismatchAction where
  | none
  | sendError
  | warn
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.3.6-001" "REQ-33501-13.2.3.6-002" "REQ-33501-13.2.3.6-003" "REQ-33501-13.2.3.6-004"]
def onReceivedPolicy {α : Type} [BEq α] (configured received : α) (operatorSendsError : Bool) :
    MismatchAction :=
  if configured == received then .none else if operatorSendsError then .sendError else .warn

end FiveGLean.TS33501
