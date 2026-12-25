/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Non3gpp
import FiveGLean.TS29573.Types

/-!
# TS 33.501 clauses 13.1 to 13.2.3: transport security of the service based
architecture, between SEPPs, and the protection policies

The model covers the TLS profile between network functions, the telescopic FQDN
and target header, how a SEPP picks its trust anchor and transport protection,
the N32-c negotiation, the N32-f context and the protection policies.

The SBA certificate profile of TS 33.310 [5] is not modelled.
-/

namespace FiveGLean.TS33501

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
  /-- HTTP/2 over TLS -/
  https : Bool
  serverCert : Bool
  clientCert : Bool
  /-- a client sends the SNI extension -/
  sendsSni : Bool
  pskKe : Bool
  ffdhe2048 : Bool
  deriving DecidableEq, Repr

def versionsConform (l : List TlsVersion) : Bool :=
  l.contains .tls12 && l.contains .tls13 && !(forbiddenVersions.any l.contains)

@[req "REQ-33501-13.1.0-001" "REQ-33501-13.1.0-003" "REQ-33501-13.1.0-006" "REQ-33501-X.1-013"]
def endpointConforms (e : TlsEndpoint) : Bool :=
  versionsConform e.versions && e.mutualAuth && e.https && e.serverCert && e.clientCert &&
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
    exact hc.1.1.1.1.1.1.1
  have hs' : versionsConform s.versions = true := by
    simp only [endpointConforms, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.1.1
  have h12 : (c.versions.contains .tls12 && s.versions.contains .tls12) = true := by
    simp only [(conforming_versions_have_tls12 _ hc').1, (conforming_versions_have_tls12 _ hs').1,
      Bool.and_self]
  unfold negotiateVersion
  by_cases h13 : (c.versions.contains .tls13 && s.versions.contains .tls13) = true
  · simp only [ite_eq_left h13, Option.isSome_some]
  · simp only [ite_eq_right h13, ite_eq_left h12, Option.isSome_some]

/-- A conforming endpoint offers mutually authenticated TLS and HTTPS, holds
server and client certificates, sends SNI as a client, and offers neither of the
excluded TLS 1.3 features. -/
theorem conforming_endpoint_properties (e : TlsEndpoint) (h : endpointConforms e = true) :
    e.mutualAuth = true ∧ e.https = true ∧ e.serverCert = true ∧ e.clientCert = true ∧
      e.sendsSni = true ∧ e.pskKe = false ∧ e.ffdhe2048 = false := by
  simp only [endpointConforms, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Peer authentication and use of TLS (clause 13.1.0) -/

/-- An end entity certificate, after chain verification. -/
structure PeerCertificate where
  identity : String
  chainValid : Bool
  deriving DecidableEq, Repr

/-- The identity used for authentication and policy checks is the one of the
verified end entity certificate. -/
@[req "REQ-33501-13.1.0-002"]
def authenticatePeer (allowed : List String) (cert : PeerCertificate) : Option String :=
  if cert.chainValid && allowed.contains cert.identity then some cert.identity else none

theorem authenticatePeer_sound (allowed : List String) (cert : PeerCertificate) (i : String)
    (h : authenticatePeer allowed cert = some i) : i = cert.identity ∧ i ∈ allowed := by
  unfold authenticatePeer at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
    exact ⟨rfl, hc.2⟩
  · simp at h

/-- TLS within a PLMN unless the network is secured by other means. -/
@[req "REQ-33501-13.1.0-007" "REQ-33501-X.1-014"]
def useTlsInPlmn (otherwiseSecured : Bool) : Bool := !otherwiseSecured

/-! ## Telescopic FQDN and target header (clause 13.1.1) -/

/-- One label, the foreign FQDN with the delimiter `d` in place of the periods,
followed by the SEPP's domain. -/
def telescopicFqdn (d : Char) (seppDomain foreign : String) : String :=
  String.ofList
    (foreign.toList.map (fun c => if c = '.' then d else c) ++ '.' :: seppDomain.toList)

/-- The three messages in which a SEPP replaces foreign FQDNs by telescopic ones. -/
inductive TelescopicCase where
  | discoveryResponse
  | subscription
  | pduSessionCreate
  deriving DecidableEq, Repr

/-- The cSEPP rewrites every NF FQDN of a discovery response and forwards it to the NRF; the
pSEPP rewrites the FQDN of the callback URI of a subscription and forwards it to the producer NF,
and that of a PDU session creation and forwards it to the H-SMF. -/
@[req "REQ-33501-13.1.1.1-006" "REQ-33501-13.1.1.1-008" "REQ-33501-13.1.1.1-010"]
def seppForwardTelescopic (d : Char) (seppDomain : String) (case : TelescopicCase)
    (fqdns : List String) : String × List String :=
  (match case with
    | .discoveryResponse => "NRF"
    | .subscription => "producer NF"
    | .pduSessionCreate => "H-SMF",
   fqdns.map (telescopicFqdn d seppDomain))

#guard seppForwardTelescopic '-' "sepp.a" .subscription ["x.b"] = ("producer NF", ["x-b.sepp.a"])

/-- Back to the original FQDN: the delimiter becomes a period again and the
SEPP's own suffix is removed. Any other FQDN is left as it is. -/
@[req "REQ-33501-13.1.1.1-004"]
def originalFqdn (d : Char) (seppDomain fqdn : String) : String :=
  let suffix := '.' :: seppDomain.toList
  if suffix.isSuffixOf fqdn.toList then
    String.ofList ((fqdn.toList.take (fqdn.toList.length - suffix.length)).map
      fun c => if c = d then '.' else c)
  else fqdn

theorem original_of_telescopic (d : Char) (seppDomain foreign : String)
    (h : d ∉ foreign.toList) :
    originalFqdn d seppDomain (telescopicFqdn d seppDomain foreign) = foreign := by
  have hs : ('.' :: seppDomain.toList).isSuffixOf
      (foreign.toList.map (fun c => if c = '.' then d else c) ++ '.' :: seppDomain.toList) =
      true := by
    rw [List.isSuffixOf_iff_suffix]
    exact List.suffix_append _ _
  have hm : ∀ l : List Char, d ∉ l →
      (l.map (fun c => if c = '.' then d else c)).map (fun c => if c = d then '.' else c) =
        l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro hl
      simp only [List.mem_cons, not_or] at hl
      rw [List.map_cons, List.map_cons, ih hl.2]
      by_cases ha : a = '.'
      · simp [ha]
      · simp [ha, Ne.symm hl.1]
  simp only [originalFqdn, telescopicFqdn, String.toList_ofList, hs, ite_true]
  rw [List.take_left' (by simp), hm _ h, String.ofList_toList]

/-- Does the certificate `*.seppDomain` cover the FQDN? Exactly one label may
precede the domain. -/
def wildcardCovers (seppDomain fqdn : String) : Bool :=
  let suffix := '.' :: seppDomain.toList
  suffix.isSuffixOf fqdn.toList &&
    !(fqdn.toList.take (fqdn.toList.length - suffix.length)).contains '.'

/-- The SEPP's wildcard certificate covers every telescopic FQDN it generates. -/
@[req "REQ-33501-13.1.1.0-002"]
theorem wildcard_covers_telescopic (d : Char) (seppDomain foreign : String) (h : d ≠ '.') :
    wildcardCovers seppDomain (telescopicFqdn d seppDomain foreign) = true := by
  have hs : ('.' :: seppDomain.toList).isSuffixOf
      (foreign.toList.map (fun c => if c = '.' then d else c) ++ '.' :: seppDomain.toList) =
      true := by
    rw [List.isSuffixOf_iff_suffix]
    exact List.suffix_append _ _
  have hn : '.' ∉ foreign.toList.map (fun c => if c = '.' then d else c) := by
    intro hm
    obtain ⟨c, _, hc⟩ := List.mem_map.mp hm
    split at hc
    · exact h hc
    · rename_i hne
      exact hne hc
  simp only [wildcardCovers, telescopicFqdn, String.toList_ofList, hs, Bool.true_and]
  rw [List.take_left' (by simp)]
  simpa using hn

/-- In the TLS set-up with an NF or SCP that uses a telescopic FQDN, the SEPP
authenticates with its wildcard certificate. -/
@[req "REQ-33501-13.1.1.1-003"]
def seppCertificateFor (seppDomain requested : String) : Option String :=
  if wildcardCovers seppDomain requested then
    some (String.ofList ('*' :: '.' :: seppDomain.toList))
  else none

/-- The content of a message received over N32-f, with the FQDNs it carries. -/
inductive N32fContent where
  | nfDiscoveryResponse (targets : List String)
  | subscription (callback : String)
  | pduSessionCreate (vsmfSession : String)
  | other (fqdns : List String)
  deriving DecidableEq, Repr

def N32fContent.fqdns : N32fContent → List String
  | .nfDiscoveryResponse l => l
  | .subscription c => [c]
  | .pduSessionCreate v => [v]
  | .other l => l

/-- The messages for which the SEPP generates telescopic FQDNs: NF discovery
response, subscription with a callback URI and `PduSessionCreateData`. The
rewritten message is forwarded. -/
@[req "REQ-33501-13.1.1.1-001" "REQ-33501-13.1.1.1-002"]
def rewriteReceived (d : Char) (seppDomain : String) : N32fContent → N32fContent
  | .nfDiscoveryResponse l => .nfDiscoveryResponse (l.map (telescopicFqdn d seppDomain))
  | .subscription c => .subscription (telescopicFqdn d seppDomain c)
  | .pduSessionCreate v => .pduSessionCreate (telescopicFqdn d seppDomain v)
  | .other l => .other l

/-- What the SEPP forwards inside the PLMN for those three messages carries only
FQDNs of its own domain. -/
theorem received_fqdns_telescopic (d : Char) (seppDomain : String) (c : N32fContent)
    (hd : d ≠ '.') (h : ∀ l, c ≠ .other l) :
    ∀ f ∈ (rewriteReceived d seppDomain c).fqdns, wildcardCovers seppDomain f = true := by
  cases c with
  | nfDiscoveryResponse l =>
    intro f hf
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
    exact wildcard_covers_telescopic d seppDomain x hd
  | subscription x =>
    intro f hf
    simp [rewriteReceived, N32fContent.fqdns] at hf
    subst hf
    exact wildcard_covers_telescopic d seppDomain x hd
  | pduSessionCreate x =>
    intro f hf
    simp [rewriteReceived, N32fContent.fqdns] at hf
    subst hf
    exact wildcard_covers_telescopic d seppDomain x hd
  | other l => exact absurd rfl (h l)

/-- An SBI request: authority, apiRoot of the request URI and the
`3gpp-Sbi-Target-apiRoot` header. -/
structure SbiRequest where
  authority : String
  apiRoot : String
  targetApiRoot : Option String
  deriving DecidableEq, Repr

/-- The SEPP supports both ways for an NF of its PLMN to name a target: the
target header, or else a telescopic FQDN as authority. -/
@[req "REQ-33501-13.1.1.0-003"]
def targetOf (d : Char) (seppDomain : String) (r : SbiRequest) : String :=
  r.targetApiRoot.getD (originalFqdn d seppDomain r.authority)

/-- With PRINS the header gives the apiRoot of the protected request, and is
removed. -/
@[req "REQ-33501-13.1.1.2-001"]
def seppForwardPrins (r : SbiRequest) : SbiRequest :=
  { r with apiRoot := r.targetApiRoot.getD r.apiRoot, targetApiRoot := none }

/-- With TLS the authority becomes the FQDN of the receiving SEPP. -/
@[req "REQ-33501-13.1.1.2-002"]
def seppForwardTls (receivingSepp : String) (r : SbiRequest) : SbiRequest :=
  { r with authority := receivingSepp }

@[req "REQ-33501-13.1.1.2-003"]
theorem target_header_unchanged (s : String) (r : SbiRequest) :
    (seppForwardTls s r).targetApiRoot = r.targetApiRoot := rfl

/-! ## Protection between SEPPs (clause 13.1.2) -/

/-- Trusted root certificates with their PLMN IDs, and for PRINS possibly the RI
identifiers. -/
@[req "REQ-33501-13.1.2-003"]
structure TrustAnchor where
  roots : List String
  plmnIds : List String
  riIds : List String := []
  deriving DecidableEq, Repr

def anchorsDisjoint (a b : TrustAnchor) : Bool :=
  !(a.plmnIds.any b.plmnIds.contains) && !(a.riIds.any b.riIds.contains)

/-- The SEPP's set of trust anchors: a new one is refused if it repeats a PLMN ID
or an RI identifier. -/
@[req "REQ-33501-13.1.2-002" "REQ-33501-5.9.3.2-014"]
def addAnchor (store : List TrustAnchor) (a : TrustAnchor) : List TrustAnchor :=
  if store.all (anchorsDisjoint a) then a :: store else store

/-- A PLMN ID and an RI identifier stay in at most one trust anchor when an anchor is added. -/
@[req "REQ-33501-13.1.2-004"]
theorem addAnchor_keeps_each_identifier_in_one_anchor (store : List TrustAnchor)
    (a : TrustAnchor)
    (h : store.Pairwise fun x y =>
      (∀ plmnId ∈ x.plmnIds, plmnId ∉ y.plmnIds) ∧ ∀ riId ∈ x.riIds, riId ∉ y.riIds) :
    (addAnchor store a).Pairwise fun x y =>
      (∀ plmnId ∈ x.plmnIds, plmnId ∉ y.plmnIds) ∧ ∀ riId ∈ x.riIds, riId ∉ y.riIds := by
  have key : ∀ x y : TrustAnchor, anchorsDisjoint x y = true →
      (∀ plmnId ∈ x.plmnIds, plmnId ∉ y.plmnIds) ∧ ∀ riId ∈ x.riIds, riId ∉ y.riIds := by
    intro x y hxy
    simpa [anchorsDisjoint] using hxy
  unfold addAnchor
  split
  · rename_i ha
    exact List.pairwise_cons.mpr ⟨fun y hy => key a y (List.all_eq_true.mp ha y hy), h⟩
  · exact h

/-- The anchors that list one of the identifiers of a certificate. -/
def anchorsFor (ids : TrustAnchor → List String) (anchors : List TrustAnchor)
    (certIds : List String) : List TrustAnchor :=
  anchors.filter fun a => certIds.any (ids a).contains

/-- The anchor of the PLMN IDs of a SEPP certificate: the certificate is rejected
when they map to different anchors. -/
@[req "REQ-33501-13.1.2-005"]
def selectAnchor (anchors : List TrustAnchor) (certPlmnIds : List String) : Option TrustAnchor :=
  match anchorsFor (·.plmnIds) anchors certPlmnIds with
  | [a] => some a
  | _ => none

/-- The same for the RI identifiers of an RI certificate. A certificate whose
identifiers map to different anchors should be rejected: an implementation that
does not reject it takes the first anchor. -/
@[req "REQ-33501-13.1.2-019" "REQ-33501-13.1.2-020"]
def selectRiAnchor (anchors : List TrustAnchor) (certRiIds : List String)
    (rejectAmbiguous : Bool := true) : Option TrustAnchor :=
  match anchorsFor (·.riIds) anchors certRiIds with
  | [] => none
  | [a] => some a
  | a :: _ :: _ => if rejectAmbiguous then none else some a

/-- Whose certificate it is, with the trust anchor it is verified against. -/
inductive N32Peer where
  | peerSepp (anchor : TrustAnchor)
  | roamingIntermediary (anchor : TrustAnchor)
  deriving DecidableEq, Repr

/-- The SEPP tells the certificate of a peer SEPP, with PLMN IDs, from that of a
Roaming Intermediary, with RI identifiers. -/
@[req "REQ-33501-5.9.3.2-013"]
def classifyN32Certificate (anchors : List TrustAnchor) (certPlmnIds certRiIds : List String) :
    Option N32Peer :=
  if certRiIds.isEmpty then (selectAnchor anchors certPlmnIds).map .peerSepp
  else (selectRiAnchor anchors certRiIds).map .roamingIntermediary

/-- A certificate whose PLMN IDs belong to two different trust anchors is rejected. -/
@[req "REQ-33501-13.1.2-007"]
theorem certificate_spanning_two_anchors_rejected (anchors : List TrustAnchor)
    (certPlmnIds : List String) (first second : TrustAnchor) (hFirst : first ∈ anchors)
    (hSecond : second ∈ anchors) (p q : String) (hp : p ∈ certPlmnIds) (hq : q ∈ certPlmnIds)
    (pFirst : p ∈ first.plmnIds) (qSecond : q ∈ second.plmnIds) (different : first ≠ second) :
    selectAnchor anchors certPlmnIds = none := by
  have mem : ∀ x ∈ anchors, ∀ plmnId ∈ certPlmnIds, plmnId ∈ x.plmnIds →
      x ∈ anchorsFor (·.plmnIds) anchors certPlmnIds := by
    intro x hx plmnId hc hm
    simp only [anchorsFor, List.mem_filter, List.any_eq_true]
    exact ⟨hx, plmnId, hc, by simpa using hm⟩
  have m1 := mem first hFirst p hp pFirst
  have m2 := mem second hSecond q hq qSecond
  unfold selectAnchor
  split
  · rename_i a heq
    rw [heq, List.mem_singleton] at m1 m2
    exact absurd (m1.trans m2.symm) different
  · rfl

@[req "REQ-33501-13.1.2-006"]
def verifyChain (anchors : List TrustAnchor) (certIds : List String) (root : String) : Bool :=
  match selectAnchor anchors certIds with
  | some a => a.roots.contains root
  | none => false

theorem two_anchors_rejected (a b : TrustAnchor) (l : List TrustAnchor) (anchors : List TrustAnchor)
    (ids : List String) (root : String)
    (h : anchorsFor (·.plmnIds) anchors ids = a :: b :: l) :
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

def n32cSecurity (_ : Intermediaries) : N32Security := .tls

/-- An N32-c connection is accepted only with TLS, whatever sits between the
SEPPs. -/
def n32cAccepts (i : Intermediaries) (s : N32Security) : Bool := s == n32cSecurity i

theorem n32c_uses_tls (i : Intermediaries) : n32cSecurity i = .tls := rfl

/-- An N32-c connection between the SEPPs is accepted exactly when it uses TLS. -/
@[req "REQ-33501-13.1.2-001"]
theorem n32c_connection_requires_tls (i : Intermediaries) (s : N32Security) :
    n32cAccepts i s = true ↔ s = .tls := by
  simp [n32cAccepts, n32cSecurity]

/-- N32-f uses TLS without intermediaries, either with routing-only ones, and
PRINS with modifying ones. -/
@[req "REQ-33501-13.1.2-008" "REQ-33501-13.1.2-009" "REQ-33501-13.1.2-014"]
def n32fAllowed : Intermediaries → List N32Security
  | .none => [.tls]
  | .ipRoutingOnly => [.tls, .prins]
  | .modifying => [.prins]

theorem modifying_needs_prins : N32Security.tls ∉ n32fAllowed .modifying := by decide

structure N32cCertificate where
  connection : Nat
  plmnIds : List String
  deriving DecidableEq, Repr

/-- The N32-c connection an N32-f TLS connection belongs to: one whose
certificate has every PLMN ID of the N32-f certificate. Without one the N32-f
certificate is rejected. -/
@[req "REQ-33501-13.1.2-010" "REQ-33501-13.1.2-011"]
def correlate (n32c : List N32cCertificate) (n32fIds : List String) : Option N32cCertificate :=
  n32c.find? fun c => n32fIds.all c.plmnIds.contains

theorem correlate_sound (n32c : List N32cCertificate) (f : List String) (c : N32cCertificate)
    (h : correlate n32c f = some c) (x : String) (hx : x ∈ f) : x ∈ c.plmnIds := by
  have := List.find?_some h
  simp only [List.all_eq_true] at this
  simpa using this x hx

/-- PLMN IDs in headers and JSON fields are matched against those of the trust
anchor or of the N32-f context. Returns whether the message passes and what is
logged; in logging mode it always passes. -/
@[req "REQ-33501-13.1.2-012" "REQ-33501-13.1.2-013"]
def checkPlmnIds (expected inMessage : List String) (logOnly : Bool) : Bool × List String :=
  let bad := inMessage.filter fun i => !expected.contains i
  (bad.isEmpty || logOnly, bad)

/-- Transport protection between a SEPP and an RI. -/
inductive RiHopProtection where
  | ndsIp
  | tlsVpn (mutualAuth : Bool)
  | none
  deriving DecidableEq, Repr

/-- With PRINS the hop to an RI also has NDS/IP or a mutually authenticated TLS
VPN. -/
def riHopOk : N32Security → RiHopProtection → Bool
  | .prins, .ndsIp => true
  | .prins, .tlsVpn mutualAuth => mutualAuth
  | .prins, .none => false
  | .tls, _ => true

/-- With PRINS, a message leaves for a Roaming Intermediary over the transport protection of the
hop; a hop without the required protection is not used. -/
def sendToRi (hop : RiHopProtection) (message : List UInt8) :
    Option (RiHopProtection × List UInt8) :=
  if riHopOk .prins hop then some (hop, message) else none

/-- What is sent to a Roaming Intermediary went over NDS/IP or a mutually authenticated TLS
VPN. -/
@[req "REQ-33501-13.1.2-015"]
theorem sent_to_ri_uses_additional_protection (hop used : RiHopProtection)
    (message sent : List UInt8) (h : sendToRi hop message = some (used, sent)) :
    used = .ndsIp ∨ used = .tlsVpn (mutualAuth := true) := by
  unfold sendToRi at h
  split at h
  · rename_i ok
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    cases hop with
    | ndsIp => exact Or.inl rfl
    | tlsVpn mutualAuth =>
      cases mutualAuth with
      | false => simp [riHopOk] at ok
      | true => exact Or.inr rfl
    | none => simp [riHopOk] at ok
  · simp at h

/-- NDS/IP is one of the methods over which the SEPP sends to a Roaming Intermediary. -/
@[req "REQ-33501-13.1.2-016"]
theorem sends_to_ri_over_nds_ip (message : List UInt8) :
    sendToRi .ndsIp message = some (.ndsIp, message) :=
  rfl

/-- The selected anchor is one of the SEPP's anchors and lists one of the
identifiers of the certificate. -/
theorem selectAnchor_sound (anchors : List TrustAnchor) (ids : List String) (a : TrustAnchor)
    (h : selectAnchor anchors ids = some a) :
    a ∈ anchors ∧ ∃ i ∈ ids, a.plmnIds.contains i = true := by
  unfold selectAnchor at h
  split at h
  · rename_i b hf
    obtain rfl := Option.some.inj h
    have hm : b ∈ anchorsFor (·.plmnIds) anchors ids := by rw [hf]; simp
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

/-! ## Protection policies (clause 13.2.3) -/

/-- Data types that a policy can require to be encrypted. -/
inductive DataType where
  | supiOrNai
  | authenticationVector
  | location
  | cryptographicMaterial
  | authorizationToken
  /-- Content of SMS over SBI: not a data type of clause 13.2.3.2, but one that clause
  5.9.3.3 makes confidential on N32-f. -/
  | smsContent
  | other
  deriving DecidableEq, Repr

/-- A data-type encryption policy, with its identifier and release. -/
@[req "REQ-33501-13.2.3.2-003" "REQ-33501-13.2.2.1-005"]
structure EncryptionPolicy where
  id : Nat
  release : Nat
  encrypt : List DataType
  deriving DecidableEq, Repr

/-- Which IEs (JSON paths) of one API hold which data type, and which API it is:
NF name, API version, mapping identifier and NF release. -/
structure PlacementMapping where
  api : String
  ies : List (String × DataType)
  nfName : String := ""
  apiVersion : String := ""
  mappingId : Nat := 0
  release : Nat := 19
  deriving DecidableEq, Repr

/-- The IEs an RI provider may modify, as JSON paths. -/
@[req "REQ-33501-13.2.3.4-004" "REQ-33501-13.2.2.1-003"]
structure ModificationPolicy where
  provider : String
  allowedPaths : List String
  deriving DecidableEq, Repr

/-- A mapping identifies its NF API: NF name, API version, mapping identifier
and NF release are all present. -/
@[req "REQ-33501-13.2.3.3-007"]
def PlacementMapping.identifiesApi (m : PlacementMapping) : Bool :=
  !m.nfName.isEmpty && !m.apiVersion.isEmpty && m.mappingId != 0 && m.release != 0

/-- The IEs to encrypt: those holding a data type the policy names. -/
@[req "REQ-33501-13.2.3.2-001"]
def mustEncrypt (p : EncryptionPolicy) (m : PlacementMapping) : List String :=
  (m.ies.filter fun x => p.encrypt.contains x.2).map (·.1)

/-- The encryption policies of the two partner SEPPs name the same data types. -/
def policiesConsistent (mine theirs : EncryptionPolicy) : Bool :=
  mine.encrypt.all theirs.encrypt.contains && theirs.encrypt.all mine.encrypt.contains

/-- Equal policies make both SEPPs cipher the same IEs. -/
theorem consistent_same_ciphering (mine theirs : EncryptionPolicy) (m : PlacementMapping)
    (h : policiesConsistent mine theirs = true) : mustEncrypt mine m = mustEncrypt theirs m := by
  simp only [policiesConsistent, Bool.and_eq_true, List.all_eq_true] at h
  unfold mustEncrypt
  congr 1
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  exact ⟨fun hx => h.1 _ (by simpa using hx), fun hx => h.2 _ (by simpa using hx)⟩

/-- The IEs of one data type. -/
def iesOfType (m : PlacementMapping) (t : DataType) : List String :=
  (m.ies.filter fun x => x.2 == t).map (·.1)

/-- A mapping tells for each type, cryptographic material and authorization
tokens included, exactly which IEs hold it. -/
theorem mem_iesOfType (m : PlacementMapping) (t : DataType) (ie : String) :
    ie ∈ iesOfType m t ↔ (ie, t) ∈ m.ies := by
  simp only [iesOfType, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact hx
  · intro h
    exact ⟨(ie, t), ⟨h, rfl⟩, rfl⟩

/-- A mapping tells which IEs contain SUPI or NAI. -/
@[req "REQ-33501-13.2.3.3-002"]
theorem mapping_tells_supi_or_nai_ies (m : PlacementMapping) (ie : String) :
    ie ∈ iesOfType m .supiOrNai ↔ (ie, .supiOrNai) ∈ m.ies :=
  mem_iesOfType m .supiOrNai ie

/-- A mapping tells which IEs contain authentication vectors. -/
@[req "REQ-33501-13.2.3.3-003"]
theorem mapping_tells_authentication_vector_ies (m : PlacementMapping) (ie : String) :
    ie ∈ iesOfType m .authenticationVector ↔ (ie, .authenticationVector) ∈ m.ies :=
  mem_iesOfType m .authenticationVector ie

/-- A mapping tells which IEs contain location data. -/
@[req "REQ-33501-13.2.3.3-004"]
theorem mapping_tells_location_ies (m : PlacementMapping) (ie : String) :
    ie ∈ iesOfType m .location ↔ (ie, .location) ∈ m.ies :=
  mem_iesOfType m .location ie

/-- A mapping tells which IEs contain cryptographic material. -/
@[req "REQ-33501-13.2.3.3-005"]
theorem mapping_tells_cryptographic_material_ies (m : PlacementMapping) (ie : String) :
    ie ∈ iesOfType m .cryptographicMaterial ↔ (ie, .cryptographicMaterial) ∈ m.ies :=
  mem_iesOfType m .cryptographicMaterial ie

/-- A mapping tells which IEs contain authorization tokens. -/
@[req "REQ-33501-13.2.3.3-006"]
theorem mapping_tells_authorization_token_ies (m : PlacementMapping) (ie : String) :
    ie ∈ iesOfType m .authorizationToken ↔ (ie, .authorizationToken) ∈ m.ies :=
  mem_iesOfType m .authorizationToken ie

/-- Segment-wise path matching: `*` stands for exactly one path segment. -/
def segCovers : List String → List String → Bool
  | [], [] => true
  | p :: ps, s :: ss => (p == "*" || p == s) && segCovers ps ss
  | _, _ => false

/-- JSON paths are `/` separated. The wildcard syntax is not given in the
clause (see `docs/FROM_MEMORY.md`). -/
def pathCovers (pattern path : String) : Bool :=
  segCovers (pattern.splitOn "/") (path.splitOn "/")

theorem segCovers_refl (l : List String) : segCovers l l = true := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [segCovers, ih]

/-- A wildcard segment stands for any segment. -/
@[req "REQ-33501-13.2.3.4-005"]
theorem segCovers_wildcard (s : String) (ps ss : List String) :
    segCovers ("*" :: ps) (s :: ss) = segCovers ps ss := by
  simp [segCovers]

/-- An RI may modify only the listed paths, never one that holds encrypted
data. -/
@[req "REQ-33501-13.2.3.4-001"]
def modificationAllowed (p : ModificationPolicy) (encrypted : List String) (path : String) : Bool :=
  p.allowedPaths.any (pathCovers · path) && !encrypted.contains path

theorem encrypted_never_modifiable (p : ModificationPolicy) (e : List String) (x : String)
    (h : x ∈ e) : modificationAllowed p e x = false := by
  simp [modificationAllowed, h]

/-- The policies of the two kinds. -/
structure ProtectionSuite where
  encryption : EncryptionPolicy
  modification : List ModificationPolicy

/-- A change an RI makes to a message element: addition, deletion or
modification. -/
inductive RiEdit where
  | add (path value : String)
  | delete (path : String)
  | modify (path value : String)
  deriving DecidableEq, Repr

def RiEdit.path : RiEdit → String
  | .add p _ => p
  | .delete p => p
  | .modify p _ => p

/-- An RI edit is applied to the elements of a message only where the
modification policy allows it, never on an element that is encrypted. -/
@[req "REQ-33501-5.9.3.1-002"]
def applyRiEdit (p : ModificationPolicy) (encrypted : List String)
    (message : List (String × String)) (e : RiEdit) : List (String × String) :=
  if modificationAllowed p encrypted e.path then
    match e with
    | .add k v => if message.any (·.1 == k) then message else message ++ [(k, v)]
    | .delete k => message.filter (·.1 != k)
    | .modify k v => message.map fun x => if x.1 == k then (k, v) else x
  else message

/-- Together they say which IEs are confidentiality protected and which an RI may
modify. -/
def protectionOfIe (s : ProtectionSuite) (m : PlacementMapping) (ie : String) : Bool × Bool :=
  ((mustEncrypt s.encryption m).contains ie,
    s.modification.any fun p => modificationAllowed p (mustEncrypt s.encryption m) ie)

/-- What the protection policy suite says of one IE. -/
structure IeProtection where
  confidential : Bool
  modifiableByRi : Bool
  deriving DecidableEq, Repr

/-- Together the data-type encryption policy and the modification policies determine whether an
IE is confidentiality protected and whether an RI may modify it. -/
@[req "REQ-33501-13.2.3.1-001"]
def ieProtection (s : ProtectionSuite) (m : PlacementMapping) (ie : String) : IeProtection :=
  { confidential := (mustEncrypt s.encryption m).contains ie
    modifiableByRi :=
      s.modification.any fun p => modificationAllowed p (mustEncrypt s.encryption m) ie }

theorem never_both (s : ProtectionSuite) (m : PlacementMapping) (ie : String)
    (h : (protectionOfIe s m ie).1 = true) : (protectionOfIe s m ie).2 = false := by
  simp only [protectionOfIe, List.contains_eq_mem, decide_eq_true_eq] at h
  simp [protectionOfIe, modificationAllowed, h]

/-- What the SEPP stores: for outgoing messages the generic and partner specific
encryption policies, the placement mappings and the modification policies (per RI
provider, `none` for any partner, or per provider and partner); for incoming
messages the partner specific policies of both kinds. -/
structure SeppPolicies where
  generic : EncryptionPolicy
  perPartner : List (String × EncryptionPolicy) := []
  mappings : List PlacementMapping := []
  modifications : List (Option String × ModificationPolicy) := []
  incomingEncryption : List (String × EncryptionPolicy) := []
  incomingModifications : List (String × ModificationPolicy) := []

/-- A partner specific encryption policy takes precedence over the generic one. -/
@[req "REQ-33501-13.2.3.2-002" "REQ-33501-13.2.3.5-003" "REQ-33501-13.2.3.5-004"]
def effectivePolicy (s : SeppPolicies) (partner : String) : EncryptionPolicy :=
  (s.perPartner.lookup partner).getD s.generic

/-- The operator sets the encryption policy of a partner by hand. -/
def configurePartnerPolicy (s : SeppPolicies) (partner : String) (p : EncryptionPolicy) :
    SeppPolicies :=
  { s with perPartner := (partner, p) :: s.perPartner }

theorem configure_effective (s : SeppPolicies) (partner : String) (p : EncryptionPolicy) :
    effectivePolicy (configurePartnerPolicy s partner p) partner = p := by
  simp [effectivePolicy, configurePartnerPolicy]

/-- The interface through which the operator configures the protection policies
of a partner by hand: its encryption policy, its modification policy, or both. -/
@[req "REQ-33501-13.2.3.5-001"]
def configurePolicies (s : SeppPolicies) (partner : String)
    (encryption : Option EncryptionPolicy) (modification : Option ModificationPolicy) :
    SeppPolicies :=
  { s with
    perPartner := (encryption.map fun p => (partner, p)).toList ++ s.perPartner
    modifications := (modification.map fun m => (some partner, m)).toList ++ s.modifications }

/-- The placement mapping of an API, held by the SEPP. -/
@[req "REQ-33501-13.2.3.5-005"]
def mappingFor (s : SeppPolicies) (api : String) : Option PlacementMapping :=
  s.mappings.find? (·.api == api)

private def findModification (l : List (Option String × ModificationPolicy))
    (partner : Option String) (provider : String) : Option ModificationPolicy :=
  (l.find? fun x => x.1 == partner && x.2.provider == provider).map (·.2)

/-- The modification policy of an RI provider for a partner: the one specific to
both, else the one of the provider. -/
@[req "REQ-33501-13.2.3.4-006" "REQ-33501-13.2.3.5-006"]
def policyFor (s : SeppPolicies) (partner provider : String) : Option ModificationPolicy :=
  (findModification s.modifications (some partner) provider).or
    (findModification s.modifications none provider)

/-- The nodes of an N32 exchange. -/
inductive N32Node where
  | nf
  | sepp
  | roamingIntermediary
  deriving DecidableEq, Repr

/-- The protection policies are held by the SEPP: no other node of the exchange has them. -/
def policiesAt (s : SeppPolicies) : N32Node → Option SeppPolicies
  | .sepp => some s
  | _ => none

@[req "REQ-33501-13.2.3.3-008"]
theorem mapping_resides_in_sepp (s : SeppPolicies) (api : String) :
    (policiesAt s .sepp).bind (mappingFor · api) = mappingFor s api ∧
      ∀ node, node ≠ .sepp → (policiesAt s node).bind (mappingFor · api) = none :=
  ⟨rfl, fun node hn => by cases node <;> first | rfl | exact absurd rfl hn⟩

@[req "REQ-33501-13.2.3.4-007"]
theorem modification_policy_resides_in_sepp (s : SeppPolicies) (partner provider : String) :
    (policiesAt s .sepp).bind (policyFor · partner provider) = policyFor s partner provider ∧
      ∀ node, node ≠ .sepp → (policiesAt s node).bind (policyFor · partner provider) = none :=
  ⟨rfl, fun node hn => by cases node <;> first | rfl | exact absurd rfl hn⟩

/-- An N32 connection is set up only when a modification policy was agreed with
each of the RI providers on the way. -/
def mayEstablishN32 (s : SeppPolicies) (partner : String) (providers : List String) : Bool :=
  providers.all fun p => (policyFor s partner p).isSome

/-- An N32 connection with a partner over the given RI providers. -/
structure N32Connection where
  partner : String
  providers : List String
  deriving DecidableEq, Repr

def establishN32 (s : SeppPolicies) (partner : String) (providers : List String) :
    Option N32Connection :=
  if mayEstablishN32 s partner providers then
    some { partner := partner, providers := providers }
  else none

/-- A connection is established only when a modification policy was agreed with each of its RI
providers beforehand. -/
@[req "REQ-33501-13.2.3.4-002"]
theorem connection_needs_agreed_modification_policies (s : SeppPolicies) (partner : String)
    (providers : List String) (connection : N32Connection)
    (established : establishN32 s partner providers = some connection) :
    ∀ provider ∈ connection.providers, (policyFor s partner provider).isSome = true := by
  unfold establishN32 at established
  split at established
  · rename_i may
    obtain rfl := Option.some.inj established
    exact List.all_eq_true.mp may
  · simp at established

/-- The policy stored for receiving from a partner through one of its RI
providers. -/
@[req "REQ-33501-13.2.3.4-008" "REQ-33501-13.2.3.5-009"]
def incomingModification (s : SeppPolicies) (partner provider : String) :
    Option ModificationPolicy :=
  (s.incomingModifications.find? fun x => x.1 == partner && x.2.provider == provider).map (·.2)

@[req "REQ-33501-13.2.3.5-008"]
def incomingEncryption (s : SeppPolicies) (partner : String) : Option EncryptionPolicy :=
  s.incomingEncryption.lookup partner

inductive MismatchAction where
  | none
  | sendError
  | warn
  deriving DecidableEq, Repr

/-- Policies received over N32-c are compared with those configured by hand for
the partner and RI provider; a mismatch in either leads to an error message or a
local warning, as the operator chooses. -/
@[req "REQ-33501-13.2.3.6-001" "REQ-33501-13.2.3.6-002" "REQ-33501-13.2.3.6-004"]
def onReceivedPolicies (s : SeppPolicies) (partner : String) (encryption : EncryptionPolicy)
    (modification : ModificationPolicy) (operatorSendsError : Bool) : MismatchAction :=
  if incomingEncryption s partner == some encryption &&
      incomingModification s partner modification.provider == some modification then .none
  else if operatorSendsError then .sendError else .warn

/-- The data-type encryption policies of the partner SEPPs have to be equal: a received policy that
differs from the one held for the partner is reported, by an error message or a warning. -/
@[req "REQ-33501-13.2.3.2-004"]
theorem unequal_encryption_policy_reported (s : SeppPolicies) (partner : String)
    (encryption : EncryptionPolicy) (modification : ModificationPolicy) (operatorSendsError : Bool)
    (differs : incomingEncryption s partner ≠ some encryption) :
    onReceivedPolicies s partner encryption modification operatorSendsError ≠ .none := by
  have unequal : (incomingEncryption s partner == some encryption) = false := by
    simpa using differs
  cases operatorSendsError <;> simp [onReceivedPolicies, unequal]

/-! ## N32-c negotiation (clause 13.2.2) -/

structure RiSecurityInfo where
  provider : String
  keys : List String
  deriving DecidableEq, Repr

/-- The error message of a policy mismatch: the `REQUESTED_PARAM_MISMATCH`
response of TS 29.573 to the peer SEPP. -/
@[req "REQ-33501-13.2.3.6-003"]
def mismatchErrorMessage : MismatchAction → Option (Nat × String)
  | .sendError => some (409, "REQUESTED_PARAM_MISMATCH")
  | _ => none

/-- Complete policies, or only a security profile. -/
@[req "REQ-33501-13.2.2.2-014"]
inductive PolicyOffer where
  | complete (suite : ProtectionSuite)
  | profile (id : Nat)

/-- The configuration a SEPP brings to the negotiation. `contextId` is the random
value it picked for this exchange. -/
structure SeppConfig where
  cipherSuites : List Nat
  contextId : Nat
  policy : Option PolicyOffer := none
  riInfo : List RiSecurityInfo := []

/-- The Security Parameter Exchange request: what may be exchanged is the cipher
suites, the N32-f context ID, the policies and the RI security information. -/
structure ExchangeRequest where
  cipherSuites : List Nat
  contextId : Nat
  policy : Option PolicyOffer
  riInfo : List RiSecurityInfo

structure ExchangeResponse where
  suite : Nat
  contextId : Nat
  policy : Option PolicyOffer
  riInfo : List RiSecurityInfo

/-- The initiator sends its cipher suites in its order of priority, and its
policies. -/
def buildRequest (c : SeppConfig) : ExchangeRequest :=
  ⟨c.cipherSuites, c.contextId, c.policy, c.riInfo⟩

/-- The request carries the initiator's cipher suites in the order of its configuration, which
is its order of priority. -/
@[req "REQ-33501-13.2.2.2-002" "REQ-33501-13.2.2.2-003"]
theorem request_carries_cipher_suites_in_priority_order (c : SeppConfig) :
    (buildRequest c).cipherSuites = c.cipherSuites :=
  rfl

/-- The request carries the data-type encryption policies and the modification policies of the
initiator. -/
@[req "REQ-33501-13.2.2.2-010"]
theorem request_carries_protection_policies (c : SeppConfig) (encryption : EncryptionPolicy)
    (modification : List ModificationPolicy)
    (configured : c.policy =
      some (.complete { encryption := encryption, modification := modification })) :
    (buildRequest c).policy =
      some (.complete { encryption := encryption, modification := modification }) :=
  configured

/-- The responder picks among the suites both support, by local policy (by
default the initiator's highest priority). -/
@[req "REQ-33501-13.2.2.2-005"]
def selectSuite (supported : List Nat) (r : ExchangeRequest)
    (localPolicy : List Nat → Option Nat := List.head?) : Option Nat :=
  let common := r.cipherSuites.filter supported.contains
  (localPolicy common).filter common.contains

theorem selected_is_common (s : List Nat) (r : ExchangeRequest) (c : Nat)
    (localPolicy : List Nat → Option Nat) (h : selectSuite s r localPolicy = some c) :
    c ∈ r.cipherSuites ∧ c ∈ s := by
  have hx := (Option.filter_eq_some_iff.mp h).2
  have := List.mem_filter.mp (List.contains_iff_mem.mp hx)
  exact ⟨this.1, by simpa using this.2⟩

@[req "REQ-33501-13.2.2.2-006" "REQ-33501-13.2.2.2-007" "REQ-33501-13.2.2.2-012"]
def respond (c : SeppConfig) (r : ExchangeRequest) : Option ExchangeResponse :=
  (selectSuite c.cipherSuites r).map fun s => ⟨s, c.contextId, c.policy, c.riInfo⟩

/-- What a SEPP holds after the negotiation. -/
structure N32cState where
  myContextId : Nat
  peerContextId : Nat
  suite : Nat
  peerPolicy : Option PolicyOffer
  peerRiInfo : List RiSecurityInfo

/-- The exchange between the initiating and the responding SEPP: the state each
ends with. -/
@[req "REQ-33501-5.9.3.2-006"]
def negotiateN32c (i r : SeppConfig) : Option (N32cState × N32cState) :=
  (respond r (buildRequest i)).map fun a =>
    (⟨i.contextId, a.contextId, a.suite, a.policy, a.riInfo⟩,
     ⟨r.contextId, (buildRequest i).contextId, a.suite, (buildRequest i).policy,
       (buildRequest i).riInfo⟩)

private theorem negotiateN32c_some (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b)) :
    ∃ s, selectSuite r.cipherSuites (buildRequest i) = some s ∧
      a = ⟨i.contextId, r.contextId, s, r.policy, r.riInfo⟩ ∧
      b = ⟨r.contextId, i.contextId, s, i.policy, i.riInfo⟩ := by
  unfold negotiateN32c respond at h
  rw [Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, h⟩ := h
  simp only [Function.comp, Prod.mk.injEq] at h
  exact ⟨s, hs, h.1.symm, h.2.symm⟩

/-- Both SEPPs agree on one suite that both support. -/
@[req "REQ-33501-13.2.2.2-001"]
theorem n32c_suite (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b)) :
    a.suite = b.suite ∧ a.suite ∈ i.cipherSuites ∧ a.suite ∈ r.cipherSuites := by
  obtain ⟨s, hs, rfl, rfl⟩ := negotiateN32c_some i r a b h
  have := selected_is_common _ _ _ _ hs
  exact ⟨rfl, this.1, this.2⟩

/-- Each SEPP gets the context ID chosen by the other, to put in the messages it
sends to it. -/
@[req "REQ-33501-13.2.2.2-004" "REQ-33501-13.2.2.4.1-002" "REQ-33501-13.2.2.4.1-003"]
theorem n32c_contexts (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b)) :
    a.peerContextId = b.myContextId ∧ b.peerContextId = a.myContextId ∧
      a.peerContextId = r.contextId ∧ b.peerContextId = i.contextId := by
  obtain ⟨s, _, rfl, rfl⟩ := negotiateN32c_some i r a b h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Each SEPP stores the policies the other sent, if any. -/
@[req "REQ-33501-13.2.2.2-008" "REQ-33501-13.2.2.2-009" "REQ-33501-13.2.2.2-011"
  "REQ-33501-13.2.2.2-013"]
theorem n32c_policies (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b)) : a.peerPolicy = r.policy ∧ b.peerPolicy = i.policy := by
  obtain ⟨s, _, rfl, rfl⟩ := negotiateN32c_some i r a b h
  exact ⟨rfl, rfl⟩

/-- Both SEPPs end up with the other's RI security information, and both sides'
modification policies are exchanged, covering the whole connection. -/
@[req "REQ-33501-13.2.2.2-015"]
theorem n32c_ri_info (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b)) :
    a.peerRiInfo = r.riInfo ∧ b.peerRiInfo = i.riInfo ∧
      (∀ s, r.policy = some (.complete s) → a.peerPolicy = some (.complete s)) ∧
      (∀ s, i.policy = some (.complete s) → b.peerPolicy = some (.complete s)) := by
  obtain ⟨s, _, rfl, rfl⟩ := negotiateN32c_some i r a b h
  exact ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩

/-- To cover the whole N32 connection, the negotiation gives each partner SEPP the modification
policies of the other, sent with its data-type encryption policy. -/
@[req "REQ-33501-13.2.3.4-003"]
theorem n32c_partners_exchange_modification_policies (i r : SeppConfig) (a b : N32cState)
    (h : negotiateN32c i r = some (a, b))
    (initiatorEncryption responderEncryption : EncryptionPolicy)
    (initiatorModification responderModification : List ModificationPolicy)
    (initiatorOffers : i.policy = some (.complete
      { encryption := initiatorEncryption, modification := initiatorModification }))
    (responderOffers : r.policy = some (.complete
      { encryption := responderEncryption, modification := responderModification })) :
    a.peerPolicy = some (.complete
        { encryption := responderEncryption, modification := responderModification }) ∧
      b.peerPolicy = some (.complete
        { encryption := initiatorEncryption, modification := initiatorModification }) := by
  obtain ⟨s, _, rfl, rfl⟩ := negotiateN32c_some i r a b h
  exact ⟨responderOffers, initiatorOffers⟩

inductive TlsExporter where
  | rfc5705
  | rfc8446
  deriving DecidableEq, Repr

/-- The keying material is exported from the TLS session, with the exporter of
its TLS version. -/
@[req "REQ-33501-13.2.2.2-017" "REQ-33501-13.2.2.2-018"]
def exporterFor : TlsVersion → Option TlsExporter
  | .tls12 => some .rfc5705
  | .tls13 => some .rfc8446
  | _ => none

/-- The keying material is exported from the TLS session between the SEPPs with
the export function of the session, the exporter of its TLS version. -/
@[req "REQ-33501-13.2.2.2-016"]
def exportN32MasterKey (tlsExport : TlsExporter → List UInt8) (v : TlsVersion) :
    Option (List UInt8) :=
  (exporterFor v).map tlsExport

inductive SeppRole where
  | initiator
  | responder
  deriving DecidableEq, Repr

structure N32cSession where
  client : SeppRole
  mutualTls : Bool := true
  deriving DecidableEq, Repr

/-- To send over N32-c a SEPP uses a session in which it is the client, and sets
up a new mutually authenticated one if it has none: the responder for its first
reverse traffic, either SEPP after a teardown. -/
@[req "REQ-33501-13.2.2.2-021"]
def openN32c (sessions : List N32cSession) (sender : SeppRole) : List N32cSession :=
  if sessions.any (·.client == sender) then sessions else ⟨sender, true⟩ :: sessions

/-- A responder with no session of its own sets up a second, mutually authenticated one. -/
@[req "REQ-33501-13.2.2.2-020"]
theorem responder_sets_up_mutually_authenticated_connection (sessions : List N32cSession)
    (none_yet : sessions.any (·.client == .responder) = false) :
    openN32c sessions .responder =
      { client := .responder, mutualTls := true } :: sessions := by
  simp only [openN32c, none_yet, Bool.false_eq_true, ite_false]

theorem responder_opens_second :
    openN32c [⟨.initiator, true⟩] .responder = [⟨.responder, true⟩, ⟨.initiator, true⟩] := by
  decide

/-- The whole N32 connection is covered only when each SEPP holds the
modification policy, or security profile, of the other. -/
def modificationPoliciesExchanged (a b : N32cState) : Bool :=
  a.peerPolicy.isSome && b.peerPolicy.isSome

/-! ### Error handling (clause 13.2.2.3) -/

structure N32Error where
  cause : String
  messageIds : List UInt64
  deriving DecidableEq, Repr

/-- The error is mapped to a cause code, carried in a message to the peer SEPP. -/
def errorMessage {ε : Type} (causeOf : ε → String) (e : ε) (messageIds : List UInt64) :
    N32Error := ⟨causeOf e, messageIds⟩

/-- What can go wrong when a SEPP processes N32-f messages. -/
inductive N32Fault where
  | integrityCheck
  | modificationIntegrityCheck
  | modificationInstructions
  | deciphering
  | messageReconstruction
  | unknownContext
  | expiredIntegrityKey
  | expiredEncryptionKey
  | policyMismatch
  deriving DecidableEq, Repr

/-- The cause code (`N32fErrorType` of TS 29.573) of each error. -/
@[req "REQ-33501-13.2.2.3-001"]
def n32CauseCode : N32Fault → FiveGLean.TS29573.N32fErrorType
  | .integrityCheck => .integrityCheckFailed
  | .modificationIntegrityCheck => .integrityCheckOnModificationsFailed
  | .modificationInstructions => .modificationsInstructionsFailed
  | .deciphering => .decipheringFailed
  | .messageReconstruction => .messageReconstructionFailed
  | .unknownContext => .contextNotFound
  | .expiredIntegrityKey => .integrityKeyExpired
  | .expiredEncryptionKey => .encryptionKeyExpired
  | .policyMismatch => .policyMismatch

/-- The signalling message that informs the peer SEPP of an error. -/
structure N32ErrorSignal where
  cause : FiveGLean.TS29573.N32fErrorType
  messageIds : List UInt64
  deriving DecidableEq, Repr

def n32ErrorSignal (fault : N32Fault) (messageIds : List UInt64) : N32ErrorSignal :=
  { cause := n32CauseCode fault, messageIds := messageIds }

/-- The message to the peer SEPP has the cause code of the error among its parameters. -/
@[req "REQ-33501-13.2.2.3-002"]
theorem error_signal_carries_cause_code (fault : N32Fault) (messageIds : List UInt64) :
    (n32ErrorSignal fault messageIds).cause = n32CauseCode fault :=
  rfl

inductive Channel where
  | n32c
  | n32f
  deriving DecidableEq, Repr

/-- The channels tried: N32-c, or for an error relevant to the RIs N32-f and then
N32-c if that delivery failed. -/
@[req "REQ-33501-13.2.2.3-003" "REQ-33501-13.2.2.3-004"]
def errorChannels (riRelevant n32fDelivered : Bool) : List Channel :=
  if !riRelevant then [.n32c] else if n32fDelivered then [.n32f] else [.n32f, .n32c]

/-! ## N32-f context (clause 13.2.2.4) -/

@[req "REQ-33501-13.2.2.4.2-001" "REQ-33501-13.2.2.4.2-002" "REQ-33501-13.2.2.4.2-003"
  "REQ-33501-13.2.2.4.2-004"]
structure PeerInfo where
  remotePlmnId : String
  remoteSeppId : String
  remoteSeppAddress : String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.4.3-002" "REQ-33501-13.2.2.4.3-003" "REQ-33501-13.2.2.4.3-009"]
structure SessionSecurity where
  sessionKeys : List (List UInt8)
  cipherSuite : Nat
  ivs : List (List UInt8)
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.4.3-004" "REQ-33501-13.2.2.4.3-005" "REQ-33501-13.2.2.4.3-008"]
structure PolicyRecords where
  encryptionPolicyIds : List Nat
  modificationPolicies : List (Nat × ModificationPolicy)
  counters : List Nat
  deriving DecidableEq, Repr

/-- One entry of the RI security information list: provider identifier and its
raw public keys or certificates. -/
@[req "REQ-33501-13.2.2.4.3-011" "REQ-33501-13.2.2.4.3-012"]
structure RiEntry where
  providerId : String
  publicKeys : List String
  deriving DecidableEq, Repr

@[req "REQ-33501-13.2.2.4.4-001" "REQ-33501-13.2.2.4.4-002" "REQ-33501-13.2.2.4.4-003"]
structure ContextInfo where
  validity : Nat
  usage : String := "PRINS"
  deriving DecidableEq, Repr

/-- The N32-f context. Its security context holds the session keys, the cipher
suite, the IVs, the encryption policy IDs, the modification policies and their
IDs, the RI provider identifiers, the counters and the RI security information
list. -/
@[req "REQ-33501-13.2.2.4.3-010"]
structure N32fContext where
  peer : PeerInfo
  security : SessionSecurity
  policies : PolicyRecords
  riList : List RiEntry
  info : ContextInfo
  deriving DecidableEq, Repr

/-- An N32-f context built from the parameters of its security context: the session keys, the
negotiated cipher suite, the data-type encryption policy IDs, the modification policies with their
IDs (each policy names its RI provider), the counters, the IVs and the RI security information
list. -/
@[req "REQ-33501-13.2.2.4.3-001"]
def n32fContextWith (peer : PeerInfo) (sessionKeys : List (List UInt8)) (cipherSuite : Nat)
    (encryptionPolicyIds : List Nat) (modificationPolicies : List (Nat × ModificationPolicy))
    (counters : List Nat) (ivs : List (List UInt8)) (riSecurityInformation : List RiEntry)
    (info : ContextInfo) : N32fContext :=
  { peer := peer
    security := { sessionKeys := sessionKeys, cipherSuite := cipherSuite, ivs := ivs }
    policies :=
      { encryptionPolicyIds := encryptionPolicyIds
        modificationPolicies := modificationPolicies
        counters := counters }
    riList := riSecurityInformation
    info := info }

/-- The modification policy IDs of a security context. -/
@[req "REQ-33501-13.2.2.4.3-006"]
def N32fContext.modificationPolicyIds (c : N32fContext) : List Nat :=
  c.policies.modificationPolicies.map fun (policyId, _) => policyId

/-- The RI provider identifiers of a security context: those that its modification policies
name. -/
@[req "REQ-33501-13.2.2.4.3-007"]
def N32fContext.riProviderIdentifiers (c : N32fContext) : List String :=
  c.policies.modificationPolicies.map fun (_, policy) => policy.provider

/-- The context ID carried over N32-f identifies the set of security related configuration
parameters that applies to a protected message received from the other SEPP. -/
@[req "REQ-33501-13.2.2.1-008"]
def findContext (table : List (Nat × N32fContext)) (id : Nat) : Option N32fContext :=
  table.lookup id

def usable (now : Nat) (c : N32fContext) : Bool :=
  now < c.info.validity && c.info.usage == "PRINS"

end FiveGLean.TS33501
