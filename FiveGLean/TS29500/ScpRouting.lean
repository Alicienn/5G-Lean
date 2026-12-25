/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Fqdn
import FiveGLean.TS29500.IndirectAuth
import FiveGLean.TS29500.IndirectErrors
import FiveGLean.TS29500.Security

/-!
# TS 29.500: what each hop puts on the wire (clauses 6.1.4 and 6.10)

Authorities and pseudo-headers towards the next hop, `3gpp-Sbi-Discovery-*` headers,
notification requests sent through an SCP, the `Server` and `Via` values of errors, token
reuse and the routing decision of a cSEPP.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot SbiScheme MaxForwardHops NrfUriParam printNrfUriHeader)

/-- HTTP headers as name and value pairs, in order. -/
abbrev HeaderList := List (String × String)

/-! ## Clause 6.1.4.2: authority within the client's PLMN -/

/-- The addresses a target NF service can be reached at. -/
structure ServiceAddress where
  fqdn : Option String := none
  ip : Option String := none
  deriving DecidableEq, Repr

/-- The `:authority` towards an origin server of the client's own PLMN. -/
def intraPlmnAuthority (a : ServiceAddress) (preferIp : Bool) (port : Option Nat) :
    Option Authority :=
  let byName := a.fqdn.map fun n => UriHost.fqdn n none
  let byIp := a.ip.map UriHost.ip
  (if preferIp then byIp.orElse (fun _ => byName) else byName.orElse (fun _ => byIp)).map
    (⟨·, port⟩)

/-- The uri-host of that authority is the FQDN or the IP address of the target service, the
port follows it when there is one, and there is an authority as soon as the service has one of
the two names. -/
theorem intraPlmnAuthority_host (a : ServiceAddress) (preferIp : Bool) (port : Option Nat) :
    (∀ x, intraPlmnAuthority a preferIp port = some x →
      ((∃ n, a.fqdn = some n ∧ x.host = .fqdn n none) ∨
        (∃ i, a.ip = some i ∧ x.host = .ip i)) ∧ x.port = port) ∧
    ((intraPlmnAuthority a preferIp port).isSome ↔ a.fqdn.isSome ∨ a.ip.isSome) := by
  cases hf : a.fqdn <;> cases hi : a.ip <;> cases preferIp <;>
    simp [intraPlmnAuthority, hf, hi]

/-- Inside one PLMN an FQDN without PLMN identifier is as good as one with it. -/
@[req "REQ-29500-6.1.4.2-005"]
theorem intraPlmn_fqdn_plmnId_optional (own : PlmnId) (name : String) (port : Option Nat) :
    (Authority.mk (.fqdn name none) port).valid own own = true ∧
    (Authority.mk (.fqdn name (some own)) port).valid own own = true := by
  simp [Authority.valid]

/-! ## Clause 6.1.4.3: towards another PLMN, and between NFs and SEPP -/

/-- The names a URI towards another PLMN can take its authority from. -/
structure InterPlmnNames where
  service : String
  callback : String
  linkRelation : String
  deriving DecidableEq, Repr

/-- The authority towards another PLMN, by what the URI designates. -/
def interPlmnAuthority (names : InterPlmnNames) (target : PlmnId) (port : Option Nat) :
    UriRole → Authority
  | .targetService => ⟨.fqdn names.service (some target), port⟩
  | .callback => ⟨.fqdn names.callback (some target), port⟩
  | .linkRelation => ⟨.fqdn names.linkRelation (some target), port⟩

/-- Its uri-host is the FQDN of the target service, of the callback URI or of the link
relation. -/
@[req "REQ-29500-6.1.4.3.1-004"]
theorem interPlmnAuthority_host (names : InterPlmnNames) (own target : PlmnId)
    (port : Option Nat) (role : UriRole) :
    (interPlmnAuthority names target port role).valid own target = true ∧
    (interPlmnAuthority names target port role).host =
      .fqdn (match role with
        | .targetService => names.service
        | .callback => names.callback
        | .linkRelation => names.linkRelation) (some target) := by
  cases role <;> simp [interPlmnAuthority, Authority.valid]

/-! ## Clauses 6.1.4.2 and 6.1.4.3.1: the form chosen by the PLMN of the origin server -/

/-- The `:authority` of a request: the form of clause 6.1.4.2 when the origin server is in the
client's own PLMN, that of clause 6.1.4.3.1 when it is not. -/
def requestAuthority (own target : PlmnId) (a : ServiceAddress) (names : InterPlmnNames)
    (preferIp : Bool) (port : Option Nat) (role : UriRole) : Option Authority :=
  if target = own then intraPlmnAuthority a preferIp port
  else some (interPlmnAuthority names target port role)

/-- Towards an origin server of another PLMN, `:authority` is made of the FQDN, with the PLMN
identifier of the target, of the target service, of the callback URI or of the link relation,
and of the port. -/
@[req "REQ-29500-6.1.4.3.1-002" "REQ-29500-6.1.4.3.1-003"]
theorem requestAuthority_otherPlmn (own target : PlmnId) (a : ServiceAddress)
    (names : InterPlmnNames) (preferIp : Bool) (port : Option Nat) (role : UriRole)
    (h : target ≠ own) :
    requestAuthority own target a names preferIp port role =
      some ⟨.fqdn (match role with
        | .targetService => names.service
        | .callback => names.callback
        | .linkRelation => names.linkRelation) (some target), port⟩ := by
  cases role <;> simp [requestAuthority, h, interPlmnAuthority]

/-- Towards an origin server of the client's own PLMN the uri-host is the FQDN or the IP address
of the target NF service, the port follows it when there is one, and there is an authority as
soon as the service has one of the two names. -/
@[req "REQ-29500-6.1.4.2-001" "REQ-29500-6.1.4.2-002" "REQ-29500-6.1.4.2-003"
  "REQ-29500-6.1.4.2-004"]
theorem requestAuthority_samePlmn (own : PlmnId) (a : ServiceAddress) (names : InterPlmnNames)
    (preferIp : Bool) (port : Option Nat) (role : UriRole) :
    (∀ x, requestAuthority own own a names preferIp port role = some x →
      ((∃ n, a.fqdn = some n ∧ x.host = .fqdn n none) ∨
        (∃ i, a.ip = some i ∧ x.host = .ip i)) ∧ x.port = port) ∧
    ((requestAuthority own own a names preferIp port role).isSome ↔
      a.fqdn.isSome ∨ a.ip.isSome) := by
  simpa [requestAuthority] using intraPlmnAuthority_host a preferIp port

/-- A SEPP forwards a request of an NF of its PLMN that names the remote target in
`3gpp-Sbi-Target-apiRoot`: it takes the target from the header, and tells a pSEPP that
supports the header about it. -/
@[req "REQ-29500-6.1.4.3.1-008"]
theorem seppForwards_nf_header (target sepp remoteSepp : ApiRoot) (scp : Option ApiRoot) :
    seppTarget (nfToSepp target sepp scp) = some target ∧
    (seppForward (.tls true true) remoteSepp (.header target)).targetHeader = some target ∧
    (seppForward .prins remoteSepp (.header target)).requestApiRoot = remoteSepp ∧
    protectedApiRoot (.header target) = target :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Telescopic FQDN and target header are served by the same SEPP at the same time, so NFs
that were upgraded and NFs that were not can coexist. -/
theorem sepp_serves_both_solutions (scpOrSepp a b : ApiRoot) :
    seppTarget { requestApiRoot := scpOrSepp, telescopicTarget := some a } = some a ∧
    seppTarget { requestApiRoot := scpOrSepp, targetHeader := some b } = some b := ⟨rfl, rfl⟩

/-- Whether a SEPP policy, keyed by the target FQDN, keeps the header solution for a request
received from the remote PLMN. -/
def skipTelescopicByPolicy (headerSolutionTargets : List String) (targetFqdn : String) : Bool :=
  headerSolutionTargets.contains targetFqdn

/-- The host a SEPP puts in a URI it hands to an NF of its PLMN: a telescopic FQDN under its
own name for a foreign URI, unless the header solution is used. -/
def seppRewriteHost (seppPlmn : PlmnId) (useHeader : Bool) (u : ForeignUri)
    (label seppFqdn host : List Char) : List Char :=
  if mustTelescope seppPlmn useHeader u then
    FiveGLean.TS23003.Fqdn5Gc.telescopic label seppFqdn
  else host

/-- On the client side the SEPP forms the telescopic FQDN of TS 23.003 for a URI of another
PLMN. -/
@[req "REQ-29500-6.1.4.3.2-001"]
theorem seppRewriteHost_foreign (p q : PlmnId) (r : UriRole) (l s h : List Char) (hq : q ≠ p) :
    seppRewriteHost p false ⟨r, q⟩ l s h = FiveGLean.TS23003.Fqdn5Gc.telescopic l s := by
  simp [seppRewriteHost, mustTelescope, hq]

/-- In a request from the remote PLMN, URIs are left unconverted for the target FQDNs that
the SEPP's policy names, and converted for the others. -/
@[req "REQ-29500-6.1.4.3.1-012"]
theorem seppRewriteHost_by_policy (p q : PlmnId) (r : UriRole) (l s h : List Char)
    (policy : List String) (fqdn : String) (hq : q ≠ p) :
    seppRewriteHost p (skipTelescopicByPolicy policy fqdn) ⟨r, q⟩ l s h =
      if fqdn ∈ policy then h else FiveGLean.TS23003.Fqdn5Gc.telescopic l s := by
  by_cases hm : fqdn ∈ policy <;>
    simp [seppRewriteHost, skipTelescopicByPolicy, mustTelescope, hq, hm]

/-! ## Clauses 6.10.1, 6.10.2: the SCP and the pseudo-headers towards it -/

/-- What an NF is given about its SCP. -/
structure RawScpSetting where
  scheme : Option String := none
  host : Option ScpHost := none
  port : Option Nat := none
  prefixPath : Option String := none
  deriving DecidableEq, Repr

/-- The SCP an NF can use from its settings. -/
def configureScp (r : RawScpSetting) : Option ScpConfig :=
  match r.scheme.bind SbiScheme.parse, r.host with
  | some s, some h =>
    some { scheme := s, host := h, port := r.port, prefixPath := r.prefixPath.getD "" }
  | _, _ => none

/-- A setting is usable exactly when it has a scheme `http` or `https` and an authority; the
prefix and the port of the authority are optional, and a configured port is the one used. -/
@[req "REQ-29500-6.10.1-003" "REQ-29500-6.10.1-004" "REQ-29500-6.10.1-007"]
theorem configureScp_isSome (r : RawScpSetting) :
    ((configureScp r).isSome ↔
      (r.scheme = some "http" ∨ r.scheme = some "https") ∧ r.host.isSome) ∧
    (∀ c, configureScp r = some c → c.port = r.port) := by
  have hp : ∀ t : String, (SbiScheme.parse t).isSome ↔ t = "http" ∨ t = "https" := by
    intro t
    unfold SbiScheme.parse
    split <;> simp_all
  refine ⟨?_, fun c hc => ?_⟩
  · unfold configureScp
    cases hs : r.scheme with
    | none => simp
    | some t =>
      have := hp t
      cases ht : SbiScheme.parse t <;> cases hh : r.host <;> simp_all
  · unfold configureScp at hc
    split at hc
    · cases hc; rfl
    · cases hc

/-- Without a configured prefix the SCP's prefix is empty. -/
@[req "REQ-29500-6.10.1-008"]
theorem configureScp_default_prefix (r : RawScpSetting) (c : ScpConfig)
    (h : configureScp r = some c) (hp : r.prefixPath = none) : c.prefixPath = "" := by
  unfold configureScp at h
  split at h
  · cases h
    simp [hp]
  · simp at h

/-- The authority string of a configured node: host and optional port. -/
def ScpConfig.authority (c : ScpConfig) : String :=
  (match c.host with | .fqdn n => n | .ipLiteral a => a) ++
  (c.port.map fun p => ":" ++ toString p).getD ""

/-- Sets `:scheme` and `:authority` for the node a request is sent to next; `none` for a
node that cannot be addressed that way (`https` to an IP address). -/
def addressHop (next : ScpConfig) (p : PseudoHeaders) : Option PseudoHeaders :=
  if next.valid then
    some { p with scheme := some next.scheme.print, authority := some next.authority }
  else none

/-- The scheme sent to the next node is `http` or `https`. -/
@[req "REQ-29500-6.10.2.4-002"]
theorem addressHop_scheme (next : ScpConfig) (p q : PseudoHeaders)
    (h : addressHop next p = some q) : q.scheme = some "http" ∨ q.scheme = some "https" := by
  unfold addressHop at h
  split at h
  · cases h
    cases next.scheme <;> simp [SbiScheme.print]
  · simp at h

/-- `:authority` is that of the next SCP: FQDN or IP address with `http`, an FQDN with
`https`. -/
@[req "REQ-29500-6.10.2.4-003" "REQ-29500-6.10.2.4-013"]
theorem addressHop_authority (next : ScpConfig) (p q : PseudoHeaders)
    (h : addressHop next p = some q) :
    q.authority = some next.authority ∧ (next.scheme = .https → ∃ n, next.host = .fqdn n) := by
  unfold addressHop at h
  split at h
  · rename_i hv
    cases h
    refine ⟨rfl, fun hs => ?_⟩
    cases hh : next.host with
    | fqdn n => exact ⟨n, rfl⟩
    | ipLiteral a => simp [ScpConfig.valid, hs, hh] at hv
  · simp at h

/-- Both forms of address are accepted with `http`. -/
theorem addressHop_http (next : ScpConfig) (p : PseudoHeaders) (hs : next.scheme = .http) :
    (addressHop next p).isSome := by
  unfold addressHop ScpConfig.valid
  cases next.host <;> simp [hs]

/-- Behind an SCP, `:authority` becomes the FQDN or IP address of the target NF service instance
with `http`, and its FQDN with `https`; `none` for `https` to an IP address. -/
@[req "REQ-29500-6.10.2.4-020"]
def addressInstance (scheme : SbiScheme) (host : ScpHost) (port : Option Nat)
    (p : PseudoHeaders) : Option PseudoHeaders :=
  addressHop { scheme, host, port } p

/-- Splits a callback URI into the apiRoot for `3gpp-Sbi-Target-apiRoot` and the path: only
a prefix received earlier is treated as a deployment specific string. -/
@[req "REQ-29500-6.10.2.4-005"]
def splitCallback (scheme : SbiScheme) (host : String) (port : Option Nat) (fullPath : String)
    (learnedPrefix : Option String) : ApiRoot × String :=
  match learnedPrefix with
  | none => (⟨scheme, host, port, none⟩, fullPath)
  | some p => (⟨scheme, host, port, some p⟩, (fullPath.drop p.length).toString)

/-- A client that received no information about a prefix assumes there is none. -/
theorem splitCallback_unknown (s : SbiScheme) (h : String) (pt : Option Nat) (path : String) :
    (splitCallback s h pt path none).1.pathPrefix = none ∧
    (splitCallback s h pt path none).2 = path := ⟨rfl, rfl⟩

/-- A client that received the prefix sends it in `3gpp-Sbi-Target-apiRoot`. -/
@[req "REQ-29500-6.10.2.4-006"]
theorem splitCallback_known (s : SbiScheme) (h : String) (pt : Option Nat)
    (path pre : String) (scp : ApiRoot) (ck : Option String) :
    ((clientToScp scp (some (splitCallback s h pt path (some pre)).1)
      (splitCallback s h pt path (some pre)).2 ck).targetApiRoot.bind (·.pathPrefix)) =
      some pre := rfl

/-- The notification an HTTP client sends to the SCP: to the callback it knows, or to the
pseudo target URI for default subscriptions when it knows none. -/
@[req "REQ-29500-6.10.2.4-007"]
def notificationToScp (scp : ApiRoot) (callback : Option (ApiRoot × String)) : SbiRequest :=
  match callback with
  | none => clientToScp scp none pseudoDefaultNotifyPath none
  | some (root, path) => clientToScp scp (some root) path none

/-- Without a known target the `:path` is the SCP's prefix then the pseudo target URI. -/
theorem notificationToScp_default_path (scp : ApiRoot) :
    (notificationToScp scp none).wirePath =
      scp.pathPrefix.getD "" ++ "/scp-default-sub-notify-uri" := rfl

/-- Clause 6.10.2.4, last example: the producer posts to the SCP and names the callback's
apiRoot. -/
@[req "REQ-29500-6.10.2.4-030"]
theorem example_prefixed_callback_request :
    let scp : ApiRoot := ⟨.https, "scp.com", none, some "/1/2/3"⟩
    let tgt : ApiRoot := ⟨.https, "example.com", none, some "/prefix123"⟩
    let r := notificationToScp scp (some (tgt, "/a/b/c/notification"))
    pseudoHeaders .ordinary "POST" "https" r.root.host r.wirePath =
      ⟨"POST", some "https", some "scp.com", some "/1/2/3/a/b/c/notification"⟩ ∧
    r.targetApiRoot = some tgt := by decide

/-- Sets the cache key of a request from its target apiRoot alone. -/
def attachCacheKey (hash : ApiRoot → String) (r : SbiRequest) : SbiRequest :=
  { r with cacheKey := r.targetApiRoot.map hash }

/-- Requests towards the same target apiRoot carry the same `ck`, whatever else differs. -/
@[req "REQ-29500-6.10.2.6-002"]
theorem attachCacheKey_same_target (hash : ApiRoot → String) (a b : SbiRequest)
    (h : a.targetApiRoot = b.targetApiRoot) :
    (attachCacheKey hash a).cacheKey = (attachCacheKey hash b).cacheKey := by
  simp [attachCacheKey, h]

/-- How requests reach an SCP. -/
inductive ScpRouting where
  | explicit
  | interception
  deriving DecidableEq, Repr

/-- Which routing works, given whether TLS is used up to the SCP. -/
@[req "REQ-29500-6.10.2.1-003"]
def ScpRouting.usable (tls : Bool) : ScpRouting → Bool
  | .explicit => true
  | .interception => interceptionUsable tls

/-- With TLS only the explicit routing of clause 6.10.2 is left. -/
@[req "REQ-29500-6.10.2.1-002"]
theorem tls_needs_explicit_routing (m : ScpRouting) (h : m.usable true = true) :
    m = .explicit := by
  cases m
  · rfl
  · simp [ScpRouting.usable, interceptionUsable] at h

/-- The explicit routing works with and without TLS. -/
theorem explicit_routing_usable (tls : Bool) : ScpRouting.explicit.usable tls = true := rfl

/-- The request of a consumer behind an unknown SCP, for a resource under an apiRoot. -/
def interceptedFor (method authority apiRootPrefix resource : String) (query : Option String) :
    PseudoHeaders :=
  interceptedRequest method authority (requestPath apiRootPrefix resource query)

/-- Its `:path` has the path and the query of the target URI. -/
@[req "REQ-29500-6.10.2A.3-004"]
theorem interceptedFor_path (m a pre res : String) (q : Option String) :
    (interceptedFor m a pre res q).path =
      some (pre ++ res ++ (match q with | none => "" | some x => "?" ++ x)) := by
  cases q <;> rfl

/-! ## Clauses 6.10.3, 6.10.5, 6.10.6, 6.10.12: discovery headers -/

private def disc (name value : String) : String × String :=
  ("3gpp-Sbi-Discovery-" ++ name, value)

/-- Clause 6.10.12.2.2: a request from the source PLMN or SNPN to the target one carries the
discovery header identifying the target and the one identifying the source. `sourceSnpn` and
`targetSnpn` say which kind each network is; `source` and `target` are their header values. -/
@[req "REQ-29500-6.10.12.2.2-006"]
def interPlmnIdentityHeadersOk (sourceSnpn targetSnpn : Bool) (source target : String)
    (headers : List (String × String)) : Bool :=
  let has (h : String × String) :=
    headers.any fun x => x.1.toLower == h.1.toLower && x.2 == h.2
  has (disc (if targetSnpn then "target-snpn" else "target-plmn-list") target) &&
  has (disc (if sourceSnpn then "requester-snpn-list" else "requester-plmn-list") source)

/-- How the values of the structured factors are written. TS 29.510 defines the text; only the
header that carries each factor is fixed here. -/
structure FactorEncoding where
  apiMajor : Nat → String
  features : List Nat → String
  plmns : List PlmnId → String

private def nonEmpty {α : Type} (l : List α) (enc : List α → String) : Option String :=
  if l.isEmpty then none else some (enc l)

private def discoveryParams (enc : FactorEncoding) (f : DiscoveryFactors) :
    List (String × Option String) :=
  [("target-nf-type", f.targetNfType),
   ("service-names", nonEmpty f.serviceNames (",".intercalate ·)),
   ("preferred-api-versions", f.preferredApiMajor.map enc.apiMajor),
   ("target-nf-set-id", f.targetNfSet),
   ("required-features", nonEmpty f.requiredFeatures enc.features),
   ("notification-type", f.notificationType),
   ("n1-msg-class", f.n1MsgClass),
   ("n2-info-class", f.n2InfoClass),
   ("requester-plmn-list", nonEmpty f.requesterPlmns enc.plmns),
   ("target-plmn-list", nonEmpty f.targetPlmns enc.plmns)]

/-- The headers that convey the discovery factors: one per factor that has a value, and one per
factor known only by its parameter name. -/
def discoveryHeaders (enc : FactorEncoding) (f : DiscoveryFactors) : HeaderList :=
  (discoveryParams enc f).filterMap (fun p => p.2.map (disc p.1)) ++
  f.others.map (fun o => disc o.1 o.2)

private theorem mem_discoveryHeaders {enc : FactorEncoding} {f : DiscoveryFactors}
    {name value : String} (h : (name, some value) ∈ discoveryParams enc f) :
    ("3gpp-Sbi-Discovery-" ++ name, value) ∈ discoveryHeaders enc f :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, h, rfl⟩)

/-- Every factor travels in its `3gpp-Sbi-Discovery-` header, and no other header is made. -/
@[req "REQ-29500-6.10.3.2-002"]
theorem discoveryHeaders_convey (enc : FactorEncoding) (f : DiscoveryFactors) :
    (∀ h ∈ discoveryHeaders enc f, ∃ n, h.1 = "3gpp-Sbi-Discovery-" ++ n) ∧
    (∀ t, f.targetNfType = some t →
      ("3gpp-Sbi-Discovery-target-nf-type", t) ∈ discoveryHeaders enc f) ∧
    (f.serviceNames ≠ [] →
      ("3gpp-Sbi-Discovery-service-names", ",".intercalate f.serviceNames) ∈
        discoveryHeaders enc f) ∧
    (∀ v, f.preferredApiMajor = some v →
      ("3gpp-Sbi-Discovery-preferred-api-versions", enc.apiMajor v) ∈
        discoveryHeaders enc f) ∧
    (∀ s, f.targetNfSet = some s →
      ("3gpp-Sbi-Discovery-target-nf-set-id", s) ∈ discoveryHeaders enc f) ∧
    (f.requiredFeatures ≠ [] →
      ("3gpp-Sbi-Discovery-required-features", enc.features f.requiredFeatures) ∈
        discoveryHeaders enc f) ∧
    (∀ t, f.notificationType = some t →
      ("3gpp-Sbi-Discovery-notification-type", t) ∈ discoveryHeaders enc f) ∧
    (∀ c, f.n1MsgClass = some c →
      ("3gpp-Sbi-Discovery-n1-msg-class", c) ∈ discoveryHeaders enc f) ∧
    (∀ c, f.n2InfoClass = some c →
      ("3gpp-Sbi-Discovery-n2-info-class", c) ∈ discoveryHeaders enc f) ∧
    (f.requesterPlmns ≠ [] →
      ("3gpp-Sbi-Discovery-requester-plmn-list", enc.plmns f.requesterPlmns) ∈
        discoveryHeaders enc f) ∧
    (f.targetPlmns ≠ [] →
      ("3gpp-Sbi-Discovery-target-plmn-list", enc.plmns f.targetPlmns) ∈
        discoveryHeaders enc f) ∧
    (∀ o ∈ f.others, ("3gpp-Sbi-Discovery-" ++ o.1, o.2) ∈ discoveryHeaders enc f) := by
  refine ⟨fun h hm => ?_, fun t ht => ?_, fun hs => ?_, fun v hv => ?_, fun s hs => ?_,
    fun hr => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_, fun hp => ?_,
    fun hp => ?_, fun o ho => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨p.1, rfl⟩
    · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨o.1, rfl⟩
  · exact mem_discoveryHeaders (name := "target-nf-type")
      (by simp [discoveryParams, ht])
  · exact mem_discoveryHeaders (name := "service-names")
      (by simp [discoveryParams, nonEmpty, hs])
  · exact mem_discoveryHeaders (name := "preferred-api-versions")
      (by simp [discoveryParams, hv])
  · exact mem_discoveryHeaders (name := "target-nf-set-id")
      (by simp [discoveryParams, hs])
  · exact mem_discoveryHeaders (name := "required-features")
      (by simp [discoveryParams, nonEmpty, hr])
  · exact mem_discoveryHeaders (name := "notification-type")
      (by simp [discoveryParams, ht])
  · exact mem_discoveryHeaders (name := "n1-msg-class")
      (by simp [discoveryParams, hc])
  · exact mem_discoveryHeaders (name := "n2-info-class")
      (by simp [discoveryParams, hc])
  · exact mem_discoveryHeaders (name := "requester-plmn-list")
      (by simp [discoveryParams, nonEmpty, hp])
  · exact mem_discoveryHeaders (name := "target-plmn-list")
      (by simp [discoveryParams, nonEmpty, hp])
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩)

/-- The NRF to use, named in `3gpp-Sbi-Nrf-Uri` with its API URIs. -/
def nrfIndication (uris : List NrfUriParam) : HeaderList :=
  if uris.isEmpty then [] else [("3gpp-Sbi-Nrf-Uri", printNrfUriHeader uris)]

/-- A consumer may name the NRF, or not. -/
@[req "REQ-29500-6.10.3.2-004" "REQ-29500-6.10.5.1-007"]
theorem nrfIndication_optional (uris : List NrfUriParam) :
    (uris ≠ [] → ("3gpp-Sbi-Nrf-Uri", printNrfUriHeader uris) ∈ nrfIndication uris) ∧
    nrfIndication [] = [] := by
  refine ⟨fun h => ?_, rfl⟩
  have : uris.isEmpty = false := by simpa [List.isEmpty_iff] using h
  simp [nrfIndication, this]

/-- A set the consumer selected. -/
inductive SelectedSet where
  | nfSet (setId : String)
  | nfServiceSet (setId : String)
  deriving DecidableEq, Repr

/-- Clause 6.10.5.1: the identity of a selected NF Set or NF Service Set, in its discovery
header. -/
@[req "REQ-29500-6.10.5.1-004"]
def selectedSetHeaders : Option SelectedSet → HeaderList
  | none => []
  | some (.nfSet i) => [disc "target-nf-set-id" i]
  | some (.nfServiceSet i) => [disc "target-nf-service-set-id" i]

/-- A consumer that leaves the instance to the SCP names the set and gives type, service and
S-NSSAI. -/
def setOnlyHeaders (enc : FactorEncoding) (nfType service snssai setId : String) : HeaderList :=
  discoveryHeaders enc { targetNfType := some nfType, serviceNames := [service],
                         targetNfSet := some setId } ++ [disc "snssais" snssai]

@[req "REQ-29500-6.10.5.1-005" "REQ-29500-6.10.5.1-006"]
theorem setOnlyHeaders_content (enc : FactorEncoding) (nfType service snssai setId : String) :
    ("3gpp-Sbi-Discovery-target-nf-type", nfType) ∈
      setOnlyHeaders enc nfType service snssai setId ∧
    ("3gpp-Sbi-Discovery-service-names", service) ∈
      setOnlyHeaders enc nfType service snssai setId ∧
    ("3gpp-Sbi-Discovery-snssais", snssai) ∈
      setOnlyHeaders enc nfType service snssai setId := by
  have h := discoveryHeaders_convey enc { targetNfType := some nfType, serviceNames := [service],
                                          targetNfSet := some setId }
  have hs : ",".intercalate [service] = service := by simp
  refine ⟨List.mem_append_left _ (h.2.1 _ rfl), List.mem_append_left _ ?_,
    List.mem_append_right _ (by simp [disc])⟩
  have := h.2.2.1 (by simp)
  rwa [hs] at this

/-- The feature header of a request that creates a resource. -/
def requiredFeatureHeaders (method : String) (required : Option String) : HeaderList :=
  if method == "PUT" || method == "POST" then
    (required.map (disc "required-features")).toList
  else []

/-- A creation request that needs features of the producer says which. -/
@[req "REQ-29500-6.10.6-002"]
theorem requiredFeatureHeaders_creation (method features : String)
    (h : method = "PUT" ∨ method = "POST") :
    ("3gpp-Sbi-Discovery-required-features", features) ∈
      requiredFeatureHeaders method (some features) := by
  rcases h with rfl | rfl <;> simp [requiredFeatureHeaders, disc]

/-- The error of an SCP whose discovery found no producer. -/
structure DiscoveryFailure where
  status : Nat
  cause : String
  noProfileMatchInfo : Option String
  deriving DecidableEq, Repr

@[req "REQ-29500-6.10.6-004"]
def discoveryFailure (matchInfo : Option String) : DiscoveryFailure :=
  ⟨400, "NF_DISCOVERY_FAILURE", matchInfo⟩

/-- `noProfileMatchInfo` may be there or not; the error is the same. -/
theorem discoveryFailure_info (i : Option String) :
    (discoveryFailure i).noProfileMatchInfo = i ∧
    (discoveryFailure i).status = (discoveryFailure none).status ∧
    (discoveryFailure i).cause = (discoveryFailure none).cause := ⟨rfl, rfl, rfl⟩

/-- What an SCP sends to the next SCP or domain: the request headers, plus its own `Via`. -/
def scpRelayHeaders (ownVia : String) (incoming : HeaderList) : HeaderList :=
  incoming ++ [("via", ownVia)]

/-- An SCP that leaves discovery to a later SCP, or sends towards another PLMN, forwards the
discovery factors and the authorization headers it received. -/
@[req "REQ-29500-6.10.3.2-012" "REQ-29500-6.10.12.4.1-002" "REQ-29500-6.10.12.4.1-003"]
theorem scpRelayHeaders_forwards (ownVia : String) (incoming : HeaderList) :
    ∀ h ∈ incoming, h ∈ scpRelayHeaders ownVia incoming :=
  fun _ h => List.mem_append_left _ h

/-- Clause 6.10.3.2: a `preferred-api-versions` header agrees with the request URI. -/
@[req "REQ-29500-6.10.3.2-018"]
theorem preferredVersionOk_iff (r : DelegatedRequest) :
    preferredVersionOk r = true ↔
      ∀ v, r.factors.preferredApiMajor = some v → v = r.apiMajor := by
  unfold preferredVersionOk
  cases r.factors.preferredApiMajor <;> simp

/-! ## Clauses 6.10.3.3, 6.10.5.2: default notifications through an SCP -/

/-- The header naming the message class of an N1 or N2 default subscription. -/
def messageClassHeaders (notificationType messageClass : String) : HeaderList :=
  if notificationType = "N1_MESSAGE" then [disc "n1-msg-class" messageClass]
  else if notificationType = "N2_INFORMATION" then [disc "n2-info-class" messageClass]
  else []

/-- The headers of a default notification sent with delegated discovery. -/
def delegatedNotificationHeaders (operation : String) (major : Nat)
    (notificationType messageClass consumerType : String) (extra : HeaderList) : HeaderList :=
  [("3gpp-Sbi-Callback", callbackHeader operation major),
   disc "notification-type" notificationType] ++
  messageClassHeaders notificationType messageClass ++
  [disc "target-nf-type" consumerType] ++ extra

@[req "REQ-29500-6.10.3.3-004" "REQ-29500-6.10.3.3-005" "REQ-29500-6.10.3.3-006"
  "REQ-29500-6.10.3.3-007"]
theorem delegatedNotificationHeaders_content (op : String) (major : Nat)
    (ty cls consumer : String) (extra : HeaderList) :
    let hs := delegatedNotificationHeaders op major ty cls consumer extra
    ("3gpp-Sbi-Callback", callbackHeader op major) ∈ hs ∧
    ("3gpp-Sbi-Discovery-notification-type", ty) ∈ hs ∧
    (ty = "N1_MESSAGE" → ("3gpp-Sbi-Discovery-n1-msg-class", cls) ∈ hs) ∧
    (ty = "N2_INFORMATION" → ("3gpp-Sbi-Discovery-n2-info-class", cls) ∈ hs) ∧
    ("3gpp-Sbi-Discovery-target-nf-type", consumer) ∈ hs := by
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, ?_⟩ <;>
    simp [delegatedNotificationHeaders, messageClassHeaders, disc, *]

/-- Further discovery factors are optional: they are added when given. -/
@[req "REQ-29500-6.10.3.3-008"]
theorem delegatedNotificationHeaders_extra (op : String) (major : Nat)
    (ty cls consumer : String) (extra : HeaderList) :
    delegatedNotificationHeaders op major ty cls consumer extra =
      delegatedNotificationHeaders op major ty cls consumer [] ++ extra := by
  simp [delegatedNotificationHeaders]

/-- A notification request without delegated discovery. -/
structure NotificationRequest where
  /-- Request URI, when the SCP is unknown and the request goes to the URI itself. -/
  requestUri : Option String
  headers : HeaderList
  deriving DecidableEq, Repr

/-- What the producer knows about the default subscription it notifies. -/
structure DefaultTarget where
  operation : String
  major : Nat
  notificationType : String
  messageClass : String
  notificationUri : String
  /-- Binding Indication in the NF profile of the consumer. -/
  binding : Option String := none
  /-- Discovery factors to reselect a consumer. -/
  discovery : HeaderList := []
  callbackUriPrefix : Option String := none

/-- The notification request of the producer, through a known or an unknown SCP. With
`scpReselects` the producer does not perform reselection and adds what the SCP reselects with. -/
@[req "REQ-29500-6.10.5.2-004"]
def indirectNotification (knownScp scpReselects : Bool) (t : DefaultTarget) :
    NotificationRequest :=
  { requestUri := if knownScp then none else some t.notificationUri,
    headers :=
      [("3gpp-Sbi-Callback", callbackHeader t.operation t.major)] ++
      (if knownScp then [("3gpp-Sbi-Target-apiRoot", t.notificationUri)] else []) ++
      (if scpReselects then
        [disc "notification-type" t.notificationType] ++
        messageClassHeaders t.notificationType t.messageClass ++
        match t.binding with
        | some b => [("3gpp-Sbi-Routing-Binding", b)]
        | none => t.discovery ++
            (t.callbackUriPrefix.map fun p =>
              ("3gpp-Sbi-Request-Info", "callback-uri-prefix=\"" ++ p ++ "\"")).toList
      else []) }

/-- Callback name and notification URI (header or request URI), whoever reselects. -/
@[req "REQ-29500-6.10.5.2-005" "REQ-29500-6.10.5.2-006"]
theorem indirectNotification_content (known scp : Bool) (t : DefaultTarget) :
    let q := indirectNotification known scp t
    ("3gpp-Sbi-Callback", callbackHeader t.operation t.major) ∈ q.headers ∧
    (("3gpp-Sbi-Target-apiRoot", t.notificationUri) ∈ q.headers ∨
      q.requestUri = some t.notificationUri) := by
  refine ⟨?_, ?_⟩
  · simp [indirectNotification]
  · cases known <;> simp [indirectNotification]

/-- When the SCP reselects: the notification type and, for N1 and N2, the message class. -/
@[req "REQ-29500-6.10.5.2-008" "REQ-29500-6.10.5.2-009"]
theorem indirectNotification_type (known : Bool) (t : DefaultTarget) :
    let q := indirectNotification known true t
    ("3gpp-Sbi-Discovery-notification-type", t.notificationType) ∈ q.headers ∧
    (t.notificationType = "N1_MESSAGE" →
      ("3gpp-Sbi-Discovery-n1-msg-class", t.messageClass) ∈ q.headers) ∧
    (t.notificationType = "N2_INFORMATION" →
      ("3gpp-Sbi-Discovery-n2-info-class", t.messageClass) ∈ q.headers) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · simp [indirectNotification, disc]
  · simp [indirectNotification, messageClassHeaders, disc, h]
  · simp [indirectNotification, messageClassHeaders, disc, h]

/-- When the SCP reselects: the routing binding of the consumer's profile when there is one,
else the discovery factors and the callback prefix. -/
@[req "REQ-29500-6.10.5.2-010"]
theorem indirectNotification_reselection (known : Bool) (t : DefaultTarget) :
    let q := indirectNotification known true t
    (∀ b, t.binding = some b → ("3gpp-Sbi-Routing-Binding", b) ∈ q.headers) ∧
    (t.binding = none → (∀ h ∈ t.discovery, h ∈ q.headers) ∧
      ∀ p, t.callbackUriPrefix = some p →
        ("3gpp-Sbi-Request-Info", "callback-uri-prefix=\"" ++ p ++ "\"") ∈ q.headers) := by
  refine ⟨fun b h => by simp [indirectNotification, h], fun h => ⟨fun x hx => ?_, fun p hp => ?_⟩⟩
  · simp [indirectNotification, h, hx]
  · simp [indirectNotification, h, hp]

/-- What an SCP reselects a notification target with: the routing binding if received, else
the discovery headers and `3gpp-Sbi-Request-Info`. -/
def reselectionHeaders (hs : HeaderList) : HeaderList :=
  if hs.any (·.1 == "3gpp-Sbi-Routing-Binding") then
    hs.filter (·.1 == "3gpp-Sbi-Routing-Binding")
  else hs.filter fun h =>
    h.1.startsWith "3gpp-Sbi-Discovery-" || h.1 == "3gpp-Sbi-Request-Info"

@[req "REQ-29500-6.10.5.2-013"]
theorem reselectionHeaders_choice (hs : HeaderList) :
    (∀ b, ("3gpp-Sbi-Routing-Binding", b) ∈ hs →
      ("3gpp-Sbi-Routing-Binding", b) ∈ reselectionHeaders hs ∧
      ∀ h ∈ reselectionHeaders hs, h.1 = "3gpp-Sbi-Routing-Binding") ∧
    ((∀ h ∈ hs, h.1 ≠ "3gpp-Sbi-Routing-Binding") → ∀ h ∈ hs,
      h.1.startsWith "3gpp-Sbi-Discovery-" = true ∨ h.1 = "3gpp-Sbi-Request-Info" →
      h ∈ reselectionHeaders hs) := by
  refine ⟨fun b hb => ?_, fun hno h hm hk => ?_⟩
  · have : hs.any (·.1 == "3gpp-Sbi-Routing-Binding") = true :=
      List.any_eq_true.mpr ⟨_, hb, by simp⟩
    simp only [reselectionHeaders, this, ↓reduceIte]
    exact ⟨List.mem_filter.mpr ⟨hb, by simp⟩,
      fun h hm => by simpa using (List.mem_filter.mp hm).2⟩
  · have : hs.any (·.1 == "3gpp-Sbi-Routing-Binding") = false := by
      rw [List.any_eq_false]
      intro x hx
      simpa using hno x hx
    simp only [reselectionHeaders, this, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    rcases hk with hk | hk <;> simp [hk]

/-! ## Clause 6.10.3.5: alternate CHF -/

/-- A CHF, or the SCP, may name the alternate charging server in the response. -/
@[req "REQ-29500-6.10.3.5-001"]
theorem addAlternateChf_names (id : String) (r : RelayedResponse)
    (h : r.alternateChfId = none) :
    (addAlternateChf (some id) r).alternateChfId = some id ∧
    addAlternateChf none r = r := by
  cases r
  simp_all [addAlternateChf]

/-! ## Clause 6.10.8: retransmission and originator of errors -/

/-- A client can tell an error of its next hop from one of the server behind it. -/
@[req "REQ-29500-6.10.8.1-002"]
theorem client_tells_hop_from_server (hop server proxyType serverType : String) (s : Nat)
    (c : Option String) :
    originatedByNextHop hop (originate proxyType hop s c) = some true ∧
    originatedByNextHop hop (relayError proxyType hop (originate serverType server s c)) =
      some false := by
  refine ⟨originatedByNextHop_originate _ _ _ _, ?_⟩
  simp [originatedByNextHop, relayError, originate]

/-- What an SCP does with an error response. -/
inductive ScpErrorStep where
  | forward (e : SbiError)
  | retry (server : String)
  deriving DecidableEq, Repr

/-- Retries an alternative server if one is left and retrying is allowed, else forwards. -/
def scpOnError (scpFqdn : String) (e : SbiError) (alternatives : List String) : ScpErrorStep :=
  match alternatives with
  | a :: _ => if e.noRetry then .forward (relayError "SCP" scpFqdn e) else .retry a
  | [] => .forward (relayError "SCP" scpFqdn e)

/-- With `no-retry` nothing is tried again, anywhere, and the SCP passes the information on
to the client. -/
@[req "REQ-29500-6.10.8.1-004"]
theorem scpOnError_noRetry (fqdn : String) (e : SbiError) (alts : List String)
    (atProxy : Bool) (h : e.noRetry = true) :
    retryScope atProxy e = .none ∧
    ∃ f, scpOnError fqdn e alts = .forward f ∧ f.noRetry = true ∧ f.status = e.status := by
  refine ⟨retryScope_noRetry _ _ h, relayError "SCP" fqdn e, ?_, h, rfl⟩
  cases alts <;> simp [scpOnError, h]

/-- Who generates an error. -/
inductive ErrorOrigin where
  | scp (fqdn : String)
  | sepp (fqdn : String)
  | server (nfType instanceId : String)
  deriving DecidableEq, Repr

/-- The `Server` value: the NF type of the originator, then its FQDN (SCP, SEPP) or NF
instance identifier (server). -/
@[req "REQ-29500-6.10.8.2-002" "REQ-29500-6.10.8.2-003"]
def serverValue : ErrorOrigin → String
  | .scp f => "SCP-" ++ f
  | .sepp f => "SEPP-" ++ f
  | .server t i => t ++ "-" ++ i

/-- A node relaying a message. -/
inductive Relay where
  | httpProxy (name : String)
  | scp (fqdn : String)
  | sepp (fqdn : String)
  deriving DecidableEq, Repr

/-- The `Via` entry of a relaying node: received protocol, then who received. -/
@[req "REQ-29500-6.10.8.3-002" "REQ-29500-6.10.8.3-003" "REQ-29500-6.10.8.3-004"]
def viaValue (receivedProtocol : String) : Relay → String
  | .httpProxy n => receivedProtocol ++ " " ++ n
  | .scp f => receivedProtocol ++ " SCP-" ++ f
  | .sepp f => receivedProtocol ++ " SEPP-" ++ f

/-- Clause 6.10.8.3: the `Via` header of a relayed message, among them an error response that
an SCP or SEPP forwards: it gains the forwarder's entry. -/
@[req "REQ-29500-6.10.8.3-001"]
def insertVia (receivedProtocol : String) (r : Relay) (via : List String) : List String :=
  via ++ [viaValue receivedProtocol r]

/-- Proxies, SCPs and SEPPs each add their entry when they relay a message. -/
@[req "REQ-29500-6.10.10.3-001"]
theorem insertVia_adds (p : String) (r : Relay) (via : List String) :
    viaValue p r ∈ insertVia p r via ∧ (insertVia p r via).length = via.length + 1 := by
  simp [insertVia]

/-! ## Clause 6.10.10.2: inserting the forwarding depth -/

/-- The `3gpp-Sbi-Max-Forward-Hops` value a client, or an SCP, adds to a request. -/
@[req "REQ-29500-6.10.10.2-001"]
def insertForwardDepth (enabled : Bool) (received : Option MaxForwardHops)
    (configured : Nat) : Option MaxForwardHops :=
  if enabled && received.isNone then some { hops := configured, nodeType := "scp" }
  else received

/-- With depth control on and no header received, the message leaves with the maximum number
of SCPs, of node type `scp`. -/
theorem insertForwardDepth_adds (configured : Nat) :
    insertForwardDepth true none configured =
      some { hops := configured, nodeType := "scp" } := rfl

/-! ## Clause 6.10.11: access tokens -/

/-- The cached token a consumer puts in `Authorization`: one valid for the request. -/
def tokenForRequest (cache : List CachedToken) (accessScope producerRequires : List String) :
    Option CachedToken :=
  cache.find? (reuseToken · accessScope producerRequires)

/-- A consumer holding a token that is valid for the new request puts one in the
`Authorization` header of the request. -/
@[req "REQ-29500-6.10.11.2.1-002"]
theorem tokenForRequest_reuses (cache : List CachedToken) (a r : List String)
    (t : CachedToken) (hm : t ∈ cache) (h : reuseToken t a r = true) :
    ∃ u, tokenForRequest cache a r = some u ∧ reuseToken u a r = true ∧
      ∀ encode : CachedToken → String,
        authorizationHeader true ((tokenForRequest cache a r).map encode) =
          some ("Authorization", "Bearer " ++ encode u) := by
  have hs : (tokenForRequest cache a r).isSome := List.find?_isSome.mpr ⟨t, hm, h⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨u, hu, ?_, fun encode => by rw [hu]; rfl⟩
  unfold tokenForRequest at hu
  exact List.find?_some (p := fun k => reuseToken k a r) hu

/-- A token received in a service response is kept and used in the next request. -/
@[req "REQ-29500-6.10.11.2.1-019" "REQ-29500-6.10.11.2.2A-007"]
theorem tokenForRequest_stored (cache : List CachedToken) (t : CachedToken)
    (a r : List String) (h : reuseToken t a r = true) :
    tokenForRequest (storeToken cache (some t)) a r = some t := by
  simp [tokenForRequest, storeToken, h]

/-- The `scope` parameter of the Access Token Response: the granted scopes. -/
def accessTokenScope (requested allowed : List String) : Option String :=
  (nrfGrant requested allowed).map (" ".intercalate ·)

/-- When the NRF restricts the grant to the allowed scopes, `scope` says which. -/
@[req "REQ-29500-6.10.11.2.1-016"]
theorem accessTokenScope_restricted (requested allowed : List String)
    (h : requested.filter allowed.contains ≠ []) :
    accessTokenScope requested allowed =
      some (" ".intercalate (requested.filter allowed.contains)) := by
  have : (requested.filter allowed.contains).isEmpty = false := by
    simpa [List.isEmpty_iff] using h
  simp only [accessTokenScope, nrfGrant, this, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Option.map_some]

/-- The problem details of an SCP whose token request the NRF rejected: the NRF's error,
and optionally the request sent and the NRF's FQDN. -/
@[req "REQ-29500-6.10.11.2.2-006" "REQ-29500-6.10.11.2.2-008" "REQ-29500-6.10.11.2.2-009"]
def denialAfterNrfReject (scpFqdn nrfFqdn nrfError sentRequest : String)
    (withRequest withNrfId : Bool) : AccessTokenDenied :=
  accessTokenDenied scpFqdn (some nrfError) (if withRequest then some sentRequest else none)
    (if withNrfId then some nrfFqdn else none)

/-- `accessTokenError` is what the NRF answered. -/
theorem denialAfterNrfReject_error (scp nrf err sent : String) (a b : Bool) :
    (denialAfterNrfReject scp nrf err sent a b).accessTokenError = some err := rfl

/-- The request sent to the NRF and the NRF's FQDN may each be added. -/
theorem denialAfterNrfReject_optional (scp nrf err sent : String) (a b : Bool) :
    (denialAfterNrfReject scp nrf err sent a b).accessTokenRequest =
      (if a then some sent else none) ∧
    (denialAfterNrfReject scp nrf err sent a b).nrfId = (if b then some nrf else none) :=
  ⟨rfl, rfl⟩

/-- A consumer drops the token the producer refused. -/
def dropToken (cache : List CachedToken) (used : CachedToken) : List CachedToken :=
  cache.filter (· != used)

/-- A refusal of the consumer's own token is passed back by the SCP; the consumer deletes
that token and repeats the request without a token or with another one. -/
@[req "REQ-29500-6.10.11.2.3-001"]
theorem consumerToken_refused (cache : List CachedToken) (used : CachedToken) (again : Bool) :
    onChallenge .fromConsumer again = .forwardToConsumer ∧
    used ∉ dropToken cache used ∧
    ∀ a r, tokenForRequest (dropToken cache used) a r ≠ some used := by
  have hd : used ∉ dropToken cache used := by
    intro h
    simp [dropToken] at h
  refine ⟨rfl, hd, fun a r h => hd ?_⟩
  unfold tokenForRequest at h
  exact List.mem_of_find?_eq_some h

/-! ## Clause 6.10.12.3.3: between cSEPP and pSEPP -/

/-- What the cSEPP sends to the pSEPP. A request that names its target, by header or
telescopic FQDN, follows the SEPP to SEPP routing of clause 6.1.4.3.4. -/
@[req "REQ-29500-6.10.12.3.3-001"]
def cseppHop (sec : N32Security) (psepp : ApiRoot) (telescopic : Option ApiRoot)
    (r : CrossRequest) : N32Out :=
  match telescopic, r.targetApiRoot with
  | some t, _ => seppForward sec psepp (.telescopic t)
  | none, some t => seppForward sec psepp (.header t)
  | none, none =>
    match sec with
    | .prins => seppForward .prins psepp (.cleartext r.root)
    | .tls _ _ => { requestApiRoot := psepp, targetHeader := none }

/-- Without a target address the request still goes to the pSEPP: under PRINS as in clause
6.1.4.3.4, and never with a target header. -/
@[req "REQ-29500-6.10.12.3.3-002" "REQ-29500-6.10.12.3.3-003"]
theorem cseppHop_without_target (sec : N32Security) (psepp : ApiRoot) (r : CrossRequest)
    (h : r.targetApiRoot = none) :
    (cseppHop sec psepp none r).requestApiRoot = psepp ∧
    (cseppHop sec psepp none r).targetHeader = none ∧
    (sec = .prins →
      cseppHop sec psepp none r = seppForward .prins psepp (.cleartext r.root)) := by
  cases sec <;> simp [cseppHop, h, seppForward]

end FiveGLean.TS29500
