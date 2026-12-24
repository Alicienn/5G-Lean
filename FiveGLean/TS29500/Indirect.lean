/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Routing
import FiveGLean.TS29500.Stateless

/-!
# TS 29.500: indirect communication, routing through SCPs (clauses 6.10.1 to 6.10.2A)

SCP configuration, hop by hop connections, pseudo-headers, `3gpp-Sbi-Target-apiRoot`
rewriting, the cache key query parameter and routing through an unknown (interception) SCP.
URIs are kept as an apiRoot and the remaining path, so that rewriting is explicit.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot SbiScheme)

/-! ## Clause 6.10.1: general -/

/-- Whether an NF knows its SCP. -/
inductive ScpKnowledge where
  | known (apiRoot : ApiRoot)
  | unknown (delegatedDiscovery : Bool)
  deriving DecidableEq, Repr

/-- An FQDN or literal IP address. -/
inductive ScpHost where
  | fqdn (name : String)
  | ipLiteral (addr : String)
  deriving DecidableEq, Repr

/-- Configuration of a known SCP: scheme, authority, optional prefix. -/
structure ScpConfig where
  scheme : SbiScheme
  host : ScpHost
  port : Option Nat := none
  prefixPath : String := ""
  deriving DecidableEq, Repr

/-- Clause 6.10.1: `https` requires an FQDN; `http` allows either form. -/
@[req "REQ-29500-6.10.1-005" "REQ-29500-6.10.1-006"]
def ScpConfig.valid (c : ScpConfig) : Bool :=
  match c.scheme, c.host with
  | .https, .ipLiteral _ => false
  | _, _ => true

/-- Clause 6.10.1: security is as strong as with direct communication: TLS towards the SCP
unless protected otherwise; co-located NF and SCP may use plain HTTP. -/
@[req "REQ-29500-6.10.1-011" "REQ-29500-6.10.1-012"]
def scpHopOk (tls protectedOtherwise colocated : Bool) : Bool :=
  tls || protectedOtherwise || colocated

/-- Clause 6.10.1: a path may hold several SCPs. -/
abbrev ScpChain := List ApiRoot

/-! ## Clause 6.10.2.1 to 6.10.2.3: routing and connections -/

/-- Clause 6.10.2.1: the explicit SCP routing of clause 6.10.2 (on top of clause 6.1) is
mandatory with TLS and allowed without. -/
def explicitRoutingAllowed (_tls : Bool) : Bool := true

/-- Separate connections per hop: client to SCP, SCP to SCP, SCP to server; the path may hold
any number of SCPs. -/
@[req "REQ-29500-6.10.2.2-001" "REQ-29500-6.10.1-013"]
def hopConnections (client server : String) (scps : List String) : List (String × String) :=
  (client :: scps).zip (scps ++ [server])

theorem hopConnections_length (c s : String) (p : List String) :
    (hopConnections c s p).length = p.length + 1 := by
  simp [hopConnections]

/-- Clause 6.10.2.2: no `CONNECT` in indirect communication; connections are managed as in
clause 5.2.6. -/
@[req "REQ-29500-6.10.2.2-002"]
def methodAllowedViaScp (method : String) : Bool := method != "CONNECT"

/-- Next connection target of a node in the chain. -/
inductive NextHop where
  | cache
  | scp (apiRoot : ApiRoot)
  | server (apiRoot : ApiRoot)
  | sepp (apiRoot : ApiRoot)
  deriving DecidableEq, Repr

/-- Clause 6.10.2.3: cache, else an available SCP; the last SCP connects to the authority
server, through the SEPP for another PLMN. -/
@[req "REQ-29500-6.10.2.3-001" "REQ-29500-6.10.2.3-002" "REQ-29500-6.10.2.3-003" "REQ-29500-6.10.2.3-004"]
def nextHop (cacheHit : Bool) (nextScp : Option ApiRoot) (target sepp : ApiRoot)
    (samePlmn : Bool) : NextHop :=
  if cacheHit then .cache
  else match nextScp with
    | some s => .scp s
    | none => if samePlmn then .server target else .sepp sepp

/-! ## Clauses 6.10.2.4, 6.10.2.5: pseudo-headers and Target-apiRoot -/

/-- A request between indirect communication hops. -/
structure SbiRequest where
  /-- apiRoot of the request URI, the hop being addressed. -/
  root : ApiRoot
  /-- Path and query of the target URI without any deployment specific prefix. -/
  path : String
  targetApiRoot : Option ApiRoot := none
  cacheKey : Option String := none
  deriving DecidableEq, Repr

/-- The wire `:path`: the hop's prefix, then the target path and query. -/
@[req "REQ-29500-6.10.2.4-004"]
def SbiRequest.wirePath (r : SbiRequest) : String := r.root.pathPrefix.getD "" ++ r.path

/-- Clause 6.10.2.4: how the HTTP client addresses the SCP (scheme, authority and path of the
SCP apiRoot, target in the header). The callback prefix is unknown unless received, and is
then empty. -/
@[req "REQ-29500-6.10.2.4-001" "REQ-29500-6.10.2.4-009" "REQ-29500-6.10.2.5-001"]
def clientToScp (scp : ApiRoot) (target : Option ApiRoot) (path : String)
    (cacheKey : Option String) : SbiRequest :=
  { root := scp, path, targetApiRoot := target, cacheKey }

/-- Clauses 6.10.2.4, 6.10.2.5: the target apiRoot (including a received callback prefix)
goes into `3gpp-Sbi-Target-apiRoot` when available. -/
theorem clientToScp_target (s : ApiRoot) (t : Option ApiRoot) (p : String) (k : Option String) :
    (clientToScp s t p k).targetApiRoot = t := rfl

/-- The pseudo target URI of a default notification with unknown target. -/
def pseudoDefaultNotifyPath : String := "/scp-default-sub-notify-uri"

/-- Clause 6.10.2.4: cacheable requests (e.g. GET) should carry a cache key, an
implementation specific value (`keyOf`) bound to the target NF. -/
@[req "REQ-29500-6.10.2.4-008"]
def shouldAddCacheKey (cacheable : Bool) (keyOf : ApiRoot → String) (targetNf : ApiRoot) :
    Option String :=
  if cacheable then some (keyOf targetNf) else none

/-- Real path substituted for the pseudo default subscription URI. -/
@[req "REQ-29500-6.10.2.4-023"]
def resolvePseudoPath (registered : String) (path : String) : String :=
  if path = pseudoDefaultNotifyPath then registered else path

/-- Clause 6.10.2.4: towards another SCP, the pseudo default subscription path, if present, is
replaced by the real path registered in the selected default subscription. -/
@[req "REQ-29500-6.10.2.4-016"]
def selectedSubscriptionPath (selected : Option String) (path : String) : String :=
  (selected.map (resolvePseudoPath · path)).getD path

/-- Clauses 6.10.2.4, 6.10.2.5: forwarding to a next hop SCP: replace the apiRoot, keep the
target header (adding it when the SCP knows the target), remove the cache key, replace the
pseudo default subscription path. -/
@[req "REQ-29500-6.10.2.4-010" "REQ-29500-6.10.2.4-011" "REQ-29500-6.10.2.4-014"
  "REQ-29500-6.10.2.4-015"]
def scpToScp (nextScp : ApiRoot) (knownTarget : Option ApiRoot)
    (defaultSubPath : Option String) (r : SbiRequest) : SbiRequest :=
  { r with root := nextScp, path := selectedSubscriptionPath defaultSubPath r.path,
           targetApiRoot := knownTarget.orElse (fun _ => r.targetApiRoot), cacheKey := none }

/-- Between SCPs the pseudo-headers follow the same rules and the cache key is removed. -/
theorem scpToScp_removes_cacheKey (n : ApiRoot) (k : Option ApiRoot) (r : SbiRequest) :
    (scpToScp n k none r).cacheKey = none ∧ (scpToScp n k none r).path = r.path := ⟨rfl, rfl⟩

/-- Clause 6.10.2.4: forwarding to the HTTP server: the apiRoot becomes that of the selected
target (the header when not reselected), the header and cache key are removed, the pseudo
default subscription path is replaced. -/
@[req "REQ-29500-6.10.2.4-017" "REQ-29500-6.10.2.4-018" "REQ-29500-6.10.2.4-022"]
def scpToServer (reselected : Option ApiRoot) (defaultSubPath : Option String)
    (r : SbiRequest) : Option SbiRequest :=
  (reselected.orElse fun _ => r.targetApiRoot).map fun t =>
    { root := t, path := selectedSubscriptionPath defaultSubPath r.path,
      targetApiRoot := none, cacheKey := none }

/-- Clause 6.10.2.4: towards the server the SCP sets the pseudo-headers from the target
apiRoot, swapping the SCP prefix for the target prefix. -/
theorem scpToServer_clean (s : Option ApiRoot) (d : Option String) (r q : SbiRequest)
    (h : scpToServer s d r = some q) : q.targetApiRoot = none ∧ q.cacheKey = none := by
  simp only [scpToServer, Option.map_eq_some_iff] at h
  obtain ⟨t, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- Clause 6.10.2.4: the `:path` sent to the server carries the deployment specific string of
the target, not that of the SCP. -/
@[req "REQ-29500-6.10.2.4-021"]
theorem scpToServer_wirePath (s : Option ApiRoot) (r q : SbiRequest) (t : ApiRoot)
    (ht : s.orElse (fun _ => r.targetApiRoot) = some t) (h : scpToServer s none r = some q) :
    q.wirePath = t.pathPrefix.getD "" ++ r.path := by
  simp only [scpToServer, ht, Option.map_some, Option.some.injEq] at h
  subst h
  rfl

/-- Clause 6.10.2.4, example 1: a service request through an SCP with prefix `/1/2/3`. -/
@[req "REQ-29500-6.10.2.4-024" "REQ-29500-6.10.2.4-025"]
theorem example_service_request :
    let scp : ApiRoot := ⟨.https, "scp.com", none, some "/1/2/3"⟩
    let tgt : ApiRoot := ⟨.https, "example.com", none, some "/a/b/c"⟩
    let r := clientToScp scp (some tgt) "/nudm-sdm/v1/{supi}/nssai" none
    r.root = scp ∧ r.targetApiRoot = some tgt ∧
    r.wirePath = "/1/2/3/nudm-sdm/v1/{supi}/nssai" ∧
    (scpToServer none none r).map (fun q => (q.root.host, q.wirePath, q.targetApiRoot)) =
      some ("example.com", "/a/b/c/nudm-sdm/v1/{supi}/nssai", none) := by decide

/-- Clause 6.10.2.4, example 2: a notification through the SCP. -/
@[req "REQ-29500-6.10.2.4-026" "REQ-29500-6.10.2.4-027"]
theorem example_notification :
    let scp : ApiRoot := ⟨.https, "scp.com", none, some "/1/2/3"⟩
    let tgt : ApiRoot := ⟨.https, "example.com", none, none⟩
    let r := clientToScp scp (some tgt) "/a/b/c/notification" none
    r.root = scp ∧ r.targetApiRoot = some tgt ∧
    r.wirePath = "/1/2/3/a/b/c/notification" ∧
    (scpToServer none none r).map (fun q => (q.root.host, q.wirePath, q.targetApiRoot)) =
      some ("example.com", "/a/b/c/notification", none) := by decide

/-- Clause 6.10.2.4, example 3: a default notification with an unknown target. -/
@[req "REQ-29500-6.10.2.4-028" "REQ-29500-6.10.2.4-029"]
theorem example_default_notification :
    let scp : ApiRoot := ⟨.https, "scp.com", none, some "/1/2/3"⟩
    let r := clientToScp scp none pseudoDefaultNotifyPath none
    r.wirePath = "/1/2/3/scp-default-sub-notify-uri" ∧
    (scpToServer (some ⟨.https, "example.com", none, none⟩) (some "/a/b/c/notification") r).map
      (fun q => (q.root.host, q.wirePath)) = some ("example.com", "/a/b/c/notification") := by
  decide

/-- Clause 6.10.2.4, example 4: a callback URI with a known prefix. -/
@[req "REQ-29500-6.10.2.4-031"]
theorem example_prefixed_callback :
    let scp : ApiRoot := ⟨.https, "scp.com", none, some "/1/2/3"⟩
    let tgt : ApiRoot := ⟨.https, "example.com", none, some "/prefix123"⟩
    let r := clientToScp scp (some tgt) "/a/b/c/notification" none
    r.root = scp ∧ r.targetApiRoot = some tgt ∧
    (scpToServer none none r).map (fun q => (q.root.host, q.wirePath, q.targetApiRoot)) =
      some ("example.com", "/prefix123/a/b/c/notification", none) := by decide

/-- The requests a consumer sends to an SCP, by situation. -/
inductive ClientSituation where
  /-- Creation of a resource, with the instance the consumer selected, if it did. -/
  | create (scheme : SbiScheme) (selected : Option SetMember)
  /-- Request on a created resource, with the URI of the earlier `Location` header. -/
  | subsequent (scheme : SbiScheme) (location : SbiUri)
  /-- Notification or callback; the prefix of the URI is the Callback URI prefix, if any. -/
  | notification (scheme : SbiScheme) (callback : SbiUri)
  deriving DecidableEq, Repr

/-- The apiRoot of a URI: scheme, authority and, when present, the prefix. -/
def apiRootOfUri (scheme : SbiScheme) (u : SbiUri) : ApiRoot :=
  { scheme, host := u.authority, port := u.port,
    pathPrefix := if u.pathPrefix.isEmpty then none else some u.pathPrefix }

/-- Clause 6.10.2.5: the header value in each situation: the apiRoot of the selected instance
at creation, of the `Location` URI afterwards, of the callback URI (with its prefix) for
notifications. -/
@[req "REQ-29500-6.10.2.5-002" "REQ-29500-6.10.2.5-003" "REQ-29500-6.10.2.5-004"]
def targetHeaderFor : ClientSituation → Option ApiRoot
  | .create scheme selected =>
      selected.map fun m => { scheme, host := m.authority, port := m.port, pathPrefix := m.pathPrefix }
  | .subsequent scheme location => some (apiRootOfUri scheme location)
  | .notification scheme callback => some (apiRootOfUri scheme callback)

/-- SCP decision on the target header towards a next hop SCP. -/
structure ScpSelection where
  received : Option ApiRoot
  /-- A different instance must be selected. -/
  reselect : Bool
  /-- Result of the SCP's discovery and selection, if it does it. -/
  selected : Option ApiRoot
  delegatedToNextScp : Bool
  deriving DecidableEq, Repr

/-- Clause 6.10.2.5: forwarded header: a fresh selection when none was received (unless the
next SCP discovers), the new one after reselection, else the received one. -/
@[req "REQ-29500-6.10.2.5-005" "REQ-29500-6.10.2.5-006" "REQ-29500-6.10.2.5-007" "REQ-29500-6.10.2.5-008"]
def forwardedTarget (s : ScpSelection) : Option ApiRoot :=
  match s.received with
  | none => if s.delegatedToNextScp then none else s.selected
  | some r => if s.reselect then s.selected.orElse (fun _ => some r) else some r

theorem forwardedTarget_keeps (r : ApiRoot) (sel : Option ApiRoot) (d : Bool) :
    forwardedTarget ⟨some r, false, sel, d⟩ = some r := rfl

/-- Clause 6.10.2.5: towards the server pseudo-headers follow clause 6.10.2.4. -/
@[req "REQ-29500-6.10.2.5-009" "REQ-29500-6.10.2.6-004"]
def forwardToServer := scpToServer

/-! ## Clause 6.10.2.6: cache key -/

/-- Clause 6.10.2.6: the key depends only on the target apiRoot (e.g. a short hash). -/
@[req "REQ-29500-6.10.2.6-003"]
def cacheKeyOf (hash : ApiRoot → String) (target : ApiRoot) : String := hash target

theorem cacheKeyOf_deterministic (h : ApiRoot → String) (a b : ApiRoot) (e : a = b) :
    cacheKeyOf h a = cacheKeyOf h b := by rw [e]

/-- Clause 6.10.2.6: used only between consumer and SCP, never sent to the producer; it is a
query parameter named `ck` with a string value. -/
theorem cacheKey_not_forwarded (next : ApiRoot) (k : Option ApiRoot) (d : Option String)
    (r : SbiRequest) : (scpToScp next k d r).cacheKey = none := rfl

/-! ## Clause 6.10.2A: routing through an unknown SCP -/

/-- Clause 6.10.2A.1: the SCP intercepts a direct connection; impossible under TLS. -/
@[req "REQ-29500-6.10.2A.1-002"]
def interceptionUsable (tlsToScp : Bool) : Bool := !tlsToScp

/-- Clauses 6.10.2A.2, 6.10.2A.3: connections as in clause 5.2.6; scheme `http`, authority
of the target resource, path and query of the target URI, and the method of the request. -/
@[req "REQ-29500-6.10.2A.3-001" "REQ-29500-6.10.2A.3-002"]
def interceptedRequest (method targetAuthority path : String) : PseudoHeaders :=
  pseudoHeaders .ordinary method "http" targetAuthority path

theorem interceptedRequest_fields (m a p : String) :
    (interceptedRequest m a p).authority = some a ∧ (interceptedRequest m a p).path = some p ∧
    (interceptedRequest m a p).scheme = some "http" := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS29500
