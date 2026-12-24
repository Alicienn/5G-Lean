/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Framework
import FiveGLean.TS29571.Subscription

/-!
# TS 29.500: routing of HTTP/2 messages (clause 6.1)

Pseudo-headers, the `:authority` within and across PLMNs, telescopic FQDNs, the
`3gpp-Sbi-Target-apiRoot` header towards the SEPP, and SEPP to SEPP forwarding.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot)

/-! ## Clause 6.1.3, 6.1.4.1: connecting and pseudo-headers -/

/-- Where a client sends a request. -/
inductive Inbound where
  | fromCache
  | connectAuthority
  | connectProxy
  deriving DecidableEq, Repr

/-- Clause 6.1.3: without a cache hit, connect to the authority server or a proxy. -/
@[req "REQ-29500-6.1.3-001"]
def connectInbound (cacheHit : Bool) (proxy : Bool) : Inbound :=
  if cacheHit then .fromCache else if proxy then .connectProxy else .connectAuthority

/-- Kind of request, which determines the pseudo-headers. -/
inductive RequestForm where
  | ordinary
  | connect
  | serverOptions
  deriving DecidableEq, Repr

/-- The HTTP/2 request pseudo-headers. -/
structure PseudoHeaders where
  method : String
  scheme : Option String
  authority : Option String
  path : Option String
  deriving DecidableEq, Repr

/-- Path of an ordinary request: the deployment specific prefix of `apiRoot`, then the
resource path and the query. -/
@[req "REQ-29500-6.1.4.1-004" "REQ-29500-6.1.4.1-005"]
def requestPath (apiRootPrefix resource : String) (query : Option String) : String :=
  apiRootPrefix ++ resource ++ (match query with | none => "" | some q => "?" ++ q)

/-- Clause 6.1.4.1: pseudo-headers of a request, for each request form. -/
@[req "REQ-29500-6.1.4.1-001" "REQ-29500-6.1.4.1-002" "REQ-29500-6.1.4.1-003" "REQ-29500-6.1.4.1-009"]
def pseudoHeaders (form : RequestForm) (method scheme authority path : String) : PseudoHeaders :=
  match form with
  | .ordinary => ⟨method, some scheme, some authority, some path⟩
  | .connect => ⟨"CONNECT", none, some authority, none⟩
  | .serverOptions => ⟨"OPTIONS", some scheme, some authority, some "*"⟩

/-- Clause 6.1.4.1: the pseudo-header set required or forbidden per form. -/
@[req "REQ-29500-6.1.4.1-006" "REQ-29500-6.1.4.1-007" "REQ-29500-6.1.4.1-008" "REQ-29500-6.1.4.1-011"]
def PseudoHeaders.valid (form : RequestForm) (p : PseudoHeaders) : Bool :=
  match form with
  | .ordinary => p.scheme.isSome && p.authority.isSome && p.path.isSome
  | .connect => p.authority.isSome && p.scheme.isNone && p.path.isNone
  | .serverOptions => p.scheme.isSome && p.authority.isSome && p.path == some "*"

@[req "REQ-29500-6.1.4.1-010"]
theorem pseudoHeaders_valid (f : RequestForm) (m s a p : String) :
    (pseudoHeaders f m s a p).valid f = true := by cases f <;> rfl

/-! ## Clause 6.1.4.2, 6.1.4.3.1: authority -/

/-- PLMN identity: the common type of TS 29.571 clause 5.4.4.3. -/
abbrev PlmnId := FiveGLean.TS29571.PlmnId

/-- Host of an authority component: an FQDN with the PLMN it names, or an IP address. -/
inductive UriHost where
  | fqdn (name : String) (plmn : Option PlmnId)
  | ip (addr : String)
  deriving DecidableEq, Repr

/-- An authority component. -/
structure Authority where
  host : UriHost
  port : Option Nat := none
  deriving DecidableEq, Repr

/-- What the URI host designates. -/
inductive UriRole where
  | targetService
  | callback
  | linkRelation
  deriving DecidableEq, Repr

/-- Clause 6.1.4.2: inside the client's PLMN the host is the FQDN or the IP address of the
target service; `UriHost` admits nothing else. -/
theorem UriHost.fqdn_or_ip (h : UriHost) : (∃ n p, h = .fqdn n p) ∨ (∃ a, h = .ip a) := by
  cases h with
  | fqdn n p => exact Or.inl ⟨n, p, rfl⟩
  | ip a => exact Or.inr ⟨a, rfl⟩

/-- Clauses 6.1.4.2 and 6.1.4.3.1: towards another PLMN the host is an FQDN with the PLMN
identifier of the target (service, callback or link relation). -/
@[req "REQ-29500-6.1.4.3.1-001" "REQ-29500-6.1.4.3.1-002" "REQ-29500-6.1.4.3.1-003"]
def Authority.valid (own target : PlmnId) (a : Authority) : Bool :=
  if own = target then true
  else match a.host with
    | .fqdn _ p => p == some target
    | .ip _ => false

@[req "REQ-29500-6.1.4.3.1-005"]
theorem Authority.interPlmn_has_plmn (own target : PlmnId) (a : Authority)
    (hne : own ≠ target) (h : a.valid own target = true) :
    ∃ n, a.host = .fqdn n (some target) := by
  unfold Authority.valid at h
  simp only [hne, ↓reduceIte] at h
  cases ha : a.host with
  | ip _ => simp [ha] at h
  | fqdn n p => simp [ha] at h; exact ⟨n, by rw [h]⟩

/-! ## Clause 6.1.4.3.1, 6.1.4.3.2: TLS between SEPP and NFs -/

/-- SEPP capabilities for TLS with the functions of its own PLMN. -/
structure SeppTlsSupport where
  wildcardCertificate : Bool
  telescopicFqdn : Bool
  targetApiRootForwarding : Bool
  deriving DecidableEq, Repr

def SeppTlsSupport.compliant (s : SeppTlsSupport) : Bool :=
  s.wildcardCertificate && s.telescopicFqdn && s.targetApiRootForwarding

/-- Which of the two TLS solutions a transaction uses; both may coexist in one PLMN. -/
inductive SeppTlsSolution where
  | telescopic
  | targetApiRoot
  deriving DecidableEq, Repr

/-- Kind of message a SEPP receives from the remote PLMN and may rewrite. -/
inductive FromRemote where
  | response (requestHadTargetApiRoot : Bool)
  | request (policySaysTargetApiRoot : Bool)
  deriving DecidableEq, Repr

/-- Clause 6.1.4.3.1: whether the SEPP skips converting URIs into telescopic FQDNs. -/
@[req "REQ-29500-6.1.4.3.1-010" "REQ-29500-6.1.4.3.1-011"]
def seppSkipsTelescopic : FromRemote → Bool
  | .response hadHeader => hadHeader
  | .request policy => policy

/-- The URI whose authority a SEPP turns into a telescopic FQDN. -/
structure ForeignUri where
  role : UriRole
  /-- PLMN owning the resource. -/
  home : PlmnId
  deriving DecidableEq, Repr

/-- Clause 6.1.4.3.2: the SEPP serving `sepp`'s PLMN rewrites every URI (target service,
callback, link relation) of the other PLMN, unless the header solution is used. -/
@[req "REQ-29500-6.1.4.3.2-002" "REQ-29500-6.1.4.3.2-003" "REQ-29500-6.1.4.3.2-004" "REQ-29500-6.1.4.3.2-005"]
def mustTelescope (seppPlmn : PlmnId) (useHeader : Bool) (u : ForeignUri) : Bool :=
  !useHeader && u.home != seppPlmn

@[req "REQ-29500-6.1.4.3.2-006" "REQ-29500-6.1.4.3.2-007"]
theorem mustTelescope_all_roles (p q : PlmnId) (r : UriRole) (h : q ≠ p) :
    mustTelescope p false ⟨r, q⟩ = true := by
  simp [mustTelescope, h]

/-! ## Clause 6.1.4.3.3: 3gpp-Sbi-Target-apiRoot between NFs and SEPP -/

/-- The routing view of a request: the apiRoot of the request URI and the target header. -/
structure Routed where
  requestApiRoot : ApiRoot
  targetHeader : Option ApiRoot := none
  telescopicTarget : Option ApiRoot := none
  deriving DecidableEq, Repr

/-- Clause 6.1.4.3.3: an NF calling a remote PLMN moves the target apiRoot into the header
and addresses the SEPP, or the SCP on the way to it; that apiRoot may carry a prefix. -/
@[req "REQ-29500-6.1.4.3.3-001" "REQ-29500-6.1.4.3.3-002"]
def nfToSepp (target sepp : ApiRoot) (scp : Option ApiRoot) : Routed :=
  { requestApiRoot := scp.getD sepp, targetHeader := some target }

/-- Clause 6.1.4.3.3: an SCP forwards the header unchanged and addresses the SEPP. -/
@[req "REQ-29500-6.1.4.3.3-004"]
def scpToSepp (sepp : ApiRoot) (r : Routed) : Routed := { r with requestApiRoot := sepp }

@[req "REQ-29500-6.1.4.3.3-004"]
theorem scpToSepp_preserves_target (t s c : ApiRoot) :
    (scpToSepp s (nfToSepp t s (some c))).targetHeader = some t ∧
    (scpToSepp s (nfToSepp t s (some c))).requestApiRoot = s := ⟨rfl, rfl⟩

/-- Clause 6.1.4.3.3: a telescopic request URI wins over the header. -/
@[req "REQ-29500-6.1.4.3.3-005" "REQ-29500-6.1.4.3.1-009"]
def seppTarget (r : Routed) : Option ApiRoot := r.telescopicTarget.orElse (fun _ => r.targetHeader)

/-! ## Clause 6.1.4.3.4: between SEPPs -/

/-- Security negotiated between two SEPPs. -/
inductive N32Security where
  | prins
  | tls (localSupportsHeader remoteSupportsHeader : Bool)
  deriving DecidableEq, Repr

/-- How the NF told its SEPP where to go. -/
inductive NfMode where
  | header (target : ApiRoot)
  | telescopic (target : ApiRoot)
  | cleartext (requestUriRoot : ApiRoot)
  deriving DecidableEq, Repr

def NfMode.target : NfMode → ApiRoot
  | .header t | .telescopic t | .cleartext t => t

/-- What the sending SEPP puts on N32. -/
structure N32Out where
  requestApiRoot : ApiRoot
  targetHeader : Option ApiRoot
  /-- TLS connection established beforehand, bytes relayed without reformatting. -/
  passThrough : Bool := false
  https : Bool := false
  deriving DecidableEq, Repr

/-- Clause 6.1.4.3.4: forwarding between SEPPs under PRINS, TLS without header support and
TLS with header support. -/
@[req "REQ-29500-6.1.4.3.4-001" "REQ-29500-6.1.4.3.4-002" "REQ-29500-6.1.4.3.4-003" "REQ-29500-6.1.4.3.4-004"]
def seppForward (sec : N32Security) (remoteSepp : ApiRoot) (m : NfMode) : N32Out :=
  match sec with
  | .prins => -- protected message: apiRoot of the remote SEPP outside, real target inside
    { requestApiRoot := remoteSepp, targetHeader := none }
  | .tls l r =>
    if l && r then
      { requestApiRoot := remoteSepp, targetHeader := some m.target, https := true }
    else
      { requestApiRoot := m.target, targetHeader := none, passThrough := true }

/-- Clause 6.1.4.3.4: without header support on both sides, the request goes to the apiRoot
of the target NF, however the NF conveyed it. -/
@[req "REQ-29500-6.1.4.3.4-005"]
theorem seppForward_passThrough (s : ApiRoot) (m : NfMode) (l r : Bool) (h : (l && r) = false) :
    (seppForward (.tls l r) s m).requestApiRoot = m.target := by
  unfold seppForward
  simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- Clause 6.1.4.3.4: the apiRoot carried inside the N32-f protected message. -/
def protectedApiRoot (m : NfMode) : ApiRoot := m.target

@[req "REQ-29500-6.1.4.3.4-006" "REQ-29500-6.1.4.3.4-007" "REQ-29500-6.1.4.3.4-008" "REQ-29500-6.1.4.3.4-009"]
theorem seppForward_header (s : ApiRoot) (m : NfMode) :
    seppForward (.tls true true) s m =
      { requestApiRoot := s, targetHeader := some m.target, https := true } := rfl

theorem seppForward_prins_no_header (s : ApiRoot) (m : NfMode) :
    (seppForward .prins s m).targetHeader = none := rfl

/-! ## Clauses 6.1.5, 6.1.6: Host header and proxies -/

/-- Clause 6.1.5: a generated request names its authority with `:authority`, never `Host`. -/
@[req "REQ-29500-6.1.5-001"]
def noHostHeader (headers : List String) : Bool := !headers.any (·.toLower == "host")

/-- Clause 6.1.6: a proxy that cannot answer from cache connects inbound using `:authority`,
optionally refined by other headers or content. -/
@[req "REQ-29500-6.1.6-001"]
def proxyNextHop (authority : String) (cache : Option String)
    (refine : String → String := id) : Option String :=
  match cache with
  | some _ => none
  | none => some (refine authority)

end FiveGLean.TS29500
