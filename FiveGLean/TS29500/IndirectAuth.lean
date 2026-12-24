/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.IndirectErrors

/-!
# TS 29.500: authorization and inter-PLMN indirect communication (clauses 6.10.11, 6.10.12)
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (ApiRoot)

/-! ## Clause 6.10.11: service access authorization -/

/-- An access token as known to consumer and SCP. -/
structure CachedToken where
  scopes : List String
  /-- Restricted to one producer instance. -/
  instanceSpecific : Option String := none
  targetNfType : String := ""
  nfSet : Option String := none
  deriving DecidableEq, Repr

/-- The authorization part of a request through an SCP. -/
structure AuthRequest where
  token : Option CachedToken := none
  accessScope : List String := []
  otherScopes : List String := []
  cca : Option String := none
  requesterPlmns : List PlmnId := []
  deriving DecidableEq, Repr

/-- Clause 6.10.11.2.1: whether the consumer's token is enough, or discovery factors and
`3gpp-Sbi-Access-Scope` must be given to the SCP. -/
@[req "REQ-29500-6.10.11.2.1-003"]
def scpNeedsScope (token : Option CachedToken) (operationScope : Option String)
    (mayReselect : Bool) : Bool :=
  match token with
  | none => true
  | some t => !(operationScope.all t.scopes.contains) || (t.instanceSpecific.isSome && mayReselect)

/-- Clause 6.10.11.2.1: what the consumer then sends: when its token does not suffice, the
access scope of the request, with possibly other scopes that the request itself does not
require; its CCA may be added. -/
@[req "REQ-29500-6.10.11.2.1-005" "REQ-29500-6.10.11.2.1-008"]
def scopeRequest (token : Option CachedToken) (operationScope : Option String) (mayReselect : Bool)
    (needed other : List String) (cca : Option String) : AuthRequest :=
  if scpNeedsScope token operationScope mayReselect then
    { token, accessScope := needed, otherScopes := other.filter (!needed.contains ·), cca }
  else { token, cca }

/-- Clauses 6.10.11.2.1, 6.7.5: the headers carrying the authorization part of the request. -/
@[req "REQ-29500-6.10.11.2.1-009"]
def authRequestHeaders (r : AuthRequest) : List (String × String) :=
  (if r.accessScope.isEmpty then []
    else [("3gpp-Sbi-Access-Scope", (ReqHeaders.AccessScope.mk r.accessScope).print)]) ++
  (if r.otherScopes.isEmpty then []
    else [("3gpp-Sbi-Other-Access-Scopes", (ReqHeaders.AccessScope.mk r.otherScopes).print)]) ++
  (r.cca.map (("3gpp-Sbi-Client-Credentials", ·))).toList

/-- Clause 6.10.11.2.1: a consumer with several PLMN (or SNPN) identities names the one it
acts for, towards another PLMN always, and consistently within its PLMN. -/
@[req "REQ-29500-6.10.11.2.1-006" "REQ-29500-6.10.11.2.1-007"]
def requesterPlmnHeader (identities : List PlmnId) (actingFor : PlmnId) (otherPlmn include_ : Bool) :
    List PlmnId :=
  if 1 < identities.length ∧ (otherPlmn ∨ include_) then [actingFor] else []

/-- Clause 6.10.11.2.1: scope to request from the NRF: the request's access scopes (also the
producer's expected ones) intersected, plus optionally the other scopes. -/
@[req "REQ-29500-6.10.11.2.1-010" "REQ-29500-6.10.11.2.1-011" "REQ-29500-6.10.11.2.1-012"]
def scopesToRequest (accessScope other producerExpects : List String) (addOther : Bool) :
    List String :=
  (if producerExpects.isEmpty then accessScope
    else accessScope.filter producerExpects.contains) ++ (if addOther then other else [])

/-- Clause 6.10.11.2.1: whether the scopes of a token suffice for the SCP: always without access
scope, else when it grants one of them and every one that the producer requires. -/
@[req "REQ-29500-6.10.11.2.1-014"]
def reuseToken (t : CachedToken) (accessScope producerRequires : List String) : Bool :=
  accessScope.isEmpty ||
  (accessScope.any t.scopes.contains &&
    (accessScope.filter producerRequires.contains).all t.scopes.contains)

/-- A token the SCP was granted, with the restrictions it carries. -/
structure GrantedToken where
  token : CachedToken
  snssais : List String := []
  nsis : List String := []
  plmn : Option String := none
  expiry : Nat
  deriving DecidableEq, Repr

/-- The producer targeted by a service request and the time of the request. -/
structure TokenTarget where
  nfType : String
  instanceId : Option String := none
  nfSet : Option String := none
  snssai : Option String := none
  nsi : Option String := none
  plmn : Option String := none
  now : Nat
  deriving DecidableEq, Repr

/-- Clause 6.10.11.2.1: a granted token matches a request: audience, then NF set, S-NSSAI, NSI
and PLMN when the token restricts them, and it has not expired. -/
def GrantedToken.matchesRequest (g : GrantedToken) (r : TokenTarget) : Bool :=
  (match g.token.instanceSpecific with
    | some i => r.instanceId == some i
    | none => g.token.targetNfType == r.nfType) &&
  g.token.nfSet.all (some · == r.nfSet) &&
  (g.snssais.isEmpty || r.snssai.any g.snssais.contains) &&
  (g.nsis.isEmpty || r.nsi.any g.nsis.contains) &&
  g.plmn.all (some · == r.plmn) && decide (r.now < g.expiry)

/-- Clause 6.10.11.2.1: the available token the SCP reuses: the one the consumer included, if its
scopes suffice, else a granted one that matches the request. -/
@[req "REQ-29500-6.10.11.2.1-013"]
def scpReusedToken (included : Option CachedToken) (accessScope producerRequires : List String)
    (target : TokenTarget) (cache : List GrantedToken) : Option CachedToken :=
  let cached := (cache.find? fun g =>
    g.matchesRequest target && reuseToken g.token accessScope producerRequires).map (·.token)
  match included with
  | some t => if reuseToken t accessScope producerRequires then some t else cached
  | none => cached

/-- Clause 6.10.11.2.1: the NRF grants the allowed subset and reports it, unless the request
cannot be authorized for another reason. -/
@[req "REQ-29500-6.10.11.2.1-015"]
def nrfGrant (requested allowed : List String) (refusedOtherwise : Bool := false) :
    Option (List String) :=
  let g := requested.filter allowed.contains
  if refusedOtherwise || g.isEmpty then none else some g

theorem nrfGrant_allowed (r a g : List String) (h : nrfGrant r a = some g) :
    ∀ x ∈ g, x ∈ r ∧ x ∈ a := by
  intro x hx
  unfold nrfGrant at h
  simp only at h
  split at h
  · simp at h
  · cases h; simpa using hx

/-- Result at the SCP after asking the NRF. -/
inductive TokenOutcome where
  | proceed (returnToken : Bool)
  | reject (status : Nat) (cause : String) (invalidParams : List String)
  deriving DecidableEq, Repr

/-- Why no token was obtained. -/
inductive TokenFailure where
  | missingInfo (params : List String)
  | nrfRejected (cause : Option String) (invalidParams : List String := [])
  deriving DecidableEq, Repr

/-- Clause 6.10.11.2.2: missing information gives 400 `MISSING_ACCESS_TOKEN_INFO`, any other
refusal 403 `ACCESS_TOKEN_DENIED`. -/
@[req "REQ-29500-6.10.11.2.2-001" "REQ-29500-6.10.11.2.2-002" "REQ-29500-6.10.11.2.2-003" "REQ-29500-6.10.11.2.2-004"]
def tokenFailure : TokenFailure → TokenOutcome
  | .missingInfo p => .reject 400 "MISSING_ACCESS_TOKEN_INFO" p
  | .nrfRejected c p =>
    if c = some "MISSING_PARAMETER" then .reject 400 "MISSING_ACCESS_TOKEN_INFO" p
    else .reject 403 "ACCESS_TOKEN_DENIED" []

/-- Optional details of a 403 `ACCESS_TOKEN_DENIED`, plus the mandatory `Server` header. -/
structure AccessTokenDenied where
  accessTokenError : Option String := none
  accessTokenRequest : Option String := none
  nrfId : Option String := none
  server : String
  deriving DecidableEq, Repr

@[req "REQ-29500-6.10.11.2.2-010"]
def accessTokenDenied (scpFqdn : String) (err req nrf : Option String) : AccessTokenDenied :=
  ⟨err, req, nrf, "SCP-" ++ scpFqdn⟩

/-- Clause 6.10.11.2.1 and 6.10.11.2.2A: the grant must cover the scopes required by the
incoming request (the other scopes are optional). -/
@[req "REQ-29500-6.10.11.2.1-017" "REQ-29500-6.10.11.2.2A-001"]
def afterGrant (required granted : List String) (returnToken : Bool) : TokenOutcome :=
  if required.all granted.contains then .proceed returnToken
  else .reject 403 "ACCESS_TOKEN_DENIED" []

theorem afterGrant_ignores_other (req g : List String) (b : Bool) (x : String)
    (h : afterGrant req g b = .proceed b) : afterGrant req (x :: g) b = .proceed b := by
  unfold afterGrant at h ⊢
  split at h
  · rename_i h1
    rw [ite_eq_left]
    simp only [List.all_eq_true, List.contains_iff_mem] at h1 ⊢
    exact fun y hy => List.mem_cons_of_mem _ (h1 y hy)
  · simp at h

/-- Clauses 6.10.11.2.1, 6.10.11.2.2A: what the SCP answers after a grant: the outcome and, if
it chooses to offer it for re-use, the token obtained from the NRF in `3gpp-Sbi-Access-Token`,
whether the request proceeds or is rejected. -/
@[req "REQ-29500-6.10.11.2.1-018" "REQ-29500-6.10.11.2.2A-006"]
def responseWithToken (required granted : List String) (obtained : ReqHeaders.AccessToken)
    (offer : Bool) : TokenOutcome × List (String × String) :=
  (afterGrant required granted offer,
    if offer then [("3gpp-Sbi-Access-Token", obtained.print)] else [])

/-- Clauses 6.10.11.2.2A, 6.10.11.2.1: the denial details and the consumer storing a
returned token for later requests. -/
@[req "REQ-29500-6.10.11.2.2A-003" "REQ-29500-6.10.11.2.2A-004" "REQ-29500-6.10.11.2.2A-005"]
def deniedWithDetails (scpFqdn : String) (request nrf : Option String) : AccessTokenDenied :=
  accessTokenDenied scpFqdn none request nrf

def storeToken (cache : List CachedToken) (returned : Option CachedToken) : List CachedToken :=
  returned.toList ++ cache

/-! ### 401 and 403 from the producer -/

/-- Where the SCP got the token it sent. -/
inductive TokenOrigin where
  | fromConsumer
  | fromScp
  | none
  deriving DecidableEq, Repr

/-- What happens next. -/
inductive ChallengeAction where
  | forwardToConsumer
  | repeatWithNewToken
  deriving DecidableEq, Repr

/-- Clause 6.10.11.2.3: a consumer token is not replaced by the SCP; with its own token the
SCP may retry once with a new one (`scpRepeats` is its choice); with none it should fetch
one. -/
@[req "REQ-29500-6.10.11.2.3-002" "REQ-29500-6.10.11.2.3-003"]
def onChallenge (origin : TokenOrigin) (alreadyRepeated : Bool) (scpRepeats : Bool := true) :
    ChallengeAction :=
  match origin with
  | .fromConsumer => .forwardToConsumer
  | .fromScp =>
    if alreadyRepeated || !scpRepeats then .forwardToConsumer else .repeatWithNewToken
  | .none => if alreadyRepeated then .forwardToConsumer else .repeatWithNewToken

/-- Clause 6.10.11.2.3: the new token takes into account the scopes or claims named by the
error. -/
@[req "REQ-29500-6.10.11.2.3-004"]
def widenScopes (requested fromError : List String) : List String :=
  requested ++ fromError.filter (fun s => !requested.contains s)

/-- Clause 6.10.11.3: without delegated discovery, when the SCP may (re)select, the token is
not instance specific and is valid for the target NF type and set. -/
@[req "REQ-29500-6.10.11.3-002" "REQ-29500-6.10.11.3-003"]
def tokenUsableForReselection (t : CachedToken) (nfType : String) (set : String) : Bool :=
  t.instanceSpecific.isNone && t.targetNfType == nfType && t.nfSet.all (· == set)

/-! ## Clause 6.10.12: between PLMNs -/

/-- Clause 6.10.12.2.1: factors plus target and requester PLMN identities, the requester
being the identity acted for. -/
@[req "REQ-29500-6.10.12.2.1-002" "REQ-29500-6.10.12.2.1-003"]
def interPlmnFactors (f : DiscoveryFactors) (source target : PlmnId) : DiscoveryFactors :=
  { f with targetPlmns := [target], requesterPlmns := [source] }

/-- Clause 6.10.12.2.2: the instance the request goes to. With only a set selected in the source
PLMN, the SCP of the target PLMN selects one of its members; with an instance selected, it may
reselect another member of the set (`scpChoice`). -/
@[req "REQ-29500-6.10.12.2.2-002" "REQ-29500-6.10.12.2.2-003"]
def targetScpChoice (setMembers : List ApiRoot) (sourceInstance scpChoice : Option ApiRoot) :
    Option ApiRoot :=
  let choice := scpChoice.filter setMembers.contains
  match sourceInstance with
  | none => choice.orElse fun _ => setMembers.head?
  | some i => some (choice.getD i)

/-- Clause 6.10.12.2.2: a default notification towards another PLMN follows the rules of clause
6.10.5 and also carries the target PLMN and the source PLMN identity acted for. -/
@[req "REQ-29500-6.10.12.2.2-005" "REQ-29500-6.10.12.2.2-006" "REQ-29500-6.10.12.2.2-007"]
def interPlmnDefaultNotificationOk (scpReselects : Bool) (binding uriPrefix : Option String)
    (n : DefaultNotification) (actingFor target : PlmnId) : Bool :=
  indirectDefaultNotificationOk scpReselects binding uriPrefix n &&
  n.factors.targetPlmns == [target] &&
  n.factors.requesterPlmns == [actingFor]

/-- A request on the inter-PLMN path. -/
structure CrossRequest where
  root : ApiRoot
  targetApiRoot : Option ApiRoot := none
  scpApiRoot : Option ApiRoot := none
  hasDiscovery : Bool := false
  hasRoutingBinding : Bool := false
  deriving DecidableEq, Repr

/-- Clause 6.10.12.3.2: from the source SCP to the SEPP. With a selected instance the request
follows clause 6.1.4.3, else the SEPP plays the next SCP and no target header is sent; the
target SCP address goes in `3gpp-Sbi-Scp-apiRoot`. -/
@[req "REQ-29500-6.10.12.3.2-002" "REQ-29500-6.10.12.3.2-003" "REQ-29500-6.10.12.3.2-004"
  "REQ-29500-6.10.12.3.2-006"]
def sourceScpToSepp (sepp : ApiRoot) (selected targetScp : Option ApiRoot) : CrossRequest :=
  { root := sepp, targetApiRoot := selected, scpApiRoot := targetScp }

/-- Clause 6.10.12.3.2: the SEPP is chosen by the target PLMN, and without a selected
instance the request URI is the SEPP and there is no target header. -/
@[req "REQ-29500-6.10.12.3.2-005"]
def seppFor (table : List (PlmnId × ApiRoot)) (f : DiscoveryFactors) : Option ApiRoot :=
  f.targetPlmns.head?.bind fun p => (table.find? (·.1 == p)).map (·.2)

theorem sourceScpToSepp_no_target (s : ApiRoot) (t : Option ApiRoot) :
    (sourceScpToSepp s none t).targetApiRoot = none ∧ (sourceScpToSepp s none t).root = s :=
  ⟨rfl, rfl⟩

/-- Clause 6.10.12.3.3: cSEPP to pSEPP. A request with a target address follows clause
6.1.4.3.4; without one the apiRoot becomes the pSEPP (inside the protected message with
PRINS), without target header, keeping `3gpp-Sbi-Scp-apiRoot`. -/
@[req "REQ-29500-6.10.12.3.3-004" "REQ-29500-6.10.12.3.3-006"
  "REQ-29500-6.10.12.3.3-007"]
def cseppToPsepp (psepp : ApiRoot) (r : CrossRequest) : CrossRequest :=
  if r.targetApiRoot.isSome then r else { r with root := psepp }

theorem cseppToPsepp_no_target (p : ApiRoot) (r : CrossRequest) (h : r.targetApiRoot = none) :
    (cseppToPsepp p r).root = p ∧ (cseppToPsepp p r).targetApiRoot = none ∧
    (cseppToPsepp p r).scpApiRoot = r.scpApiRoot := by
  simp [cseppToPsepp, h]

/-- What the cSEPP builds under PRINS: the request inside the protected message. -/
structure PrinsProtected where
  encapsulated : CrossRequest

/-- Clause 6.10.12.3.3, PRINS, request without target address: the encapsulated request goes
to the pSEPP. -/
def cseppPrinsProtect (psepp : ApiRoot) (r : CrossRequest) : PrinsProtected :=
  { encapsulated := cseppToPsepp psepp r }

/-- Clause 6.10.12.3.3, PRINS: a received `3gpp-Sbi-Scp-apiRoot` header is forwarded in the
encapsulated protected message. -/
@[req "REQ-29500-6.10.12.3.3-005"]
theorem cseppPrinsProtect_forwards_scpApiRoot (psepp scp : ApiRoot) (r : CrossRequest)
    (received : r.scpApiRoot = some scp) :
    (cseppPrinsProtect psepp r).encapsulated.scpApiRoot = some scp := by
  unfold cseppPrinsProtect cseppToPsepp
  split <;> exact received

/-- Clause 6.10.12.3.3: the cSEPP forwards a received `3gpp-Sbi-Scp-apiRoot` header. -/
@[req "REQ-29500-6.10.12.3.3-008"]
theorem cseppToPsepp_keeps_scp (p : ApiRoot) (r : CrossRequest) :
    (cseppToPsepp p r).scpApiRoot = r.scpApiRoot := by
  unfold cseppToPsepp
  split <;> rfl

/-- Where the pSEPP sends a request. -/
inductive TargetRoute where
  | viaScp (r : CrossRequest)
  | direct (r : CrossRequest)
  deriving DecidableEq, Repr

/-- Clause 6.10.12.3.4: the pSEPP prefers the SCP named by the header (an alternative if
unreachable); without target address it uses a local SCP; with one, it uses an SCP when
reselection information is present, and may otherwise (`preferScp`). -/
@[req "REQ-29500-6.10.12.3.4-001" "REQ-29500-6.10.12.3.4-002" "REQ-29500-6.10.12.3.4-003"
  "REQ-29500-6.10.12.3.4-004"]
def psppRoute (reachable : ApiRoot → Bool) (localScp : ApiRoot) (preferScp : Bool)
    (r : CrossRequest) : TargetRoute :=
  match r.scpApiRoot with
  | some s =>
    .viaScp { r with root := if reachable s then s else localScp, scpApiRoot := none }
  | none =>
    if r.targetApiRoot.isNone then .viaScp { r with root := localScp }
    else if r.hasDiscovery || r.hasRoutingBinding || preferScp then
      .viaScp { r with root := localScp }
    else .direct r

theorem psppRoute_no_target (reach : ApiRoot → Bool) (l : ApiRoot) (p : Bool) (r : CrossRequest)
    (h1 : r.scpApiRoot = none) (h2 : r.targetApiRoot = none) :
    psppRoute reach l p r = .viaScp { r with root := l } := by
  simp [psppRoute, h1, h2]

theorem psppRoute_reselection (reach : ApiRoot → Bool) (l : ApiRoot) (p : Bool)
    (r : CrossRequest) (h1 : r.scpApiRoot = none) (h2 : r.hasDiscovery = true) :
    psppRoute reach l p r = .viaScp { r with root := l } := by
  unfold psppRoute
  rw [h1]
  simp [h2]

/-- Clause 6.10.12.3.4: without target apiRoot the request goes to an SCP of the target domain,
with that apiRoot on the request URI and no target header. -/
@[req "REQ-29500-6.10.12.3.4-005" "REQ-29500-6.10.12.3.4-006"]
theorem psppRoute_no_target_request (reach : ApiRoot → Bool) (l : ApiRoot) (p : Bool)
    (r : CrossRequest) (h1 : r.scpApiRoot = none) (h2 : r.targetApiRoot = none) :
    ∃ q, psppRoute reach l p r = .viaScp q ∧ q.root = l ∧ q.targetApiRoot = none :=
  ⟨_, psppRoute_no_target reach l p r h1 h2, rfl, h2⟩

/-- Clause 6.10.12.3.4: with a target apiRoot, when there is discovery or routing binding
information, or when the pSEPP chooses to use an SCP without it, the request goes to an SCP of
the target domain, keeping the target apiRoot. -/
@[req "REQ-29500-6.10.12.3.4-007" "REQ-29500-6.10.12.3.4-009"]
theorem psppRoute_to_scp (reach : ApiRoot → Bool) (l t : ApiRoot) (p : Bool) (r : CrossRequest)
    (h1 : r.scpApiRoot = none) (h2 : r.targetApiRoot = some t)
    (h3 : r.hasDiscovery = true ∨ r.hasRoutingBinding = true ∨ p = true) :
    ∃ q, psppRoute reach l p r = .viaScp q ∧ q.root = l ∧ q.targetApiRoot = some t := by
  refine ⟨{ r with root := l }, ?_, rfl, h2⟩
  rcases h3 with h3 | h3 | h3 <;> simp [psppRoute, h1, h2, h3]

/-- Clause 6.10.12.3.4: with only a target apiRoot, using an SCP is permitted, not required. -/
@[req "REQ-29500-6.10.12.3.4-008"]
theorem psppRoute_may_use_scp (reach : ApiRoot → Bool) (l t : ApiRoot) (r : CrossRequest)
    (h1 : r.scpApiRoot = none) (h2 : r.targetApiRoot = some t)
    (h3 : r.hasDiscovery = false) (h4 : r.hasRoutingBinding = false) :
    psppRoute reach l true r = .viaScp { r with root := l } ∧
    psppRoute reach l false r = .direct r := by
  simp [psppRoute, h1, h2, h3, h4]

/-- Clause 6.10.12.4.1: the source SCP forwards factors and authorization headers; the
target SCP obtains a token when there is none (clause 6.10.11.2). -/
@[req "REQ-29500-6.10.12.4.1-004"]
def targetScpRequestsToken (forwarded : AuthRequest) : Bool := forwarded.token.isNone

/-- Clause 6.10.12.4.2: the token the consumer, else the source SCP, puts in the request.
When the SCP of the target PLMN may select or reselect the producer (e.g. a target NF Set
ID, a routing binding or a discovery header with the NF Set ID), only a token valid for
any instance of the NF type and set is included. -/
@[req "REQ-29500-6.10.12.4.2-001" "REQ-29500-6.10.12.4.2-002"]
def interPlmnToken (mayReselect : Bool) (own source : Option CachedToken)
    (nfType set : String) : Option CachedToken :=
  let chosen := own.orElse fun _ => source
  if mayReselect then chosen.filter (tokenUsableForReselection · nfType set) else chosen

theorem interPlmnToken_usable (o s : Option CachedToken) (t st : String) (k : CachedToken)
    (h : interPlmnToken true o s t st = some k) : tokenUsableForReselection k t st = true := by
  simp only [interPlmnToken, ↓reduceIte, Option.filter_eq_some_iff] at h
  exact h.2

end FiveGLean.TS29500
