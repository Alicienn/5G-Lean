/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Provisioning
import FiveGLean.Crypto.Sha512

/-!
# TS 26.512 clause 7.6.4: distribution of hosted content

Caching directives (7.6.4.2), purging (7.6.4.3), content processing (7.6.4.4), URL signing with
an executable SHA-512 token (7.6.4.5), geofencing (7.6.4.6), service chaining (7.6.4.7) and
affinity groups (7.6.4.8).

A signed URL produced by `sign` is accepted by `validate` while it has not expired
(`signed_url_accepted`). The decimal reading of `token_expiry` is an input of the theorem
(`h : (toString expiry).toNat? = some expiry`), and URL pattern matching is an oracle.
-/

namespace FiveGLean.TS26512

/-! ## Content caching (clause 7.6.4.2) -/

/-- A caching directive. -/
@[req "REQ-26512-7.6.4.2-006"]
structure CacheDirective where
  noCache : Bool
  /-- Seconds, meaningful when `noCache` is false. -/
  maxAge : Nat
  deriving DecidableEq, Repr

/-- A caching configuration of a distribution configuration: a URL pattern and its directive. -/
@[req "REQ-26512-7.6.4.2-001"]
structure CachingConfig where
  urlPatternFilter : String
  directive : CacheDirective
  deriving DecidableEq, Repr

/-- Pattern matching of a URL (the regular expression engine). -/
abbrev Matches := String → String → Bool

/-- The first caching configuration whose pattern matches the URL. -/
@[req "REQ-26512-7.6.4.2-002" "REQ-26512-7.6.4.2-003"]
def matchingConfig (m : Matches) (cfgs : List CachingConfig) (url : String) :
    Option CachingConfig :=
  cfgs.find? (fun c => m c.urlPatternFilter url)

/-- The directive that applies: the first matching configuration, else the origin's directive,
else the default for the media resource type (TS 26.510 clause 8.8.3.1). -/
@[req "REQ-26512-7.6.4.2-004" "REQ-26512-7.6.4.2-005"]
def effectiveDirective (m : Matches) (cfgs : List CachingConfig) (url : String)
    (origin : Option CacheDirective) (byType : CacheDirective) : CacheDirective :=
  match matchingConfig m cfgs url with
  | some c => c.directive
  | none => origin.getD byType

theorem matchingConfig_first (m : Matches) (c : CachingConfig) (rest : List CachingConfig)
    (url : String) (h : m c.urlPatternFilter url = true) (origin byType) :
    effectiveDirective m (c :: rest) url origin byType = c.directive := by
  simp [effectiveDirective, matchingConfig, h]

theorem effectiveDirective_origin (m : Matches) (cfgs : List CachingConfig) (url : String)
    (o byType : CacheDirective) (h : ∀ c ∈ cfgs, m c.urlPatternFilter url = false) :
    effectiveDirective m cfgs url (some o) byType = o := by
  have : cfgs.find? (fun c => m c.urlPatternFilter url) = none :=
    List.find?_eq_none.2 (fun c hc => by simp [h c hc])
  simp [effectiveDirective, matchingConfig, this]

/-- Whether the AS may store the resource at all. -/
@[req "REQ-26512-7.6.4.2-007"]
def cacheableByAs (d : CacheDirective) : Bool := !d.noCache

/-- Whether a downstream M4d client may store the resource. -/
def cacheableDownstream (d : CacheDirective) : Bool := !d.noCache

theorem noCache_nowhere (d : CacheDirective) (h : d.noCache = true) :
    cacheableByAs d = false ∧ cacheableDownstream d = false := by
  simp [cacheableByAs, cacheableDownstream, h]

/-- A resource is fresh while `now` is before `t_ingest + maxAge`. -/
@[req "REQ-26512-7.6.4.2-008" "REQ-26512-7.6.4.2-009"]
def fresh (d : CacheDirective) (tIngest now : Nat) : Bool :=
  !d.noCache && now < tIngest + d.maxAge

/-- At `t_ingest + maxAge` the resource is stale and is not served from the cache. -/
theorem stale_at_deadline (d : CacheDirective) (tIngest now : Nat)
    (h : tIngest + d.maxAge ≤ now) : fresh d tIngest now = false := by
  simp [fresh, Nat.not_lt.2 h]

/-- The ingest time on the AS clock: the origin's `Date` corrected by the clock skew
(AS clock minus origin clock). -/
@[req "REQ-26512-7.6.4.2-010"]
def ingestTime (originDate : Nat) (skew : Int) : Nat := (originDate + skew).toNat

/-- An origin whose clock is ahead by `s` seconds does not extend the lifetime. -/
theorem ingestTime_compensates (originDate s : Nat) (h : s ≤ originDate) :
    ingestTime originDate (-(s : Int)) = originDate - s := by
  unfold ingestTime
  omega

/-- The headers that signal the lifetime to M4d clients. -/
@[req "REQ-26512-7.6.4.2-011" "REQ-26512-7.6.4.2-012"]
def cacheHeaders (d : CacheDirective) : List (String × String) :=
  if d.noCache then [("Cache-Control", "no-cache, no-store, max-age=0")]
  else [("Cache-Control", "max-age=" ++ toString d.maxAge)]

/-- Origin header fields are not forwarded unless `originCacheHeaders` is true. -/
@[req "REQ-26512-7.6.4.2-013"]
def forwardedHeaders (originCacheHeaders : Bool) (origin : List (String × String)) :
    List (String × String) :=
  if originCacheHeaders then origin else []

/-! ## Cache purging and content processing (clauses 7.6.4.3 and 7.6.4.4) -/

/-- The M1 operation with which the Application Provider invalidates cached resources. -/
@[req "REQ-26512-7.6.4.3-001"]
def purgeClause : String := "5.2.8.6"

/-- The AF turns the invalidation into a purge of the configuration at M3, which removes matching
resources of every distribution configuration. -/
@[req "REQ-26512-7.6.4.3-002"]
def purgeRequest (configuration pattern : String) : M3.Op :=
  .purge (.hosting, configuration) [("pattern", pattern)]

theorem purgeRequest_clears (rx : M3.Regex) (s : M3.State) (k pattern : String)
    (p : String → Bool) (h : s.has (.hosting, k) = true) (hp : rx pattern = some p)
    (c : M3.Key × String) (hc : c ∈ (M3.step rx s (purgeRequest k pattern)).1.cache)
    (hk : c.1 = (.hosting, k)) : p c.2 = false := by
  simp only [purgeRequest, M3.step, h, M3.purgePattern, hp] at hc
  by_cases he : (s.matching (.hosting, k) p).isEmpty = true
  · simp [he] at hc
    have hm : s.matching (.hosting, k) p = [] := by simpa using he
    have := List.filter_eq_nil_iff.1 hm c hc
    simpa [hk] using this
  · simp [he] at hc
    exact Bool.eq_false_iff.2 (fun hpc => by
      have := hc.2
      simp [hk, hpc] at this)

/-- Processing tasks a Content Preparation Template may specify. -/
@[req "REQ-26512-7.6.4.4-001"]
inductive ProcessingTask where
  | repackage | encrypt | abrTranscode | multiSourceCoding | other (name : String)
  deriving DecidableEq, Repr

/-- The tasks of a distribution configuration are those of the template it references. -/
@[req "REQ-26512-7.6.4.4-002"]
def tasksOf (templates : List (String × List ProcessingTask)) (m : MediaConfig) :
    List ProcessingTask :=
  match m.preparation with
  | some t => (templates.lookup t).getD []
  | none => []

theorem no_template_no_tasks (templates : List (String × List ProcessingTask)) (m : MediaConfig)
    (h : m.preparation = none) : tasksOf templates m = [] := by
  simp [tasksOf, h]

/-! ## URL signing (clause 7.6.4.5) -/

def base64urlAlphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

def base64urlChar (n : Nat) : Char := base64urlAlphabet.getD (n % 64) 'A'

/-- BASE64URL without padding (RFC 4648 section 5). -/
def base64urlChars : List UInt8 → List Char
  | [] => []
  | [a] => [base64urlChar (a.toNat / 4), base64urlChar (a.toNat % 4 * 16)]
  | [a, b] =>
    [base64urlChar (a.toNat / 4), base64urlChar (a.toNat % 4 * 16 + b.toNat / 16),
      base64urlChar (b.toNat % 16 * 4)]
  | a :: b :: c :: rest =>
    base64urlChar (a.toNat / 4) :: base64urlChar (a.toNat % 4 * 16 + b.toNat / 16) ::
      base64urlChar (b.toNat % 16 * 4 + c.toNat / 64) :: base64urlChar (c.toNat % 64) ::
        base64urlChars rest

#guard String.ofList (base64urlChars "foobar".toUTF8.toList) == "Zm9vYmFy"
#guard String.ofList (base64urlChars [0xfb, 0xff]) == "-_8"

theorem base64urlChar_mem (n : Nat) : base64urlChar n ∈ base64urlAlphabet := by
  have h : ∀ i < 64, base64urlAlphabet.getD i 'A' ∈ base64urlAlphabet := by decide
  exact h _ (Nat.mod_lt _ (by decide))

theorem base64urlChars_mem (l : List UInt8) : ∀ c ∈ base64urlChars l, c ∈ base64urlAlphabet := by
  induction l using base64urlChars.induct with
  | case1 => simp [base64urlChars]
  | case2 a => simp [base64urlChars, base64urlChar_mem]
  | case3 a b => simp [base64urlChars, base64urlChar_mem]
  | case4 a b c rest ih =>
    intro x hx
    simp only [base64urlChars, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact base64urlChar_mem _
    · exact base64urlChar_mem _
    · exact base64urlChar_mem _
    · exact base64urlChar_mem _
    · exact ih x hx

/-- The URL signing properties of a distribution configuration (`urlSignature`). -/
@[req "REQ-26512-7.6.4.5-002" "REQ-26512-7.6.4.5-003" "REQ-26512-7.6.4.5-004"]
structure UrlSignature where
  urlPattern : String
  tokenName : String
  tokenExpiryName : String
  passphraseName : String
  /-- The secret shared by the AS and the origin. -/
  passphrase : String
  useIPAddress : Bool
  ipAddressName : String

/-- A URL as parsed by the AS. -/
structure Url where
  scheme : String
  authority : String
  path : String
  query : List (String × String) := []
  fragment : Option String := none
  deriving Repr

/-- Scheme, authority and path: the query and fragment are excluded. -/
@[req "REQ-26512-7.6.4.5-009"]
def Url.base (u : Url) : String := u.scheme ++ "://" ++ u.authority ++ u.path

theorem base_ignores_query (u : Url) (q : List (String × String)) (f : Option String) :
    { u with query := q, fragment := f }.base = u.base := rfl

/-- The string that is hashed; the address part is present only if `useIPAddress` is set. -/
@[req "REQ-26512-7.6.4.5-001" "REQ-26512-7.6.4.5-007"]
def tokenInput (s : UrlSignature) (url : String) (expiry : String) (uePublicIp : String) : String :=
  url ++ "&" ++ s.tokenExpiryName ++ "=" ++ expiry ++
    (if s.useIPAddress then "&" ++ s.ipAddressName ++ "=" ++ uePublicIp else "") ++
    "&" ++ s.passphraseName ++ "=" ++ s.passphrase

theorem tokenInput_without_ip (s : UrlSignature) (url expiry a b : String)
    (h : s.useIPAddress = false) : tokenInput s url expiry a = tokenInput s url expiry b := by
  simp [tokenInput, h]

/-- The `base64url` encoding of the SHA-512 hash of the token input. -/
@[req "REQ-26512-7.6.4.5-008" "REQ-26512-7.6.4.5-010"]
def signatureToken (input : String) : String :=
  String.ofList (base64urlChars (Crypto.sha512 input.toUTF8.toList))

/-- The signed URL: its query is the expiry time (seconds since the epoch) and the token. -/
@[req "REQ-26512-7.6.4.5-005" "REQ-26512-7.6.4.5-006" "REQ-26512-7.6.4.5-011"]
def sign (s : UrlSignature) (expiry : Nat) (uePublicIp : String) (u : Url) : Url :=
  { u with query := [(s.tokenExpiryName, toString expiry),
      (s.tokenName, signatureToken (tokenInput s u.base (toString expiry) uePublicIp))] }

/-- A token is malformed if it is empty or contains a character outside `base64url`. -/
def wellFormedToken (t : String) : Bool :=
  !t.isEmpty && t.toList.all (fun c => base64urlAlphabet.contains c)

/-- Outcome of the validation of a request. -/
inductive SignDecision where
  | forbidden
  | valid
  deriving DecidableEq, Repr

/-- The validation steps of clause 7.6.4.5, in order. -/
@[req "REQ-26512-7.6.4.5-012" "REQ-26512-7.6.4.5-015" "REQ-26512-7.6.4.5-016"]
def validate (s : UrlSignature) (now : Nat) (uePublicIp : String) (u : Url) : SignDecision :=
  match u.query.lookup s.tokenName with
  | none => .forbidden
  | some t =>
    if !wellFormedToken t then .forbidden
    else match u.query.lookup s.tokenExpiryName with
      | none => .forbidden
      | some e =>
        match e.toNat? with
        | none => .forbidden
        | some n =>
          if n ≤ now then .forbidden
          else if signatureToken (tokenInput s u.base e uePublicIp) == t then .valid
          else .forbidden

@[req "REQ-26512-7.6.4.5-013"]
theorem token_missing_or_malformed (s : UrlSignature) (now : Nat) (ip : String) (u : Url)
    (h : ∀ t, u.query.lookup s.tokenName = some t → wellFormedToken t = false) :
    validate s now ip u = .forbidden := by
  unfold validate
  cases ht : u.query.lookup s.tokenName with
  | none => rfl
  | some t => simp [h t ht]

@[req "REQ-26512-7.6.4.5-014"]
theorem expiry_missing_expired_or_malformed (s : UrlSignature) (now : Nat) (ip : String) (u : Url)
    (h : ∀ e, u.query.lookup s.tokenExpiryName = some e → ∀ n, e.toNat? = some n → n ≤ now) :
    validate s now ip u = .forbidden := by
  unfold validate
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i e he
  split
  · rfl
  rename_i n hn
  simp [h e he n hn]

@[req "REQ-26512-7.6.4.5-017"]
theorem token_mismatch (s : UrlSignature) (now : Nat) (ip : String) (u : Url) (t e : String)
    (ht : u.query.lookup s.tokenName = some t) (he : u.query.lookup s.tokenExpiryName = some e)
    (hne : signatureToken (tokenInput s u.base e ip) ≠ t) : validate s now ip u = .forbidden := by
  unfold validate
  rw [ht]
  simp only [he]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · simp [hne]

/-- A URL signed with the shared secret is accepted while it has not expired, given a hash output
that is non-empty (64 bytes for SHA-512). -/
theorem signed_url_accepted (s : UrlSignature) (now expiry : Nat) (ip : String) (u : Url)
    (hn : s.tokenName ≠ s.tokenExpiryName) (h : (toString expiry).toNat? = some expiry)
    (hx : now < expiry)
    (hne : (signatureToken (tokenInput s u.base (toString expiry) ip)).isEmpty = false) :
    validate s now ip (sign s expiry ip u) = .valid := by
  have hwf : wellFormedToken (signatureToken (tokenInput s u.base (toString expiry) ip))
      = true := by
    simp only [wellFormedToken, hne, Bool.not_false, Bool.true_and, List.all_eq_true]
    intro c hc
    simp only [signatureToken, String.toList_ofList] at hc
    simpa using base64urlChars_mem _ c hc
  have hb : (s.tokenName == s.tokenExpiryName) = false := by simpa using hn
  have hl : (sign s expiry ip u).query.lookup s.tokenName
      = some (signatureToken (tokenInput s u.base (toString expiry) ip)) := by
    simp [sign, List.lookup, hb]
  have he : (sign s expiry ip u).query.lookup s.tokenExpiryName = some (toString expiry) := by
    simp [sign]
  have hbase : (sign s expiry ip u).base = u.base := rfl
  unfold validate
  rw [hl]
  simp only [hwf, he, h, hbase, Nat.not_le.2 hx]
  simp

/-- The response to a request on a signed resource. -/
inductive SignedResponse where
  | forbidden403 | ok200 | notFound404 | unavailable503
  deriving DecidableEq, Repr

/-- A valid token leads to the resource, or to an error about the resource itself. -/
@[req "REQ-26512-7.6.4.5-018"]
def serveSigned (d : SignDecision) (present reachable : Bool) : SignedResponse :=
  match d with
  | .forbidden => .forbidden403
  | .valid => if !reachable then .unavailable503 else if present then .ok200 else .notFound404

theorem serveSigned_valid (p r : Bool) : serveSigned .valid p r ≠ .forbidden403 := by
  cases p <;> cases r <;> decide

/-! ## Geofencing (clause 7.6.4.6) -/

/-- Restriction of distribution to geographical zones. -/
structure GeoFencing where
  locatorType : String
  locators : List String

/-- Without geofencing the content is open; with it only UEs in a listed zone get it. -/
@[req "REQ-26512-7.6.4.6-001"]
def geoAllowed (within : String → Bool) (g : Option GeoFencing) : Bool :=
  match g with
  | none => true
  | some f => f.locators.any within

theorem geoAllowed_outside (within : String → Bool) (f : GeoFencing)
    (h : ∀ l ∈ f.locators, within l = false) : geoAllowed within (some f) = false := by
  simp only [geoAllowed, List.any_eq_false]
  intro l hl
  simp [h l hl]

/-- The locator type is one of table B.1-1 of TS 26.510 and every locator has its format. -/
@[req "REQ-26512-7.6.4.6-002"]
def validGeoFencing (types : List (String × (String → Bool))) (g : GeoFencing) : Bool :=
  match types.lookup g.locatorType with
  | some format => g.locators.all format
  | none => false

/-! ## Service chaining (clause 7.6.4.7) -/

/-- The ingest and distribution base URLs of a content hosting configuration. -/
structure ChainConfig where
  ingestBaseURL : String
  distributionBaseURLs : List String

/-- A chain: at least one configuration ingests from the Application Provider at M2d; every other
one ingests at M10d from the distribution base URL of a configuration already in the chain. -/
@[req "REQ-26512-7.6.4.7-001"]
def validChain (providerOrigin : String → Bool) : List ChainConfig → Bool
  | [] => false
  | first :: rest =>
    providerOrigin first.ingestBaseURL && go providerOrigin [first] rest
where
  go (providerOrigin : String → Bool) (done : List ChainConfig) : List ChainConfig → Bool
    | [] => true
    | c :: cs =>
      (providerOrigin c.ingestBaseURL ||
          done.any (fun p => p.distributionBaseURLs.contains c.ingestBaseURL)) &&
        go providerOrigin (done ++ [c]) cs

@[req "REQ-26512-7.6.4.7-002"]
theorem chain_has_origin (o : String → Bool) (l : List ChainConfig) (h : validChain o l = true) :
    ∃ c ∈ l, o c.ingestBaseURL = true := by
  cases l with
  | nil => simp [validChain] at h
  | cons a l =>
    simp [validChain] at h
    exact ⟨a, List.mem_cons_self, h.1⟩

/-- Each additional configuration ingests from the provider or from an upstream distribution. -/
@[req "REQ-26512-7.6.4.7-003"]
theorem chain_upstream (o : String → Bool) (done l : List ChainConfig)
    (h : validChain.go o done l = true) : ∀ c ∈ l, o c.ingestBaseURL = true ∨
      ∃ p ∈ done ++ l, c.ingestBaseURL ∈ p.distributionBaseURLs := by
  induction l generalizing done with
  | nil => simp
  | cons a l ih =>
    simp only [validChain.go, Bool.and_eq_true] at h
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · have h1 := h.1
      simp only [Bool.or_eq_true, List.any_eq_true] at h1
      rcases h1 with h1 | ⟨p, hp, hm⟩
      · exact Or.inl h1
      · exact Or.inr ⟨p, List.mem_append_left _ hp, by simpa using hm⟩
    · rcases ih _ h.2 c hc with h' | ⟨p, hp, hm⟩
      · exact Or.inl h'
      · exact Or.inr ⟨p, by simpa using hp, hm⟩

/-! ## Service location deployment (clause 7.6.4.8) -/

/-- Whether the service locations of two distribution configurations of one Content Hosting
Configuration should be deployed apart: their affinity groups differ. -/
@[req "REQ-26512-7.6.4.8-004" "REQ-26512-7.6.4.8-001"]
def shouldSeparate (a b : MediaConfig) : Bool := a.affinityGroup != b.affinityGroup

/-- Affinity groups only constrain configurations of the same Content Hosting Configuration;
across configurations the AF decides. -/
@[req "REQ-26512-7.6.4.8-002" "REQ-26512-7.6.4.8-003"]
def mayColocate (sameConfiguration afChoice : Bool) (a b : MediaConfig) : Bool :=
  if sameConfiguration then !shouldSeparate a b else afChoice

theorem colocate_same_group (a b : MediaConfig) (h : a.affinityGroup = b.affinityGroup)
    (x : Bool) : mayColocate true x a b = true := by
  simp [mayColocate, shouldSeparate, h]

theorem colocate_across (a b : MediaConfig) (x : Bool) : mayColocate false x a b = x := rfl

end FiveGLean.TS26512
