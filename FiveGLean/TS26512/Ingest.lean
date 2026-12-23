/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Caching

/-!
# TS 26.512 clause 8: content ingest and egest

The HTTP pull, DASH-IF push and low-latency pull protocols of clauses 8.2 to 8.7: the URL
translation between M4 and M2 (prefix replacement, path rewrite rules, handling of origin
redirects), the delivery of partial segments, and the byte range convention of RFC 8673.

URLs are lists of characters, so that the prefix replacement has a proved inverse.
-/

namespace FiveGLean.TS26512

/-! ## CMCD stays on M4 (clause 8.1) -/

/-- A request: headers and query parameters. -/
structure HttpRequest where
  headers : List (String × String) := []
  query : List (String × String) := []
  deriving Repr

/-- The names that carry CMCD information (CTA-5004). -/
def isCmcdName (n : String) : Bool := "CMCD".toList.isPrefixOf n.toList

/-- The request the AS sends to the Application Provider at M2d: without any CMCD information. -/
@[req "REQ-26512-8.1-001"]
def toProvider (r : HttpRequest) : HttpRequest :=
  { headers := r.headers.filter (fun h => !isCmcdName h.1),
    query := r.query.filter (fun q => !isCmcdName q.1) }

theorem toProvider_no_cmcd (r : HttpRequest) (p : String × String)
    (hp : p ∈ (toProvider r).headers ++ (toProvider r).query) : isCmcdName p.1 = false := by
  simp [toProvider, List.mem_append] at hp
  rcases hp with h | h <;> exact h.2

/-! ## Protocols and modes -/

/-- Ingest and egest protocols of clause 8. -/
inductive Transfer where
  | httpPull | dashIfPush | httpLowLatencyPull
  deriving DecidableEq, Repr

/-- The mode property of an ingest or egest configuration. -/
inductive Mode where
  | pull | push
  deriving DecidableEq, Repr

/-- The identifiers of the ingest protocols, including the deprecated DASH-IF value. The
deprecated HTTP pull value of clause 8.2 differs from the current one only by invisible
characters (AMB-2651201), so one identifier covers both. -/
@[req "REQ-26512-8.2-001" "REQ-26512-8.3-001" "REQ-26512-8.4-001"]
def ingestProtocol (uri : String) : Option Transfer :=
  if uri == "urn:3gpp:5gms:content-protocol:http-pull" then some .httpPull
  else if uri == "http://dashif.org/ingest/v1.2/interface-1" ||
      uri == "http://dashif.org/ingest/v1.2/interface-2" ||
      uri == "urn:3gpp:5gms:content-protocol:dash-if-ingest" then some .dashIfPush
  else if uri == "urn:3gpp:5gms:content-protocol:http-ll-pull" then some .httpLowLatencyPull
  else none

/-- The identifiers of the egest protocols. -/
@[req "REQ-26512-8.7-001"]
def egestProtocol (uri : String) : Option Transfer :=
  if uri == "urn:3gpp:5gms:content-protocol:http-pull-egest" then some .httpPull
  else if uri == "http://dashif.org/ingest/v1.2/interface-1" ||
      uri == "http://dashif.org/ingest/v1.2/interface-2" then some .dashIfPush
  else if uri == "urn:3gpp:5gms:content-protocol:http-ll-pull" then some .httpLowLatencyPull
  else none

/-- Low-latency pull follows the provisions of the pull protocol; the mode tells who initiates. -/
@[req "REQ-26512-8.2-003" "REQ-26512-8.3-003" "REQ-26512-8.5-003" "REQ-26512-8.6-003"]
def modeOf : Transfer → Mode
  | .httpPull | .httpLowLatencyPull => .pull
  | .dashIfPush => .push

/-- A push ingest protocol needs media published by the sender; a pull one a request by the
receiver (clause 5.1 applies the same choice to uplink egest). -/
@[req "REQ-26512-8.3-002" "REQ-26512-8.6-001"]
def initiator : Transfer → String
  | .dashIfPush => "sender"
  | .httpPull | .httpLowLatencyPull => "receiver"

/-- HTTP is the transport of the pull protocols, ingest and egest alike. -/
@[req "REQ-26512-8.2-002" "REQ-26512-8.5-001"]
def transport (_t : Transfer) : String := "HTTP"

/-- The ingest base URL points at the provider's origin or at the distribution base URL of
another Content Hosting Configuration; HTTPS is allowed. -/
@[req "REQ-26512-8.2-004"]
def validIngestBase (providerOrigins distributionBases : List String) (base : String) : Bool :=
  providerOrigins.contains base || distributionBases.contains base

/-- Who sets the base URL: the AF for pull ingest and for push ingest, and for pull egest; the
Application Provider for push egest. -/
inductive BaseOwner where
  | af | applicationProvider
  deriving DecidableEq, Repr

@[req "REQ-26512-8.3-004" "REQ-26512-8.5-004" "REQ-26512-8.6-004"]
def baseURLOwner (ingest : Bool) (t : Transfer) : BaseOwner :=
  match ingest, t with
  | false, .dashIfPush => .applicationProvider
  | _, _ => .af

/-! ## Prefix replacement -/

/-- Replaces the prefix `from_` of a URL by `to_`. -/
def replacePrefix (from_ to_ url : List Char) : Option (List Char) :=
  if from_.isPrefixOf url then some (to_ ++ url.drop from_.length) else none

/-- Replacing the prefix and replacing it back gives the original URL. -/
theorem replacePrefix_inverse (a b url r : List Char) (h : replacePrefix a b url = some r) :
    replacePrefix b a r = some url := by
  unfold replacePrefix at h ⊢
  split at h
  · rename_i hp
    obtain rfl := Option.some.inj h
    rw [List.isPrefixOf_iff_prefix] at hp
    obtain ⟨t, rfl⟩ := hp
    simp
  · simp at h

/-- A path rewrite rule. -/
structure RewriteRule where
  requestPathPattern : String
  mappedPath : String
  deriving Repr

/-- Applies a rule to a path: `none` if the pattern does not match (the regular expression
engine). -/
abbrev Substitute := String → String → List Char → Option (List Char)

/-- The first matching rule rewrites the path; later rules are not applied. -/
@[req "REQ-26512-8.2-009" "REQ-26512-8.2-010"]
def rewritePath (sub : Substitute) (rules : List RewriteRule) (path : List Char) : List Char :=
  (rules.findSome? (fun r => sub r.requestPathPattern r.mappedPath path)).getD path

theorem rewritePath_first (sub : Substitute) (r : RewriteRule) (rest : List RewriteRule)
    (path out : List Char) (h : sub r.requestPathPattern r.mappedPath path = some out) :
    rewritePath sub (r :: rest) path = out := by
  simp [rewritePath, h]

theorem rewritePath_none (sub : Substitute) (rules : List RewriteRule) (path : List Char)
    (h : ∀ r ∈ rules, sub r.requestPathPattern r.mappedPath path = none) :
    rewritePath sub rules path = path := by
  have : rules.findSome? (fun r => sub r.requestPathPattern r.mappedPath path) = none :=
    List.findSome?_eq_none_iff.2 h
  simp [rewritePath, this]

/-- A cache miss at M4d: a GET to the origin whose URL is the ingest base URL followed by the
rewritten remainder of the request URL. -/
@[req "REQ-26512-8.2-005" "REQ-26512-8.2-006"]
def originRequest (sub : Substitute) (rules : List RewriteRule)
    (distributionBase ingestBase url : List Char) : Option (String × List Char) :=
  if distributionBase.isPrefixOf url then
    some ("GET", ingestBase ++ rewritePath sub rules (url.drop distributionBase.length))
  else none

/-- Without rewrite rules the request is exactly the prefix replacement. -/
theorem originRequest_prefix (sub : Substitute) (d i url : List Char)
    (h : d.isPrefixOf url = true) :
    originRequest sub [] d i url = some ("GET", i ++ url.drop d.length) := by
  simp [originRequest, h, rewritePath]

/-! ## Redirects from the origin (clause 8.2) -/

/-- Dynamically generated M4d endpoints and the targets they stand for. -/
structure RedirectTable where
  entries : List (Nat × String) := []
  next : Nat := 0
  deriving Repr

/-- On a `3xx` from M2d or M10d the AS answers the player with an equivalent redirect to a new
M4d endpoint. -/
@[req "REQ-26512-8.2-007"]
def relayRedirect (distributionBase : String) (t : RedirectTable) (status : Nat)
    (target : String) : RedirectTable × Nat × String :=
  ({ entries := (t.next, target) :: t.entries, next := t.next + 1 }, status,
    distributionBase ++ "redirect/" ++ toString t.next)

/-- A request to such an endpoint is rewritten to the redirection target. -/
@[req "REQ-26512-8.2-008"]
def resolveRedirect (t : RedirectTable) (endpoint : Nat) : Option String :=
  t.entries.lookup endpoint

theorem resolve_relayed (base : String) (t : RedirectTable) (status : Nat) (target : String) :
    resolveRedirect (relayRedirect base t status target).1 t.next = some target := by
  simp [resolveRedirect, relayRedirect]

theorem relay_keeps_status (base : String) (t : RedirectTable) (status : Nat) (target : String) :
    (relayRedirect base t status target).2.1 = status := rfl

/-! ## Partial segments (clauses 8.4 and 8.7) -/

/-- A CMAF segment being received as a series of HTTP chunks. -/
structure Segment where
  chunks : List (List UInt8)
  complete : Bool
  deriving Repr

/-- What can be served of a segment: in low-latency mode every chunk received so far; otherwise
only the whole segment. -/
@[req "REQ-26512-8.4-002" "REQ-26512-8.4-004"]
def availableChunks (lowLatency : Bool) (s : Segment) : List (List UInt8) :=
  if lowLatency || s.complete then s.chunks else []

theorem low_latency_serves_partial (s : Segment) : availableChunks true s = s.chunks := by
  simp [availableChunks]

theorem store_and_forward_waits (s : Segment) (h : s.complete = false) :
    availableChunks false s = [] := by
  simp [availableChunks, h]

/-- The provider should send each CMAF chunk in one HTTP chunk. -/
@[req "REQ-26512-8.4-003" "REQ-26512-8.4-005"]
def oneCmafChunkPerHttpChunk (httpChunks : List (List Nat)) : Bool :=
  httpChunks.all (fun c => c.length ≤ 1)

/-- A segment of a low-latency egest is a CMAF segment split into one or more CMAF chunks. -/
@[req "REQ-26512-8.7-002" "REQ-26512-8.7-003"]
def validCmafSegment (s : Segment) : Bool := !s.chunks.isEmpty

/-- The `last-pos` value that signals an aggregating response (RFC 8673). -/
def aggregatingLastPos : Nat := 9007199254740991

/-- The byte range of a request for a partially available segment: aggregation is signalled by the
special `last-pos` when the range does not start at zero. -/
@[req "REQ-26512-8.7-004" "REQ-26512-8.7-005" "REQ-26512-8.7-006"]
def byteRange (firstPos : Nat) (wantsAggregate : Bool) (last : Nat) : Nat × Nat :=
  if firstPos ≠ 0 ∧ wantsAggregate then (firstPos, aggregatingLastPos) else (firstPos, last)

theorem byteRange_aggregate (f l : Nat) (h : f ≠ 0) :
    byteRange f true l = (f, 9007199254740991) := by
  simp [byteRange, aggregatingLastPos, h]

/-! ## Egest (clauses 8.5 and 8.6) -/

/-- Contributed media goes through the Content Preparation Templates of the configuration before it
is made available or published. -/
@[req "REQ-26512-8.5-002" "REQ-26512-8.6-002"]
def egestMedia {α : Type} (templates : List (α → α)) (media : α) : α :=
  templates.foldl (fun m f => f m) media

theorem egestMedia_none {α : Type} (m : α) : egestMedia [] m = m := rfl

/-- Without content preparation the AS publishes each resource by replacing the contribution base
URL of its M4u URL with the egest base URL. -/
@[req "REQ-26512-8.5-006" "REQ-26512-8.6-007"]
def egestURL (contributionBase egestBase m4uURL : List Char) : Option (List Char) :=
  replacePrefix contributionBase egestBase m4uURL

/-- The egest entry point is at the egest base URL followed by the relative path. -/
@[req "REQ-26512-8.5-005" "REQ-26512-8.6-005" "REQ-26512-8.6-006"]
def egestEntryPoint (egestBase relativePath : List Char) : List Char := egestBase ++ relativePath

theorem egestURL_of_entryPoint (c e p : List Char) :
    egestURL c e (c ++ p) = some (egestEntryPoint e p) := by
  have h : c.isPrefixOf (c ++ p) = true := by
    rw [List.isPrefixOf_iff_prefix]; exact List.prefix_append _ _
  simp [egestURL, replacePrefix, h, egestEntryPoint]

/-! ## Key exchange (clause 8.8) -/

/-- The key exchange format the AS supports at M2d for encrypted content. -/
@[req "REQ-26512-8.8-001"]
def supportedKeyExchange : List String := ["CPIX"]

theorem cpix_supported : "CPIX" ∈ supportedKeyExchange := List.mem_cons_self

end FiveGLean.TS26512
