/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Generic

/-!
# TS 29.500: HTTP/2 usage and standard headers (clauses 5.2.1, 5.2.2)

Computable model of the HTTP/2 protocol requirements and mandatory-to-support
standard headers on the 5GC Service-Based Interface (SBI):

* HTTP protocol version (`HttpVersion`, RFC 9113 HTTP/2 requirement in 5.2.1);
* HTTP methods (`HttpMethod`) and SBI media types (`MediaType`);
* Mandatory request standard headers (Table 5.2.2.2-1, 12 headers) and
  mandatory response standard headers (Table 5.2.2.2-2, 14 headers);
* Cache-Control directives mandated in Table 5.2.2.2-2;
* Simple HTTP/2 message records (`HttpRequest`, `HttpResponse`) and context
  types (`RequestContext`, `ResponseContext`);
* Computable checkers (`checkHeaderCaps`, `checkRequest`, `checkRequestWarnings`,
  `checkResponse`, `checkResponseWarnings`, `checkScpForwardedRequest`) that
  report violations of the normative "shall" and "should" rules;
* Decidable consistency proofs on the header tables and directive list.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-! ## Protocol version, HTTP methods, and media types -/

/-- HTTP protocol version observed on an SBI interface. -/
inductive HttpVersion where
  | http10
  | http11
  | http2
  | http3
  | other (name : String)
  deriving DecidableEq, Repr

/-- Whether the protocol version satisfies the SBI HTTP/2 requirement (RFC 9113). -/
@[req "REQ-29500-5.2.1-001"]
def HttpVersion.isHttp2 : HttpVersion → Bool
  | .http2 => true
  | _ => false

/-- HTTP methods used on the 5GC SBI (Table 5.2.7.1-1). -/
inductive HttpMethod where
  | delete
  | get
  | patch
  | post
  | put
  | options
  deriving DecidableEq, Repr

/-- All six HTTP methods listed in Table 5.2.7.1-1. -/
def allHttpMethods : List HttpMethod :=
  [.delete, .get, .patch, .post, .put, .options]

/-- Canonical uppercase token for an HTTP method. -/
def HttpMethod.toString : HttpMethod → String
  | .delete => "DELETE"
  | .get => "GET"
  | .patch => "PATCH"
  | .post => "POST"
  | .put => "PUT"
  | .options => "OPTIONS"

/-- Media types commonly used on the 5GC SBI. -/
inductive MediaType where
  | json
  | problemJson
  | mergePatchJson
  | jsonPatchJson
  | multipartRelated
  | other (value : String)
  deriving DecidableEq, Repr

/-- Wire string of a media type. -/
def MediaType.toString : MediaType → String
  | .json => "application/json"
  | .problemJson => "application/problem+json"
  | .mergePatchJson => "application/merge-patch+json"
  | .jsonPatchJson => "application/json-patch+json"
  | .multipartRelated => "multipart/related"
  | .other v => v

/-- Whether a media type is one of the two PATCH document media types. -/
def MediaType.isPatchDocument : MediaType → Bool
  | .mergePatchJson => true
  | .jsonPatchJson => true
  | _ => false

/-- Mandatory response Cache-Control directives (Table 5.2.2.2-2). -/
inductive CacheDirective where
  | noCache
  | noStore
  | maxAge
  | mustRevalidate
  deriving DecidableEq, Repr

/-- Wire token for a mandatory Cache-Control directive. -/
def CacheDirective.toString : CacheDirective → String
  | .noCache => "no-cache"
  | .noStore => "no-store"
  | .maxAge => "max-age"
  | .mustRevalidate => "must-revalidate"

/-- All four Cache-Control directives required to be supported. -/
def mandatoryCacheDirectives : List CacheDirective :=
  [.noCache, .noStore, .maxAge, .mustRevalidate]

/-! ## Mandatory standard headers (Tables 5.2.2.2-1 and 5.2.2.2-2) -/

/-- HTTP request standard headers required to be supported on SBI (Table 5.2.2.2-1). -/
inductive ReqHeaderName where
  | accept
  | acceptEncoding
  | contentLength
  | contentType
  | contentEncoding
  | userAgent
  | cacheControl
  | ifModifiedSince
  | ifNoneMatch
  | ifMatch
  | via
  | authorization
  deriving DecidableEq, Repr

/-- Canonical field name of a request standard header (lowercase per HTTP/2). -/
def ReqHeaderName.toLower : ReqHeaderName → String
  | .accept => "accept"
  | .acceptEncoding => "accept-encoding"
  | .contentLength => "content-length"
  | .contentType => "content-type"
  | .contentEncoding => "content-encoding"
  | .userAgent => "user-agent"
  | .cacheControl => "cache-control"
  | .ifModifiedSince => "if-modified-since"
  | .ifNoneMatch => "if-none-match"
  | .ifMatch => "if-match"
  | .via => "via"
  | .authorization => "authorization"

/-- All 12 mandatory-to-support HTTP request standard headers (Table 5.2.2.2-1). -/
def mandatoryReqHeaders : List ReqHeaderName :=
  [.accept, .acceptEncoding, .contentLength, .contentType, .contentEncoding,
   .userAgent, .cacheControl, .ifModifiedSince, .ifNoneMatch, .ifMatch,
   .via, .authorization]

/-- HTTP response standard headers required to be supported on SBI (Table 5.2.2.2-2). -/
inductive RespHeaderName where
  | contentLength
  | contentType
  | location
  | retryAfter
  | contentEncoding
  | cacheControl
  | age
  | lastModified
  | eTag
  | via
  | allow
  | wwwAuthenticate
  | acceptEncoding
  | server
  deriving DecidableEq, Repr

/-- Canonical field name of a response standard header (lowercase per HTTP/2). -/
def RespHeaderName.toLower : RespHeaderName → String
  | .contentLength => "content-length"
  | .contentType => "content-type"
  | .location => "location"
  | .retryAfter => "retry-after"
  | .contentEncoding => "content-encoding"
  | .cacheControl => "cache-control"
  | .age => "age"
  | .lastModified => "last-modified"
  | .eTag => "etag"
  | .via => "via"
  | .allow => "allow"
  | .wwwAuthenticate => "www-authenticate"
  | .acceptEncoding => "accept-encoding"
  | .server => "server"

/-- All 14 mandatory-to-support HTTP response standard headers (Table 5.2.2.2-2). -/
def mandatoryRespHeaders : List RespHeaderName :=
  [.contentLength, .contentType, .location, .retryAfter, .contentEncoding,
   .cacheControl, .age, .lastModified, .eTag, .via,
   .allow, .wwwAuthenticate, .acceptEncoding, .server]

/-- General HTTP header field carried in a request or response.
`other` permits additional IETF RFC or 3GPP custom headers (clause 5.2.2.1). -/
structure HttpHeader where
  /-- Header field name (matched case-insensitively). -/
  name : String
  /-- Header field value. -/
  value : String
  deriving DecidableEq, Repr

/-- Whether a standard request header carries content-encoding negotiation or metadata
(`Accept-Encoding` or `Content-Encoding`, e.g. `gzip`). -/
def isReqEncodingHeader : ReqHeaderName → Bool
  | .acceptEncoding => true
  | .contentEncoding => true
  | _ => false

/-- Whether a standard response header carries applied content-encoding metadata
(`Content-Encoding`, e.g. `gzip`). -/
def isRespEncodingHeader : RespHeaderName → Bool
  | .contentEncoding => true
  | _ => false

/-- Whether a request header carries HTTP cache-control directives accepted by the client. -/
def isReqCacheControlHeader : ReqHeaderName → Bool
  | .cacheControl => true
  | _ => false

/-- Whether a response header carries HTTP cache-control directives. -/
def isRespCacheControlHeader : RespHeaderName → Bool
  | .cacheControl => true
  | _ => false

/-- Whether a response header refers to a specific resource URI (`Location`). -/
def isRespLocationHeader : RespHeaderName → Bool
  | .location => true
  | _ => false

/-- Whether a response header signals follow-up wait time (`Retry-After`). -/
def isRespRetryAfterHeader : RespHeaderName → Bool
  | .retryAfter => true
  | _ => false

/-- Whether a response header indicates a cached proxy response (`Age`). -/
def isRespAgeHeader : RespHeaderName → Bool
  | .age => true
  | _ => false

/-- Whether a response header lists methods supported by the target resource (`Allow`). -/
def isRespAllowHeader : RespHeaderName → Bool
  | .allow => true
  | _ => false

/-- Convert an ASCII uppercase character to lowercase (pure, kernel-reducible). -/
private def asciiLowerCharHttp (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Split a character list on a single delimiter character (pure, kernel-reducible). -/
private def splitCharsOnHttp (delim : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == delim then [] :: splitCharsOnHttp delim cs
    else match splitCharsOnHttp delim cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

/-- Drop leading and trailing ASCII whitespace using pure `List Char` recursion
(kernel-reducible for proofs). -/
def trimWhitespace (s : String) : String :=
  let isWs (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n'
  String.ofList ((s.toList.dropWhile isWs).reverse.dropWhile isWs |>.reverse)

/-- Parse a `Cache-Control` directive token (stripping optional `=<value>`). -/
@[req "REQ-29500-5.2.2.2-022"]
def parseCacheDirective (raw : String) : Option CacheDirective :=
  let isWs (c : Char) := c == ' ' || c == '\t' || c == '\r' || c == '\n'
  let trim (cs : List Char) := (cs.dropWhile isWs).reverse.dropWhile isWs |>.reverse
  let name :=
    match splitCharsOnHttp '=' (trim raw.toList) with
    | d :: _ => (trim d).map asciiLowerCharHttp
    | [] => []
  match name with
  | ['n', 'o', '-', 'c', 'a', 'c', 'h', 'e'] => some .noCache
  | ['n', 'o', '-', 's', 't', 'o', 'r', 'e'] => some .noStore
  | ['m', 'a', 'x', '-', 'a', 'g', 'e'] => some .maxAge
  | ['m', 'u', 's', 't', '-', 'r', 'e', 'v', 'a', 'l', 'i', 'd', 'a', 't', 'e'] => some .mustRevalidate
  | _ => none

/-- Extract the recognized mandatory `Cache-Control` directives from a header value. -/
@[req "REQ-29500-5.2.2.2-022"]
def extractCacheDirectives (headerValue : String) : List CacheDirective :=
  (headerValue.splitOn ",").filterMap parseCacheDirective

/-- Reported HTTP/2 and header support capabilities of an NF, SCP, or SEPP. -/
structure HeaderCaps where
  /-- HTTP protocol version supported on SBI. -/
  version : HttpVersion := .http2
  /-- Request standard headers supported. -/
  supportedReqHeaders : List ReqHeaderName := mandatoryReqHeaders
  /-- Response standard headers supported. -/
  supportedRespHeaders : List RespHeaderName := mandatoryRespHeaders
  /-- Cache-Control directives supported in responses. -/
  supportedCacheDirectives : List CacheDirective := mandatoryCacheDirectives
  deriving DecidableEq, Repr

/-! ## Header value formatting helpers -/

/-- Whether a string is a non-empty base-10 unsigned integer (e.g. Content-Length). -/
def isDecimalNat (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

/-- Split a header value on the first `'-'` character, returning `(prefix, rest)`. -/
def splitFirstDash (s : String) : Option (String × String) :=
  match s.splitOn "-" with
  | [] => none
  | [_] => none
  | p :: rest => some (p, String.intercalate "-" rest)

/-- Uppercase prefix check for `User-Agent` (Table 5.2.2.2-1):
either the exact token or `<token>-<info>` where `<token>` is `"SCP"` for a request originated
by an SCP (`mustBeScp`) and an NF type of `allowedNfTypes` otherwise (case-insensitive). -/
@[req "REQ-29500-5.2.2.2-004" "REQ-29500-5.2.2.2-008"]
def hasValidUserAgentPattern (value : String) (allowedNfTypes : List String)
    (mustBeScp : Bool := false) : Bool :=
  let v := value.trimAscii.toString
  if v.isEmpty then false
  else
    let prefixTok :=
      match splitFirstDash v with
      | some (p, _) => p.toUpper
      | none => v.toUpper
    if mustBeScp then prefixTok == "SCP"
    else allowedNfTypes.any (fun t => t.toUpper == prefixTok)

/-- Parse an ASCII hexadecimal digit (case-insensitive) into `0..15`. -/
def hexValOfChar (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Whether a character is an ASCII hexadecimal digit (`0-9`, `A-F`, `a-f`). -/
def isAsciiHexDig (c : Char) : Bool :=
  (hexValOfChar c).isSome

/-- Whether a string is a valid UUID (8-4-4-4-12 hex digits, used for NF Instance IDs
and RFC 9562 idempotency keys). -/
def isValidUuid (s : String) : Bool :=
  match s.splitOn "-" with
  | [g1, g2, g3, g4, g5] =>
    g1.length == 8 && g1.all isAsciiHexDig &&
    g2.length == 4 && g2.all isAsciiHexDig &&
    g3.length == 4 && g3.all isAsciiHexDig &&
    g4.length == 4 && g4.all isAsciiHexDig &&
    g5.length == 12 && g5.all isAsciiHexDig
  | _ => false

/-- Check the `Via` header format recommended for SCP and SEPP (Table 5.2.2.2-2):
`<protocol> <received-by>` where `<protocol>` is `"HTTP/2.0"` or `"2.0"` and
`<received-by>` is `"SCP-"` or `"SEPP-"` followed by an FQDN. -/
@[req "REQ-29500-5.2.2.2-014" "REQ-29500-5.2.2.2-029"]
def hasValidViaFormat (value : String) : Bool :=
  let parts := value.trimAscii.toString.splitOn " "
  match parts.filter (fun p => !p.isEmpty) with
  | proto :: receivedBy :: _ =>
    let protoOk := proto == "HTTP/2.0" || proto == "2.0"
    let byOk :=
      match splitFirstDash receivedBy with
      | some (kind, fqdn) =>
        (kind == "SCP" || kind == "SEPP") && FiveGLean.TS29571.isValidFqdn fqdn
      | none => false
    protoOk && byOk
  | _ => false

/-- Whether a `Via` entry has an SCP or SEPP as `<received-by>`. -/
def claimsScpOrSepp (entry : String) : Bool :=
  (entry.trimAscii.toString.splitOn " ").any (fun p =>
    p.startsWith "SCP-" || p.startsWith "SEPP-")

/-- Check the `Server` header format recommended for NF, SCP, and SEPP (Table 5.2.2.2-2):
`"SCP-<FQDN>"`, `"SEPP-<FQDN>"`, or `"<NFType>-<NF Instance ID>"`, the NF Instance ID
being a UUID. -/
@[req "REQ-29500-5.2.2.2-034"]
def hasValidServerFormat (value : String) (allowedNfTypes : List String) : Bool :=
  match splitFirstDash value.trimAscii.toString with
  | some (kind, rest) =>
    let k := kind.toUpper
    if k == "SCP" || k == "SEPP" then FiveGLean.TS29571.isValidFqdn rest
    else allowedNfTypes.any (fun t => t.toUpper == k) && isValidUuid rest
  | none => false

/-! ## Simple HTTP/2 message records -/

/-- Simple model of an HTTP/2 request on SBI. -/
structure HttpRequest where
  /-- HTTP protocol version. -/
  version : HttpVersion := .http2
  /-- HTTP request method (`:method`). -/
  method : HttpMethod
  /-- Request target path (`:path`). -/
  path : String
  /-- Header fields carried in the request (excluding pseudo-headers). -/
  headers : List HttpHeader := []
  /-- Media type of the request representation, if a body is present. -/
  bodyMediaType : Option MediaType := none
  /-- Byte length of the request body (`0` if no body). -/
  bodyLength : Nat := 0
  deriving DecidableEq, Repr

/-- Simple model of an HTTP/2 response on SBI. -/
structure HttpResponse where
  /-- HTTP protocol version. -/
  version : HttpVersion := .http2
  /-- HTTP status code (`:status`). -/
  status : Nat
  /-- Header fields carried in the response (excluding pseudo-headers). -/
  headers : List HttpHeader := []
  /-- Media type of the response representation, if a body is present. -/
  bodyMediaType : Option MediaType := none
  /-- Byte length of the response body (`0` if no body). -/
  bodyLength : Nat := 0
  deriving DecidableEq, Repr

/-- Look up the first header matching `name` (case-insensitive). -/
def lookupHeader (headers : List HttpHeader) (name : String) : Option String :=
  let target := name.toLower
  (headers.find? (fun h => h.name.toLower == target)).map (·.value)

/-- Look up all headers matching `name` (case-insensitive). -/
def lookupHeaders (headers : List HttpHeader) (name : String) : List String :=
  let target := name.toLower
  (headers.filter (fun h => h.name.toLower == target)).map (·.value)

/-- The request field `target` carrying the value of the field `source` of a cached response,
if that response has one. -/
def validatorHeader (cached : HttpResponse) (source target : String) : List HttpHeader :=
  match lookupHeader cached.headers source with
  | some v => [{ name := target, value := v }]
  | none => []

/-- A conditional GET for server revalidation, derived from a cached response: `Last-Modified`
is sent back in `If-Modified-Since` and `ETag` in `If-None-Match`. A request with another method
is left unchanged. -/
@[req "REQ-29500-5.2.2.2-010" "REQ-29500-5.2.2.2-011" "REQ-29500-5.2.2.2-024"
  "REQ-29500-5.2.2.2-025"]
def HttpRequest.conditionalGet (req : HttpRequest) (cached : HttpResponse) : HttpRequest :=
  if req.method == .get then
    { req with headers := req.headers ++
        validatorHeader cached "last-modified" "if-modified-since" ++
        validatorHeader cached "etag" "if-none-match" }
  else req

/-- A conditional POST, PUT, DELETE or PATCH, derived from a cached response: `ETag` is sent
back in `If-Match`. A request with another method is left unchanged. -/
@[req "REQ-29500-5.2.2.2-012" "REQ-29500-5.2.2.2-025"]
def HttpRequest.conditionalModification (req : HttpRequest) (cached : HttpResponse) :
    HttpRequest :=
  if req.method == .post || req.method == .put || req.method == .delete ||
      req.method == .patch then
    { req with headers := req.headers ++ validatorHeader cached "etag" "if-match" }
  else req

/-- Convenience lookup on a request. -/
def HttpRequest.headerValue (req : HttpRequest) (name : String) : Option String :=
  lookupHeader req.headers name

/-- Convenience lookup on a response. -/
def HttpResponse.headerValue (resp : HttpResponse) (name : String) : Option String :=
  lookupHeader resp.headers name

/-- Whether a request contains a header (case-insensitive). -/
def HttpRequest.hasHeader (req : HttpRequest) (name : String) : Bool :=
  (req.headerValue name).isSome

/-- Whether a response contains a header (case-insensitive). -/
def HttpResponse.hasHeader (resp : HttpResponse) (name : String) : Bool :=
  (resp.headerValue name).isSome

/-- Sender/relay role for checking request rules. -/
inductive RequestRole where
  /-- Direct NF-to-NF request. -/
  | directNf
  /-- Indirect request requiring target NF (re-)selection at the SCP. -/
  | indirectSelectionAtScp
  /-- Request relayed by an HTTP proxy, SCP, or SEPP. -/
  | relayedByProxyOrScpSepp
  /-- Request originated by an SCP towards the NRF. -/
  | scpToNrf
  deriving DecidableEq, Repr

/-- The `NFType` values of TS 29.510 Table 6.1.6.3.3-1 (Rel-19). -/
def nfTypeValues : List String :=
  ["NRF", "UDM", "AMF", "SMF", "AUSF", "NEF", "PCF", "SMSF", "NSSF", "UDR", "LMF", "GMLC",
   "5G_EIR", "SEPP", "UPF", "N3IWF", "AF", "UDSF", "BSF", "CHF", "NWDAF", "PCSCF", "CBCF",
   "UCMF", "HSS", "SOR_AF", "SPAF", "MME", "SCSAS", "SCEF", "SCP", "NSSAAF", "ICSCF", "SCSCF",
   "DRA", "IMS_AS", "AANF", "5G_DDNMF", "NSACF", "MFAF", "EASDF", "DCCF", "MB_SMF", "TSCTSF",
   "ADRF", "GBA_BSF", "CEF", "MB_UPF", "NSWOF", "PKMF", "MNPF", "SMS_GMSC", "SMS_IWMSC",
   "MBSF", "MBSTF", "PANF", "IP_SM_GW", "SMS_ROUTER", "DCSF", "MRF", "MRFP", "MF", "SLPKMF",
   "RH", "EIF", "AIOTF", "ADM"]

/-- Context for validating an HTTP/2 request. -/
structure RequestContext where
  /-- Sender or relay role. -/
  role : RequestRole := .directNf
  /-- Whether OAuth 2.0 Client Credentials authorization is used. -/
  oauthClientCredentials : Bool := false
  /-- Whether the request carries a representation body. -/
  hasBody : Bool := false
  /-- Allowed NF type enumerations (from TS 29.510) for `User-Agent` validation. -/
  allowedNfTypes : List String := nfTypeValues
  deriving DecidableEq, Repr

/-- Context for validating an HTTP/2 response. -/
structure ResponseContext where
  /-- Whether the response is relayed by an HTTP proxy. -/
  relayedByHttpProxy : Bool := false
  /-- Whether the response is relayed by an SCP or SEPP. -/
  relayedByScpOrSepp : Bool := false
  /-- Whether the response is originated by an NF, SCP, or SEPP (rather than a third party). -/
  originatedBy3gppEntity : Bool := true
  /-- Whether the response carries a representation body. -/
  hasBody : Bool := false
  /-- Allowed NF type enumerations (from TS 29.510) for `Server` validation. -/
  allowedNfTypes : List String := nfTypeValues
  deriving DecidableEq, Repr

/-! ## Violations and checkers -/

/-- Normative violations detected on HTTP/2 capabilities, requests, or responses. -/
inductive HeaderViolation where
  | notHttp2 (found : HttpVersion)
  | missingReqHeaderSupport (header : ReqHeaderName)
  | missingRespHeaderSupport (header : RespHeaderName)
  | missingCacheDirectiveSupport (directive : CacheDirective)
  | missingUserAgent
  | invalidUserAgentFormat (value : String)
  | userAgentNotForwarded
  | missingVia
  | invalidViaFormat (value : String)
  | missingAuthorization
  | missingContentType
  | invalidContentLength (value : String)
  | missingWwwAuthenticate
  | missingServerOnError
  | invalidServerFormat (value : String)
  | wrongContentType (value : String)
  deriving DecidableEq, Repr

/-- Check that an NF/SCP/SEPP supports HTTP/2, all Table 5.2.2.2-1 request headers,
all Table 5.2.2.2-2 response headers, and the mandatory Cache-Control directives. -/
@[req "REQ-29500-5.2.1-001" "REQ-29500-5.2.2.1-001" "REQ-29500-5.2.2.2-001"
  "REQ-29500-5.2.2.2-022"]
def checkHeaderCaps (caps : HeaderCaps) : List HeaderViolation :=
  (if caps.version.isHttp2 then [] else [.notHttp2 caps.version]) ++
  (mandatoryReqHeaders.filter (fun h => !caps.supportedReqHeaders.contains h)
    |>.map .missingReqHeaderSupport) ++
  (mandatoryRespHeaders.filter (fun h => !caps.supportedRespHeaders.contains h)
    |>.map .missingRespHeaderSupport) ++
  (mandatoryCacheDirectives.filter (fun d => !caps.supportedCacheDirectives.contains d)
    |>.map .missingCacheDirectiveSupport)

/-- Check `User-Agent` presence and SCP identity on an HTTP/2 request. -/
@[req "REQ-29500-5.2.2.2-007"]
def checkRequestUserAgent (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  match ctx.role, req.headerValue "user-agent" with
  | .indirectSelectionAtScp, none => [.missingUserAgent]
  | .scpToNrf, none => [.missingUserAgent]
  | .scpToNrf, some ua =>
    if hasValidUserAgentPattern ua ctx.allowedNfTypes (mustBeScp := true) then []
    else [.invalidUserAgentFormat ua]
  | _, _ => []

/-- Check `Via` header presence when relayed by an HTTP proxy, SCP, or SEPP. -/
@[req "REQ-29500-5.2.2.2-013"]
def checkRequestVia (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  match ctx.role with
  | .relayedByProxyOrScpSepp =>
    if req.hasHeader "via" then [] else [.missingVia]
  | _ => []

/-- Check `Authorization` header presence when OAuth 2.0 Client Credentials is used. -/
@[req "REQ-29500-5.2.2.2-015"]
def checkRequestAuth (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  if ctx.oauthClientCredentials && !req.hasHeader "authorization" then
    [.missingAuthorization]
  else []

/-- Check `Content-Type` presence and `Content-Length` decimal syntax on a request. -/
def checkRequestContent (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  let vContentType :=
    if (ctx.hasBody || req.bodyMediaType.isSome) && !req.hasHeader "content-type" then
      [.missingContentType]
    else []
  let vContentLength :=
    match req.headerValue "content-length" with
    | some cl => if isDecimalNat cl then [] else [.invalidContentLength cl]
    | none => []
  vContentType ++ vContentLength

/-- Check mandatory ("shall") rules on an HTTP/2 request (clauses 5.2.1 and 5.2.2.2). -/
@[req "REQ-29500-5.2.1-001"]
def checkRequest (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  let vProto := if req.version.isHttp2 then [] else [.notHttp2 req.version]
  vProto ++ checkRequestUserAgent ctx req ++ checkRequestVia ctx req ++
  checkRequestAuth ctx req ++ checkRequestContent ctx req

/-- Strength of the obligation to send a header. -/
inductive HeaderObligation where
  | shall
  | should
  deriving DecidableEq, Repr

/-- Clause 5.2.2.2: `User-Agent` is mandatory in indirect communication when the SCP has to
(re-)select the target NF (and from an SCP to the NRF), recommended in every other request. -/
@[req "REQ-29500-5.2.2.2-005"]
def userAgentObligation : RequestRole → HeaderObligation
  | .indirectSelectionAtScp | .scpToNrf => .shall
  | .directNf | .relayedByProxyOrScpSepp => .should

/-- Check recommended ("should") rules on an HTTP/2 request (clause 5.2.2.2). -/
@[req "REQ-29500-5.2.2.2-008"]
def checkRequestWarnings (ctx : RequestContext) (req : HttpRequest) : List HeaderViolation :=
  let wUa :=
    match req.headerValue "user-agent" with
    | none => [.missingUserAgent]
    | some ua =>
      if hasValidUserAgentPattern ua ctx.allowedNfTypes (ctx.role == .scpToNrf) then []
      else [.invalidUserAgentFormat ua]
  let wVia :=
    match ctx.role, req.headerValue "via" with
    | .relayedByProxyOrScpSepp, some _ =>
      -- only the entries naming an SCP or SEPP have the recommended format; other HTTP
      -- proxies may add their own entries
      (((lookupHeaders req.headers "via").flatMap (·.splitOn ",")).filter claimsScpOrSepp).filterMap
        (fun e => if hasValidViaFormat e then none else some (.invalidViaFormat e))
    | _, _ => []
  wUa ++ wVia

/-- Check that an SCP forwarding a request preserves the original NF's `User-Agent`
header and inserts a `Via` header (clause 5.2.2.2). -/
@[req "REQ-29500-5.2.2.2-006" "REQ-29500-5.2.2.2-013"]
def checkScpForwardedRequest (incoming forwarded : HttpRequest) : List HeaderViolation :=
  let vUa :=
    if incoming.headerValue "user-agent" == forwarded.headerValue "user-agent" then []
    else [.userAgentNotForwarded]
  -- the SCP adds its own entry to the ones it received
  let entries (r : HttpRequest) := ((lookupHeaders r.headers "via").flatMap (·.splitOn ",")).length
  let vVia :=
    if entries incoming < entries forwarded then [] else [.missingVia]
  vUa ++ vVia

/-- Whether a `Content-Type` value indicates the media type `m`: type and subtype are compared
without regard to case, parameters are ignored. -/
def indicatesMediaType (value : String) (m : MediaType) : Bool :=
  (trimWhitespace ((value.splitOn ";").headD "")).toLower == m.toString.toLower

/-- Check that `Content-Type` is present and indicates the media type of the representation, and
the decimal syntax of `Content-Length`, on a response. -/
@[req "REQ-29500-5.2.2.2-016" "REQ-29500-5.2.2.2-017"]
def checkResponseContent (ctx : ResponseContext) (resp : HttpResponse) : List HeaderViolation :=
  let vContentType :=
    match resp.headerValue "content-type" with
    | none =>
      if ctx.hasBody || resp.bodyMediaType.isSome then [.missingContentType] else []
    | some v =>
      match resp.bodyMediaType with
      | some m => if indicatesMediaType v m then [] else [.wrongContentType v]
      | none => []
  let vContentLength :=
    match resp.headerValue "content-length" with
    | some cl => if isDecimalNat cl then [] else [.invalidContentLength cl]
    | none => []
  vContentType ++ vContentLength

/-- Check `Via` header presence on responses relayed by proxies, SCPs, or SEPPs. -/
@[req "REQ-29500-5.2.2.2-026" "REQ-29500-5.2.2.2-027" "REQ-29500-5.2.2.2-028"]
def checkResponseVia (ctx : ResponseContext) (resp : HttpResponse) : List HeaderViolation :=
  let isError := resp.status >= 400 && resp.status < 600
  if (ctx.relayedByHttpProxy || (ctx.relayedByScpOrSepp && isError)) && !resp.hasHeader "via" then
    [.missingVia]
  else []

/-- Check `WWW-Authenticate` header presence on 401 Unauthorized responses. -/
@[req "REQ-29500-5.2.2.2-031"]
def checkResponseWwwAuth (resp : HttpResponse) : List HeaderViolation :=
  if resp.status == 401 && !resp.hasHeader "www-authenticate" then
    [.missingWwwAuthenticate]
  else []

/-- Check mandatory ("shall") rules on an HTTP/2 response (clauses 5.2.1 and 5.2.2.2). -/
@[req "REQ-29500-5.2.1-001"]
def checkResponse (ctx : ResponseContext) (resp : HttpResponse) : List HeaderViolation :=
  let vProto := if resp.version.isHttp2 then [] else [.notHttp2 resp.version]
  vProto ++ checkResponseContent ctx resp ++ checkResponseVia ctx resp ++
  checkResponseWwwAuth resp

/-- Check recommended ("should") rules on an HTTP/2 response (clause 5.2.2.2). -/
@[req "REQ-29500-5.2.2.2-029" "REQ-29500-5.2.2.2-032" "REQ-29500-5.2.2.2-033"
  "REQ-29500-5.2.2.2-034"]
def checkResponseWarnings (ctx : ResponseContext) (resp : HttpResponse) : List HeaderViolation :=
  let isError := resp.status >= 400 && resp.status < 600
  let wVia :=
    if ctx.relayedByScpOrSepp then
      let entries := (lookupHeaders resp.headers "via").flatMap (·.splitOn ",")
      -- on an error response the SCP or SEPP adds an entry, so one entry has to name it
      if isError && !entries.isEmpty && !entries.any claimsScpOrSepp then
        [.invalidViaFormat (",".intercalate entries)]
      else
        -- as for requests, only the entries naming an SCP or SEPP have the recommended format
        (entries.filter claimsScpOrSepp).filterMap
          (fun e => if hasValidViaFormat e then none else some (.invalidViaFormat e))
    else []
  let wServer :=
    if ctx.originatedBy3gppEntity then
      match resp.headerValue "server" with
      | none => if isError then [.missingServerOnError] else []
      | some srv =>
        if hasValidServerFormat srv ctx.allowedNfTypes then []
        else [.invalidServerFormat srv]
    else []
  wVia ++ wServer

/-! ## Consistency proofs -/

/-- No request header appears twice in `mandatoryReqHeaders`. -/
theorem mandatoryReqHeaders_nodup : mandatoryReqHeaders.Nodup := by decide

/-- No response header appears twice in `mandatoryRespHeaders`. -/
theorem mandatoryRespHeaders_nodup : mandatoryRespHeaders.Nodup := by decide

/-- No cache directive appears twice in `mandatoryCacheDirectives`. -/
theorem mandatoryCacheDirectives_nodup : mandatoryCacheDirectives.Nodup := by decide

/-- All canonical request header names are distinct. -/
theorem mandatoryReqHeaders_names_nodup :
    (mandatoryReqHeaders.map ReqHeaderName.toLower).Nodup := by decide

/-- All canonical response header names are distinct. -/
theorem mandatoryRespHeaders_names_nodup :
    (mandatoryRespHeaders.map RespHeaderName.toLower).Nodup := by decide

/-- Table 5.2.2.2-1 lists exactly 12 request headers. -/
theorem mandatoryReqHeaders_length : mandatoryReqHeaders.length = 12 := by decide

/-- Table 5.2.2.2-2 lists exactly 14 response headers. -/
theorem mandatoryRespHeaders_length : mandatoryRespHeaders.length = 14 := by decide

/-- Table 5.2.2.2-2 mandates exactly 4 Cache-Control directives. -/
theorem mandatoryCacheDirectives_length : mandatoryCacheDirectives.length = 4 := by decide

/-- Default `HeaderCaps` satisfies all capability requirements. -/
theorem checkHeaderCaps_default_ok : checkHeaderCaps {} = [] := by decide

/-- Every mandatory `Cache-Control` directive round-trips through `parseCacheDirective`. -/
@[req "REQ-29500-5.2.2.2-022"]
theorem parseCacheDirective_roundtrip :
    ∀ d ∈ mandatoryCacheDirectives, parseCacheDirective d.toString = some d := by decide

/-- Every SCP-relayed non-error response without `Via` produces no `Via` violation. -/
theorem checkResponseVia_scp_ok_optional (resp : HttpResponse) (h : resp.status = 200) :
    checkResponseVia { relayedByScpOrSepp := true } resp = [] := by
  simp [checkResponseVia, h]

/-- Every SCP-relayed error response without `Via` reports `missingVia`. -/
theorem checkResponseVia_scp_error_requires (resp : HttpResponse)
    (hErr : 400 ≤ resp.status ∧ resp.status < 600) (hNoVia : resp.hasHeader "via" = false) :
    HeaderViolation.missingVia ∈ checkResponseVia { relayedByScpOrSepp := true } resp := by
  simp [checkResponseVia, hErr.1, hErr.2, hNoVia]

/-- Every 401 response without `WWW-Authenticate` reports `missingWwwAuthenticate`. -/
theorem checkResponseWwwAuth_401_requires (resp : HttpResponse)
    (h401 : resp.status = 401) (hNo : resp.hasHeader "www-authenticate" = false) :
    checkResponseWwwAuth resp = [.missingWwwAuthenticate] := by
  simp [checkResponseWwwAuth, h401, hNo]

/-- Every OAuth 2.0 Client Credentials request without `Authorization` reports `missingAuthorization`. -/
theorem checkRequestAuth_oauth_requires (ctx : RequestContext) (req : HttpRequest)
    (hOauth : ctx.oauthClientCredentials = true) (hNo : req.hasHeader "authorization" = false) :
    checkRequestAuth ctx req = [.missingAuthorization] := by
  simp [checkRequestAuth, hOauth, hNo]

/-- Forwarding a request with a modified `User-Agent` reports `userAgentNotForwarded`. -/
theorem checkScpForwardedRequest_preserves_userAgent (incoming forwarded : HttpRequest)
    (hDiff : incoming.headerValue "user-agent" ≠ forwarded.headerValue "user-agent") :
    HeaderViolation.userAgentNotForwarded ∈ checkScpForwardedRequest incoming forwarded := by
  have hNeq : (incoming.headerValue "user-agent" == forwarded.headerValue "user-agent") = false := by
    simp [beq_eq_false_iff_ne, hDiff]
  simp [checkScpForwardedRequest, hNeq]

/-- Every HTTP/2 request fails validation if its protocol version is not HTTP/2. -/
theorem checkRequest_non_http2_rejected (ctx : RequestContext) (req : HttpRequest)
    (h : req.version ≠ .http2) :
    HeaderViolation.notHttp2 req.version ∈ checkRequest ctx req := by
  have hFalse : req.version.isHttp2 = false := by
    cases hv : req.version <;> simp [HttpVersion.isHttp2] at h hv ⊢
    all_goals exact (h hv).elim
  simp [checkRequest, hFalse]

/-- Every HTTP/2 response fails validation if its protocol version is not HTTP/2. -/
theorem checkResponse_non_http2_rejected (ctx : ResponseContext) (resp : HttpResponse)
    (h : resp.version ≠ .http2) :
    HeaderViolation.notHttp2 resp.version ∈ checkResponse ctx resp := by
  have hFalse : resp.version.isHttp2 = false := by
    cases hv : resp.version <;> simp [HttpVersion.isHttp2] at h hv ⊢
    all_goals exact (h hv).elim
  simp [checkResponse, hFalse]

end FiveGLean.TS29500
