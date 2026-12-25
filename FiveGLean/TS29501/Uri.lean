/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.ApiVersion

/-!
# TS 29.501: resource, custom operation and callback URIs (clause 4.4)

Computable model of the URI structures of the 5GC SBI APIs:

* the resource URI `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificResourceUriPart>` with
  `apiRoot = scheme "://" authority [prefix]` (4.4.1);
* the custom operation URIs, with and without an associated resource (4.4.2);
* the callback URI `scheme "://" host [":" port] [prefix] "/" callbackUriPart` (4.4.3).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- The URI scheme: `http` or `https`. -/
inductive Scheme where
  | http
  | https
  deriving DecidableEq, Repr

/-- The scheme string. -/
def Scheme.text : Scheme → String
  | .http => "http"
  | .https => "https"

/-- The `apiRoot` and API name and version of an API URI. -/
structure ApiUri where
  /-- Scheme ("http" or "https"). -/
  scheme : Scheme
  /-- Host of the authority: operator specific FQDN (should) or an IP address. -/
  host : String
  /-- Optional port of the authority. -/
  port : Option Nat := none
  /-- Optional deployment-specific string (API prefix), as path segments. -/
  prefixSegs : List String := []
  /-- Name of the API, for example `nsmf-pdusession`. -/
  apiName : String
  /-- MAJOR version of the API. -/
  major : Nat
  deriving DecidableEq, Repr

/-- The authority: host and optional port. -/
def authority (u : ApiUri) : String :=
  match u.port with
  | none => u.host
  | some p => u.host ++ ":" ++ toString p

/-- Join path segments with `/`, each preceded by a slash. -/
def slashJoin (segs : List String) : String := segs.foldl (fun acc s => acc ++ "/" ++ s) ""

/-- `apiRoot`: scheme, `://`, authority and the optional deployment-specific prefix. -/
@[req "REQ-29501-4.4.1-002" "REQ-29501-4.4.1-008"]
def apiRoot (u : ApiUri) : String := u.scheme.text ++ "://" ++ authority u ++ slashJoin u.prefixSegs

/-- The scheme of an `apiRoot` is "http" or "https". -/
@[req "REQ-29501-4.4.1-003"]
theorem apiRoot_scheme (u : ApiUri) :
    (u.scheme.text = "http" ∨ u.scheme.text = "https") ∧
    ∃ rest, apiRoot u = u.scheme.text ++ rest := by
  refine ⟨by cases u.scheme <;> simp [Scheme.text], ?_⟩
  exact ⟨"://" ++ authority u ++ slashJoin u.prefixSegs, by simp [apiRoot, String.append_assoc]⟩

/-- The authority of an `apiRoot` is the host, followed by `:` and the port when there is one. -/
@[req "REQ-29501-4.4.1-009"]
theorem apiRoot_authority (u : ApiUri) :
    (u.port = none →
      apiRoot u = u.scheme.text ++ "://" ++ u.host ++ slashJoin u.prefixSegs) ∧
    (∀ p, u.port = some p →
      apiRoot u = u.scheme.text ++ "://" ++ u.host ++ ":" ++ toString p ++
        slashJoin u.prefixSegs) := by
  refine ⟨fun h => ?_, fun p h => ?_⟩ <;> simp [apiRoot, authority, h, String.append_assoc]

/-- The API URI: `apiRoot`, `apiName` and `apiVersion` (the letter `v` and the MAJOR version). -/
@[req "REQ-29501-4.4.1-006"]
def apiUri (u : ApiUri) : String :=
  apiRoot u ++ "/" ++ u.apiName ++ "/" ++ ("v" ++ toString u.major)

/-- Resource URI: `{apiRoot}/<apiName>/<apiVersion>/<apiSpecificResourceUriPart>`. -/
@[req "REQ-29501-4.4.1-001"]
def resourceUri (u : ApiUri) (resourcePart : List String) : String :=
  apiUri u ++ slashJoin resourcePart

/-- The version segment of the API URI is the one of clause 4.3.1.3. -/
@[req "REQ-29501-4.4.1-006" "REQ-29501-4.3.1.3-001"]
theorem apiUri_version_segment (u : ApiUri) (v : ApiVersion) (h : v.major = u.major) :
    apiUri u = apiRoot u ++ "/" ++ u.apiName ++ "/" ++ uriVersion v := by
  simp [apiUri, uriVersion, h]

/-- Remove one trailing slash from an API URI. -/
@[req "REQ-29501-4.4.1-007"]
def stripTrailingSlash (s : String) : String :=
  let l := s.toList
  if l.getLast? == some '/' then String.ofList l.dropLast else s

/-- Custom operation URI. With a resource: `{apiRoot}/<apiName>/<apiVersion>/<resourcePart>/<custOpName>`;
without: `{apiRoot}/<apiName>/<apiVersion>/<custOpName>`. -/
@[req "REQ-29501-4.4.2-001" "REQ-29501-4.4.2-002"]
def customOpUri (u : ApiUri) (resourcePart : Option (List String)) (custOpName : String) : String :=
  match resourcePart with
  | some r => resourceUri u r ++ "/" ++ custOpName
  | none => apiUri u ++ "/" ++ custOpName

/-- The two custom operation URIs share the API URI prefix. -/
@[req "REQ-29501-4.4.2-001" "REQ-29501-4.4.2-002"]
theorem customOp_prefix (u : ApiUri) (r : List String) (op : String) :
    customOpUri u none op = apiUri u ++ "/" ++ op ∧
    customOpUri u (some r) op = apiUri u ++ slashJoin r ++ "/" ++ op := by
  simp [customOpUri, resourceUri, String.append_assoc]

/-! ## Callback URI (clause 4.4.3) -/

/-- The scheme prefix `http://` or `https://` of a string, when present. Schemes are compared
without case (RFC 3986 clause 3.1). -/
def splitScheme (l : List Char) : Option (Scheme × List Char) :=
  if (l.take 8).map Char.toLower = "https://".toList then some (.https, l.drop 8)
  else if (l.take 7).map Char.toLower = "http://".toList then some (.http, l.drop 7)
  else none

/-- A callback URI is an absolute URI of the form `scheme "://" host [":" port] [prefix] "/" part`,
with an authority and without query, fragment or userinfo. -/
@[req "REQ-29501-4.4.3-001"]
def validCallbackUri (s : String) : Bool :=
  match splitScheme s.toList with
  | none => false
  | some (_, rest) =>
    let auth := rest.takeWhile (· != '/')
    let path := rest.dropWhile (· != '/')
    !auth.isEmpty && !auth.contains '@' && !path.isEmpty &&
    !s.toList.contains '?' && !s.toList.contains '#'

/-- A valid callback URI contains no query or fragment. -/
theorem callback_no_query_fragment_userinfo (s : String) (h : validCallbackUri s = true) :
    s.toList.contains '?' = false ∧ s.toList.contains '#' = false := by
  unfold validCallbackUri at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.2, h.2⟩

/-- A callback URI built from its components: the optional port and the optional prefix. -/
@[req "REQ-29501-4.4.3-002" "REQ-29501-4.4.3-003"]
def callbackUri (scheme : Scheme) (host : String) (port : Option Nat) (prefixSegs : List String)
    (callbackUriPart : String) : String :=
  scheme.text ++ "://" ++ authority { scheme, host, port, apiName := "", major := 0 } ++
    slashJoin prefixSegs ++ "/" ++ callbackUriPart

end FiveGLean.TS29501
