/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.OpenApi
import FiveGLean.TS29501.Uri

/-!
# TS 29.501: list items of the URI structure and of the OpenAPI conventions

The items of clause 4.4.1 (the parts of a resource URI), clauses 5.3.9 and 5.3.10
(array attributes) and clause 5.3.16 (the OAuth 2.0 security scheme).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## The parts of `apiRoot` (clause 4.4.1) -/

/-- After the scheme come the fixed string "://", the authority and the optional
prefix, which starts with "/" when it is present. -/
@[req "REQ-29501-4.4.1-008" "REQ-29501-4.4.1-009" "REQ-29501-4.4.1-010"]
theorem apiRoot_parts (u : ApiUri) :
    apiRoot u = u.scheme.text ++ "://" ++ authority u ++ slashJoin u.prefixSegs ∧
      (u.prefixSegs = [] → slashJoin u.prefixSegs = "") := by
  refine ⟨rfl, fun h => ?_⟩
  simp [h, slashJoin]

/-! ## Array attributes (clauses 5.3.9 and 5.3.10) -/

/-- An array of a simple type: `type: array` with an `items` entry that uses the
type as value, and the optional description. -/
@[req "REQ-29501-5.3.9-007" "REQ-29501-5.3.9-008" "REQ-29501-5.3.9-009"]
theorem notationSchema_array_structured (n : String) (lo hi : Option Nat)
    (descr : Option String) (h : isOpenApiSimple n = true) :
    notationSchema (.array n) lo hi descr =
      some (.array (.simple n none) lo hi descr) := by
  simp [notationSchema, typeSchema, h]

/-- The same for the alternatives of clause 5.3.10. -/
@[req "REQ-29501-5.3.10-003" "REQ-29501-5.3.10-004" "REQ-29501-5.3.10-005"]
theorem notationSchema_array_alternative (n : String) (lo hi : Option Nat)
    (h : isOpenApiSimple n = true) :
    notationSchema (.array n) lo hi none = some (.array (.simple n none) lo hi none) :=
  notationSchema_array_structured n lo hi none h

/-! ## The OAuth 2.0 security scheme (clause 5.3.16) -/

/-- The security scheme of an API file. -/
structure OAuthScheme where
  type : String
  tokenUrl : String
  scopes : List String
  deriving Repr, DecidableEq

/-- The scheme of an API: type `oauth2`, the Access Token Request URL of the NRF,
and every scope of the API, the API name first. -/
@[req "REQ-29501-5.3.16-016" "REQ-29501-5.3.16-017" "REQ-29501-5.3.16-018"]
def oauthScheme (nrfApiRoot apiName : String) (operationScopes : List String) : OAuthScheme :=
  { type := "oauth2"
    tokenUrl := nrfApiRoot ++ "/oauth2/token"
    scopes := apiName :: operationScopes }

theorem oauthScheme_api_scope (r a : String) (s : List String) :
    a ∈ (oauthScheme r a s).scopes := by simp [oauthScheme]

/-- The requirement of an operation that needs further scopes lists the API name
and each of them. -/
def operationScopes (apiName : String) (extra : List String) : List String := apiName :: extra

/-- One further scope, or two. -/
@[req "REQ-29501-5.3.16-014" "REQ-29501-5.3.16-015"]
theorem operationScopes_one_or_two (api s t : String) :
    operationScopes api [s] = [api, s] ∧ operationScopes api [s, t] = [api, s, t] := ⟨rfl, rfl⟩

end FiveGLean.TS29501
