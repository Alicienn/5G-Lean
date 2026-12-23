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

private theorem foldl_slash (segs : List String) (x : String) :
    ∃ t, segs.foldl (fun acc s => acc ++ "/" ++ s) ("/" ++ x) = "/" ++ t := by
  induction segs generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons s rest ih =>
    have e : "/" ++ x ++ "/" ++ s = "/" ++ (x ++ "/" ++ s) := by
      simp [String.append_assoc]
    rw [List.foldl_cons, e]
    exact ih _

/-- The optional deployment-specific string starts with "/" when it is present, and there is
nothing when it is absent. -/
@[req "REQ-29501-4.4.1-010"]
theorem apiPrefix_starts_with_slash (segs : List String) :
    (segs ≠ [] → ∃ t, slashJoin segs = "/" ++ t) ∧ slashJoin [] = "" := by
  refine ⟨fun h => ?_, rfl⟩
  cases segs with
  | nil => exact absurd rfl h
  | cons s rest =>
    have e : "" ++ "/" ++ s = "/" ++ s := by simp
    unfold slashJoin
    rw [List.foldl_cons, e]
    exact foldl_slash rest s

/-! ## Array attributes (clauses 5.3.9 and 5.3.10) -/

/-- An attribute or alternative of a simple type: a type definition with that type, and the
optional description. -/
@[req "REQ-29501-5.3.9-007" "REQ-29501-5.3.9-008" "REQ-29501-5.3.10-003" "REQ-29501-5.3.10-004"]
theorem notationSchema_plain_simple (n : String) (lo hi : Option Nat)
    (descr : Option String) (h : isOpenApiSimple n = true) :
    notationSchema (.plain n) lo hi descr = some (.simple n descr) := by
  simp [notationSchema, typeSchema, h]

/-- An array attribute or alternative: `type: array` whose `items` are the schema of the element
type. -/
@[req "REQ-29501-5.3.9-009" "REQ-29501-5.3.10-005"]
theorem notationSchema_array_structured (n : String) (lo hi : Option Nat)
    (descr : Option String) :
    notationSchema (.array n) lo hi descr =
      some (.array (typeSchema n none) lo hi descr) := rfl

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

end FiveGLean.TS29501
