/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.ErrorsMulti

/-!
# TS 29.501: content of an API specification and OAuth 2.0 scopes (clauses 4.1 and 4.10)

* `ApiSpecContent`: what a 5GC SBI API specification includes for each service (4.1);
* the authorization scopes of an API: the service-level scope and optional resource/operation-level
  scopes, and the access they grant (4.10).
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- The information that each service of a 5GC SBI API specification includes. -/
structure ApiSpecContent where
  /-- Purpose of the API. -/
  purpose : Bool
  /-- URIs of resources. -/
  resourceUris : Bool
  /-- Supported HTTP methods per resource. -/
  methods : Bool
  /-- Supported representations. -/
  representations : Bool
  /-- Request body schemas, where applicable. -/
  requestSchemas : Bool
  /-- Response body schemas, where applicable. -/
  responseSchemas : Bool
  /-- Supported response status codes. -/
  statusCodes : Bool
  /-- Relation types, when HATEOAS is implemented. -/
  relationTypes : Bool
  /-- Archetype reference when the design matches one of Annex C. -/
  archetypes : Bool
  /-- Identifiers of the optional features. -/
  optionalFeatures : Bool
  deriving DecidableEq, Repr

/-- The first group of items of clause 4.1. -/
def specBasicsOk (c : ApiSpecContent) : Bool := c.purpose && c.resourceUris && c.methods

/-- Representations, schemas and status codes. -/
def specMessagesOk (c : ApiSpecContent) : Bool := c.representations && c.requestSchemas && c.responseSchemas && c.statusCodes

/-- Relation types (with HATEOAS), archetype reference and optional features. -/
def specExtrasOk (hateoas archetypeMatches : Bool) (c : ApiSpecContent) : Bool :=
  (!hateoas || c.relationTypes) && (!archetypeMatches || c.archetypes) && c.optionalFeatures

/-- Organisation of the specification: a normative OpenAPI annex that takes precedence, the template
of Annex A, and the common definitions in TS 29.500 and TS 29.571. -/
def specOrganisationOk (hasOpenApiAnnex annexTakesPrecedence usesTemplate commonInTs29500 : Bool) : Bool :=
  hasOpenApiAnnex && annexTakesPrecedence && usesTemplate && commonInTs29500

/-- Common data types are defined in TS 29.571 and referenced. -/
def commonTypesReferenced (definedLocally : Bool) : Bool := !definedLocally

/-! ## Authorization scopes (clause 4.10) -/

/-- OAuth 2.0 scopes of an API. -/
structure ScopeSet where
  /-- Service-level scope: the service name of the NF service. -/
  serviceScope : String
  /-- Additional resource/operation-level scopes with their descriptions. -/
  additional : List (String × String) := []
  deriving DecidableEq, Repr

/-- Each API has a service-level scope equal to the service name. -/
@[req "REQ-29501-4.10-002"]
def serviceScopeOk (serviceName : String) (s : ScopeSet) : Bool := s.serviceScope == serviceName

/-- A request is authorized when the token carries the service-level scope and, if the operation needs
a specific authorization, the corresponding resource/operation-level scope as well. -/
@[req "REQ-29501-4.10-003" "REQ-29501-4.10-006"]
def authorized (s : ScopeSet) (tokenScopes : List String) (operationScope : Option String) : Bool :=
  tokenScopes.contains s.serviceScope &&
  (match operationScope with | none => true | some o => tokenScopes.contains o)

/-- With only the service-level scope, every operation is granted to the allowed consumers. -/
@[req "REQ-29501-4.10-006"]
theorem service_scope_grants_all (s : ScopeSet) (tok : List String) (h : tok.contains s.serviceScope = true) :
    authorized s tok none = true := by
  simpa [authorized] using h

/-- Additional scopes are defined when different NF service consumers need different access
rights to the operations of the API. -/
@[req "REQ-29501-4.10-008"]
def scopeDesignOk (differentRightsNeeded : Bool) (s : ScopeSet) : Bool :=
  !differentRightsNeeded || !s.additional.isEmpty

/-- Typical reasons for additional scopes, their cost, and the conventions of each scope. -/
def scopeCountReasonable (s : ScopeSet) (limit : Nat) : Bool := s.additional.length ≤ limit

/-- Each additional scope is described both in the main body of the specification (`s.additional`)
and in its OpenAPI file (`openApi`, scope and description). -/
@[req "REQ-29501-4.10-012"]
def additionalScopesDescribed (s : ScopeSet) (openApi : List (String × String)) : Bool :=
  s.additional.all (fun (n, d) => !d.isEmpty && !((openApi.lookup n).getD "").isEmpty)

end FiveGLean.TS29501
