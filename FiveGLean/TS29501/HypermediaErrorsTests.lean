/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.SpecAuthoring

/-!
# TS 29.501 hypermedia, error handling, multiple resources and scopes tests

Executable `#guard` tests for `Hypermedia`, `ErrorsMulti` and `SpecAuthoring`.
-/

namespace FiveGLean.TS29501.HypermediaErrorsTests

open FiveGLean.TS29501

#guard acceptHeader false false == [] && acceptHeader true false == [halMediaType]
#guard acceptHeader true true == [halMediaType, halFormsMediaType]
#guard reusedTypes true == ["LinksValueSchema", "Link", "HalTemplate"]
#guard responseContentType (basicDoc [] []) == "application/3gppHal+json"

#guard groupLinks [("a", ⟨"/1"⟩), ("b", ⟨"/2"⟩), ("a", ⟨"/3"⟩)] ==
  [("a", [⟨"/1"⟩, ⟨"/3"⟩]), ("b", [⟨"/2"⟩])]
#guard uniqueRelations (groupLinks [("a", ⟨"/1"⟩), ("b", ⟨"/2"⟩), ("a", ⟨"/3"⟩)])
#guard withSelf true "/r" [] == [("self", [⟨"/r"⟩])] && withSelf false "/r" [] == []
#guard linkSemantics "item" "/x/1" == linkSemantics "item" "/y"
#guard chooseRelType (some "next") "x" == .registered "next" && chooseRelType none "https://ex/rel" == .extension "https://ex/rel"
#guard extensionSpecOk false false false false && !extensionSpecOk true true false true
#guard hateoasFeatureUsable true true && !hateoasFeatureUsable true false

#guard mapApplicationError true 404 == 404 && mapApplicationError true 503 == 400
#guard mapApplicationError false 503 == 503 && mapApplicationError false 200 == 500
#guard isUpperWithUnderscore "CONTEXT_NOT_FOUND" && !isUpperWithUnderscore "contextNotFound"
#guard errorInfoRecommended true true { cause := some "INVALID_X", invalidParams := ["a"] }
#guard !errorInfoRecommended true false { cause := some "bad" }
#guard !errorInfoRecommended false true {}
#guard errorContentType .problemDetails == "application/problem+json"
#guard errorContentType .applicationSpecific == "application/json"
#guard errorContentForRelease true == .extendedProblemDetails
#guard titleStable ["a", "a"] && !titleStable ["a", "b"]

private def pl : PartialList :=
  { self := "/c?page=2", next := some "/c?page=3", previous := some "/c?page=1", first := some "/c?page=1",
    child := [⟨"/c/1", "r1"⟩, ⟨"/c/2", "r2"⟩] }
#guard partialListLinksOk false true pl && !partialListLinksOk false false { pl with next := none }
#guard partialListLinksOk true false { pl with next := none }
#guard childrenOk pl && !childrenOk { pl with child := [⟨"", "r"⟩] }
#guard nextRequest pl == some (.get, "/c?page=3") && nextRequest { pl with next := none } == none
#guard linkListOk ["/a", "/b"] { item := [⟨"/a"⟩, ⟨"/b"⟩], self := "/q" }
#guard !linkListOk ["/a", "/b"] { item := [⟨"/a"⟩], self := "/q" }
#guard (requestsFromLinks { item := [⟨"/a"⟩, ⟨"/b"⟩], self := "/q" }).length == 2
#guard directDeliveryOk ["/a"] ["/a"]
#guard chooseDelivery (some 1) false false == .serverPush && chooseDelivery (some 0) true false == .iterative
#guard chooseDelivery none false true == .serverPush && chooseDelivery none false false == .direct
#guard pushAllowedIndirect true true && !pushAllowedIndirect true false && pushAllowedIndirect false false
#guard pushConforms { promised := ["/a"], delivered := ["/a"], linksInData := ["/a"] }
#guard !pushConforms { promised := ["/a"], delivered := [], linksInData := ["/a"] }
#guard consumerPushAction false false "/a" == some (.get, "/a") && consumerPushAction true false "/a" == none

private def allOk : ApiSpecContent :=
  { purpose := true, resourceUris := true, methods := true, representations := true, requestSchemas := true,
    responseSchemas := true, statusCodes := true, relationTypes := false, archetypes := false,
    optionalFeatures := true }
#guard specBasicsOk allOk && specMessagesOk allOk && specExtrasOk false false allOk
#guard !specExtrasOk true false allOk && !specBasicsOk { allOk with methods := false }
#guard specOrganisationOk true true true true && !specOrganisationOk true false true true
#guard commonTypesReferenced false && !commonTypesReferenced true

private def scopes : ScopeSet :=
  { serviceScope := "nsmf-pdusession", additional := [("nsmf-pdusession:sm-contexts:create", "create SM contexts")] }
#guard serviceScopeOk "nsmf-pdusession" scopes && !serviceScopeOk "other" scopes
#guard authorized scopes ["nsmf-pdusession"] none
#guard !authorized scopes ["nsmf-pdusession"] (some "nsmf-pdusession:sm-contexts:create")
#guard authorized scopes ["nsmf-pdusession", "nsmf-pdusession:sm-contexts:create"] (some "nsmf-pdusession:sm-contexts:create")
#guard !authorized scopes ["x"] none
#guard scopeDesignOk true scopes false && !scopeDesignOk true { scopes with additional := [] } false
#guard !scopeDesignOk false scopes true
#guard scopeCountReasonable scopes 5 && !scopeCountReasonable scopes 0
#guard additionalScopesDescribed scopes && !additionalScopesDescribed { scopes with additional := [("bad", "")] }

end FiveGLean.TS29501.HypermediaErrorsTests
