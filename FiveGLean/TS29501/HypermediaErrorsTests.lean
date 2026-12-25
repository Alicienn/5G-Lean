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
#guard responseContentType (basicDoc [] [("self", [])]) == "application/3gppHal+json"
#guard responseContentType (extendedDoc [] [] []) == "application/3gppHalForms+json"

#guard groupLinks [("a", ⟨"/1"⟩), ("b", ⟨"/2"⟩), ("a", ⟨"/3"⟩)] ==
  [("a", [⟨"/1"⟩, ⟨"/3"⟩]), ("b", [⟨"/2"⟩])]
#guard uniqueRelations (groupLinks [("a", ⟨"/1"⟩), ("b", ⟨"/2"⟩), ("a", ⟨"/3"⟩)])
#guard advertiseTransitions [("id", "1")] [("a", ⟨"/1"⟩), ("a", ⟨"/3"⟩)] ==
  basicDoc [("id", "1")] [("a", [⟨"/1"⟩, ⟨"/3"⟩])]
#guard withSelf true "/r" [] == [("self", [⟨"/r"⟩])] && withSelf false "/r" [] == []
#guard linksFor (basicDoc [] [("item", [{ href := "/x/1" }])]) "item" == [{ href := "/x/1" }]
#guard chooseRelType (some "next") "x" == .registered "next" && chooseRelType none "https://ex/rel" == .extension "https://ex/rel"
#guard extensionSpecOk false false false false && !extensionSpecOk true true false true
#guard hateoasFeatureUsable true true && !hateoasFeatureUsable true false

#guard mapApplicationError true 404 == 404 && mapApplicationError true 503 == 400
#guard mapApplicationError false 503 == 503 && mapApplicationError false 200 == 500
#guard isUpperWithUnderscore "CONTEXT_NOT_FOUND" && !isUpperWithUnderscore "contextNotFound"
#guard errorInfoRecommended (some "INVALID_X") ["a"] { cause := some "INVALID_X", invalidParams := ["a"] }
#guard !errorInfoRecommended (some "INVALID_X") [] { cause := some "OTHER" }
#guard !errorInfoRecommended none ["a"] { invalidParams := ["b"] }
#guard errorContentType .problemDetails == "application/problem+json"
#guard errorContentType .applicationSpecific == "application/json"
#guard errorContentForRelease true == .extendedProblemDetails
#guard errorBodyOfLaterRelease { cause := some "X" } [] == .inl { cause := some "X" }
#guard errorBodyOfLaterRelease { cause := some "X" } [("retryAfter", "3")] ==
  .inr { cause := some "X", additionalInfo := [("retryAfter", "3")] }
#guard titleStable ["a", "a"] && !titleStable ["a", "b"]

private def pages : List (String × List (String × String)) :=
  [("/c?page=1", [("/c/1", "r1")]), ("/c?page=2", [("/c/2", "r2")]), ("/c?page=3", [("/c/3", "r3")])]
#guard embedChildren [("/c/1", "r1")] == [⟨"/c/1", "r1"⟩]
#guard partialList pages 1 == some { self := "/c?page=2", next := some "/c?page=3", previous := some "/c?page=1", first := some "/c?page=1", last := some "/c?page=3", child := [⟨"/c/2", "r2"⟩] }
#guard (partialList pages 0).map (fun p => (p.previous, p.next)) == some (none, some "/c?page=2")
#guard (partialList pages 2).map (fun p => (p.next, nextRequest p)) == some (none, none)
#guard partialList pages 3 == none
#guard (partialList pages 0).bind nextRequest == some (.get, "/c?page=2")
#guard linkListOk ["/a", "/b"] "/q" { item := [⟨"/a"⟩, ⟨"/b"⟩], self := "/q" }
#guard !linkListOk ["/a", "/b"] "/q" { item := [⟨"/a"⟩], self := "/q" }
#guard !linkListOk ["/a"] "/q" { item := [⟨"/a"⟩], self := "/other" }
#guard (requestsFromLinks { item := [⟨"/a"⟩, ⟨"/b"⟩], self := "/q" }).length == 2
#guard directDeliveryOk ["/a"] ["/a"]
#guard recommendedDelivery true (some 1) == some .serverPush && recommendedDelivery true (some 0) == none
#guard recommendedDelivery false (some 1) == none
#guard pushAllowed (some 1) false && !pushAllowed (some 0) true && pushAllowed none true && !pushAllowed none false
#guard pushAllowedIndirect true true && !pushAllowedIndirect true false && pushAllowedIndirect false false
#guard pushConforms [("/a", "ra")] { promises := [⟨2, .get, "/a"⟩], responses := [(2, "ra")], linksInData := ["/a"] }
#guard !pushConforms [("/a", "ra")] { promises := [⟨2, .get, "/a"⟩], responses := [], linksInData := ["/a"] }
#guard !pushConforms [("/a", "ra")] { promises := [], responses := [], linksInData := ["/a"] }
#guard !pushConforms [("/a", "ra"), ("/b", "rb")] { promises := [⟨2, .get, "/a"⟩, ⟨2, .get, "/b"⟩], responses := [(2, "ra")], linksInData := ["/a", "/b"] }
#guard consumerPushAction false "/a" == some (.get, "/a") && consumerPushAction true "/a" == none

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
#guard scopeDesignOk true scopes && !scopeDesignOk true { scopes with additional := [] }
#guard scopeDesignOk false { scopes with additional := [] }
#guard scopeCountReasonable scopes 5 && !scopeCountReasonable scopes 0
#guard additionalScopesDescribed scopes scopes.additional && !additionalScopesDescribed scopes []

end FiveGLean.TS29501.HypermediaErrorsTests
