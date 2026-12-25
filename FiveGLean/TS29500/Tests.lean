/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Http
import FiveGLean.TS29500.StatusCodes

/-!
# TS 29.500: tests for HTTP/2 usage, standard headers, and status codes
-/

namespace FiveGLean.TS29500.Tests

/-! ## Capabilities and protocol version (clauses 5.2.1, 5.2.2) -/

#guard checkHeaderCaps {} == []
#guard checkHeaderCaps { version := .http11 } == [.notHttp2 .http11]
#guard checkHeaderCaps { supportedCacheDirectives := [.noCache, .noStore] } ==
  [.missingCacheDirectiveSupport .maxAge, .missingCacheDirectiveSupport .mustRevalidate]
#guard checkHeaderCaps { supportedReqHeaders := mandatoryReqHeaders.drop 1 } ==
  [.missingReqHeaderSupport .accept]
#guard checkHeaderCaps { supportedRespHeaders := mandatoryRespHeaders.drop 1 } ==
  [.missingRespHeaderSupport .contentLength]

/-! ## Header format helpers -/

#guard isDecimalNat "0" == true
#guard isDecimalNat "1024" == true
#guard isDecimalNat "" == false
#guard isDecimalNat "12a" == false

#guard hasValidUserAgentPattern "UDM-instance1" ["UDM", "AMF"] == true
#guard hasValidUserAgentPattern "udm" ["UDM", "AMF"] == true
#guard hasValidUserAgentPattern "SCP-scp1.example" ["UDM"] (mustBeScp := true) == true
#guard hasValidUserAgentPattern "UDM-1" ["UDM"] (mustBeScp := true) == false
#guard hasValidUserAgentPattern "SCP-scp1.example" ["UDM"] == false
#guard hasValidUserAgentPattern "UNKNOWN-1" ["UDM"] == false

#guard hasValidViaFormat "HTTP/2.0 SCP-scp1.5gc.example" == true
#guard hasValidViaFormat "2.0 SEPP-sepp1.5gc.example" == true
#guard hasValidViaFormat "HTTP/1.1 SCP-scp1.5gc.example" == false
#guard hasValidViaFormat "HTTP/2.0 NF-amf1.5gc.example" == false

#guard hasValidServerFormat "SCP-scp1.5gc.example" ["AMF"] == true
#guard hasValidServerFormat "SEPP-sepp1.5gc.example" ["AMF"] == true
#guard hasValidServerFormat "AMF-54804518-4191-46b3-955c-ac631f953ed8" ["AMF"] == true
#guard hasValidServerFormat "AMF-12345678" ["AMF"] == false
#guard hasValidServerFormat "SCP-scp1" ["AMF"] == false
#guard hasValidViaFormat "2.0 SCP-scp1" == false
#guard hasValidServerFormat "AMF-" ["AMF"] == false
#guard hasValidServerFormat "AMF" ["AMF"] == false

/-! ## Request and response header checkers -/

def okGetReq : HttpRequest :=
  { method := .get
    path := "/nudm-sdm/v2/imsi-001010000000001/am-data"
    headers :=
      [ { name := "Accept", value := "application/json" }
      , { name := "User-Agent", value := "AMF-amf1" }
      , { name := "If-None-Match", value := "\"v1\"" }
      ] }

def okPostReq : HttpRequest :=
  { method := .post
    path := "/npcf-smpolicycontrol/v1/sm-policies"
    headers :=
      [ { name := "Content-Type", value := "application/json" }
      , { name := "Content-Length", value := "42" }
      , { name := "User-Agent", value := "SMF-smf1" }
      , { name := "Authorization", value := "Bearer token" }
      ]
    bodyMediaType := some .json
    bodyLength := 42 }

#guard checkRequest {} okGetReq == []
#guard checkRequestWarnings {} okGetReq == []
#guard checkRequest { oauthClientCredentials := true, hasBody := true } okPostReq == []

-- Non-HTTP/2 rejected
#guard checkRequest {} { okGetReq with version := .http11 } == [.notHttp2 .http11]

-- Indirect selection at SCP requires User-Agent
#guard checkRequest { role := .indirectSelectionAtScp } { okGetReq with headers := [] } ==
  [.missingUserAgent]

-- SCP to NRF requires SCP-prefixed User-Agent
#guard checkRequest { role := .scpToNrf } okGetReq == [.invalidUserAgentFormat "AMF-amf1"]
#guard checkRequest { role := .scpToNrf }
  { okGetReq with headers := [{ name := "User-Agent", value := "SCP-scp1" }] } == []

-- Relaying requires Via
#guard checkRequest { role := .relayedByProxyOrScpSepp } okGetReq == [.missingVia]
def relayedReq : HttpRequest :=
  { okGetReq with headers := okGetReq.headers ++ [{ name := "Via", value := "2.0 SCP-scp1.example" }] }
#guard checkRequest { role := .relayedByProxyOrScpSepp } relayedReq == []
#guard checkRequestWarnings { role := .relayedByProxyOrScpSepp } relayedReq == []
#guard checkScpForwardedRequest okGetReq relayedReq == []
#guard checkScpForwardedRequest okGetReq
  { relayedReq with headers := [{ name := "User-Agent", value := "SCP-scp1" }, { name := "Via", value := "2.0 SCP-scp1" }] } ==
  [.userAgentNotForwarded]

-- OAuth2 Authorization, Content-Type, Content-Length, and conditional headers
#guard checkRequest { oauthClientCredentials := true } okGetReq == [.missingAuthorization]
#guard checkRequest { hasBody := true } { okPostReq with headers := [{ name := "User-Agent", value := "SMF-smf1" }] } ==
  [.missingContentType]
#guard checkRequest {} { okPostReq with headers :=
  [{ name := "Content-Type", value := "application/json" }, { name := "Content-Length", value := "abc" }] } ==
  [.invalidContentLength "abc"]

-- Conditional requests built from a cached response
def cachedResp : HttpResponse :=
  { status := 200
    headers := [{ name := "ETag", value := "\"v1\"" },
      { name := "Last-Modified", value := "Tue, 15 Nov 1994 12:45:26 GMT" }] }

#guard (HttpRequest.conditionalGet { method := .get, path := "/a" } cachedResp).headers ==
  [{ name := "if-modified-since", value := "Tue, 15 Nov 1994 12:45:26 GMT" },
    { name := "if-none-match", value := "\"v1\"" }]
#guard (HttpRequest.conditionalGet { method := .post, path := "/a" } cachedResp).headers == []
#guard (HttpRequest.conditionalModification { method := .patch, path := "/a" } cachedResp).headers ==
  [{ name := "if-match", value := "\"v1\"" }]
#guard (HttpRequest.conditionalModification { method := .get, path := "/a" } cachedResp).headers ==
  []

-- Response checks
def ok200Resp : HttpResponse :=
  { status := 200
    headers := [{ name := "Content-Type", value := "application/json" }, { name := "Content-Length", value := "10" }]
    bodyMediaType := some .json
    bodyLength := 10 }

#guard checkResponse { hasBody := true } ok200Resp == []
#guard checkResponse {} { ok200Resp with bodyMediaType := some .problemJson } ==
  [.wrongContentType "application/json"]
#guard checkResponse {}
  { ok200Resp with headers := [{ name := "Content-Type", value := "Application/JSON; charset=utf-8" }] } == []
#guard checkResponse {} { status := 401 } == [.missingWwwAuthenticate]
#guard checkResponse {} { status := 401, headers := [{ name := "WWW-Authenticate", value := "Bearer" }] } == []
#guard checkResponse { relayedByScpOrSepp := true } ok200Resp == []
#guard checkResponse { relayedByHttpProxy := true } ok200Resp == [.missingVia]
#guard checkResponse { relayedByScpOrSepp := true } { status := 503 } == [.missingVia]
#guard checkResponseWarnings {} { status := 500 } == [.missingServerOnError]
#guard checkResponseWarnings { relayedByScpOrSepp := true }
  { status := 503, headers := [{ name := "Via", value := "HTTP/2.0 SCP-a.example" }, { name := "Server", value := "AMF-54804518-4191-46b3-955c-ac631f953ed8" }] } == []

/-! ## Status code tables and lookups (clause 5.2.7.1) -/

example : sbiStatusTable.length = 30 := by decide
example : serverErrorTable.length = 35 := by decide
example : scpSeppErrorTable.length = 33 := by decide
example : scpSeppRedirectTable.length = 3 := by decide

example : statusSupportFor 200 .get = some .mandatory := by decide
example : statusSupportFor 200 .delete = some .serviceSpecific := by decide
example : statusSupportFor 204 .delete = some .mandatory := by decide
example : statusSupportFor 204 .get = some .notApplicable := by decide
example : statusSupportFor 406 .get = some .mandatory := by decide
example : statusSupportFor 411 .patch = some .mandatory := by decide
example : statusSupportFor 413 .post = some .mandatory := by decide
example : statusSupportFor 415 .put = some .mandatory := by decide
example : statusSupportFor 422 .patch = some .serviceSpecific := by decide
example : statusSupportFor 422 .post = some .notApplicable := by decide

/-! ## Server, client, and SCP/SEPP checks (clauses 5.2.7.2 - 5.2.7.4) -/

#guard decideServerRejection {} == .accept
#guard decideServerRejection { methodSupportedByApi := false } == .reject 501 none
#guard decideServerRejection { resourceExists := false } == .reject 404 none
#guard decideServerRejection { methodAllowedOnResource := false } == .reject 405 none (needsAllow := true)
#guard decideServerRejection { contentTooLarge := true } == .reject 413 none
#guard decideServerRejection { unsupportedMediaType := true, unsupportedPatchDocument := true } ==
  .reject 415 none (needsAcceptPatch := true)
#guard decideServerRejection { schemaNonCompliant := true } == .reject 400 (some "INVALID_MSG_FORMAT")
#guard decideServerRejection { postEquivalentResourceExists := true } == .reject 303 none (needsLocation := true)

#guard handleServerUnknownIes false false true == .discardAndProcess
#guard handleServerUnknownIes false false false == .keepAndProcess
#guard handleServerUnknownIes true false true == .rejectSchemaViolation
#guard handleServerUnknownIes false true true == .validateAgainstSchema

#guard evalServerPatch ["a"] ["x"] false [.mergePatchJson, .jsonPatchJson] [.mergePatchJson] true ==
  { applied := ["a"]
    discarded := ["x"]
    retainedDocuments := [.mergePatchJson]
    ignoredDocuments := [.jsonPatchJson]
    patchResult := some { report := [{ path := "/x" }] } }

#guard evalServerPatch ["a"] ["x"] true [.mergePatchJson] [.mergePatchJson] false ==
  { applied := ["a", "x"]
    discarded := []
    retainedDocuments := [.mergePatchJson]
    ignoredDocuments := []
    patchResult := none }

#guard checkServerResponse .get { status := 204 } == [.statusNotAllowedForMethod 204 .get]
#guard checkServerResponse .get { status := 405, bodyMediaType := some .problemJson } == [.missingAllowOn405]
#guard checkServerResponse .get
  { status := 405, headers := [{ name := "Allow", value := "POST" }], bodyMediaType := some .problemJson } == []
#guard checkServerResponse .post { status := 303 } == [.missingLocationOn303]
#guard checkServerResponse .post { status := 303, headers := [{ name := "Location", value := "/res/1" }] } == []
#guard checkServerResponse .patch { status := 415, bodyMediaType := some .problemJson }
  (isPatchUnsupportedDoc := true) == [.missingAcceptPatchOn415]
#guard checkServerResponse .patch
  { status := 415
    headers := [{ name := "Accept-Patch", value := "application/merge-patch+json, application/json-patch+json" }]
    bodyMediaType := some .problemJson }
  (isPatchUnsupportedDoc := true) == []
#guard checkServerResponse .get { status := 400 } == [.missingProblemDetailsContentType 400]
#guard checkServerResponse .get { status := 400, bodyMediaType := some .problemJson }
  (problem := some { status := some 400, cause := some "INVALID_API" }) == []
#guard checkServerResponse .get { status := 404, bodyMediaType := some .problemJson }
  (problem := some { status := some 404, cause := some "INVALID_API" }) ==
  [.causeStatusMismatch "INVALID_API" 400 404]

#guard normalizeClientStatus 200 == some 200
#guard normalizeClientStatus 418 == some 400
#guard normalizeClientStatus 599 == some 500
#guard normalizeClientStatus 700 == none

#guard classifyClientAction { status := 103 } == .discardAndWaitFinal
#guard classifyClientAction { status := 201 } false == .treatAsSuccess
#guard classifyClientAction { status := 201 } true == .parseBodyOrFail
#guard classifyClientAction { status := 307 } == .retryAtLocation
#guard classifyClientAction { status := 409 } == .validateCorrectOrError
#guard classifyClientAction { status := 503 } == .stopAndErrorHandle
#guard fallbackClientAction false { status := 204 } == some .treatAsSuccess
#guard fallbackClientAction true { status := 204 } == none
#guard fallbackClientAction false { status := 409 } == none

#guard handleClientUnknownIes true { status := 200 } == .treatAsSuccess
#guard handleClientUnknownIes true { status := 400 } == .validateCorrectOrError
#guard handleClientUnknownIes false { status := 200 } == .stopAndErrorHandle
#guard checkClientResponse .get { status := 200 } false == [.clientMustStopOnSchemaError]

#guard fallbackStatus none .client == 400
#guard fallbackStatus none .server == 500
#guard fallbackStatus (some 429) .client == 429
#guard fallbackStatus (some 499) .client == 400

#guard canScpSeppForward 400 .get == true
#guard canScpSeppForward 204 .get == false
#guard decideScpSeppRequest { loopDetected := true } == .reject 400 (some "MSG_LOOP_DETECTED")
#guard decideScpSeppRequest { contentTooLarge := true } == .reject 413 none
#guard decideScpSeppRequest { congestionRisk := true } == .reject 429 (some "NF_CONGESTION_RISK")
#guard decideScpSeppRequest { redirectToOther := some "SCP_REDIRECTION" } true ==
  .reject 308 (some "SCP_REDIRECTION") (needsLocation := true)

#guard checkScpSeppResponse { status := 400, bodyMediaType := some .problemJson }
  (problem := some { status := some 400, cause := some "MSG_LOOP_DETECTED" }) == []
#guard checkScpSeppResponse { status := 307, headers := [{ name := "Location", value := "https://scp2" }] }
  (problem := some { status := some 307, cause := some "SCP_REDIRECTION" }) == []
#guard checkScpSeppResponse { status := 307 }
  (problem := some { status := some 307, cause := some "SCP_REDIRECTION" }) == [.missingLocationOnRedirect 307]
#guard checkScpSeppResponse { status := 307, headers := [{ name := "Location", value := "https://scp2" }] }
  (problem := some { status := some 307, cause := some "INVALID_CAUSE" }) == [.invalidRedirectCause "INVALID_CAUSE"]

/-! ## Tightened helper checks (clauses 5.2.2, 5.2.7) -/

#guard isReqEncodingHeader .acceptEncoding && isReqEncodingHeader .contentEncoding
#guard !isReqEncodingHeader .userAgent
#guard isRespEncodingHeader .contentEncoding && !isRespEncodingHeader .location
#guard isReqCacheControlHeader .cacheControl && isRespCacheControlHeader .cacheControl
#guard isRespLocationHeader .location && isRespRetryAfterHeader .retryAfter
#guard isRespAgeHeader .age && isRespAllowHeader .allow
#guard extractCacheDirectives "no-cache, max-age=60, must-revalidate" ==
  [.noCache, .maxAge, .mustRevalidate]
#guard (checkRequestUserAgent { role := .indirectSelectionAtScp }
  { method := .get, path := "/" }) == [.missingUserAgent]
#guard (checkRequestAuth { oauthClientCredentials := true }
  { method := .get, path := "/" }) == [.missingAuthorization]
#guard (checkResponseWwwAuth { status := 401 }) == [.missingWwwAuthenticate]
#guard decideServerMethodOrResource { methodSupportedByApi := false } == some (.reject 501 none)
#guard decideServerPayloadError { contentTooLarge := true } == some (.reject 413 none)
#guard decideServerSchemaOrDuplicate { postEquivalentResourceExists := true } ==
  some (.reject 303 none (needsLocation := true))
#guard canSendNewOptionalIe true false false && !canSendNewOptionalIe false false false
#guard (checkServerStatusHeaders .get { status := 405 }) == [.missingAllowOn405]
#guard (checkServerProblemDetails { status := 400 }) == [.missingProblemDetailsContentType 400]

-- A response through an HTTP proxy and an SCP: only the SCP entry is checked.
#guard checkResponseWarnings { relayedByScpOrSepp := true }
  { status := 200, headers := [{ name := "via", value := "1.1 proxy, 2.0 SCP-scp1.example" }] } == []

end FiveGLean.TS29500.Tests
