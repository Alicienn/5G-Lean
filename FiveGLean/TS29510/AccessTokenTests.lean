/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.AccessToken

/-!
# TS 29.510: tests of Nnrf_AccessToken and Nnrf_Bootstrapping (clauses 5.4, 5.5)
-/

namespace FiveGLean.TS29510.AccessToken.Tests

open FiveGLean.TS29500
open FiveGLean.TS29510

def plmnHome : PlmnId := { mcc := "208", mnc := "01" }
def plmnPartner : PlmnId := { mcc := "208", mnc := "20" }

def udm1 : NfProfile :=
  { nfInstanceId := "aaaaaaaa-aaaa-4aaa-8aaa-aaaaaaaaaaaa"
    nfType := "UDM"
    nfStatus := .registered
    nfServices := ["nudm-sdm", "nudm-uecm"]
    other := [("allowedNfTypes", "AMF,AUSF"), ("allowedPlmns", "208-01")] }

def udm2 : NfProfile :=
  { nfInstanceId := "bbbbbbbb-bbbb-4bbb-8bbb-bbbbbbbbbbbb"
    nfType := "UDM"
    nfStatus := .registered
    nfServices := ["nudm-sdm"]
    other := [("allowedNfTypes", "AMF")] }

def amfSuspended : NfProfile :=
  { nfInstanceId := "cccccccc-cccc-4ccc-8ccc-cccccccccccc"
    nfType := "AMF"
    nfStatus := .suspended
    nfServices := ["namf-comm"] }

def nrfState : NrfState :=
  { nfs :=
      [ (udm1.nfInstanceId, { profile := udm1, etag := 0 }),
        (udm2.nfInstanceId, { profile := udm2, etag := 0 }),
        (amfSuspended.nfInstanceId, { profile := amfSuspended, etag := 0 }) ] }

def tokenState : NrfTokenState :=
  { nrf := nrfState
    nrfInstanceId := "4947a69a-f61b-4bc1-b9da-47c9c5d14b67"
    nrfSetId := some "set12.nrfset.5gc.mnc001.mcc208"
    nrfApiRoot := "https://nrf1.example"
    tokenTtl := 3600
    now := 1000
    keys :=
      [ { issuer := "4947a69a-f61b-4bc1-b9da-47c9c5d14b67"
          kid := "nrf-key-1"
          material := .rawPubKey "BASE64_PUBKEY_DATA" },
        { issuer := "4947a69a-f61b-4bc1-b9da-47c9c5d14b67"
          kid := "nrf-key-2"
          material := .x509Cert "urn:cert:nrf-key-2" } ]
    nrfFeatures := [("nnrf-nfm", "1"), ("nnrf-disc", "D"), ("nnrf-oauth2", "1")]
    oauth2Required := [("nnrf-nfm", true), ("nnrf-disc", false)] }

def reqInst : AccessTokenReq :=
  { nfInstanceId := "4e0b2760-0356-42c4-b739-8d6aaa491b63"
    nfType := some "AMF"
    targetNfInstanceId := some udm1.nfInstanceId
    scope := ["nudm-sdm", "nudm-uecm"]
    requesterPlmn := some plmnHome
    requesterSnssaiList := ["1-A08923"]
    targetPlmn := some plmnHome }

def reqType : AccessTokenReq :=
  { nfInstanceId := "4e0b2760-0356-42c4-b739-8d6aaa491b63"
    nfType := some "AMF"
    targetNfType := some "UDM"
    scope := ["nudm-sdm", "nudm-uecm"]
    requesterPlmn := some plmnHome }

-- Endpoints and HTTP methods
#guard tokenEndpoint "https://nrf.example" == "https://nrf.example/oauth2/token"
#guard retrieveKeyEndpoint "https://nrf.example" == "https://nrf.example/oauth2/retrieve-key"
#guard bootstrappingEndpoint "https://nrf.example" == "https://nrf.example/bootstrapping"
#guard (buildTokenHttpRequest "https://nrf.example").method == .post
#guard (buildRetrieveKeyHttpRequest "https://nrf.example").method == .post
#guard (buildBootstrappingHttpRequest "https://nrf.example").method == .get
#guard uriHost "https://nrf3.example/oauth2/token" == "nrf3.example"

-- Optional Retrieve Key URI exposure
#guard tokenState.retrieveKeyUri == some "https://nrf1.example/oauth2/retrieve-key"
#guard ({ tokenState with exposeRetrieveKey := false }).retrieveKeyUri == none

-- Successful grant for specific NF instance (scope equals requested -> response scope omitted)
#guard match decideTokenRequest tokenState reqInst with
  | { code := 200, body := .token rsp, location := none } =>
    rsp.tokenType == "Bearer" &&
    rsp.expiresIn == some 3600 &&
    rsp.scope == none &&
    rsp.jwt.claims.iss == tokenState.nrfInstanceId &&
    rsp.jwt.claims.sub == reqInst.nfInstanceId &&
    rsp.jwt.claims.aud == .nfInstances [udm1.nfInstanceId] &&
    rsp.jwt.claims.scope == ["nudm-sdm", "nudm-uecm"] &&
    rsp.jwt.claims.exp == 4600 &&
    rsp.accessToken == jwsCompactSerialize rsp.jwt &&
    (rsp.accessToken.splitOn ".").length == 3
  | _ => false

-- Successful grant for NF type (scope narrowed to intersection -> response scope populated)
#guard match decideTokenRequest tokenState reqType with
  | { code := 200, body := .token rsp, location := none } =>
    rsp.jwt.claims.aud == .nfType "UDM" &&
    rsp.jwt.claims.scope == ["nudm-sdm"] &&
    rsp.scope == some "nudm-sdm"
  | _ => false

-- Out-of-band expiration omits expires_in
#guard match decideTokenRequest { tokenState with ttlExternallyKnown := true } reqInst with
  | { code := 200, body := .token rsp, .. } => rsp.expiresIn == none
  | _ => false

-- Unsupported parameters are ignored
#guard decideTokenRequest tokenState
    { reqInst with unsupportedParams := [("futureParam", "value")] }
  == decideTokenRequest tokenState reqInst

-- Transport auth failure -> 401 unauthorized_client, no token
#guard (decideTokenRequest tokenState reqInst { transportAuthenticated := false }).code == 401
#guard !(decideTokenRequest tokenState reqInst { transportAuthenticated := false }).hasToken

-- Client certificate mismatch -> 400 invalid_client, no token
#guard decideTokenRequest tokenState reqInst { certNfType := some "SMF" }
  == tokenErrorResponse 400 .invalidClient (some "client certificate attribute mismatch")
#guard (decideTokenRequest tokenState reqInst { certNfInstanceId := some "wrong-id" }).code == 400

-- Grant type and mandatory parameter validation
#guard decideTokenRequest tokenState { reqInst with grantType := "password" }
  == tokenErrorResponse 400 .unsupportedGrantType (some "invalid access token request")
#guard (decideTokenRequest tokenState { reqInst with scope := [] }).code == 400

-- Operator policy missing attribute -> 403 Forbidden with ProblemDetails
#guard decideTokenRequest
    { tokenState with policy := { requireRequesterSnssai := true } }
    { reqInst with requesterSnssaiList := [] }
  == { code := 403
       body := .problem
         { status := some 403
           cause := some "MISSING_PARAMETER"
           invalidParams := FiveGLean.TS29571.InvalidParam.ofNames ["requesterSnssaiList"] } }

-- Unauthorized consumer NF type / PLMN -> 401 unauthorized_client, no token
#guard (decideTokenRequest tokenState { reqInst with nfType := some "PCF" }).code == 401
#guard (decideTokenRequest tokenState { reqInst with requesterPlmn := some plmnPartner }).code == 401

-- Target not found / suspended / no matching scope -> 400
#guard (decideTokenRequest tokenState { reqInst with targetNfInstanceId := some amfSuspended.nfInstanceId }).code == 400
#guard decideTokenRequest tokenState { reqInst with scope := ["unknown-svc"] }
  == tokenErrorResponse 400 .invalidScope (some "no requested scope offered by target NF")

-- Global redirect -> 307 with Location
#guard decideTokenRequest { tokenState with nrf := { cfg := { redirectTo := some "https://nrf2.example" } } } reqInst
  == { code := 307, body := .empty, location := some "https://nrf2.example" }

-- Intermediate forwarding NRF (5.4.2.2.2)
def hopTable : List TokenNextHopEntry :=
  [ { targetNfType := some "UDM", nextHopUri := "https://nrf3.example", source := .registered },
    { targetPlmn := some plmnPartner, nextHopUri := "https://nrf-partner.example", source := .preconfigured } ]

def fwdCtx : MultiNrfForwardCtx :=
  { nrf1ApiRoot := "https://nrf1.example"
    nrf2ApiRoot := "https://nrf2.example"
    nrf2Table := hopTable
    nrf3State := { tokenState with nrfApiRoot := "https://nrf3.example" } }

#guard match executeForwardFlow fwdCtx reqType with
  | (some hop3, { code := 200, body := .token _, .. }) =>
    hop3.originator == "https://nrf2.example" &&
    hop3.recipient == "https://nrf3.example" &&
    hop3.http.uri == "https://nrf3.example/oauth2/token"
  | _ => false

#guard (executeForwardFlow { fwdCtx with nrf2Table := [] } reqType).2.code == 404
#guard (executeForwardFlow fwdCtx { reqType with nfType := some "PCF" }).2.code == 400

-- Intermediate redirecting NRF (5.4.2.2.3)
def redirCtx : MultiNrfRedirectCtx :=
  { nrf1ApiRoot := "https://nrf1.example"
    nrf2ApiRoot := "https://nrf2.example"
    nrf2Table := hopTable
    nrf3State := { tokenState with nrfApiRoot := "https://nrf3.example" } }

#guard match executeRedirectFlow redirCtx reqType with
  | (redir, { code := 200, body := .token _, .. }) =>
    redir.code == 307 &&
    redir.location == some "https://nrf3.example/oauth2/token" &&
    (redir.location.map uriHost == some "nrf3.example") &&
    isValidTokenRedirect redir
  | _ => false

#guard (executeRedirectFlow { redirCtx with nrf2Table := [] } reqType).1.code == 404

-- Retrieve Key (5.4.2.3)
#guard decideRetrieveKey tokenState
    { issuer := tokenState.nrfInstanceId, headerParameters := [("kid", "nrf-key-1")] }
  == { code := 200, body := .key { material := .rawPubKey "BASE64_PUBKEY_DATA" } }
#guard decideRetrieveKey tokenState
    { issuer := tokenState.nrfInstanceId, headerParameters := [("kid", "nrf-key-2")] }
  == { code := 200, body := .key { material := .x509Cert "urn:cert:nrf-key-2" } }
#guard (decideRetrieveKey tokenState
    { issuer := "unknown-nrf", headerParameters := [("kid", "nrf-key-1")] }).code == 404
#guard (decideRetrieveKey tokenState
    { issuer := tokenState.nrfInstanceId, headerParameters := [("kid", "missing-kid")] }).code == 400
#guard (decideRetrieveKey tokenState
    { issuer := tokenState.nrfInstanceId, headerParameters := [] }).code == 400
#guard decideRetrieveKey
    { tokenState with nrf := { cfg := { redirectTo := some "https://nrf2.example" } } }
    { issuer := tokenState.nrfInstanceId, headerParameters := [("kid", "nrf-key-1")] }
  == { code := 307, body := .empty, location := some "https://nrf2.example/oauth2/retrieve-key" }
#guard (decideRetrieveKey
    { tokenState with nrf := { cfg := { internalError := true } } }
    { issuer := tokenState.nrfInstanceId, headerParameters := [("kid", "nrf-key-1")] }).code == 500

-- Nnrf_Bootstrapping (5.5)
#guard shouldBootstrap plmnHome plmnPartner false
#guard !shouldBootstrap plmnHome plmnPartner true
#guard shouldBootstrap plmnHome plmnHome false true
#guard !shouldBootstrap plmnHome plmnHome false false

#guard match decideBootstrapping tokenState with
  | { code := 200, body := .info info, location := none } =>
    info.status == some "OPERATIVE" &&
    info.links.self == "https://nrf1.example/bootstrapping" &&
    info.links.authorize == "https://nrf1.example/oauth2/token" &&
    info.links.retrieveKey == some "https://nrf1.example/oauth2/retrieve-key" &&
    info.nrfSetId == tokenState.nrfSetId &&
    info.nrfInstanceId == some tokenState.nrfInstanceId
  | _ => false

#guard (decideBootstrapping { tokenState with bootstrappingHealthy := false }).code == 400
#guard decideBootstrapping { tokenState with nrf := { cfg := { redirectTo := some "https://nrf2.example" } } }
  == { code := 307, body := .empty, location := some "https://nrf2.example/bootstrapping" }

end FiveGLean.TS29510.AccessToken.Tests
