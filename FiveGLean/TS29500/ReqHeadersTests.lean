/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.ReqHeaders

/-!
# TS 29.500: tests for custom HTTP headers (clauses 5.2.3.1, 5.2.3.2)
-/

namespace FiveGLean.TS29500.ReqHeadersTests

open FiveGLean.TS29500 FiveGLean.TS29500.ReqHeaders

/-! ## Clause 5.2.3.1: token/tchar, percent-encoding, and naming -/

#guard forbiddenTokenChars.length == 17
#guard isToken "namf-comm" == true
#guard isToken "bad/name" == false
#guard isToken "bad;name" == false
#guard isToken "" == false

#guard hexVal 'A' == hexVal 'a'
#guard hexVal 'F' == hexVal 'f'
#guard hexVal 'g' == none

#guard pctEncode "%" == "%25"
#guard pctEncode "{\"sst\": 1, \"sd\": \"A08923\"}" ==
  "%7B%22sst%22%3A%201%2C%20%22sd%22%3A%20%22A08923%22%7D"
#guard pctDecode (pctEncode "{\"sst\": 1, \"sd\": \"A08923\"}") ==
  some "{\"sst\": 1, \"sd\": \"A08923\"}"
-- Unnecessarily percent-encoded tchar rejected (0x41 = 'A')
#guard pctDecode "%41" == none
-- Dangling percent rejected
#guard pctDecode "abc%" == none

#guard isValidAbnfRuleName "Sbi-Oci-Header" == true
#guard isValidAbnfRuleName "1bad-Header" == false
#guard followsSbiRuleNaming "Sbi-Callback-Header" == true
#guard followsSbiRuleNaming "sbi-callback-header" == true
#guard followsSbiRuleNaming "Callback-Header" == false
#guard isValidSbiHeaderName "3gpp-Sbi-Oci" == true
#guard isValidSbiHeaderName "X-Custom" == false
#guard isTrimmedHeaderValue "10" == true
#guard isTrimmedHeaderValue " 10" == false
#guard isTrimmedHeaderValue "10\t" == false
#guard isValidHttp2CustomHeader { name := "3gpp-Sbi-Message-Priority", value := "10" } == true
#guard isValidHttp2CustomHeader { name := "3gpp-Sbi-Message-Priority:", value := "10" } == false

/-! ## Header catalog -/

example : mandatoryCustomHeaders.length = 21 := by decide
example : mandatoryCustomHeaders.Nodup := by decide

/-! ## Clauses 5.2.3.2.2 - 5.2.3.2.23: ABNF codecs -/

-- 5.2.3.2.2 Message-Priority
#guard MessagePriority.parse "10" == some ⟨10⟩
#guard MessagePriority.parse "0" == some ⟨0⟩
#guard MessagePriority.parse "31" == some ⟨31⟩
#guard MessagePriority.parse "32" == none
#guard MessagePriority.higherThan ⟨0⟩ ⟨10⟩ == true

-- 5.2.3.2.3 Callback
#guard CallbackHeader.parse "Nnrf_NFManagement_NFStatusNotify" ==
  some { cbtype := "Nnrf_NFManagement_NFStatusNotify", apiversion := none }
#guard CallbackHeader.parse "Nudm_SDM_Notification; apiversion=2" ==
  some { cbtype := "Nudm_SDM_Notification", apiversion := some 2 }
#guard checkCallbackApiVersion 2 { cbtype := "Nudm_SDM_Notification", apiversion := none } == false
#guard checkCallbackApiVersion 2 { cbtype := "Nudm_SDM_Notification", apiversion := some 2 } == true

-- 5.2.3.2.4 Target-apiRoot & 5.2.3.2.23 Scp-apiRoot
def exApiRoot : ApiRoot :=
  { scheme := .https, host := "example.com", port := some 8443, pathPrefix := some "/a/b/c" }
#guard TargetApiRoot.parse (TargetApiRoot.print ⟨exApiRoot⟩) == some ⟨exApiRoot⟩
#guard ScpApiRoot.parse "https://scp12.operator.com/a/b/c" ==
  some ⟨{ scheme := .https, host := "scp12.operator.com", port := none, pathPrefix := some "/a/b/c" }⟩
#guard ApiRoot.parse "ftp://example.com" == none

-- 5.2.3.2.5 Routing-Binding
def exRb : RoutingBinding :=
  { bl := .nfInstance
    params := [(.nfinst, "54804518-4191-46b3-955c-ac631f953ed8"),
               (.nfset, "set1.smfset.5gc.mnc012.mcc345")]
    callbackUriPrefix := some "/cb" }
#guard RoutingBinding.parse exRb.print == some exRb
#guard checkRoutingBinding exRb == []
#guard checkRoutingBinding { bl := .nfSet, params := [(.nfset, "s1"), (.backupamfinst, "a")] } ≠ []
#guard checkRoutingBinding { bl := .nfServiceInstance, params := [(.nfservinst, "x")] } ≠ []

-- 5.2.3.2.6 Binding
def exBi : BindingIndication :=
  { bl := .nfServiceInstance
    params := [(.nfservinst, "xyz"), (.nfinst, "54804518-4191-46b3-955c-ac631f953ed8")]
    noRedundancy := true }
#guard BindingIndication.parse exBi.print == some exBi
#guard checkBindingIndication exBi == []
#guard (reselectionEntities exBi).all fun p => p.1 != .nfinst && p.1 != .nfserviceset
#guard BindingIndication.effectiveScopes { bl := .nfSet, params := [(.nfset, "s1")] } == [.callback]
#guard BindingIndication.appliesToAllOtherServices
  { bl := .nfSet, params := [(.nfset, "s1"), (.scope, "other-service")] } == true
#guard checkBindingIndication
  { bl := .nfInstance, params := [(.nfinst, "a")], groupParams := [(.oldgroupid, "g1")] } true ≠ []

-- 5.2.3.2.7 Discovery-*
#guard parseDiscoveryHeaderName "3gpp-Sbi-Discovery-target-nf-type" == some "target-nf-type"
#guard parseDiscoveryHeaderName "3gpp-Sbi-Discovery-" == none
#guard checkDiscoveryHeaders
  [{ paramName := "target-nf-type", value := "AMF" }] ["target-nf-type"] == []
#guard checkDiscoveryHeaders
  [{ paramName := "snssais", value := "[]", style := .simple }] [] ["snssais"] ≠ []

-- 5.2.3.2.8 Producer-Id
def exProd : ProducerId :=
  { nfinst := "54804518-4191-46b3-955c-ac631f953ed8"
    nfservinst := some "xyz"
    nfset := some "set1.smfset.5gc.mnc012.mcc345" }
#guard ProducerId.parse exProd.print == some exProd

-- 5.2.3.2.9 OCI
def exOci : OciEntry :=
  { timestamp := "Tue, 04 Feb 2020 08:49:37 GMT"
    validityPeriodSec := 75
    reductionMetric := 50
    scope := .nfInstance "54804518-4191-46b3-955c-ac631f953ed8" }
#guard OciEntry.parse exOci.print == some exOci
#guard checkOciEntry exOci == []
#guard checkOciEntry { exOci with reductionMetric := 101 } ≠ []
#guard resolveOciNfInst (.nfServiceInstance "svc1" none) (some "nf1") ==
  .nfServiceInstance "svc1" (some "nf1")

-- 5.2.3.2.10 LCI
def exLci : LciEntry :=
  { timestamp := "Tue, 04 Feb 2020 08:49:37 GMT"
    loadMetric := 25
    scope := .nfInstance "54804518-4191-46b3-955c-ac631f953ed8" }
#guard LciEntry.parse exLci.print == some exLci
#guard checkLciEntry exLci == []
#guard checkLciEntry { exLci with scope := .callbackUri ["https://a"] } ≠ []

-- 5.2.3.2.11 & 5.2.3.2.22 Client Credentials (JWT/JWS)
def exJwt : Jwt := { header := "eyJhbGci", payload := "eyJzdWI", signature := "abc_123-z" }
#guard Jwt.parse exJwt.print == some exJwt
#guard Jwt.parse "only.two" == none
def exCca : ClientCredentialsAssertion :=
  { joseHeader := .x5u "https://nrf.example/cert"
    sub := "54804518-4191-46b3-955c-ac631f953ed8"
    iat := 100
    exp := 200
    aud := ["AMF", "NRF"] }
#guard checkClientCredentialsAssertion exCca (some 150) == []
#guard checkClientCredentialsAssertion exCca (some 250) ≠ []
#guard checkSourceNfClientCredentials exCca "54804518-4191-46b3-955c-ac631f953ed8" == []
#guard checkSourceNfClientCredentials exCca "00000000-0000-0000-0000-000000000000" ≠ []
#guard exCca.claimsJson.startsWith "{\"sub\":\"54804518-4191-46b3-955c-ac631f953ed8\",\"iat\":100,"
#guard FiveGLean.TS29571.isValidJsonText exCca.claimsJson
#guard FiveGLean.TS29571.isValidJsonText (exCca.joseHeaderJson "ES256")
#guard Jwt.parse (exCca.compactSerialization "ES256" [1, 2, 3]) ==
  some (exCca.toJwt "ES256" [1, 2, 3])
#guard base64urlOfText "{}" == "e30"

-- 5.2.3.2.12 & 5.2.3.2.20 NRF URI headers
def exNrfParams : List NrfUriParam :=
  [ .nnrfDisc "https://nrf1.operator.com/nnrf-disc/v1"
  , .nnrfOauth2 "https://nrf1.operator.com/oauth2"
  , .oauth2RequestedServices [.nnrfDisc, .nnrfNfm] ]
#guard parseNrfUriHeader (printNrfUriHeader exNrfParams) == some exNrfParams
#guard checkNrfUriHeader exNrfParams == []
#guard checkNrfUriHeader [.oauth2RequestedServices [.nnrfDisc]] ≠ []
#guard checkNrfUriCallbackHeader [.nnrfDisc "https://nrf1.operator.com/nnrf-disc/v1"] == []
#guard checkNrfUriCallbackHeader [.nnrfNfm "https://nrf1.operator.com/nnrf-nfm/v1"] ≠ []

-- 5.2.3.2.13 Target-Nf-Id
def exTargetNf : TargetNfId := { nfinst := "54804518-4191-46b3-955c-ac631f953ed8", nfservinst := some "xyz" }
#guard TargetNfId.parse exTargetNf.print == some exTargetNf

-- 5.2.3.2.14 Max-Forward-Hops
#guard MaxForwardHops.parse "5; nodetype=scp" == some { hops := 5, nodeType := "scp" }
#guard MaxForwardHops.parse "100; nodetype=scp" == none

-- 5.2.3.2.15 Originating-Network-Id
#guard OriginatingNetworkId.parse "123-45" == some { mcc := "123", mnc := "45" }
#guard OriginatingNetworkId.parse "123-45-000007ed9d5" ==
  some { mcc := "123", mnc := "45", nid := some "000007ed9d5" }
#guard OriginatingNetworkId.parse "123-45; src: SEPP-sepp001.example.org" ==
  some { mcc := "123", mnc := "45",
         srcInfo := some { srcType := .sepp, srcFqdn := "sepp001.example.org" } }
#guard checkOriginatingNetworkId { mcc := "123", mnc := "45" } true ≠ []

-- 5.2.3.2.16 Access-Scope
def exScope : AccessScope := { tokens := ["nhss-ims-uecm", "nhss-ims-uecm:authorize:invoke"] }
#guard AccessScope.parse exScope.print == some exScope

-- 5.2.3.2.17 Access-Token
def exTok : AccessToken := { scheme := "Bearer", token := "eyJhbGciOiJSUzI1NiJ9" }
#guard AccessToken.parse exTok.print == some exTok

-- 5.2.3.2.19 Target-Nf-Group-Id
#guard TargetNfGroupId.parse "nfgid=\"udm-group-15\"" == some { nfgid := "udm-group-15" }

-- 5.2.3.2.21 NF-Peer-Info
def exPeer : NfPeerInfo :=
  { entries := [(.srcinst, "54804518-4191-46b3-955c-ac631f953ed8"),
                (.dstscp, "SCP-scp1.example.org")] }
#guard NfPeerInfo.parse exPeer.print == some exPeer
#guard checkNfPeerInfo exPeer == []
#guard checkNfPeerInfo { entries := [(.srcservinst, "s1")] } ≠ []
#guard checkNfPeerInfoDest { entries := [(.dstscp, "SCP-nofqdn")] } ≠ []
#guard checkNfPeerInfoFqdn { entries := [(.dstfqdn, "not an fqdn")] } true false false ≠ []
#guard checkNfPeerInfo { entries := [(.srcscp, "SCP-a.org")] } (senderIsScp := false) ≠ []

/-! ## Table 5.2.3.2.1-1: Request/response/forwarding checkers -/

#guard checkCustomHeaderCaps {} == []
#guard checkCustomRequest { needsPriority := true } { method := .get, path := "/" } ==
  [.missingMessagePriority]
#guard checkCustomRequest { isCallback := true, isIndirectComm := true }
  { method := .post, path := "/cb" } == [.missingCallbackHeader]
#guard checkCustomRequest { targetIsNoRedundancy := true }
  { method := .put, path := "/r",
    headers := [{ name := "3gpp-Sbi-Routing-Binding", value := "bl=nf-set; nfset=s1" }] } ==
  [.routingBindingOnNoRedundancyResource]
#guard checkCustomRequest { role := .nfConsumer, isCrossPlmnOrSnpn := true }
  { method := .get, path := "/" } == [.missingOriginatingNetworkId]
#guard checkCustomForwardedRequest
  { method := .post, path := "/cb", headers := [{ name := "3gpp-Sbi-Callback", value := "Cb1" }] }
  { method := .post, path := "/cb" } == [.callbackHeaderNotForwarded]
#guard checkCustomResponse { needsPriority := true } { status := 200 } == [.missingMessagePriority]
#guard checkCustomResponseWarnings { status := 200 } == [.missingNfPeerInfo]

/-! ## Tightened helper checks (clauses 5.2.3.1, 5.2.3.2) -/

#guard (checkRoutingBindingNfAndSet { bl := .nfInstance, params := [] }) ==
  ["missing nfinst for nf-instance"]
#guard (checkRoutingBindingService { bl := .nfServiceSet, params := [] }) ==
  ["missing nfserviceset for nfservice-set"]
#guard (checkRoutingBindingBackupAmf { bl := .nfSet, params := [(.backupamfinst, "a")] }) ==
  ["backupamfinst forbidden with bl=nf-set"]
#guard (checkBindingGroupParams { bl := .nfInstance, params := [], groupParams := [(.oldgroupid, "g0")] } false).length == 2
#guard (checkBindingUriBase { bl := .nfInstance, params := [], groupParams := [(.uribase, "https://x")] } false) ==
  ["uribase requires multi-context update and group=true"]
#guard (checkBindingNoRedundancy { bl := .nfSet, params := [], noRedundancy := true } false).length == 4
#guard (checkBindingNotifReceiver { bl := .nfInstance, params := [], notifReceiver := some "https://cb" } false) ==
  ["common notification URI requires correlationID fragment"]
#guard (checkBindingCallbackUriPrefix { bl := .nfInstance, params := [], callbackUriPrefix := some "no-slash" } true) ==
  ["callback-uri-prefix must be path-absolute"]
#guard (checkDiscoveryHeaderStyles [{ paramName := "snssais", value := "{}", style := .simple }] ["snssais"]).length == 1
#guard effectiveOciExtendRegTimer { timestamp := "t", validityPeriodSec := 10, reductionMetric := 5, scope := .nfInstance "i", extendRegTimer := some true } true false == some true
#guard effectiveOciExtendRegTimer { timestamp := "t", validityPeriodSec := 10, reductionMetric := 5, scope := .nfInstance "i", extendRegTimer := some true } false true == none
#guard (checkJoseX509Header (.x5u "")) == ["empty x5u URL"]
#guard (checkClientCredentialsClaims { joseHeader := .x5u "https://x", sub := "bad", iat := 10, exp := 5, aud := [] }).length == 3
#guard (checkNfPeerInfoSource { entries := [(.dstinst, "d")] } false false) ==
  ["missing source peer information"]
#guard (checkNfPeerInfoDest { entries := [(.dstservinst, "s1")] }) ==
  ["dstservinst requires dstinst"]
#guard (checkNfPeerInfoFqdn { entries := [(.dstfqdn, "a.example")] } false true false) ==
  ["dstfqdn only allowed in requests when destination NF instance ID is unknown"]
#guard isRoutingApiRootHeaderPermitted .targetApiRoot && isAuthOrNrfRequestHeaderPermitted .clientCredentials
#guard isHopOrNrfCallbackHeaderPermitted .maxForwardHops && isProducerOrControlHeaderPermitted .oci

-- non ASCII text is encoded as its UTF-8 octets
#guard pctEncode "é" == "%C3%A9"
#guard pctDecode "%C3%A9" == some "é"
#guard pctDecode "%E2%82%AC" == some "€"
#guard pctDecode "%C3" == none
#guard isSimpleUri "http://nrf.example/nnrf-disc/v1"
#guard !isSimpleUri "://"
#guard !isSimpleUri "http://a<b"

end FiveGLean.TS29500.ReqHeadersTests
