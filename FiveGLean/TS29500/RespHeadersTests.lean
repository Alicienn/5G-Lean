/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.RespHeaders

/-!
# TS 29.500: tests for custom headers, HTTP/2 management, retries, query handling, and URL encoding
-/

namespace FiveGLean.TS29500.RespHeadersTests

/-! ## Table 5.2.3.3-1 custom header catalog -/

example : optionalCustomHeaders.length = 13 := by decide
example : optionalCustomHeaders.Nodup := by decide
example : (optionalCustomHeaders.map CustomHeaderName.toLower).Nodup := by decide

/-! ## 5.2.3.3.2 `3gpp-Sbi-Sender-Timestamp` -/

def exTimestamp : SenderTimestamp :=
  { dayName := .sun, day := 4, month := .aug, year := 2019,
    hour := 8, minute := 49, second := 37, millis := 845 }

#guard exTimestamp.isValid == true
#guard exTimestamp.print == "Sun, 04 Aug 2019 08:49:37.845 GMT"
#guard SenderTimestamp.parse exTimestamp.print == some exTimestamp
#guard SenderTimestamp.parse "Sun, 04 Aug 2019 25:00:00.000 GMT" == none
#guard SenderTimestamp.parse "Mon, 04 Aug 2019 08:00:00.000 GMT" == none
#guard SenderTimestamp.parse "Sun, 31 Feb 2019 08:00:00.000 GMT" == none
#guard (SenderTimestamp.parse "Thu, 29 Feb 2024 08:00:00.000 GMT").isSome
#guard (SenderTimestamp.parse "Sat, 01 Jan 2000 00:00:00.000 GMT").isSome
#guard measureSignalingDelayMs 1000 1125 == some 125
#guard measureSignalingDelayMs 2000 1000 == none
#guard isTimestampApproxAccurate 1000 1050 100 == true
#guard isTimestampApproxAccurate 1000 1200 100 == false

/-! ## 5.2.3.3.3 `3gpp-Sbi-Max-Rsp-Time` -/

#guard MaxRspTime.parse "10000" == some { millis := 10000 }
#guard (MaxRspTime.parse (MaxRspTime.print { millis := 2500 })) == some { millis := 2500 }
#guard MaxRspTime.parse "100000" == none
#guard MaxRspTime.parse "" == none

/-! ## 5.2.3.3.4 `3gpp-Sbi-Correlation-Info` -/

def exCorr : List CorrelationInfo :=
  [ { ctype := .imsi, cvalue := "345012123123123" }
  , { ctype := .msisdn, cvalue := "1234567890" } ]

#guard exCorr.all CorrelationInfo.isValid == true
#guard printCorrelationInfoList exCorr == "imsi-345012123123123; msisdn-1234567890"
#guard parseCorrelationInfoList (printCorrelationInfoList exCorr) == some exCorr
#guard checkImpuCvalue .sipUri "sip:alice@ims.example" == true
#guard checkImpuCvalue .telUri "tel:+123456789" == true
#guard checkImpuCvalue .sipUri "tel:+123456789" == false

/-! ## 5.2.3.3.5 `3gpp-Sbi-Alternate-Chf-Id` -/

def exChfId : AlternateChfId :=
  { nfInst := "54804518-4191-46b3-955c-ac631f953ed8", role := .secondary }

#guard exChfId.isValid == true
#guard exChfId.print == "nfinst=54804518-4191-46b3-955c-ac631f953ed8; secondary"
#guard AlternateChfId.parse exChfId.print == some exChfId
#guard AlternateChfId.parse "nfinst=not-a-uuid; primary" == none

/-! ## 5.2.3.3.6 `3gpp-Sbi-Notif-Accepted-Encoding` -/

def exEnc : List AcceptEncodingItem :=
  [ { coding := "gzip", qMillis := some 1000 }
  , { coding := "identity", qMillis := some 500 }
  , { coding := "*", qMillis := some 0 } ]

#guard exEnc.all AcceptEncodingItem.isValid == true
#guard parseAcceptEncoding (printAcceptEncoding exEnc) == some exEnc
#guard parseAcceptEncoding "gzip;q=1.0, identity;q=0.5, *;q=0" == some exEnc

/-! ## 5.2.3.3.7 `3gpp-Sbi-Consumer-Info` -/

def exConsumer : ConsumerInfoEntry :=
  { service := "nsmf-pdusession"
    apiVersions := [1, 2]
    supportedFeatures := some "0F"
    callbackUriPrefix := some "/servinst123"
    intraPlmnCallbackRoot := some { scheme := .https, authority := "operator.com" }
    intermediateNf := true }

#guard exConsumer.isValid == true
#guard parseConsumerInfo (printConsumerInfo [exConsumer]) == some [exConsumer]
#guard consumerCallbackPrefixesUnique
  [⟨"amf-1", "amf.example", "/a"⟩, ⟨"amf-2", "amf.example", "/b"⟩] == true
#guard consumerCallbackPrefixesUnique
  [⟨"amf-1", "amf.example", "/a"⟩, ⟨"amf-2", "AMF.example", "/a"⟩] == false
#guard consumerCallbackPrefixesUnique
  [⟨"amf-1", "amf.example", "/a"⟩, ⟨"amf-1", "amf.example", "/a"⟩] == true

/-! ## 5.2.3.3.8 `3gpp-Sbi-Response-Info` -/

def exRespInfo : ResponseInfo :=
  [ .requestRetransmitted true
  , .nfInst "54804518-4191-46b3-955c-ac631f953ed8"
  , .contextTransferred false
  , .noRetry true ]

#guard parseResponseInfo (printResponseInfo exRespInfo) == some exRespInfo
#guard checkResponseInfo exRespInfo == []
#guard checkResponseInfo [.nfInst "54804518-4191-46b3-955c-ac631f953ed8"] == []
#guard checkResponseInfo [.nfInst "amf-1"] == [.invalidNfInstId "amf-1"]
#guard addAttemptedTargets 504 [.requestRetransmitted true] [.nfSet "set1"] ==
  [.requestRetransmitted true, .nfSet "set1"]
#guard addAttemptedTargets 504 [.requestRetransmitted false] [.nfSet "set1"] ==
  [.requestRetransmitted false]
#guard contextTransferredParam 307 true == none
#guard contextTransferredParam 500 false == some (.contextTransferred false)
#guard responseInfoAllowsRetry exRespInfo == false
#guard responseInfoContextTransferred [.contextTransferred true] == true

/-! ## 5.2.3.3.10 `3gpp-Sbi-Selection-Info` -/

def exSelInfo : SelectionInfo :=
  [ { reselection := some true
      criteria :=
        [ (.notSelectNfServInst, "xyz1")
        , (.notSelectNfInst, "87654321-4191-46b3-955c-ac631f953ed8") ] }
  , { reselection := some true
      criteria :=
        [ (.notSelectNfServInst, "abc1")
        , (.notSelectNfInst, "12345678-4191-46b3-955c-ac631f953ed8") ] } ]

#guard parseSelectionInfo (printSelectionInfo exSelInfo) == some exSelInfo
#guard checkSelectionInfo exSelInfo == []
#guard checkSelectionInfo [{ reselection := some true }, { reselection := some false }] ==
  [.inconsistentReselectionValues]
#guard checkSelectionInfo [{ criteria := [(.notSelectNfServInst, "xyz1")] }] ==
  [.nfServInstWithoutScope]

def candA : NfCandidate :=
  { nfInst := "87654321-4191-46b3-955c-ac631f953ed8", nfServInst := "xyz1",
    nfSet := "set1", nfServiceSet := "sset1" }
def candB : NfCandidate :=
  { nfInst := "87654321-4191-46b3-955c-ac631f953ed8", nfServInst := "xyz2",
    nfSet := "set1", nfServiceSet := "sset1" }
def candC : NfCandidate :=
  { nfInst := "99999999-4191-46b3-955c-ac631f953ed8", nfServInst := "ok1",
    nfSet := "set2", nfServiceSet := "sset2" }

#guard scpApplySelectionInfo exSelInfo candA.nfInst [candA, candB, candC] == [candC]
#guard scpApplySelectionInfo
  [{ criteria := [(.notSelectNfInst, candA.nfInst)] }] candC.nfInst [candA, candC] == [candC]
#guard scpSelectionCandidates true exSelInfo (some "a") "r" (fun _ => candA.nfInst) none none
  [candA, candB, candC] == [candC]
#guard scpSelectionCandidates false exSelInfo (some "a") "r" (fun _ => candA.nfInst)
  (some fun c => c.nfSet == "set1") none [candA, candB, candC] == [candA, candB]

/-! ## 5.2.3.3.11 `3gpp-Sbi-Interplmn-Purpose` -/

def exPurpose : InterplmnPurposeHeader :=
  { purpose := .roaming, additionalInfo := "usecaseA" }

#guard exPurpose.print == "ROAMING: usecaseA"
#guard InterplmnPurposeHeader.parse exPurpose.print == some exPurpose
#guard seppEvaluateInterplmnPurpose (fun h => h.purpose == .roaming) (some exPurpose) == true
#guard seppEvaluateInterplmnPurpose (fun h => h.purpose == .smsInterconnect) (some exPurpose) ==
  false
#guard seppEvaluateInterplmnPurpose (fun h => h.additionalInfo == "other") (some exPurpose) ==
  false

/-! ## 5.2.3.3.12 `3gpp-Sbi-Request-Info` -/

def exReqInfo : RequestInfo :=
  [ .retrans true
  , .redirect true
  , .reason .temporaryRejectionCause
  , .receivedRejectionCause "INSUFFICIENT_RESOURCES"
  , .idempotencyKey "54804518-4191-46b3-955c-ac631f953ed8" ]

#guard parseRequestInfo (printRequestInfo exReqInfo) == some exReqInfo
#guard checkRequestInfo exReqInfo == []
#guard checkRequestInfo [.retrans false] == [.retransMustBeTrue]
#guard checkRequestInfo [.receivedRejectionCause "INSUFFICIENT_RESOURCES"] ==
  [.receivedCauseWithoutTempRejection]
#guard checkRequestInfo [.redirectionCause "NF shutting down"] ==
  [.redirectionCauseWithout3xxRedirect]
#guard exReqInfo.idempotencyKey? == some "54804518-4191-46b3-955c-ac631f953ed8"

/-! ## 5.2.3.3.13 - 5.2.3.3.15 -/

#guard RetryInfo.parse "no-retries" == some .noRetries
#guard scpMayRetry (some .noRetries) == false
#guard scpMayRetry none == true

def exScopes : OtherAccessScopes :=
  { tokens := ["nudm-sdm", "nudm-sdm:am-data:read"] }

#guard OtherAccessScopes.parse exScopes.print == some exScopes
#guard otherAccessScopesDisjoint ["nudm-uecm"] exScopes == true
#guard otherAccessScopesDisjoint ["nudm-sdm"] exScopes == false

def exRestrict : BindingNotifyRestricted :=
  { callbackRoot := some { scheme := .https, authority := "cb.example", pathPrefix := some "/p1" }
    callbackUriPrefix := some "/p1" }

#guard BindingNotifyRestricted.parse exRestrict.print == some exRestrict
#guard ({} : BindingNotifyRestricted).restrictsAll == true
#guard exRestrict.restrictsAll == false

/-! ## 5.2.4, 5.2.5, 5.2.6 -/

#guard checkHttp2ErrorCaps {} == true
#guard checkHttp2ErrorCaps { supportsStreamError := false } == false

#guard canServerPush { producerSupportsPush := true, settingsEnablePush := true } == true
#guard canServerPush (disableServerPush { producerSupportsPush := true, settingsEnablePush := true }) == false

def exConn : Http2Conn :=
  { id := 1, nextStreamId := 5, activeStreams := [1, 3] }

#guard mustRemainOpenWhileDraining (initiateGracefulShutdown exConn 3) == true
#guard mustRemainOpenWhileDraining (initiateGracefulShutdown { exConn with activeStreams := [5] } 3) == false
#guard canSendPing true false (some 100) 159 == false
#guard canSendPing true false (some 100) 160 == true
#guard canSendPing false false none 10 == false
#guard canSendPing false true none 10 == true
#guard respondToPing false == true
#guard respondToPing true == false
#guard (handleServerConnFailure exConn).state == .failed

#guard checkConnPool { peerHost := "amf.example", peerPort := 443, conns := [exConn] } == []
#guard checkConnPool { peerHost := "amf.example", peerPort := 443, maxConnsSupported := 1 } ==
  [.fewerThanTwoConnectionsSupported]
#guard checkConnPool { peerHost := "amf.example", peerPort := 443, pingIntervalPolicySec := some 30 } ==
  [.pingIntervalTooShort 30]

/-! ## 5.2.8 Retries and idempotency -/

#guard decideRetry { method := .get } == .retrySameServer
#guard decideRetry { method := .post } == .doNotRetry
#guard decideRetry { method := .post, unprocessed := .goawayStreamAbove 7 5 } == .retrySameServer
#guard decideRetry { method := .post, unprocessed := .rstRefusedStream } == .retrySameServer
#guard decideRetry { method := .get, initialServerOverloaded := true, alternativeAvailable := true } ==
  .retryAlternativeServer
#guard decideRetry { method := .get, allServersOverloaded := true } == .doNotRetry
#guard decideRetry { method := .get, retriesDone := 3, maxRetries := 3 } == .doNotRetry
#guard decideRetry { method := .get, retryInfoHeader := some .noRetries } == .doNotRetry

#guard checkClientIdempotency true .post false none (some "k1") [] == true
#guard checkClientIdempotency true .post false none (some "k1") ["k1"] == false
#guard checkClientIdempotency true .post true (some "k1") (some "k1") ["k1"] == true
#guard checkClientIdempotency true .post true (some "k1") (some "k2") ["k1"] == false
#guard scpForwardIdempotencyKey exReqInfo true exReqInfo == true
#guard serverLookupIdempotency [{ key := "k1", recordedAtSec := 100, responseStatus := 201 }] "k1" 150 60 ==
  some 201
#guard serverLookupIdempotency [{ key := "k1", recordedAtSec := 100, responseStatus := 201 }] "k1" 160 60 ==
  none

/-! ## 5.2.9 Unsupported query parameters -/

#guard handleUnsupportedQueryParams .get ["foo"] == .ignoreAndProcess
#guard match handleUnsupportedQueryParams .get ["foo"] (some "0F") true with
  | .reject resp body =>
    resp.status == 400 && body.problem.cause == some "INVALID_QUERY_PARAM" &&
    body.problem.invalidParamNames == ["foo"] && body.supportedFeatures == some "0F"
  | .ignoreAndProcess => false
#guard match handleUnsupportedQueryParams .post ["bar", "baz"] (some "01") with
  | .reject resp body =>
    resp.status == 400 && body.problem.cause == some "INVALID_QUERY_PARAM" &&
    body.problem.invalidParamNames == ["bar", "baz"] && body.supportedFeatures == some "01"
  | .ignoreAndProcess => false

/-! ## 5.2.10 URL encoding and round-trip -/

#guard encodeUriComponent "a b/c?d=e&f%g+{h}" == "a%20b%2Fc%3Fd%3De%26f%25g%2B%7Bh%7D"
#guard decodeUriComponent (encodeUriComponent "a b/c?d=e&f%g+{h}!") == some "a b/c?d=e&f%g+{h}!"
#guard encodeFormUrlEncoded "a b+c&d/e" == "a+b%2Bc%26d%2Fe"
#guard decodeFormUrlEncoded (encodeFormUrlEncoded "a b+c&d/e") == some "a b+c&d/e"
#guard encodeStringArrayQueryParam ["a,b", "c d"] == "a%2Cb,c%20d"

example : uriComponentReservedBytes.length = 22 := by decide
example : formUrlEncodedReservedBytes.length = 15 := by decide

/-! ## Tightened helper checks (clauses 5.2.3.3, 5.2.6, 5.2.8) -/

#guard checkSelectionReselection [{ reselection := some true }, { reselection := some false }] ==
  [.inconsistentReselectionValues]
#guard checkSelectionExclusions [{ criteria := [(.notSelectNfServInst, "s1")] }] ==
  [.nfServInstWithoutScope]
#guard checkRequestInfoFlags [.retrans false, .redirect false] ==
  [.retransMustBeTrue, .redirectMustBeTrue]
#guard requestInfoFlags true false == [.retrans true] && requestInfoFlags false false == []
#guard checkRequestInfo (previousInstanceInfo .unreachable (some "i") none) == []
#guard checkClientIdempotency false .post false none none [] &&
  !checkClientIdempotency true .post false none none []
#guard !otherAccessScopesDisjoint [] { tokens := [] }
#guard checkRequestInfoCausesAndIds [.redirectionCause "c"] ==
  [.redirectionCauseWithout3xxRedirect]
#guard checkConnPoolExchangeAndPing { peerHost := "nf.example", peerPort := 443, supportsReqRespExchange := false } ==
  [.missingReqRespExchange]
#guard checkConnPoolConnections { peerHost := "nf.example", peerPort := 443, maxConnsSupported := 1 } ==
  [.fewerThanTwoConnectionsSupported]
#guard isRetrySafe { method := .get } && !isRetrySafe { method := .post }

end FiveGLean.TS29500.RespHeadersTests
