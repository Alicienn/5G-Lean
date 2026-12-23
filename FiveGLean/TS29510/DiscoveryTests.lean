/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Discovery

/-!
# TS 29.510: tests of the NRF NF discovery model (clause 5.3)
-/

namespace FiveGLean.TS29510.DiscoveryTests

def plmnHome : PlmnId := { mcc := "208", mnc := "01" }
def plmnPartner : PlmnId := { mcc := "208", mnc := "20" }

def amf1 : NfProfile :=
  { nfInstanceId := "11111111-1111-4111-8111-111111111111"
    nfType := "AMF"
    nfStatus := .registered
    nfServices := ["namf-comm", "namf-evts"]
    customInfo := some "amf-custom"
    other := [("ipv4Addresses", "10.0.0.1"), ("taiList", "t1"), ("allowedNfTypes", "AMF")] }

def amf2 : NfProfile :=
  { nfInstanceId := "22222222-2222-4222-8222-222222222222"
    nfType := "AMF"
    nfStatus := .suspended
    nfServices := ["namf-comm"] }

def smf1 : NfProfile :=
  { nfInstanceId := "33333333-3333-4333-8333-333333333333"
    nfType := "SMF"
    nfStatus := .registered
    nfServices := ["nsmf-pdusession"]
    other := [("vendorExt", "v1")] }

def nrf1 : NfProfile :=
  { nfInstanceId := "44444444-4444-4444-8444-444444444444"
    nfType := "NRF"
    nfStatus := .registered
    nfServices := ["nnrf-disc", "nnrf-nfm"]
    other := [("nfSetId", "set-1")] }

def baseNrf : NrfState :=
  { nfs :=
      [ (amf1.nfInstanceId, { profile := amf1, etag := 0 }),
        (amf2.nfInstanceId, { profile := amf2, etag := 0 }),
        (smf1.nfInstanceId, { profile := smf1, etag := 0 }),
        (nrf1.nfInstanceId, { profile := nrf1, etag := 0 }) ] }

def baseDisc : DiscState :=
  { nrf := baseNrf
    validityPeriod := 120
    nextHops :=
      [ { supiPrefix := "imsi-20801", targetNrfUri := "https://nrf3.example",
          source := .preconfigured } ]
    interPlmn :=
      { useTelescopicFqdn := true
        telescopicFqdn := some "nrf.hplmn.example"
        oauth2Required := false
        supportsIgnoredParams := true
        supportsIndComWithDel := true
        supportsIndComWoDel := true
        maxLimit := some 2
        maxPayloadSize := some 100
        maxPayloadSizeExt := some 500
        supportedResultFeatures := ["Enh-NF-Discovery"] }
    localScpRouting := [("domA", ["domB"])]
    peerScpRoutings := [[("domA", ["domB", "domC"]), ("domD", ["domA"])]]
    gpsiPlmnMap := [("msisdn-33600000001", plmnPartner)] }

-- PLMN helpers
#guard isSamePlmn plmnHome plmnHome
#guard !isSamePlmn plmnHome plmnPartner
#guard isInterPlmn plmnHome plmnPartner

-- core discovery filtering: only REGISTERED matching profiles are returned
#guard (baseNrf.discover { targetNfType := some "AMF" }).map (·.nfInstanceId)
  == [amf1.nfInstanceId]
#guard (baseNrf.discover { serviceName := some "nsmf-pdusession" }).map (·.nfInstanceId)
  == [smf1.nfInstanceId]
#guard (baseNrf.discover { targetNfInstanceIdList := some [amf1.nfInstanceId, smf1.nfInstanceId] }).length == 2
#guard (baseNrf.discover { limit := some 1 }).length == 1
#guard (baseNrf.discover (nrfSetQuery "set-1")).map (·.nfInstanceId) == [nrf1.nfInstanceId]

-- follow-up query with nrf-disc-uri
#guard (followUpQuery [amf1.nfInstanceId] (some "https://nrf-h") true).nrfDiscUri
  == some "https://nrf-h"
#guard (followUpQuery [amf1.nfInstanceId] (some "https://nrf-h") false).nrfDiscUri == none

-- BSF serviceScenarioInd filtering
def bsfA : BsfInfo := { key := "a", serviceScenarioInd := some "scen1" }
def bsfB : BsfInfo := { key := "b", serviceScenarioInd := some "scen2" }
def bsfC : BsfInfo := { key := "c", serviceScenarioInd := some "scen1" }
#guard (filterBsfInfoByScenario [bsfA, bsfB, bsfC] bsfA).map (·.key) == ["a", "c"]

-- cache reuse rules
def qAmf : DiscoveryQuery := { targetNfType := some "AMF" }
def qAmfSvc : DiscoveryQuery := { targetNfType := some "AMF", serviceName := some "namf-comm" }
def qSmf : DiscoveryQuery := { targetNfType := some "SMF" }
def cachedAmf : CachedResult :=
  { query := qAmf
    result := { validityPeriod := 60, nfInstances := [], completeNfInstances := [amf1] }
    expiresAt := 100
    isComplete := true }
#guard considerCache {} cachedAmf qAmf 50 == .reuseExact
#guard considerCache {} cachedAmf qAmf 101 == .queryNrf
#guard considerCache {} cachedAmf qAmfSvc 50 == .reuseAndFilter
#guard considerCache { allowSupersetReuse := false } cachedAmf qAmfSvc 50 == .queryNrf
#guard considerCache {} cachedAmf qSmf 50 == .queryNrf
-- Omitting a parameter of the cached query is not an extension of it (clause 5.3.2.2.1).
#guard !qAmf.extends { qAmf with dnn := some "internet" }
#guard !qAmf.extends { qAmf with supi := some "imsi-001010000000001" }
#guard { qAmf with dnn := some "internet" }.extends qAmf
#guard (scpCheckCachedAuth cachedAmf (fun p => p.nfType == "SMF")).isEmpty
#guard (scpCheckCachedAuth cachedAmf (fun p => p.nfType == "AMF")).length == 1

-- same-PLMN NFDiscover handler
#guard (discStep baseDisc (.nfDiscover qAmf)).2.code == 200
#guard (discStep baseDisc (.nfDiscover qAmf true true true)).2.code == 400
#guard (discStep baseDisc (.nfDiscover qAmf false false true)).2
  == discProblem 400 (some "INVALID_CLIENT")
#guard (discStep { baseDisc with allowedNfTypes := some ["SMF"] } (.nfDiscover qAmf)).2.code == 403
#guard (discStep { baseDisc with rejectUnauthorizedComplete := true }
  (.nfDiscover { qAmf with requestCompleteProfile := true } false true false)).2.code == 403

-- unauthorized complete profile falls back to stripping the authorization attributes when rejectUnauthorizedComplete = false
#guard match (doNfDiscover baseDisc { qAmf with requestCompleteProfile := true } false true false).body with
  | .searchResult r =>
    r.nfInstances.all (fun p => p.customInfo == some "amf-custom" &&
      (kvFind p.other "allowedNfTypes").isNone)
  | _ => false

-- authorization attributes are only in completeNfInstances, for an authorized complete-profile request
#guard match (doNfDiscover baseDisc qAmf).body with
  | .searchResult r =>
    !r.nfInstances.isEmpty && r.completeNfInstances.isEmpty &&
      r.nfInstances.all (fun p => (kvFind p.other "allowedNfTypes").isNone)
  | _ => false
#guard match (doNfDiscover baseDisc { qAmf with requestCompleteProfile := true }).body with
  | .searchResult r =>
    r.nfInstances.all (fun p => (kvFind p.other "allowedNfTypes").isNone) &&
      r.completeNfInstances.any (fun p => (kvFind p.other "allowedNfTypes").isSome)
  | _ => false
#guard match (doNfDiscover { baseDisc with completeProfileDiscovery := false }
    { qAmf with requestCompleteProfile := true }).body with
  | .searchResult r => r.completeNfInstances.isEmpty
  | _ => false

-- ignored unsupported query parameters and Enh-NF-Discovery map
#guard match (doNfDiscover baseDisc
    { targetNfType := some "AMF"
      requesterFeatures := ["Enh-NF-Discovery"]
      unsupportedParams := ["foo"]
      keyParams := ["foo"] }).body with
  | .searchResult r =>
    r.nfInstanceList.length == 1 && !r.keyParamsSupported { keyParams := ["foo"] }
  | _ => false

-- inter-PLMN discovery: missing target-plmn-list, OAuth2 check, IP stripping, query capping
#guard (doInterPlmnDiscover baseDisc qAmf).2 == (discProblem 400 (some "MANDATORY_QUERY_PARAM_MISSING")).2
#guard (doInterPlmnDiscover
  { baseDisc with interPlmn := { baseDisc.interPlmn with oauth2Required := true } }
  { qAmf with targetPlmnList := [plmnPartner] } false).code == 401
#guard match (doInterPlmnDiscover baseDisc { qAmf with targetPlmnList := [plmnPartner] }).body with
  | .searchResult r =>
    r.nfInstances.all (fun p => p.other.all (fun kv => !isIpAddrKey kv.1))
  | _ => false
#guard (buildInterPlmnResult 60 [amf1] .withDelegatedDisc [] false true (some "https://scp-h")).nfInstances.isEmpty
#guard (buildInterPlmnResult 60 [amf1] .withoutDelegatedDisc).indComWoDelDiscReq
#guard (adjustQueryForCache baseDisc.interPlmn
  { limit := some 10, maxPayloadSize := some 200,
    requesterFeatures := ["Enh-NF-Discovery", "Service-Map"] })
  == { limit := some 2, maxPayloadSize := some 100, maxPayloadSizeExt := some 500,
       requesterFeatures := ["Enh-NF-Discovery"] }

-- subscription-based routing
def routeCfg : PartnerRouteConfig :=
  { localPlmn := plmnHome
    routingIndicatorRoutes := [("ri-1", plmnPartner)]
    supiPrefixRoutes := [("imsi-20820", plmnPartner)] }
#guard routeToPartnerPlmn routeCfg { targetNfType := some "AUSF", routingIndicator := some "ri-1" }
  == some plmnPartner
#guard routeToPartnerPlmn routeCfg { targetNfType := some "UDM", supi := some "imsi-2082012345" }
  == some plmnPartner
#guard routeToPartnerPlmn routeCfg { targetNfType := some "SMF", dnn := some "internet.mnc20.mcc208.gprs" }
  == some { mcc := "208", mnc := "20" }
#guard routeToPartnerPlmn routeCfg { targetNfType := some "SMF", dnn := some "internet.mnc01.mcc208.gprs" }
  == none

-- intermediate redirect/forward and target PLMN resolution
#guard doIntermediateRedirect baseDisc { supi := some "imsi-2080100001" }
  == { code := 307, location := some "https://nrf3.example" }
#guard (doIntermediateRedirect baseDisc { supi := some "imsi-99999" }).code == 404
#guard (doIntermediateForward baseDisc { supi := some "imsi-2080100001" }).1
  == some "https://nrf3.example"
#guard needsTargetPlmnResolution { gpsi := some "msisdn-33600000001", targetNwResolution := true }
#guard (doTargetPlmnResolution baseDisc
  { targetNfType := some "AMF", gpsi := some "msisdn-33600000001",
    targetNwResolution := true }).code == 200
#guard (doTargetPlmnResolution baseDisc { targetNwResolution := false }).code == 400

-- SCP domain routing info get, subscribe, notify, unsubscribe
#guard (doScpRoutingGet baseDisc true).body == .scpRouting [("domA", ["domB"])]
#guard match (doScpRoutingGet baseDisc false).body with
  | .scpRouting info =>
    kvFind info "domA" == some ["domB", "domC"] && kvFind info "domD" == some ["domA"]
  | _ => false
#guard (doScpRoutingSubscribe baseDisc { callbackUri := "" } 10).2.code == 400
#guard match doScpRoutingSubscribe baseDisc { callbackUri := "https://scp/cb", localInd := true } 10 with
  | (st1, resp) =>
    resp.code == 201 && resp.location == some (scpSubLocation "sub-1") &&
    (match resp.body with
      | .scpSub sub =>
        isSubscriptionValid sub 100 &&
        (buildScpRoutingNotify sub [("domA", [])]).localInd &&
        handleScpRoutingNotifyResponse 204 &&
        !handleScpRoutingNotifyResponse 500 &&
        (doScpRoutingUnsubscribe st1 { subId := sub.subId }).2 == { code := 204, body := .empty }
      | _ => false)

-- global redirect and internal error
#guard (discStep { baseDisc with nrf := { cfg := { redirectTo := some "https://nrf-alt" } } }
  (.nfDiscover qAmf)).2 == { code := 307, location := some "https://nrf-alt" }
#guard (discStep { baseDisc with nrf := { cfg := { internalError := true } } }
  (.nfDiscover qAmf)).2.code == 500

-- request metadata helper checks
#guard discRequestMethod (.nfDiscover qAmf) == "GET"
#guard discRequestMethod (.scpRoutingSubscribe { callbackUri := "https://scp/cb" } 0) == "POST"
#guard discRequestMethod (.scpRoutingUnsubscribe { subId := "sub-1" }) == "DELETE"
#guard discRequestUri (.scpRoutingGet true) == "/nnrf-disc/v1/scp-domain-routing-info?local=true"
#guard discRequestUri (.scpRoutingUnsubscribe { subId := "sub-1" }) == scpSubLocation "sub-1"
#guard isForwardNextHopValid { supiPrefix := "imsi-208", targetNrfUri := "https://nrf3", source := .registered }

end FiveGLean.TS29510.DiscoveryTests
