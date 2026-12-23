/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Subscription

/-!
# TS 29.510: tests of NRF subscriptions, notifications, listing and shared data retrieval
-/

namespace FiveGLean.TS29510.SubscriptionTests

def amfId : String := "4947a69a-f61b-4bc1-b9da-47c9c5d14b64"
def smfId : String := "11111111-2222-4333-8444-555555555555"
def udmId : String := "22222222-3333-4444-9555-666666666666"
def sd1 : String := "0a0a0a0a-1b1b-4c1c-8d1d-2e2e2e2e2e2e"
def sd2 : String := "0b0b0b0b-2c2c-4d2d-9e2e-3f3f3f3f3f3f"

def amfProf : NfProfile :=
  { nfInstanceId := amfId
    nfType := "AMF"
    nfServices := ["namf-comm"]
    other := [("allowedNfTypes", "SMF,PCF")] }

def smfProf : NfProfile :=
  { nfInstanceId := smfId
    nfType := "SMF"
    nfServices := ["nsmf-pdusession"]
    other := [("allowedNfTypes", "AMF")] }

def udmProf : NfProfile :=
  { nfInstanceId := udmId
    nfType := "UDM"
    nfServices := ["nudm-sdm"]
    other := [("allowedNfTypes", "AUSF")] }

def smfAuth : SubAuthContext := { reqNfType := some "SMF", tlsCertNfType := some "SMF" }
def scpAuth : SubAuthContext :=
  { reqNfType := some "SMF", completeProfileAuthorized := true }

def st0 : SubState := {}

-- 1. Same-PLMN subscription creation, TLS check, missing URI, and complete profile access
def amfSubData : SubData :=
  { nfStatusNotificationUri := "https://smf1/notif"
    subscrCond := .nfType "AMF"
    validityTime := some 1000
    auth := smfAuth }

def rSub1 := subStep st0 (.subscribe (some amfSubData))
#guard rSub1.2.1.code == 201
#guard rSub1.2.1.location == some "/nnrf-nfm/v1/subscriptions/sub1"
def st1 : SubState := rSub1.1

-- Missing callback URI -> 400
#guard (subStep st0 (.subscribe (some { amfSubData with nfStatusNotificationUri := "" }))).2.1.code == 400
-- TLS cert mismatch -> 400 INVALID_CLIENT
#guard (subStep st0 (.subscribe (some { amfSubData with
    auth := { reqNfType := some "SMF", tlsCertNfType := some "PCF" } }))).2.1 ==
  subProblem 400 (some "INVALID_CLIENT")

-- Complete-profile subscription: unauthorized accepted without allowedXXX by default, or rejected if configured
def compReq : SubData := { amfSubData with completeProfileSubscription := true }
#guard (subStep st0 (.subscribe (some compReq))).2.1.code == 201
#guard ((subStep st0 (.subscribe (some compReq))).1.subs.head?.map (·.2.completeProfileGranted)) == some false
#guard (subStep { st0 with subCfg := { rejectUnauthorizedCompleteProfile := true } }
    (.subscribe (some compReq))).2.1.code == 403
#guard ((subStep st0 (.subscribe (some { compReq with auth := scpAuth }))).1.subs.head?.map
    (·.2.completeProfileGranted)) == some true

-- 2. Registration notification: matching subscriber notified, allowedXXX stripped unless complete-profile granted
def rRegAmf := subStep st1 (.putNf amfId (some amfProf))
#guard rRegAmf.2.1.code == 201
#guard rRegAmf.2.2.length == 1
#guard (rRegAmf.2.2.head?.map (·.event)) == some .nfRegistered
#guard (rRegAmf.2.2.head?.map (·.callbackUri)) == some "https://smf1/notif"
#guard (rRegAmf.2.2.head?.bind (·.nfProfile) |>.map (·.other)) == some []

-- Complete-profile subscriber receives allowedNfTypes
def stComp : SubState := (subStep st0 (.subscribe (some { compReq with auth := scpAuth }))).1
#guard ((subStep stComp (.putNf amfId (some amfProf))).2.2.head?.bind (·.nfProfile) |>.map
    (·.other)) == some [("allowedNfTypes", "SMF,PCF")]

-- Non-matching NF type generates no notification
#guard (subStep st1 (.putNf udmId (some udmProf))).2.2.isEmpty

-- 3. Profile change: status change, authorization flip vs non-flip, condition entry/exit
def stWithAmf : SubState := rRegAmf.1
-- Status change -> NF_PROFILE_CHANGED
def rStatus := subStep stWithAmf (.patchNf amfId [.replaceStatus .suspended] none)
#guard rStatus.2.2.length == 1
#guard (rStatus.2.2.head?.map (·.event)) == some .nfProfileChanged
#guard (rStatus.2.2.head?.map (·.conditionEvent)) == some none

-- Auth change that keeps SMF allowed -> NO notification
def rAuthSame := subStep stWithAmf (.patchNf amfId [.replaceOther "allowedNfTypes" "SMF,AUSF"] none)
#guard rAuthSame.2.2.isEmpty

-- Auth change that revokes SMF -> NF_PROFILE_CHANGED with conditionEvent = nfRemoved
def rAuthRevoke := subStep stWithAmf (.patchNf amfId [.replaceOther "allowedNfTypes" "AUSF"] none)
#guard rAuthRevoke.2.2.length == 1
#guard (rAuthRevoke.2.2.head?.map (·.conditionEvent)) == some (some .nfRemoved)

-- Auth change that restores SMF -> NF_PROFILE_CHANGED with conditionEvent = nfAdded
def rAuthRestore := subStep rAuthRevoke.1 (.patchNf amfId [.replaceOther "allowedNfTypes" "SMF,AUSF"] none)
#guard rAuthRestore.2.2.length == 1
#guard (rAuthRestore.2.2.head?.map (·.conditionEvent)) == some (some .nfAdded)

-- Condition entry/exit by service name
def svcSub : SubData :=
  { nfStatusNotificationUri := "https://c/svc"
    subscrCond := .serviceName "namf-evts"
    auth := smfAuth }
def stSvc : SubState := (subStep stWithAmf (.subscribe (some svcSub))).1
def rAddSvc := subStep stSvc (.patchNf amfId [.addService "namf-evts"] none)
#guard rAddSvc.2.2.any (fun n => n.subscriptionId == "sub2" && n.conditionEvent == some .nfAdded)
def rRemSvc := subStep rAddSvc.1 (.patchNf amfId [.removeService "namf-evts"] none)
#guard rRemSvc.2.2.any (fun n => n.subscriptionId == "sub2" && n.conditionEvent == some .nfRemoved)

-- 4. Deregistration notification and subscription removal
def rDereg := subStep stWithAmf (.deleteNf amfId)
#guard rDereg.2.1.code == 204
#guard rDereg.2.2.length == 1
#guard (rDereg.2.2.head?.map (·.event)) == some .nfDeregistered

-- Unsubscribe: 204, unknown 404, removed subscriber receives no further notifications
def rUnsub := subStep st1 (.unsubscribe "sub1")
#guard rUnsub.2.1 == { code := 204 }
#guard (subStep rUnsub.1 (.unsubscribe "sub1")).2.1.code == 404
#guard (subStep rUnsub.1 (.putNf amfId (some amfProf))).2.2.isEmpty

-- Expiry stops notifications
#guard (subStep { st1 with now := 1000 } (.putNf amfId (some amfProf))).2.2.isEmpty

-- 5. Subscription validity-time update (204 accepted, 200 capped, 400 invalid patch)
#guard (subStep st1 (.updateSub "sub1" (some (.replaceValidity 2000)))).2.1 == { code := 204 }
#guard (subStep st1 (.updateSub "sub1" (some (.replaceValidity 200000)))).2.1.code == 200
#guard (subStep st1 (.updateSub "sub1" (some (.otherAttr "/nfStatusNotificationUri" "x")))).2.1.code == 400

-- 6. Inter-PLMN subscription ID encoding, stateless serving NRF, HPLMN routing tag
def plmn1 : SubPlmnId := { mcc := "123", mnc := "456" }
def snpn1 : SubPlmnId := { mcc := "321", mnc := "654", nid := some "023f245ac42" }
#guard formatInterPlmnSubId plmn1 "subs987654" == "123456-subs987654"
#guard formatInterPlmnSubId snpn1 "subs987654" == "321654-x3Lf57A:nid=023f245ac42:subs987654"
#guard parseInterPlmnSubId "123456-subs987654" == some (plmn1, "subs987654")
#guard parseInterPlmnSubId "321654-x3Lf57A:nid=023f245ac42:subs987654" == some (snpn1, "subs987654")
#guard resolveInterPlmnOrigId "123456-nrf2:subs987654" == some (plmn1, some "nrf2", "subs987654")

def homeRes201 : SubResponse :=
  { code := 201
    body := .subscription
      { subscriptionId := "subs987654", data := amfSubData, validityTime := 500,
        completeProfileGranted := false } }
def rInter := subStep { st0 with subCfg := { apiRoot := "https://vnrf" } }
  (.subscribeInterPlmn (some { amfSubData with plmnId := some plmn1 }) "subs987654" homeRes201)
#guard rInter.2.1.code == 201
#guard rInter.2.1.location == some "https://vnrf/nnrf-nfm/v1/subscriptions/123456-subs987654"
#guard rInter.1.subs.isEmpty

-- 7. OAuth2 required for home NRF -> 401 when no token
#guard (subStep { st0 with subCfg := { homeOAuthRequired := true } }
  (.subscribeInterPlmn (some { amfSubData with plmnId := some plmn1 }) "s1" homeRes201)).2.1.code == 401

-- 8. Intermediate forwarding and redirecting NRF
def rFwd := subStep { st0 with subCfg := { nextHopNrf := some "https://nrf2" } }
  (.subscribeForward (some amfSubData) { code := 201, location := some "https://nrf2/nnrf-nfm/v1/subscriptions/s9" })
#guard rFwd.2.1.code == 201
#guard rFwd.2.1.location == some "https://nrf2/nnrf-nfm/v1/subscriptions/s9"
#guard doSubscribeRedirectHop "https://nrf3" == { code := 307, location := some "https://nrf3" }

-- 9. Consumer delta handling and callback responses
def cs0 : SubConsumerState :=
  { validCallbackUris := ["https://smf1/notif"]
    knownServices := [(amfId, ["namf-comm"])] }
def csAfter := applyDeltas cs0 amfId
  [.modifyService "namf-unknown" "v2", .modifyService "namf-comm" "v2", .addService "namf-loc"]
#guard kvFind csAfter.serviceDetails (amfId ++ "/namf-unknown") == none
#guard kvFind csAfter.serviceDetails (amfId ++ "/namf-comm") == some "v2"
#guard kvFind csAfter.knownServices amfId == some ["namf-comm", "namf-loc"]

def sampleNotif : SubNotification :=
  { subscriptionId := "sub1", callbackUri := "https://smf1/notif", event := .nfProfileChanged,
    nfInstanceId := amfId, nfInstanceUri := nfLocation amfId, senderNrfId := "nrf-home" }
#guard (consumerReceiveNotif cs0 sampleNotif).2.code == 204
#guard (consumerReceiveNotif cs0 { sampleNotif with callbackUri := "https://bad" }).2.code == 404
#guard (consumerReceiveNotif { cs0 with redirectTo := some "https://c2" } sampleNotif).2.code == 307

-- 10. NFListRetrieval and NFProfileRetrieval
def stTwo : SubState := (subStep (subStep st0 (.putNf amfId (some amfProf))).1
  (.putNf smfId (some smfProf))).1
#guard (subStep stTwo (.listNfs none none smfAuth true)).2.1 ==
  { code := 200, body := .nfLinks [nfLocation smfId, nfLocation amfId] 2 }
#guard (subStep stTwo (.listNfs (some "AMF") none smfAuth true)).2.1 ==
  { code := 200, body := .nfLinks [nfLocation amfId] 1 }
#guard (subStep stTwo (.listNfs none (some 1) smfAuth true)).2.1 ==
  { code := 200, body := .nfLinks [nfLocation smfId] 2 }
#guard (subStep stTwo (.listNfs none none { listRetrievalAllowed := false } true)).2.1.code == 403
#guard (subStep stTwo (.listNfs none none smfAuth false)).2.1.code == 400
#guard (subStep stTwo (.getNfProfile amfId smfAuth)).2.1.code == 200
#guard (subStep stTwo (.getNfProfile amfId { forbiddenProfileIds := [amfId] })).2.1.code == 403

-- 11. SharedDataRetrieval and SharedDataListRetrieval (with higher-level fallback and partial 200)
def stSd : SubState :=
  { subCfg := { higherLevelShared := [(sd2, { content := [("k2", "v2")], etag := 0 })] } }
def stSd1 : SubState := (subStep stSd (.putShared sd1 (some [("k1", "v1")]) true)).1
#guard (subStep stSd1 (.getSharedData sd1)).2.1 ==
  { code := 200, body := .shared sd1 [("k1", "v1")] }
#guard (subStep stSd1 (.getSharedData sd2)).2.1 ==
  { code := 200, body := .shared sd2 [("k2", "v2")] }
#guard (subStep stSd1 (.getSharedData "unknown")).2.1.code == 404
#guard (subStep stSd1 (.getSharedDataList [sd1, sd2, "unknown"])).2.1 ==
  { code := 200, body := .sharedList [(sd1, [("k1", "v1")]), (sd2, [("k2", "v2")])] }

-- 12. Shared data change subscription and notification
def sdSub : SubData :=
  { nfStatusNotificationUri := "https://c/sd"
    subscrCond := .sharedDataIds [sd1]
    auth := smfAuth }
def stSdSub : SubState := (subStep stSd1 (.subscribe (some sdSub))).1
#guard (subStep stSdSub (.patchShared sd1 [.set "k1" "v2"] none true)).2.2.length == 1
#guard ((subStep stSdSub (.patchShared sd1 [.set "k1" "v2"] none true)).2.2.head?.map (·.event))
  == some .sharedDataChanged

-- 13. Redirection and internal error
#guard (subStep { st0 with subCfg := { redirectTo := some "https://nrf-alt" } }
    (.unsubscribe "sub1")).2.1 == { code := 307, location := some "https://nrf-alt" }
#guard (subStep { st0 with subCfg := { internalError := true } }
    (.unsubscribe "sub1")).2.1.code == 500

-- 14. Request metadata helper checks
#guard subRequestMethod (.subscribe (some amfSubData)) == "POST"
#guard subRequestMethod (.updateSub "sub1" none) == "PATCH"
#guard subRequestMethod (.unsubscribe "sub1") == "DELETE"
#guard subRequestMethod (.listNfs none none smfAuth true) == "GET"
#guard !subRequestHasBody (.unsubscribe "sub1")
#guard !subRequestHasBody (.unsubscribeInterPlmn "123456-sub1" { code := 204 })
#guard subRequestUri "https://nrf" (.getSharedDataList [sd1]) == "https://nrf/nnrf-nfm/v1/shared-data"

end FiveGLean.TS29510.SubscriptionTests
