/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.N1N2

/-!
# TS 29.518 clause 5.2.2.3 executable tests

`#guard` and `decide` tests exercising every `Namf_Communication` UE-specific
N1/N2 message operation in `FiveGLean.TS29518.N1N2`:

* `N1N2MessageTransfer`: CM-CONNECTED OK, outside area of validity, Case A(a) skipInd,
  Case A(b) async, Case A(c) paging, Case B(a) N1-SM-only via 3GPP, Case B(b) NAS notif,
  403/404/409/504 error rejections and state preservation;
* `N1N2Transfer Failure Notification`: trigger mapping, dummy URI fallback,
  `maxWaitingTime` gating on `extBufSupport`, consumer URI deletion;
* `N1N2MessageSubscribe` and `N1N2MessageUnSubscribe`: creation (`201`), deletion (`204`),
  and missing subscription (`404 SUBSCRIPTION_NOT_FOUND`);
* `N1MessageNotify` and `N2InfoNotify`: NRF default URI resolution, payload validation,
  and source AMF handover completion (session release, I-SMF/V-SMF release, DAPS
  `HANDOVER SUCCESS`, secondary RAT usage `200 OK`, release supervision timer).
-/

namespace FiveGLean.TS29518.N1N2.Tests

open FiveGLean.TS29500
open FiveGLean.TS29518.N1N2

/-! ## Sample fixtures -/

private def sampleSession3gpp : PduSessionContext :=
  { pduSessionId := 5
  , accessType := .access3gpp
  , smfNfId := "smf-1"
  , relocatingSmfNfId := some "smf-2"
  , upActive := true
  }

private def sampleSessionNon3gpp : PduSessionContext :=
  { pduSessionId := 6
  , accessType := .accessNon3gpp
  , smfNfId := "smf-1"
  , upActive := true
  , allowedIn3gpp := false
  }

private def sampleUeIdle : UeContext :=
  { ueContextId := "imsi-001010000000001"
  , supi := "imsi-001010000000001"
  , cm3gpp := .cmIdle
  , cmNon3gpp := .cmIdle
  , pduSessions := [sampleSession3gpp, sampleSessionNon3gpp]
  , estimatedMaxWaitSec := some 120
  }

private def sampleUeConn : UeContext :=
  { sampleUeIdle with
    cm3gpp := .cmConnected
    cmNon3gpp := .cmIdle
  }

private def sampleState : AmfState :=
  { ues := [sampleUeIdle]
  , defaultNrfUris :=
      [ { nfInstanceId := "amf-2"
        , notifType := .n1Message
        , n1Class := some .fiveGmm
        , callbackUri := "https://amf-2/n1-notify" }
      , { nfInstanceId := "lmf-1"
        , serviceInstanceId := some "svc-1"
        , notifType := .n1Message
        , n1Class := some .lpp
        , callbackUri := "https://lmf-1/lpp" }
      , { nfInstanceId := "lmf-1"
        , serviceInstanceId := some "svc-1"
        , notifType := .n2Information
        , n2Class := some .nrppa
        , callbackUri := "https://lmf-1/nrppa" }
      , { nfInstanceId := "amf-target"
        , notifType := .n2Information
        , n2Class := some .ran
        , callbackUri := "https://amf-target/n2-ran" }
      ]
  }

private def n1SmReq : N1N2MessageTransferReqData :=
  { pduSessionId := some 5
  , n1MessageContainer := some { msgClass := .sm, payload := "nas-sm" }
  , qos := { arp := some 5 }
  , delivery := { notifUri := some "https://smf-1/fail", nfId := some "smf-1" }
  }

private def n2SmSetupReq (sid : Nat) : N1N2MessageTransferReqData :=
  { pduSessionId := some sid
  , n2InfoContainer := some
      { infoClass := .sm
      , smInfo := some
          { pduSessionId := sid
          , qosProfile := "5qi-9"
          , cnN3TunnelInfo := "teid-1"
          , snssai := "1-000001"
          , msgKind := .pduSessionResourceSetup } }
  , delivery := { notifUri := some "https://smf-1/fail", nfId := some "smf-1" }
  }

private def n2SmModifyReq : N1N2MessageTransferReqData :=
  { pduSessionId := some 5
  , n2InfoContainer := some
      { infoClass := .sm
      , smInfo := some
          { pduSessionId := 5
          , qosProfile := "5qi-9"
          , cnN3TunnelInfo := "teid-1"
          , snssai := "1-000001"
          , msgKind := .pduSessionResourceModify } }
  , delivery := { nfId := some "smf-1" }
  }

/-! ## N1N2MessageTransfer tests -/

-- Case A(c): CM-IDLE UE in 3GPP access triggers paging with 202 Accepted.
#guard
  let (st', out, act) := decideN1N2Transfer sampleState "imsi-001010000000001" n1SmReq
  out.statusCode == 202 &&
  out.rspCause? == some .attemptingToReachUe &&
  act == .pagedUe3gpp "/namf-comm/v1/ue-contexts/imsi-001010000000001/n1-n2-messages/1" &&
  st'.nextResourceId == 2 &&
  ((st'.findUe "imsi-001010000000001").bind (·.ongoingPaging)).isSome

-- Case A(a): skipInd = true returns 200 OK with N1_MSG_NOT_TRANSFERRED.
#guard
  let req := { n1SmReq with delivery := { n1SmReq.delivery with skipInd := true } }
  let (st', out, act) := decideN1N2Transfer sampleState "imsi-001010000000001" req
  st' == sampleState &&
  out == .success200 { cause := .n1MsgNotTransferred } &&
  act == .skippedN1

-- Case A(b): asynchronous communication returns 202 WAITING_FOR_ASYNCHRONOUS_TRANSFER without paging.
#guard
  let stAsync : AmfState := { sampleState with ues := [{ sampleUeIdle with asyncCommEnabled := true }] }
  let (st', out, _) := decideN1N2Transfer stAsync "imsi-001010000000001" n1SmReq
  out.statusCode == 202 &&
  out.rspCause? == some .waitingForAsynchronousTransfer &&
  ((st'.findUe "imsi-001010000000001").bind (·.ongoingPaging)).isNone

-- CM-CONNECTED inside and outside area of validity.
#guard
  let stConn : AmfState := { sampleState with ues := [sampleUeConn] }
  let reqValid := { n2SmSetupReq 5 with mobility := { hasAreaOfValidity := true } }
  (decideN1N2Transfer stConn "imsi-001010000000001" reqValid).2.1 ==
    .success200 { cause := .n1N2TransferInitiated }

#guard
  let stOut : AmfState := { sampleState with ues := [{ sampleUeConn with insideAreaOfValidity := false }] }
  let reqValid := { n2SmSetupReq 5 with mobility := { hasAreaOfValidity := true } }
  (decideN1N2Transfer stOut "imsi-001010000000001" reqValid).2.1 ==
    .success200 { cause := .n2MsgNotTransferred }

-- Case B(a): N1 SM-only for Non-3GPP session while CM-CONNECTED in 3GPP sends via 3GPP (200 OK).
#guard
  let stConn : AmfState := { sampleState with ues := [sampleUeConn] }
  let req := { n1SmReq with pduSessionId := some 6 }
  let (_, out, act) := decideN1N2Transfer stConn "imsi-001010000000001" req
  out == .success200 { cause := .n1N2TransferInitiated } && act == .initiated3gpp

-- Case B(b): N2 SM for Non-3GPP session while CM-CONNECTED in 3GPP triggers NAS Notification (202).
#guard
  let stConn : AmfState := { sampleState with ues := [sampleUeConn] }
  let (_, out, act) := decideN1N2Transfer stConn "imsi-001010000000001" (n2SmSetupReq 6)
  out.statusCode == 202 &&
  out.rspCause? == some .attemptingToReachUe &&
  match act with | .nasNotif3gpp _ => true | _ => false

-- Error cases: 404 unknown UE, 403 Non-Allowed Area, 403 INVALID_SM_CONTEXT, 403 relocation allowed.
#guard
  let (st', out, _) := decideN1N2Transfer sampleState "unknown" n1SmReq
  st' == sampleState && out.statusCode == 404

#guard
  let stNaa : AmfState := { sampleState with ues := [{ sampleUeConn with inNonAllowedArea := true }] }
  let (st', out, _) := decideN1N2Transfer stNaa "imsi-001010000000001" n1SmReq
  st' == stNaa && out.statusCode == 403

#guard
  let reqBad := { n1SmReq with delivery := { nfId := some "smf-rogue" } }
  let (st', out, _) := decideN1N2Transfer sampleState "imsi-001010000000001" reqBad
  st' == sampleState && out.statusCode == 403

#guard
  let reqReloc := { n1SmReq with delivery := { nfId := some "smf-2" } }
  (decideN1N2Transfer sampleState "imsi-001010000000001" reqReloc).2.1.statusCode == 202

-- Error cases: 409 UE_IN_CM_IDLE_STATE, 409 HIGHER_PRIORITY_REQUEST_ONGOING, 504 UE_NOT_REACHABLE + eDRX wait.
#guard
  (decideN1N2Transfer sampleState "imsi-001010000000001" n2SmModifyReq).2.1.statusCode == 409

#guard
  let stPg : AmfState :=
    { sampleState with ues := [{ sampleUeIdle with ongoingPaging := some { arp := 3, n1N2MessageId := 9 } }] }
  let (_, out, _) := decideN1N2Transfer stPg "imsi-001010000000001" n1SmReq (retryAfter := some 5)
  out.statusCode == 409

#guard
  let stEdrx : AmfState :=
    { sampleState with ues := [{ sampleUeIdle with usesEdrx := true, inPagingTimeWindow := false }] }
  let reqExt := { n1SmReq with mobility := { extBufSupport := true } }
  match (decideN1N2Transfer stEdrx "imsi-001010000000001" reqExt).2.1 with
  | .error 504 e => e.maxWaitingTime == some 120
  | _ => false

-- eDRX becomes reachable after 504 and is scheduled for paging.
#guard
  let stEdrx : AmfState :=
    { sampleState with ues := [{ sampleUeIdle with usesEdrx := true, inPagingTimeWindow := false }] }
  let st' := handleEdrxReachable stEdrx "imsi-001010000000001"
  st'.pendingEdrxPages == ["imsi-001010000000001"]

-- Intra-AMF HO release check.
#guard
  let reqHo := { n1SmReq with mobility := { targetAccess := some .access3gpp } }
  isValidIntraAmfHoReleaseReq .access3gpp reqHo && !isValidIntraAmfHoReleaseReq .accessNon3gpp reqHo

-- Consumer policy checks.
#guard consumerCanSendAfterAttempting 5 3 && !consumerCanSendAfterAttempting 5 5
#guard consumerCanSendAfterRetryAfter 0 && !consumerCanSendAfterRetryAfter 10
#guard consumerOnInvalidSmContext.removeSmContext && !consumerOnInvalidSmContext.sendSmContextStatusNotif
#guard !releaseLocationUriPolicy.allowServiceRequests && releaseLocationUriPolicy.allowCorrelation

/-! ## Failure Notification & Service Request handling tests -/

#guard
  match buildFailureNotif (some "https://smf-1/fail") none .ueRejectedPage false with
  | some (_, n) =>
    n.n1n2MsgDataUri == dummyN1N2Uri && n.cause == .rejectionDueToPagingRestriction
  | none => false

#guard
  match buildFailureNotif (some "https://smf-1/fail") (some "https://amf/msg/1")
      .pagingOrNasNotifFailed true (some 30) (some 120) with
  | some (_, n) => n.maxWaitingTime == some 120 && n.retryAfter == some 30
  | none => false

#guard
  consumerOnFailureNotif ["u1", "u2"] { cause := .ueNotResponding, n1n2MsgDataUri := "u1" } == ["u2"]

#guard isValidFailureNotifResponse 204 && !isValidFailureNotifResponse 201

/-! ## Subscribe and UnSubscribe tests -/

#guard
  let subReq : N1N2SubscribeReqData :=
    { n1MessageClass := some .updp, callbackUri := "https://pcf-1/updp" }
  let (st1, out1) := decideN1N2Subscribe sampleState "imsi-001010000000001" subReq
  match out1 with
  | .created201 _ sid =>
    let (st2, out2) := decideN1N2Unsubscribe st1
      { ueContextId := "imsi-001010000000001", subscriptionId := sid }
    let (st3, out3) := decideN1N2Unsubscribe st2
      { ueContextId := "imsi-001010000000001", subscriptionId := sid }
    out2 == .deleted204 && st2.subscriptions.isEmpty &&
    out3.statusCode == 404 && st3 == st2
  | _ => false

#guard requiresExplicitN1Subscription .updp && !requiresExplicitN1Subscription .lpp

/-! ## N1MessageNotify & N2InfoNotify tests -/

#guard resolveN1ReallocUri sampleState "amf-2" == some "https://amf-2/n1-notify"
#guard resolveN1PositioningUri sampleState "imsi-001010000000001" "lmf-1" (some "svc-1") ==
  some "https://lmf-1/lpp"
#guard resolveN2NrppaUri sampleState "imsi-001010000000001" "lmf-1" (some "svc-1") ==
  some "https://lmf-1/nrppa"
#guard resolveN2RanUri sampleState "imsi-001010000000001" "amf-target" ==
  some "https://amf-target/n2-ran"

#guard
  let req : N1NotifyHttpRequest :=
    { callbackUri := "https://pcf-1/updp"
    , body := { msgClass := .updp
              , n1MessageContent := "updp"
              , updp := some { updpMessage := "policy-bytes" } } }
  validateN1UpdpPolicyUpdate req && validateN1UeTriggeredPolicy req

#guard isValidN1NotifySuccessResponse 204 true && !isValidN1NotifySuccessResponse 204 false
#guard isValidN1NotifyErrorResponse 403 (some (makeProblemDetails .unspecified))
#guard isValidN2NotifySuccessResponse 204 true

-- Source AMF handover completion with buffered secondary RAT usage and DAPS notification.
#guard
  let ueHo : UeContext := { sampleUeConn with bufferedSecRatUsage := [5] }
  let stHo : AmfState := { sampleState with ues := [ueHo] }
  let core : N2HandoverCoreFields :=
    { smfChangeInfoList := [{ pduSessionId := 5, indication := .changed }] }
  let extra : N2HandoverExtraFields :=
    { notifySourceNgRan := true
    , toReleaseSessionList := [6]
    , toReleaseSessionInfo := [{ pduSessionId := 7, releaseCause := "no-continuity" }]
    , n2NotifySubscriptionId := "imsi-001010000000001" }
  let (st', out) := handleSourceAmfHoNotify stHo "imsi-001010000000001" core extra false
  out == .ok200SecRat [5] &&
  st'.releasedPduSessions == [6, 7] &&
  st'.releasedSmContexts == [5] &&
  st'.sentHoSuccessToSourceRan == ["imsi-001010000000001"] &&
  (st'.findUe "imsi-001010000000001").isNone

/-! ## Decidable theorem checks -/

example : allN1N2AppErrors.length = 20 := by decide
example : allTransferCauses.length = 12 := by decide
example : isAllowedSbiStatus 202 .post = true := by decide
example : isAllowedSbiStatus 204 .delete = true := by decide

end FiveGLean.TS29518.N1N2.Tests
