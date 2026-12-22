/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.NonUeN2

/-!
# Tests for TS 29.518 clauses 5.2.2.4 and 5.2.2.5 (`NonUeN2`)

Executable `#guard` and `example ... := by decide` checks exercising non-UE N2
message transfer, subscription lifecycle, notification matching and fallbacks,
and AMF status change operations.
-/

namespace FiveGLean.TS29518.NonUeN2

/-! ## Sample fixtures -/

open FiveGLean.TS29571 (GlobalRanNodeId Tai Guami)

private def gnb1 : GlobalRanNodeId := { plmnId := { mcc := "001", mnc := "01" }, gNbId := some { bitLength := 24, gNBValue := "000001" } }
private def gnb2 : GlobalRanNodeId := { plmnId := { mcc := "001", mnc := "01" }, gNbId := some { bitLength := 24, gNBValue := "000002" } }
private def ngenb1 : GlobalRanNodeId := { plmnId := { mcc := "001", mnc := "01" }, ngeNbId := some "MacroNGeNB-00001" }
private def tai1 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0001" }
private def tai2 : Tai := { plmnId := { mcc := "001", mnc := "01" }, tac := "0002" }
private def guamiA : Guami := { plmnId := { mcc := "001", mnc := "01" }, amfId := "cafe01" }
private def guamiB : Guami := { plmnId := { mcc := "001", mnc := "01" }, amfId := "cafe02" }

private def baseState : AmfState :=
  { apiRoot := "https://amf1.example.org"
    apiVersion := "v1"
    supportedGuamis := [guamiA, guamiB]
    attachedRanNodes :=
      [ { id := gnb1, servedTais := [tai1], reachable := true }
      , { id := gnb2, servedTais := [tai2], reachable := false,
          tssFailureInfo := some { failureType := "NGRAN_UNREACHABLE" } }
      , { id := ngenb1, servedTais := [tai1], reachable := true } ]
    nrfDefaultSubs :=
      [ { nfInstanceId := "lmf-1"
          serviceInstanceId := some "svc-loc-1"
          notificationType := "N2_INFORMATION"
          n2InformationClass := .nrppa
          n2NotifyCallbackUri := "https://lmf1.example.org/n2-default" } ] }

/-! ## HTTP method and error table checks -/

#guard opHttpMethod .nonUeN2MessageTransfer == .post
#guard opHttpMethod .nonUeN2InfoSubscribe == .post
#guard opHttpMethod .nonUeN2InfoUnSubscribe == .delete
#guard opHttpMethod .nonUeN2InfoNotify == .post
#guard opHttpMethod .amfStatusChangeSubscribe == .post
#guard opHttpMethod .amfStatusChangeModify == .put
#guard opHttpMethod .amfStatusChangeUnSubscribe == .delete
#guard opHttpMethod .amfStatusChangeNotify == .post

#guard causeMatchesStatus 403 "UNSPECIFIED"
#guard causeMatchesStatus 404 "CONTEXT_NOT_FOUND"
#guard causeMatchesStatus 404 "SUBSCRIPTION_NOT_FOUND"
#guard causeMatchesStatus 400 "MANDATORY_IE_MISSING"
#guard causeMatchesStatus 503 "NF_CONGESTION"

#guard opResourcePath "https://amf1.example.org" "v1" "42" .nonUeN2InfoUnSubscribe ==
  "https://amf1.example.org/namf-comm/v1/non-ue-n2-messages/subscriptions/42"
#guard opResourcePath "https://amf1.example.org" "v1" "7" .amfStatusChangeUnSubscribe ==
  "https://amf1.example.org/namf-comm/v1/subscriptions/7"

/-! ## NonUeN2MessageTransfer tests -/

private def nrppaReqAllOk : N2InformationTransferReqData :=
  { globalRanNodeList := [gnb1, ngenb1]
    n2Information := { n2InformationClass := .nrppa
                       payload := .nrppaAssistanceData "nrppa-pdu"
                       nfId := some "lmf-1" } }

#guard
  let r := nonUeN2MessageTransfer baseState nrppaReqAllOk
  r.status == 200 &&
  (r.body.map (·.result)) == some .n2InfoTransferInitiated &&
  (r.body.map (·.nrppaRspPerNgranList)) == some []

private def nrppaReqPartial : N2InformationTransferReqData :=
  { globalRanNodeList := [gnb1, gnb2]
    n2Information := { n2InformationClass := .nrppa
                       payload := .nrppaBroadcastData "nrppa-bcast"
                       nfId := some "lmf-1" } }

#guard
  let r := nonUeN2MessageTransfer baseState nrppaReqPartial
  r.status == 200 &&
  (r.body.map (·.result)) == some .partialN2InfoTransfer &&
  (r.body.map (·.nrppaRspPerNgranList.length)) == some 1

#guard
  let req : N2InformationTransferReqData :=
    { globalRanNodeList := [gnb1]
      n2Information := { n2InformationClass := .nrppa
                         payload := .nrppaAssistanceData "x"
                         nfId := none } }
  let r := nonUeN2MessageTransfer baseState req
  r.status == 400 && (r.error.bind (·.error.cause)) == some "MANDATORY_IE_MISSING"

#guard
  let req : N2InformationTransferReqData :=
    { taiList := [tai1]
      ratSelector := some .nr
      n2Information := { n2InformationClass := .pws
                         payload := .pwsWriteReplaceWarning 1 4370 50 true "alert"
                         nfId := some "cbcf-1"
                         sendRanResponse := true } }
  let r := nonUeN2MessageTransfer baseState req
  r.status == 200 &&
  (r.body.bind (·.pwsRspData) |>.bind (·.n2PwsSubMissInd)) == some true &&
  r.actions == [.forwardPws [gnb1] req.n2Information.payload]

#guard
  let req : N2InformationTransferReqData :=
    { ratSelector := some .eUtra
      n2Information := { n2InformationClass := .pws
                         payload := .pwsStopWarning 2 4370 51 false "stop"
                         nfId := some "cbcf-1" } }
  let r := nonUeN2MessageTransfer baseState req { pwsUnknownTais := [tai2] }
  r.status == 200 &&
  (r.body.bind (·.pwsRspData) |>.map (·.unknownTaiList)) == some [tai2] &&
  (selectPwsTargets baseState.attachedRanNodes req).map (·.id) == [ngenb1]

#guard
  let req : N2InformationTransferReqData :=
    { globalRanNodeList := [gnb1]
      n2Information := { n2InformationClass := .ran
                         payload := .ranSonConfigTransfer "son-ie" } }
  let r := nonUeN2MessageTransfer baseState req
  isSonConfigTransferValid req && r.status == 200 &&
  r.actions == [.forwardDownlinkRanConfig gnb1 "son-ie"]

#guard
  let req : N2InformationTransferReqData :=
    { globalRanNodeList := [gnb1]
      n2Information := { n2InformationClass := .ran
                         payload := .ranRimInfoTransfer "rim-ie" } }
  let r := nonUeN2MessageTransfer baseState req
  isRimInfoTransferValid req && r.status == 200 &&
  r.actions == [.forwardDownlinkRimInfo gnb1 "rim-ie"]

#guard
  let req : N2InformationTransferReqData :=
    { globalRanNodeList := [gnb1, gnb2]
      n2Information := { n2InformationClass := .tss
                         payload := .tssRequest "start-tss"
                         nfId := some "tsctsf-1" } }
  let r := nonUeN2MessageTransfer baseState req
  r.status == 200 &&
  (r.body.map (·.tssRspPerNgranList.length)) == some 1

#guard
  let r := nonUeN2MessageTransfer baseState nrppaReqAllOk { authorized := false }
  r.status == 403 && (r.error.bind (·.error.cause)) == some "UNSPECIFIED"

#guard
  let r := nonUeN2MessageTransfer baseState nrppaReqAllOk { redirect := some (307, "https://amf2.example.org") }
  r.status == 307 && r.location == some "https://amf2.example.org"

/-! ## NonUeN2InfoSubscribe, UnSubscribe, and Notify tests -/

private def pwsSubReq : NonUeN2InfoSubscriptionCreateData :=
  { n2InformationClass := .pws
    n2NotifyCallbackUri := "https://cbcf1.example.org/pws-notify"
    nfId := some "cbcf-1"
    notifCorrelationId := some "corr-1" }

#guard
  let (st1, r1) := nonUeN2InfoSubscribe baseState pwsSubReq
  let (st2, r2) := nonUeN2InfoSubscribe { st1 with dedupPwsSubs := true } pwsSubReq
  r1.status == 201 && r1.location == some "https://amf1.example.org/namf-comm/v1/non-ue-n2-messages/subscriptions/1" &&
  r2.status == 201 && st2.nonUeSubs.length == 1 && st2.nonUeSubs.head?.map (·.subId) == some 2

#guard
  let (st1, r1) := nonUeN2InfoSubscribe baseState pwsSubReq
  let (st2, r2) := nonUeN2InfoUnSubscribe st1 1
  let (_, r3) := nonUeN2InfoUnSubscribe st2 1
  r1.status == 201 && r2.status == 204 && r2.bodyEmpty &&
  st2.nonUeSubs.isEmpty &&
  r3.status == 404 && r3.problem == some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND")

#guard
  let ev : NonUeN2Event :=
    { n2Info := { n2InformationClass := .nrppa, payload := .nrppaAssistanceData "assist" }
      sourceRanNode := some gnb1
      targetNfId := some "lmf-1"
      targetServiceId := some "svc-loc-1" }
  let dispatches := dispatchNonUeN2Notify baseState ev
  dispatches.length == 1 &&
  dispatches.head?.map (·.targetUri) == some "https://lmf1.example.org/n2-default" &&
  dispatches.head?.map (·.notification.n2NotifySubscriptionId) == some "implicit"

#guard
  let (st1, _) := nonUeN2InfoSubscribe baseState pwsSubReq
  let ev : NonUeN2Event :=
    { n2Info := { n2InformationClass := .pws, payload := .pwsWriteReplaceWarningResponse 1 4370 "resp" }
      pwsRanResponses :=
        [ { ranNodeId := gnb1, isWriteReplace := true, areaList := ["cell-1"], sendIndication := true }
        , { ranNodeId := gnb2, isWriteReplace := true, areaList := [], sendIndication := true } ] }
  let dispatches := dispatchNonUeN2Notify st1 ev
  dispatches.length == 1 &&
  dispatches.head?.map (·.notification.bcAreaList) == some ["cell-1"] &&
  dispatches.head?.map (·.notification.bcEmptyAreaList) == some [gnb2]

#guard (handleNonUeNotifyResponse 204).bodyEmpty
#guard !(handleNonUeNotifyResponse 404 (some "CONTEXT_NOT_FOUND")).bodyEmpty

/-! ## AMFStatusChange operations tests -/

#guard
  let req : AmfStatusSubscriptionData :=
    { amfStatusUri := "https://smf1.example.org/amf-status"
      guamiList := some [guamiA] }
  let (st1, r1) := amfStatusChangeSubscribe baseState req
  let req2 : AmfStatusSubscriptionData :=
    { amfStatusUri := "https://smf1.example.org/amf-status-v2"
      guamiList := some [guamiB] }
  let (st2, r2) := amfStatusChangeModify st1 1 req2
  let (_, r2b) := amfStatusChangeModify st2 1 req2 (prefer204 := true)
  let dispatches := dispatchAmfStatusChangeNotify st2 [guamiA, guamiB] .amfUnavailable (some "amf-backup")
  let (st3, r3) := amfStatusChangeUnSubscribe st2 1
  r1.status == 201 &&
  r2.status == 200 && r2.body == some req2 &&
  r2b.status == 204 && r2b.body == none &&
  dispatches.length == 1 &&
  dispatches.head?.map (·.targetUri) == some "https://smf1.example.org/amf-status-v2" &&
  (dispatches.head?.map (·.notification.amfStatusInfoList)) ==
    some [{ guamiList := [guamiB], statusChange := .amfUnavailable, targetAmfRemoval := some "amf-backup" }] &&
  r3.status == 204 && st3.statusSubs.isEmpty

#guard
  let (_, r) := amfStatusChangeUnSubscribe baseState 99 (requestBodyEmpty := false)
  r.status == 400 && r.problem == some (mkProblem 400 "INVALID_MSG_FORMAT")

example : isNonUeSubErrorStatus 403 = true := by decide
example : isNonUeUnsubErrorStatus 404 = true := by decide
example : isAmfStatusModifyErrorStatus 403 = true := by decide
example : isAmfStatusNotifyErrorStatus 404 = true := by decide
example : isValidErrorProblem 404 (some (mkProblem 404 "SUBSCRIPTION_NOT_FOUND")) = true := by decide

end FiveGLean.TS29518.NonUeN2
