/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.SmContextCreate

/-!
# TS 29.502 Create SM Context tests

Executable `#guard` and `decide` tests for `FiveGLean.TS29502.SmContextCreate`
covering normal creation, collision replacement, `EXISTING_PDU_SESSION` update,
LADN / PSER / PCF slice rate rejections, EPS-to-5GS idle mobility and handover
preparation, Xn/N2 handover, Service Request, Registration with `ranUnchangedInd`,
SMF/I-SMF context transfer, access handover with NSAC, DNAI-triggered selection,
redirection, and forwarding retry decisions.
-/

namespace FiveGLean.TS29502.Tests

open FiveGLean.TS29500 FiveGLean.TS29502

private def baseReq : SmContextCreateData :=
  { supi := some "imsi-001010000000001"
  , pduSessionId := 5
  , dnn := "internet"
  , sNssai := { sst := 1, sd := some "010203" }
  , anType := .access3gpp
  , requestType := some .initialRequest
  , smContextStatusUri := "https://amf.example.net/namf-comm/v1/sm-status/5"
  , n1SmMsg := true }

private def emptySmf : SmCreateState := {}

/-! ## HTTP request and IE validation tests -/

#guard checkSmCreateHttpRequest
  { method := .post
  , targetUri := { apiRoot := "https://smf.example.net", path := "/nsmf-pdusession/v1/sm-contexts" }
  , body := some baseReq } == true

#guard checkSmCreateHttpRequest
  { method := .put
  , targetUri := { apiRoot := "https://smf.example.net", path := "/nsmf-pdusession/v1/sm-contexts" }
  , body := some baseReq } == false

#guard checkRequestTypeRule { baseReq with maRequestInd := true, requestType := some .initialRequest } {} == false
#guard checkRequestTypeRule { baseReq with maRequestInd := true, requestType := none } {} == true
#guard checkRequestTypeRule { baseReq with requestType := none } { isSingleAccessFromUe := true, refersToExistingSession := true } == false
#guard checkRequestTypeRule { baseReq with requestType := some .existingPduSession } { isSingleAccessFromUe := true, refersToExistingSession := true } == true

/-! ## Normal creation, GPSI resolution, SPAE, AoI -/

private def outCreated : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        pcfUeCallbackInfo := some { pcfId := "pcf-1", callbackUri := "https://pcf.example.net/cb" }
        sliceAreaRestrictInd := true }
    { knownGpsi := some "msisdn-33600000001" }

#guard outCreated.response.status == 201
#guard outCreated.state.nextRef == 2
#guard outCreated.state.contexts.length == 1
#guard (match outCreated.response with
  | .created _ loc body =>
      isValidCreatedLocation loc 1 &&
      body.gpsi == some "msisdn-33600000001" &&
      body.updatedExisting == false
  | _ => false)
#guard outCreated.sideEffects.contains (.subscribeAoiReporting { sst := 1, sd := some "010203" })
#guard outCreated.sideEffects.contains
  (.forwardPcfUeCallback { pcfId := "pcf-1", callbackUri := "https://pcf.example.net/cb" })

#guard isValidCreatedLocation
  { apiRoot := "https://other-smf.example.net", smContextRef := 1 } 1 == true

/-! ## EXISTING_PDU_SESSION update vs missing context -/

private def outUpdate : SmCreateOutput :=
  smContextCreate outCreated.state
    { baseReq with requestType := some .existingPduSession, gpsi := some "msisdn-33600000009" }
    {}

#guard outUpdate.response.status == 201
#guard outUpdate.state.nextRef == 2
#guard outUpdate.state.contexts.length == 1
#guard (match outUpdate.response with
  | .created _ loc body => loc.smContextRef == 1 && body.updatedExisting == true &&
      body.gpsi == some "msisdn-33600000009"
  | _ => false)

private def outMissingExisting : SmCreateOutput :=
  smContextCreate emptySmf { baseReq with requestType := some .existingPduSession } {}

#guard outMissingExisting.response.status == 404
#guard outMissingExisting.response.errorCause == some .contextNotFound
#guard outMissingExisting.state == emptySmf

/-! ## Colliding request replaces existing context with fresh ref -/

private def outCollide : SmCreateOutput :=
  smContextCreate outCreated.state
    { baseReq with smContextStatusUri := "https://amf2.example.net/status/5" }
    {}

#guard outCollide.response.status == 201
#guard outCollide.state.nextRef == 3
#guard outCollide.state.contexts.length == 1
#guard (match outCollide.response with
  | .created _ loc body => loc.smContextRef == 2 && body.smContextRef == 2
  | _ => false)
#guard outCollide.sideEffects.contains (.releaseLocalAndExternal 1)
#guard outCollide.sideEffects.contains
  (.notifyStatusRelease "https://amf.example.net/namf-comm/v1/sm-status/5" 1)

/-! ## Rejections: LADN, PSER, PCF slice data rates, redirect -/

private def outLadnReject : SmCreateOutput :=
  smContextCreate emptySmf { baseReq with presenceInLadn := none } { dnnIsLadn := true }

#guard outLadnReject.response.status == 403
#guard outLadnReject.response.errorCause == some .outOfLadnServiceArea
#guard outLadnReject.state == emptySmf
#guard (match outLadnReject.response with
  | .error _ e => e.n1SmReject.isSome
  | _ => false)

private def outPserReject : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with estabRejectionCause := some { cause := "ODB" } }
    { supportsPser := true }

#guard outPserReject.response.status == 403
#guard outPserReject.state == emptySmf

private def outSliceRateReject : SmCreateOutput :=
  smContextCreate emptySmf baseReq { sliceDataRateExceeded := true }

#guard outSliceRateReject.response.status == 403
#guard outSliceRateReject.response.errorCause == some .exceededSliceDataRate

private def outRedirect : SmCreateOutput :=
  smContextCreate emptySmf baseReq
    { redirect := some { kind := .temporary, location := "https://smf2.example.net/sm-contexts" } }

#guard outRedirect.response.status == 307
#guard outRedirect.state == emptySmf

/-! ## EPS-to-5GS mobility and handover preparation -/

private def epsPdn : SmCreateEpsPdnConnection :=
  { defaultEbi := 6, bearers := [{ ebi := 6, qfi := 1 }, { ebi := 7, qfi := 2 }] }

private def outEpsIdle : SmCreateOutput :=
  smContextCreate { emptySmf with role := .vSmf }
    { baseReq with
        hplmnSnssai := some { sst := 2 }
        ext := .epsIdleMobility epsPdn [6] (some [{ ebi := 6, active := true }, { ebi := 7, active := false }]) false true }
    { allocatedEbiList := [6] }

#guard outEpsIdle.response.status == 201
#guard (match outEpsIdle.response with
  | .created _ _ body =>
      body.pduSessionId == 6 &&
      body.sNssai == { sst := 2 } &&
      body.upCnxState == some .activating &&
      body.releasedEpsBearers == [7]
  | _ => false)
#guard outEpsIdle.sideEffects.contains (.releaseEpsBearersLocally [7])

private def outEpsInactive : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        ext := .epsIdleMobility epsPdn [] (some [{ ebi := 6, active := false }]) false false }
    {}

#guard outEpsInactive.response.status == 403
#guard outEpsInactive.response.errorCause == some .defaultEpsBearerInactive

private def outEpsHo : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        ext := .epsHandoverPrep epsPdn .preparing .direct { ranNodeId := "gnb-1", tai := "00101-1" } }
    { udmGroupId := some "udm-grp-1", pcfGroupId := some "pcf-grp-1" }

#guard outEpsHo.response.status == 201
#guard (match outEpsHo.response with
  | .created _ _ body =>
      body.hoState == some .preparing &&
      body.n2SmInfo == some (.handoverRequestTransfer true "PDU_RES_SETUP_REQ") &&
      body.udmGroupId == some "udm-grp-1" &&
      body.pcfGroupId == some "pcf-grp-1"
  | _ => false)
#guard consumerHoStateAfterResponse .preparing outEpsInactive.response == .none
#guard (buildEpsDataForwardingAck (some { addr := "10.0.0.9", teid := 77 }) []).status == 200

/-! ## Xn/N2 handover, Service Request, Registration, NSAC, DNAI, retries -/

private def outXnFail : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        ext := .xnHandover .ismfInsertion (.pathSwitchReqTransfer "PS") none "ref-1" none
                 (some "https://smf.example.net") false }
    { xnPathSwitchFailed := true }

#guard outXnFail.response.status == 403
#guard (match outXnFail.response with
  | .error _ e => e.n2SmInfo == some (.pathSwitchReqUnsuccessfulTransfer "PATH_SWITCH_REQ_FAIL")
  | _ => false)

private def outRegRanUnchanged : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        ext := .registration .ismfChange "ref-1" none none false true true (some "https://smf.example.net") false }
    {}

#guard (match outRegRanUnchanged.response with
  | .created _ _ body =>
      body.n2SmInfo == some (.pduSessionResourceModifyReqTransfer
        { addr := "10.0.0.1", teid := 100 } { addr := "10.0.1.1", teid := 200 })
  | _ => false)

private def outAccessHoNsac : SmCreateOutput :=
  smContextCreate emptySmf
    { baseReq with
        ext := .accessHandover .ismfRemoval "ref-1" none none none true }
    { performNsac := true }

#guard outAccessHoNsac.sideEffects.contains (.performNsac { sst := 1, sd := some "010203" })

#guard decideForwardRetry "https://hsmf1.example.net"
  [{ uri := "https://hsmf2.example.net", smfId := some "hsmf-2" }] false .noResponse ==
  .tryAdditionalSmf { uri := "https://hsmf2.example.net", smfId := some "hsmf-2" }

#guard decideForwardRetry "https://hsmf1.example.net"
  [{ uri := "https://hsmf2.example.net", smfId := some "hsmf-2" }] true .noResponse ==
  .tryAlternatePath "https://hsmf1.example.net"

#guard (applyConsumerBinding [] "smf-1" outEpsIdle.response) ==
  [{ pduSessionId := 6, smfId := "smf-1", allocatedEbiList := [6] }]

example : allSmCreateErrorCauses.all (fun c => isErrorStatusCode c.httpStatus) = true := by decide
example : commonServerSmCreateErrors.all (fun c =>
  match lookupServerError c.toToken with
  | some e => e.statusCode == c.httpStatus
  | none => false) = true := by decide

/-! ## Tightened per-requirement validator and helper tests -/

#guard checkNbIotCpCiotIe baseReq { isNbIotWithTwoActiveUpSessions := true } == false
#guard checkNbIotCpCiotIe { baseReq with cpCiotEnabled := true }
  { isNbIotWithTwoActiveUpSessions := true } == true
#guard checkAllOptionalRequestAttrs { baseReq with disasterRoamingInd := true } {} {} == false
#guard checkAllOptionalRequestAttrs { baseReq with disasterRoamingInd := true } {}
  { ueRegisteredDisasterRoaming := true } == true
#guard checkSatelliteBackhaulCatAttr { baseReq with satelliteBackhaulCat := some "GEO" }
  { amfAwareOfSatelliteBackhaul := false } == false
#guard checkSatelliteBackhaulCatAttr { baseReq with satelliteBackhaulCat := some "GEO" }
  { amfAwareOfSatelliteBackhaul := true } == true
#guard checkHrsboAllowedAttr { baseReq with hrsboAllowedInd := true }
  { hrsboAllowed := true } == true
#guard checkServiceNameAttr { baseReq with serviceName := some "" } == false
#guard checkServiceNameAttr { baseReq with serviceName := some "namf-comm" } == true

#guard dnaiTriggerTargetRole .newIsmfForTargetDnai == .iSmf
#guard dnaiTriggerTargetRole .removeIsmfSmfServesDnai == .smf
#guard dnaiTriggerTargetRole .removeIsmfDnaiUnused == .smf
#guard dnaiTriggerTargetRole .newVsmfForTargetDnai == .vSmf
#guard checkDnaiTargetDnai true none == false
#guard checkDnaiTargetDnai true (some "dnai-edge-1") == true

#guard checkXnHandoverTargetRole .iSmf .ismfInsertion == true
#guard checkXnHandoverTargetRole .smf .ismfRemoval == true
#guard checkN2HandoverTargetRole .iSmf .ismfChange == true
#guard checkServiceRequestTargetRole .vSmf .vsmfChange == true
#guard checkRegistrationTargetRole .vSmf .vsmfInsertion == true
#guard checkAccessHandoverTargetRole .smf .ismfRemoval == true
#guard checkEpsIdleMobilityReq
  (.epsIdleMobility epsPdn [6] none false false) == true
#guard checkEpsHandoverPrepReq
  (.epsHandoverPrep epsPdn .preparing .direct { ranNodeId := "gnb-1", tai := "00101-1" }) == true

#guard applyEpsConsumerBinding [] "smf-1" outEpsIdle.response ==
  [{ pduSessionId := 6, smfId := "smf-1", allocatedEbiList := [6] }]
#guard applyEpsHoConsumerBinding [] "smf-1" outEpsHo.response ==
  [{ pduSessionId := 6, smfId := "smf-1", allocatedEbiList := [5] }]

end FiveGLean.TS29502.Tests
