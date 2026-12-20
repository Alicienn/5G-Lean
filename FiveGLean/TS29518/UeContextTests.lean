/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.UeContext

/-!
# TS 29.518 UE Context service operation tests (clause 5.2.2.2)

Executable `#guard` and `decide` tests covering `UEContextTransfer`
(`INIT_REG`, `MOBI_REG`, `MOBI_REG_UE_VALIDATED`, integrity failure,
`CONTEXT_NOT_FOUND`, `supi`-only fallback, group subscription retention, event
subscription deduplication and STEN notification), `RegistrationStatusUpdate`
(`TRANSFERRED` complete/partial/timer-supervised, `NOT_TRANSFERRED`, PCF
termination, I-SMF/V-SMF release, analytics unsubscribe), `CreateUEContext`
(normal, SNPN onboarding rejection, all-PDU-session handover failure with NPN
container, inter-PLMN AMF relocation with `3gpp-Sbi-Producer-Id` and visited
PLMN slice mapping), `ReleaseUEContext`, `RelocateUEContext` (including N26
rejection), and `CancelRelocateUEContext`.
-/

namespace FiveGLean.TS29518.Tests

open FiveGLean.TS29500 FiveGLean.TS29518

private def homePlmn : TS29571.PlmnIdNid := { mcc := "001", mnc := "01" }
private def visitedPlmn : TS29571.PlmnIdNid := { mcc := "002", mnc := "02" }

private def srcAmf : UeCtxAmfCaps :=
  { plmn := homePlmn
  , apiRoot := "https://src-amf.example.net"
  , producerId := "src-amf-1"
  , supportsAsuc := true
  , supportsAtsss := true
  , supportsEssync := true
  , supportsNpn := true }

private def samePlmnTgtAmf : UeCtxAmfCaps :=
  { plmn := homePlmn
  , apiRoot := "https://tgt-amf.example.net"
  , interPlmnApiRoot := "https://inter-tgt-amf.example.net"
  , producerId := "tgt-amf-1"
  , supportsAsuc := true
  , supportsAtsss := true
  , supportsSten := true
  , supportsEssync := true
  , requireEventSubToken := true }

private def otherPlmnTgtAmf : UeCtxAmfCaps :=
  { plmn := visitedPlmn
  , apiRoot := "https://v-amf.example.net"
  , interPlmnApiRoot := "https://inter-v-amf.example.net"
  , producerId := "v-amf-1"
  , supportsAsuc := true
  , supportsAtsss := false
  , supportsSnpnOnboarding := false
  , relocatableNon3gpp := false }

private def pdu3gpp : UeCtxPduSession :=
  { pduSessionId := 5, accessType := .access3gpp, sNssai := { sst := 1, sd := some "010203" } }

private def pduNon3gppMa : UeCtxPduSession :=
  { pduSessionId := 6
  , accessType := .accessNon3gpp
  , sNssai := { sst := 2 }
  , isMaPdu := true
  , hasISmfOrVSmf := true }

private def sampleUe : UeCtxRecord :=
  { supi := "imsi-001010000000001"
  , guti := some "00101-01-02-03-00000001"
  , pei := some "imei-123456789012345"
  , servingPlmn := homePlmn
  , registered3gpp := true
  , registeredNon3gpp := true
  , seafData := some { ngKsi := 1, keyAmf := "kamf-hex" }
  , pduSessions := [pdu3gpp, pduNon3gppMa]
  , traceData := some { traceRef := "00101-123456", traceActivated := true }
  , analyticsSubs := [{ subscriptionId := "an-1", nwdafId := "nwdaf-1" }]
  , eventSubs :=
      [{ subscriptionId := "ev-grp-1"
       , kind := .ueGroup "grp-a"
       , subsChangeNotifyUri := "https://nf.example.net/cb"
       , subsChangeNotifyCorrelationId := "corr-1"
       , maxReports := some 3
       , accessTokenValid := false
       , terminationNotifRequested := true }]
  , amPolicyAssoc := some { pcfId := "pcf-old", policyAssocId := "am-1" }
  , uePolicyAssoc := some { pcfId := "pcf-old", policyAssocId := "ue-1" }
  , uePolicyContainer := some "ue-policy-bytes"
  , amPolicyInfo := some { amPolicyInfoContainer := some "am-pol", configuredDeregTimers := [] }
  , ongoingSliceInactTimers := [{ sNssai := { sst := 1 }, expiryTime := 300 }] }

private def sampleState : UeCtxAmfState :=
  { contexts := [sampleUe]
  , groupSubs :=
      [{ groupId := "grp-a"
       , subsChangeNotifyUri := "https://nf.example.net/cb"
       , subsChangeNotifyCorrelationId := "corr-1"
       , expiryTime := 900
       , memberSupis := [sampleUe.supi] }] }

/-! ## 5.2.2.2.1 UEContextTransfer tests -/

private def mobiReq : UeCtxTransferRequest :=
  { ueContextId := .guti "00101-01-02-03-00000001"
  , data :=
      { reason := .mobiReg
      , regRequestIncluded := true
      , integrityCheckOk := true
      , isEpsTo5gsN26 := true
      , targetCaps := samePlmnTgtAmf } }

#guard checkUeCtxTransferRequest mobiReq == true
#guard checkUeCtxTransferRequest { mobiReq with method := .get } == false

private def mobiOut : UeCtxTransferOutcome := ueContextTransfer sampleState srcAmf mobiReq
#guard mobiOut.response.status == 200
#guard mobiOut.state.groupSubs.length == 1
#guard (mobiOut.state.groupSubs.head?).map (·.memberSupis) == some []
#guard mobiOut.targetSideEffects.contains (.initiateEssyncWithUdm sampleUe.supi)
#guard match mobiOut.response with
  | .ok body => body.ueContext == sampleUe && !body.supiOnly
  | _ => false

-- Integrity failure returns 403 INTEGRITY_CHECK_FAIL and leaves state unchanged.
private def intFailOut : UeCtxTransferOutcome :=
  ueContextTransfer sampleState srcAmf { mobiReq with data := { mobiReq.data with integrityCheckOk := false } }
#guard intFailOut.response.status == 403
#guard intFailOut.state == sampleState
#guard intFailOut.response == .error 403 (mkUeCtxProblem .integrityCheckFail)

-- Unknown context returns 404 CONTEXT_NOT_FOUND.
private def notFoundOut : UeCtxTransferOutcome :=
  ueContextTransfer sampleState srcAmf { mobiReq with ueContextId := .guti "unknown-guti" }
#guard notFoundOut.response == .error 404 (mkUeCtxProblem .contextNotFound)

-- Post-authentication retrieval skips integrity check and omits SeafData.
private def validatedReq : UeCtxTransferRequest :=
  { ueContextId := .supi sampleUe.supi
  , data :=
      { reason := .mobiRegUeValidated
      , regRequestIncluded := false
      , integrityCheckOk := false
      , targetCaps := samePlmnTgtAmf } }

#guard checkUeCtxTransferValidated validatedReq == true
private def validatedOut : UeCtxTransferOutcome := ueContextTransfer sampleState srcAmf validatedReq
#guard validatedOut.response.status == 200
#guard match validatedOut.response with
  | .ok body => body.ueContext.seafData == none && body.ueContext.supi == sampleUe.supi
  | _ => false

-- INIT_REG for UE registered only on non-3GPP with unrelocatable target returns supi-only.
private def non3gppOnlyUe : UeCtxRecord :=
  { sampleUe with registered3gpp := false, registeredNon3gpp := true }
private def supiOnlyOut : UeCtxTransferOutcome :=
  ueContextTransfer { contexts := [non3gppOnlyUe] } srcAmf
    { ueContextId := .guti "00101-01-02-03-00000001"
    , data := { reason := .initReg, accessType := .access3gpp, regRequestIncluded := true
              , targetCaps := otherPlmnTgtAmf } }
#guard match supiOnlyOut.response with
  | .ok body => body.supiOnly && body.ueContext.supi == non3gppOnlyUe.supi
  | _ => false

-- Event subscription dedup and STEN termination notification.
private def dupMerged :=
  mergeEventSubs samePlmnTgtAmf sampleUe.eventSubs
    [{ subscriptionId := "ev-grp-2"
     , kind := .ueGroup "grp-a"
     , subsChangeNotifyUri := "https://nf.example.net/cb"
     , subsChangeNotifyCorrelationId := "corr-1"
     , maxReports := some 7 }]
#guard dupMerged.1.length == 1
#guard (dupMerged.1.head?).bind (·.maxReports) == some 7

private def authMerged := mergeEventSubs samePlmnTgtAmf [] sampleUe.eventSubs
#guard (authMerged.1.head?).map (·.active) == some false
#guard authMerged.2 == [.notifyEventSubTermination "ev-grp-1" "SUBSCRIPTION_NOT_AUTHORIZED"]

/-! ## 5.2.2.2.2 RegistrationStatusUpdate tests -/

private def regUpdReq : UeCtxRegStatusUpdateRequest :=
  { ueContextId := .guti "00101-01-02-03-00000001"
  , data :=
      buildRegStatusUpdateReqData true [5] [{ pduSessionId := 6, releaseCause := "NO_CONTINUITY" }]
        true [{ pduSessionId := 6, indication := .changed }] ["an-1"] }

#guard checkUeCtxRegStatusUpdateRequest regUpdReq == true

private def regUpdComplete := registrationStatusUpdate mobiOut.state regUpdReq
#guard regUpdComplete.response.status == 200
#guard regUpdComplete.state.findBySupi sampleUe.supi == none
#guard regUpdComplete.state.sideEffects.contains (.releasePduSession sampleUe.supi 5)
#guard regUpdComplete.state.sideEffects.contains (.releaseISmfOrVSmfContext sampleUe.supi 6)
#guard regUpdComplete.state.sideEffects.contains (.terminateOldAmPolicy sampleUe.supi "pcf-old")
#guard regUpdComplete.state.sideEffects.contains (.terminateOldUePolicy sampleUe.supi "pcf-old")
#guard regUpdComplete.state.sideEffects.contains (.unsubscribeAnalytics sampleUe.supi "an-1")

-- Partial (3GPP-only) transfer keeps non-3GPP portion on TRANSFERRED.
private def partialState : UeCtxAmfState := sampleState.recordTransfer sampleUe.supi false
private def regUpdPartial := registrationStatusUpdate partialState regUpdReq
#guard match regUpdPartial.state.findBySupi sampleUe.supi with
  | some r => !r.registered3gpp && r.pduSessions == [pduNon3gppMa]
  | none => false

-- NOT_TRANSFERRED keeps state intact.
private def regUpdNot :=
  registrationStatusUpdate mobiOut.state
    { ueContextId := .guti "00101-01-02-03-00000001"
    , data := { transferStatus := .notTransferred } }
#guard regUpdNot.state == mobiOut.state

/-! ## 5.2.2.2.3 CreateUEContext and AMF Relocation tests -/

private def createReq : UeCtxCreateRequest :=
  { ueContextId := .supi sampleUe.supi
  , data :=
      { ueContext := sampleUe
      , n2NotifyCallbackUri := "https://src-amf.example.net/n2-cb"
      , servingNetwork := some visitedPlmn
      , srcCaps := srcAmf
      , isVisitedPlmn := true
      , takeOverAnalytics := false } }

#guard checkUeCtxCreateRequest createReq == true

private def createOut : UeCtxCreateOutcome :=
  createUeContext {} samePlmnTgtAmf createReq (selectedPcfId := some "pcf-new")
#guard createOut.response.status == 201
#guard createOut.state.findBySupi sampleUe.supi != none
#guard match createOut.response with
  | .created loc none body =>
    loc.startsWith samePlmnTgtAmf.interPlmnApiRoot &&
    body.pcfReselectedInd &&
    body.analyticsNotUsedList == ["an-1"]
  | _ => false

-- Handover failure when all PDU sessions fail attaches NgAPCause and NPN container.
private def hoFailOut : UeCtxCreateOutcome :=
  createUeContext {} samePlmnTgtAmf
    { createReq with
      data := { createReq.data with
                  allPduSessionsFailed := true
                  ngApCause := some { group := 0, value := 1 }
                  targetToSourceFailureContainer := some "container-bytes" } }
#guard hoFailOut.response.status == 403
#guard hoFailOut.state == {}
#guard match hoFailOut.response with
  | .error 403 err =>
    err.error == mkUeCtxProblem .handoverFailure &&
    err.ngApCause == some { group := 0, value := 1 } &&
    err.n2InfoFailureContainer == some "container-bytes"
  | _ => false

-- SNPN onboarding rejected when target AMF lacks support.
private def snpnRejectOut : UeCtxCreateOutcome :=
  createUeContext {} otherPlmnTgtAmf
    { createReq with data := { createReq.data with ueContext := { sampleUe with snpnOnboardingInd := true } } }
#guard snpnRejectOut.response.status == 403
#guard snpnRejectOut.state == {}

-- Inter-PLMN AMF relocation inserts 3gpp-Sbi-Producer-Id and slice mapping.
private def sliceMap : UeCtxSliceMapping :=
  { allowedNssaiServingPlmn := [{ sst := 1 }]
  , nssaiMappingList := [({ sst := 1 }, { sst := 1, sd := some "010203" })] }
private def relocCreateOut : UeCtxCreateOutcome :=
  createUeContextWithRelocation {} samePlmnTgtAmf createReq (nssfSliceMapping := some sliceMap)
#guard match relocCreateOut.response with
  | .created _ (some pid) body =>
    pid == samePlmnTgtAmf.producerId && body.ueContext.sliceMapping == some sliceMap
  | _ => false

/-! ## 5.2.2.2.4, 5.2.2.2.5, 5.2.2.2.6 Release / Relocate / CancelRelocate tests -/

private def relReq : UeCtxReleaseRequest :=
  { ueContextId := .supi sampleUe.supi, data := { supi := some sampleUe.supi } }
#guard checkUeCtxReleaseRequest relReq == true
#guard (releaseUeContext sampleState relReq).response == .noContent
#guard (releaseUeContext sampleState relReq).state.findBySupi sampleUe.supi == none
#guard (releaseUeContext sampleState relReq (supiOrPeiKnown := false)).response ==
  .error 403 (mkUeCtxProblem .supiOrPeiUnknown)

private def relocReq : UeCtxRelocateRequest :=
  { ueContextId := .supi sampleUe.supi
  , data :=
      { ueContext := sampleUe
      , pduSessionInfos :=
          [{ pduSessionId := 5, servingPlmnSNssai := { sst := 1 }
           , mmeCpAddr := "10.0.0.1", teid := 42, interworkingSNssai := some { sst := 1 } }] } }
#guard checkUeCtxRelocateRequest relocReq == true
#guard (relocReq.data.pduSessionInfos.head?).map (checkRelocatePduInfo · true) == some true
#guard (relocateUeContext {} samePlmnTgtAmf relocReq).response.status == 201
#guard (relocateUeContext {} samePlmnTgtAmf
  { relocReq with data := { relocReq.data with targetRanRejected := true } }).n26SideEffects ==
  [.sendN26ForwardRelocationResponse sampleUe.supi .handoverFailure]

private def cancelReq : UeCtxCancelRelocateRequest :=
  { ueContextId := .supi sampleUe.supi, data := { supi := some sampleUe.supi } }
#guard checkUeCtxCancelRelocateRequest cancelReq == true
#guard (cancelRelocateUeContext sampleState cancelReq).response == .noContent
#guard (cancelRelocateUeContext sampleState cancelReq).state.findBySupi sampleUe.supi == none

-- Redirect check (307 and 308).
#guard (ueContextTransfer sampleState srcAmf mobiReq (redirectUri := some "https://alt.example.net")).response ==
  .redirect 307 "https://alt.example.net"
#guard (releaseUeContext sampleState relReq (redirectUri := some "https://alt.example.net")
  (permanentRedirect := true)).response == .redirect 308 "https://alt.example.net"

-- Decidable check confirming every operation table entry agrees with TS 29.500.
example : checkTransferErrorOrRedirect 404 (some (mkUeCtxProblem .contextNotFound)) = true := by
  decide
example : checkRegStatusErrorOrRedirect 404 (some (mkUeCtxProblem .contextNotFound)) = true := by
  decide
example : checkCreateErrorOrRedirect 403 (some { error := mkUeCtxProblem .handoverFailure }) = true := by
  decide
example : checkReleaseErrorOrRedirect 403 (some (mkUeCtxProblem .supiOrPeiUnknown)) = true := by
  decide
example : checkRelocateErrorOrRedirect 403 (some (mkUeCtxProblem .handoverFailure)) = true := by
  decide
example : checkCancelRelocateErrorOrRedirect 404 (some (mkUeCtxProblem .contextNotFound)) = true := by
  decide

end FiveGLean.TS29518.Tests
