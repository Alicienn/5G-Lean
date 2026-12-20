/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29518.MtLocation

/-!
# TS 29.518 Namf_MT and Namf_Location tests

Executable `#guard` and `decide` tests for `FiveGLean.TS29518.MtLocation`
covering HTTP request validation, `EnableUEReachability` (connected, CM-IDLE,
eDRX CM-IDLE, eDRX RRC-INACTIVE, non-allowed area, paging restriction, MICO/eDRX
unreachable, SMF re-send, QoS flow upsert), `ProvideDomainSelectionInfo`,
`EnableGroupReachability`, `UEReachabilityInfoNotify`, ranging/SL group sizing,
`ProvidePositioningInfo`, `EventNotify`, `ProvideLocationInfo`, and
`CancelLocation`.
-/

namespace FiveGLean.TS29518.MtLocation.Tests

open FiveGLean.TS29500 FiveGLean.TS29518.MtLocation

private def qosHigh : QoSFlowPagingInfo :=
  { pduSessionId := 1, ppi := 2, arp := 3, qfi := 5, fiveQi := 1, dlDataSize := 512 }

private def qosLow : QoSFlowPagingInfo :=
  { pduSessionId := 1, ppi := 2, arp := 8, qfi := 5, fiveQi := 9, dlDataSize := 128 }

private def ueConn : UeContextEntry :=
  { ueId := "imsi-001"
  , pei := some "imei-001"
  , gpsi := some "msisdn-001"
  , rmState := .registered
  , cmState3gpp := .connected
  , rmStateNon3gpp := .registered
  , currentLoc3gpp := some "cell-1"
  , lastKnownLoc3gpp := some "cell-0"
  , lastKnownLocTs := 100
  , latestLocNon3gpp := some "n3iwf-1"
  , lastRadioContactTs := 200
  , handoverTargetAmfId := some "amf-target-1"
  , activeLocSessions :=
      [ { sessionId := "sess-1", callbackUri := "https://gmlc/cb", nrppaPeriodicInd := false }
      , { sessionId := "sess-2", callbackUri := "https://gmlc/cb", nrppaPeriodicInd := true } ] }

private def ueIdle : UeContextEntry :=
  { ueId := "imsi-002"
  , rmState := .registered
  , cmState3gpp := .idle
  , currentLoc3gpp := some "cell-2"
  , lastKnownLoc3gpp := some "cell-old-2"
  , lastKnownLocTs := 90 }

private def ueEdrxInactive : UeContextEntry :=
  { ueId := "imsi-003"
  , rmState := .registered
  , cmState3gpp := .idle
  , rrcInactiveMode := .edrxCnMtHandling }

private def ueNonAllowed : UeContextEntry :=
  { ueId := "imsi-004"
  , rmState := .registered
  , cmState3gpp := .idle
  , areaStatus := .nonAllowed }

private def ueRestricted : UeContextEntry :=
  { ueId := "imsi-005"
  , rmState := .registered
  , cmState3gpp := .idle
  , pagingRestriction := .restricted }

private def ueUnreachable : UeContextEntry :=
  { ueId := "imsi-006"
  , rmState := .registered
  , cmState3gpp := .idle
  , reachability := .unreachable 600 }

private def ueRegOngoing : UeContextEntry :=
  { ueId := "imsi-007"
  , rmState := .registered
  , registrationOngoing := true }

private def ueDereg : UeContextEntry :=
  { ueId := "imsi-008"
  , rmState := .deregistered
  , cmState3gpp := .idle }

private def ueEdrxIdle : UeContextEntry :=
  { ueId := "imsi-009"
  , rmState := .registered
  , cmState3gpp := .idle
  , edrxIdleMode := .edrxCmIdle }

private def baseAmf : AmfState :=
  { ues := [ueConn, ueIdle, ueEdrxInactive, ueNonAllowed, ueRestricted,
            ueUnreachable, ueRegOngoing, ueDereg, ueEdrxIdle]
  , availableLmfIds := ["lmf-1"]
  , backupLmfId := none
  , supportDeferredLoc := true
  , directReportSupported := true }

/-! ## HTTP method and URI validation tests -/

#guard checkEnableUeReachHttpReq
  { method := .put, path := "/namf-mt/v1/ue-contexts/imsi-001/ueReachInd", hasBody := true } == true
#guard checkEnableUeReachHttpReq
  { method := .post, path := "/namf-mt/v1/ue-contexts/imsi-001/ueReachInd", hasBody := true } == false

#guard checkProvideDomainSelHttpReq
  { method := .get, path := "/namf-mt/v1/ue-contexts/imsi-001/UeContext",
    queryParams := [("info-class", "TADS")] } == true
#guard checkProvideDomainSelHttpReq
  { method := .get, path := "/namf-mt/v1/ue-contexts/imsi-001/UeContext",
    queryParams := [("info-class", "OTHER")] } == false

#guard checkEnableGroupReachHttpReq
  { method := .post, path := "/namf-mt/v1/ue-contexts/enable-group-reachability", hasBody := true } == true

#guard checkProvidePosInfoHttpReq
  { method := .post, path := "/namf-loc/v1/imsi-001/provide-pos-info", hasBody := true } == true
#guard checkProvideLocInfoHttpReq
  { method := .post, path := "/namf-loc/v1/imsi-001/provide-loc-info", hasBody := true } == true
#guard checkCancelLocHttpReq
  { method := .post, path := "/namf-loc/v1/imsi-001/cancel-pos-info", hasBody := true } == true

/-! ## 5.4.2.2 EnableUEReachability tests -/

#guard (decideEnableUeReachability baseAmf { ueId := "imsi-001" }).response.status == 200
#guard (decideEnableUeReachability baseAmf { ueId := "imsi-001" }).actions == []

#guard (decideEnableUeReachability baseAmf { ueId := "imsi-002" }).response.status == 200
#guard (decideEnableUeReachability baseAmf { ueId := "imsi-002" }).actions == [.cnPage "imsi-002"]

#guard (decideEnableUeReachability baseAmf { ueId := "imsi-009" }).actions == [.cnPage "imsi-009"]

#guard (decideEnableUeReachability baseAmf
  { ueId := "imsi-003", qosFlowPagingInfo := [qosHigh] }).actions ==
  [.ranPage "imsi-003" [qosHigh]]

#guard (decideEnableUeReachability baseAmf { ueId := "imsi-004" }).response.status == 403
#guard (decideEnableUeReachability baseAmf { ueId := "imsi-004" }).state == baseAmf
#guard (decideEnableUeReachability baseAmf
  { ueId := "imsi-004", regulatoryPrioritized := true }).response.status == 200

#guard (decideEnableUeReachability baseAmf { ueId := "imsi-005" }).response.status == 409
#guard (decideEnableUeReachability baseAmf { ueId := "imsi-005" }).actions == []

#guard isValidUnreachableRejection
  (decideEnableUeReachability baseAmf { ueId := "imsi-006" }).response == true

#guard smfMustResendEnableUeReach
  { previousArp := 5, previousPpi := 1, waitingOrMaxWaitRejected := true, bufferedAtUpf := true }
  2 1 true false == true

#guard smfMustResendEnableUeReach
  { previousArp := 5, previousPpi := 1, waitingOrMaxWaitRejected := true, bufferedAtUpf := true }
  6 1 true false == false

#guard smfMayResendEnableUeReach
  { previousArp := 5, previousPpi := 1, waitingOrMaxWaitRejected := true, bufferedAtUpf := false }
  true 7 false true == true

#guard upsertQosFlowPaging [qosLow] [qosHigh] == [qosHigh]

#guard (completeEnableUeReachPaging baseAmf "imsi-002" false).response.status == 200
#guard (completeEnableUeReachPaging baseAmf "imsi-002" true).response.status == 409
#guard (completeEnableUeReachRrcInactive baseAmf "imsi-003" true).response.status == 200
#guard (completeEnableUeReachRrcInactive baseAmf "imsi-003" false).response.status == 504

/-! ## 5.4.2.3 ProvideDomainSelectionInfo tests -/

#guard (decideProvideDomainSelectionInfo baseAmf "imsi-001").response.status == 200
#guard (decideProvideDomainSelectionInfo baseAmf "imsi-007").response.status == 409
#guard domainSelConsumerShouldRetry (decideProvideDomainSelectionInfo baseAmf "imsi-007").response == true
#guard (decideProvideDomainSelectionInfo baseAmf "imsi-008").response.status == 403
#guard (decideProvideDomainSelectionInfo baseAmf "missing").response.status == 404

/-! ## 5.4.2.4 / 5.4.2.5 Group Reachability & Notify tests -/

#guard (decideEnableGroupReachability baseAmf
  { tmgi := "tmgi-1", ueIds := ["imsi-001", "imsi-002"], notifyUri := "https://smf/cb" }).response.body ==
  some { connectedUeIds := ["imsi-001"] }

#guard (decideEnableGroupReachability baseAmf
  { tmgi := "tmgi-1", ueIds := ["imsi-001", "imsi-002"], notifyUri := "https://smf/cb" }).actions ==
  [.cnPage "imsi-002"]

#guard (decideEnableGroupReachability baseAmf
  { tmgi := "tmgi-2", ueIds := ["imsi-002"], notifyUri := "https://smf/cb" }).response.body ==
  some { connectedUeIds := [] }

#guard (decideEnableGroupReachability baseAmf
  { tmgi := "tmgi-3", ueIds := ["unknown"], notifyUri := "https://smf/cb" }).response.status == 404

#guard (buildUeReachInfoNotifyReq "https://smf/cb"
  { reachableUeIds := ["imsi-001"], unresponsiveUeIds := ["imsi-002"] }).method == .post
#guard (handleUeReachInfoNotifyConsumer true).status == 204
#guard (handleUeReachInfoNotifyConsumer false 403).status == 403

/-! ## 5.5.1 Ranging/SL & 5.5.2.2 ProvidePositioningInfo tests -/

#guard (RangingSlGroupRequest.valid { ueIds := ["a"], requestedResults := [.relativeLocations] }) == false
#guard (RangingSlGroupRequest.valid { ueIds := ["a", "b"], requestedResults := [.distanceAndDirections] }) == true

#guard (decideProvidePositioningInfo baseAmf
  { ueId := "imsi-001", directReportRequested := true }).response.status == 200
#guard ((decideProvidePositioningInfo baseAmf
  { ueId := "imsi-001", directReportRequested := true }).response.body.bind (·.targetAmfId)) ==
  some "amf-target-1"
#guard ((decideProvidePositioningInfo baseAmf
  { ueId := "imsi-001", directReportRequested := true }).response.body.bind (·.directReportInd)) ==
  some true
#guard (decideProvidePositioningInfo baseAmf
  { ueId := "imsi-001", isDeferred := true, deferredSessionId := some "d1" }).response.status == 204
#guard (decideProvidePositioningInfo baseAmf
  { ueId := "imsi-001", timingAndLmf := { requestedLmfId := some "lmf-missing" } }).response.status == 403
#guard (decideProvidePositioningInfo baseAmf
  { ueId := "imsi-008" }).response.status == 403

/-! ## 5.5.2.3 EventNotify, 5.5.2.4 ProvideLocationInfo, 5.5.2.5 CancelLocation tests -/

#guard (buildLocationEventNotifyReq "https://gmlc/cb"
  (buildLocationEventNotifyData .periodicLocation (.supi "imsi-001")
    (lmfUsesNrppaPeriodic := true))).body.nrppaPeriodicInd == some true
#guard (handleEventNotifyConsumer true).status == 204
#guard (handleEventNotifyConsumer false 403).status == 403

#guard (decideProvideLocationInfo baseAmf { ueId := "imsi-002", reqCurrentLoc := true } true).actions ==
  [.cnPage "imsi-002"]
#guard ((decideProvideLocationInfo baseAmf { ueId := "imsi-002", reqCurrentLoc := true } true).response.body.map
  (·.currentLoc)) == some true
#guard ((decideProvideLocationInfo baseAmf { ueId := "imsi-002", reqCurrentLoc := true } false).response.body.map
  (·.currentLoc)) == some false
#guard (decideProvideLocationInfo baseAmf { ueId := "imsi-001", reqCurrentLoc := true } true true).actions ==
  [.ngRanDirectLocationReport "imsi-001"]
#guard ((decideProvideLocationInfo baseAmf { ueId := "imsi-001", reqCurrentLoc := false }).response.body.bind
  (·.npliNon3gpp)) == some "n3iwf-1"

#guard (decideCancelLocation baseAmf { ueId := "imsi-001", sessionId := "sess-1" }).actions ==
  [.cancelLocTowardUe "imsi-001" "sess-1"]
#guard (decideCancelLocation baseAmf
  { ueId := "imsi-001", sessionId := "sess-2", nrppaPeriodicInd := true }).actions ==
  [.skipCancelLocTowardUe "imsi-001" "sess-2"]
#guard (decideCancelLocation baseAmf { ueId := "imsi-001", sessionId := "missing" }).response.status == 403

/-! ## Decidable table checks -/

example : enableUeReachErrorTable.all (fun e => causeMatchesStatus enableUeReachErrorTable e.statusCode e.cause) = true := by
  decide

example : providePosInfoErrorTable.all (fun e => causeMatchesStatus providePosInfoErrorTable e.statusCode e.cause) = true := by
  decide

end FiveGLean.TS29518.MtLocation.Tests
