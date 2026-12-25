/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.NodeMsg

/-! # TS 29.244 node-related message formats and validation examples -/

namespace FiveGLean.TS29244.NodeMsg

open FiveGLean.TS29244

/-! ## Heartbeat (clause 7.4.2) -/

private def hbValidReq : HeartbeatReqBody :=
  { recoveryTimeStamp := some 1000, sourceIpAddress := some "10.0.0.1" }

private def hbValidNoSrcReq : HeartbeatReqBody :=
  { recoveryTimeStamp := some 1000, sourceIpAddress := none }

private def hbMissingRtReq : HeartbeatReqBody :=
  { recoveryTimeStamp := none, sourceIpAddress := some "10.0.0.1" }

#guard validateHeartbeatReq hbValidReq == .ok
#guard validateHeartbeatReq hbValidNoSrcReq == .ok
#guard validateHeartbeatReq hbMissingRtReq == .err .mandatoryIeMissing ieTypeRecoveryTimeStamp
#guard handleHeartbeatReq 2000 hbValidReq == .reply { recoveryTimeStamp := some 2000 }
#guard handleHeartbeatReq 2000 hbMissingRtReq == .discard
#guard validateHeartbeatResp { recoveryTimeStamp := some 2000 } == .ok
#guard validateHeartbeatResp { recoveryTimeStamp := none } ==
  .err .mandatoryIeMissing ieTypeRecoveryTimeStamp

/-! ## PFD Management (clause 7.4.3) -/

private def samplePfdCtx1 : PfdContextIE := { pfdContents := [[1, 2], [3, 4]] }
private def samplePfdCtxEmpty : PfdContextIE := { pfdContents := [] }

private def appEntryA : AppIdsPfdsIE :=
  { applicationId := some "app-a", pfdContexts := [samplePfdCtx1] }

private def appEntryB : AppIdsPfdsIE :=
  { applicationId := some "app-b", pfdContexts := [samplePfdCtx1] }

private def appEntryDeleteA : AppIdsPfdsIE :=
  { applicationId := some "app-a", pfdContexts := [] }

private def appEntryNoId : AppIdsPfdsIE :=
  { applicationId := none, pfdContexts := [samplePfdCtx1] }

private def checkAppBReject (a : AppIdsPfdsIE) : Option CauseCode :=
  if a.applicationId == some "app-b" then some .pfdContentsSyntaxError else none

#guard validatePfdContext samplePfdCtx1 == .ok
#guard validatePfdContext samplePfdCtxEmpty == .err .mandatoryIeMissing ieTypePfdContents
#guard validateAppIdsPfds appEntryA == .ok
#guard validateAppIdsPfds appEntryDeleteA == .ok
#guard validateAppIdsPfds appEntryNoId == .err .mandatoryIeMissing ieTypeApplicationId

private def initPfdTable : List (AppId × List PfdEntry) :=
  [("app-a", [{ pfdId := "p0", content := [9] }]),
   ("app-z", [{ pfdId := "p0", content := [8] }])]

-- Empty request deletes all PFDs across all App IDs
private def clearAllOut :=
  handlePfdMgmtReq "upf1" .n4 initPfdTable true true (fun _ => none) { appIdsPfds := [] }
#guard clearAllOut.1 == []
#guard clearAllOut.2.bind (·.cause) == some .requestAccepted

-- Empty PFD context deletes only the targeted App ID
private def delOneOut :=
  handlePfdMgmtReq "upf1" .sxb initPfdTable true true (fun _ => none)
    { appIdsPfds := [appEntryDeleteA], nodeId := some "smf1" }
#guard assocLookup delOneOut.1 "app-a" == none
#guard (assocLookup delOneOut.1 "app-z").isSome == true
#guard delOneOut.2.bind (·.cause) == some .requestAccepted

-- Partial acceptance with mutual PAPFD
private def partialOut :=
  handlePfdMgmtReq "upf1" .n4 [] true true checkAppBReject
    { appIdsPfds := [appEntryA, appEntryB] }
#guard partialOut.2.bind (·.cause) == some .requestPartiallyAccepted
#guard partialOut.2.map (·.partialFailures) ==
  some [{ applicationId := some "app-b", failureCause := some .pfdContentsSyntaxError }]
#guard partialOut.2.map validatePfdMgmtResp == some .ok

-- Rejection without PAPFD leaves table untouched
private def noPapfdOut :=
  handlePfdMgmtReq "upf1" .n4 initPfdTable false true checkAppBReject
    { appIdsPfds := [appEntryA, appEntryB] }
#guard noPapfdOut.1 == initPfdTable
#guard noPapfdOut.2.bind (·.cause) == some .pfdContentsSyntaxError

-- A request on an interface for which it is not defined (Sxa) is silently discarded
#guard (handlePfdMgmtReq "upf1" .sxa initPfdTable true true (fun _ => none)
  { appIdsPfds := [appEntryA] }) == (initPfdTable, none)

-- An invalid optional Node ID is ignored
#guard (handlePfdMgmtReq "upf1" .n4 [] true true (fun _ => none)
  { appIdsPfds := [appEntryA], nodeId := some "" }).2.bind (·.cause) == some .requestAccepted
#guard validatePfdMgmtResp { cause := some .requestAccepted, nodeId := some "" } == .ok

-- Response validation checks Offending IE and Partial Failure Information
#guard validatePfdMgmtResp { cause := some .mandatoryIeMissing, offendingIe := none } ==
  .err .conditionalIeMissing ieTypeOffendingIe
#guard validatePfdMgmtResp { cause := some .mandatoryIeMissing, offendingIe := some ieTypeApplicationId } == .ok
#guard validatePfdMgmtResp { cause := some .requestPartiallyAccepted, partialFailures := [] } ==
  .err .conditionalIeMissing ieTypePfdPartialFailureInfo

/-! ## Node Report (clause 7.4.5) -/

private def samplePeer : RemoteGtpuPeerIE :=
  { ipAddress := some "192.0.2.10", networkInstance := some "internet" }

private def sampleClockDrift : ClockDriftReportIE :=
  { timeDomainNumber := some 1
    timeOffsetMeas := some (-12)
    cumulativeRateRatioMeas := some 5
    timeStamp := some 3000
    networkInstance := some "tsn"
    apnDnn := some "dnn.example"
    sNssai := some "1-000001" }

private def sampleQosInfo : QosInfoIE :=
  { averagePacketDelay := some 15
    minimumPacketDelay := some 5
    maximumPacketDelay := some 30
    dscp := some 46 }

private def sampleGtpuQos : GtpuPathQosReportIE :=
  { remoteGtpuPeer := some samplePeer
    gtpuPathInterfaceType := some 1
    qosReportTrigger := some 2
    timeStamp := some 3000
    startTime := some 2900
    qosInfo := [sampleQosInfo] }

private def sampleN6Report : N6DelayMeasReportIE :=
  { endpointAddress := some "203.0.113.5"
    networkInstance := some "internet"
    reportingType := some .periodic
    timeStamp := some 3000
    startTime := some 2950
    measurementInfo := some [1, 2, 3]
    endpointPort := some 8080 }

private def validNodeReportReq : NodeReportReqBody :=
  { nodeId := some "upf1.example"
    nodeReportType := some { upfr := true, uprr := true, ckdr := true,
                             gpqr := true, purr := true, vsr := true, n6dr := true }
    vendorSpecificNodeReportType := some 42
    userPlanePathFailureReport := some { remoteGtpuPeers := [samplePeer] }
    userPlanePathRecoveryReport := some { remoteGtpuPeers := [samplePeer] }
    clockDriftReports := [sampleClockDrift]
    gtpuPathQosReports := [sampleGtpuQos]
    peerUpRestartReport := some { remoteGtpuPeers := [samplePeer] }
    n6DelayMeasReports := [sampleN6Report] }

private def fullNodeReportCtx : NodeReportCtx :=
  { clockDriftAvail := { networkInstanceAvail := true, apnDnnAvail := true, sNssaiAvail := true }
    gtpuPathQosAvail := { interfaceTypeAvail := true, startTimeRequired := true,
                          qosInfoAvail := { minDelayAvail := true, maxDelayAvail := true, dscpAvail := true } }
    n6DelayMeasCtx := { startTimeRequired := true, measurementSucceeded := true } }

#guard validateNodeReportReq fullNodeReportCtx validNodeReportReq == .ok
#guard (handleNodeReportReq "smf1" .n4 .up .cp fullNodeReportCtx validNodeReportReq) ==
  some { nodeId := some "smf1", cause := some .requestAccepted }
#guard (handleNodeReportReq "smf1" .n4 .up .cp fullNodeReportCtx validNodeReportReq).map
  validateNodeReportResp == some .ok

-- Wrong direction silently discarded
#guard handleNodeReportReq "smf1" .n4 .cp .up fullNodeReportCtx validNodeReportReq == none

-- Missing mandatory / conditional IEs
#guard (handleNodeReportReq "smf1" .sxa .up .cp {}
  { nodeId := none, nodeReportType := some { upfr := true } }).bind (·.cause) ==
  some .mandatoryIeMissing
#guard (handleNodeReportReq "smf1" .sxa .up .cp {}
  { nodeId := some "upf1", nodeReportType := some { upfr := true } }).bind (·.offendingIe) ==
  some ieTypeUserPlanePathFailureReport
#guard validateQosInfo { dscpAvail := true } { averagePacketDelay := some 10, dscp := some 64 } ==
  .err .mandatoryIeIncorrect ieTypeTransportLevelMarking
#guard validateN6DelayMeasReport { measurementSucceeded := false }
  { sampleN6Report with measurementInfo := none, failureInfo := none } ==
  .err .conditionalIeMissing ieTypeN6DelayMeasFailureInfo
#guard validateN6DelayMeasReport { measurementSucceeded := true }
  { sampleN6Report with endpointPort := some 70000 } ==
  .err .mandatoryIeIncorrect ieTypeMeasEndpointPortNumber
#guard n6DelayMeasPayloadPresent sampleN6Report == true

/-! ## Session Set Deletion (clause 7.4.6) -/

private def sampleFqCsid : FqCsidIE := { nodeId := "smf1.example", csids := [1, 2, 3] }

private def validSessSetDelReq : SessionSetDelReqBody :=
  { nodeId := some "smf1.example", pgwcSmfFqCsid := some sampleFqCsid }

#guard (handleSessionSetDelReq "upf1" .n4 .cp .up { requirePgwcSmf := true } validSessSetDelReq) ==
  some { nodeId := some "upf1", cause := some .requestAccepted }
#guard (handleSessionSetDelReq "smf1" .n4 .up .cp { requirePgwcSmf := true } validSessSetDelReq) ==
  some { nodeId := some "smf1", cause := some .requestAccepted }
#guard handleSessionSetDelReq "upf1" .sxc .cp .up {} validSessSetDelReq == none
#guard (handleSessionSetDelReq "upf1" .n4 .cp .up { requirePgwcSmf := true }
  { nodeId := some "smf1" }).bind (·.cause) == some .conditionalIeMissing
#guard (handleSessionSetDelReq "upf1" .n4 .cp .up {} { nodeId := none }).bind (·.cause) ==
  some .mandatoryIeMissing
#guard (handleSessionSetDelReq "upf1" .n4 .cp .up {} { nodeId := none }).map
  validateSessionSetDelResp == some .ok

/-! ## Kernel-checked examples -/

example : handleHeartbeatReq 5000 { recoveryTimeStamp := none } = .discard := by decide

example : validateNodeReportReq {} { nodeId := some "upf1", nodeReportType := none } =
    .err .mandatoryIeMissing ieTypeNodeReportType := by decide

example : (handleSessionSetDelReq "upf1" .sxb .cp .up {} { nodeId := none }).bind
    (·.offendingIe) = some ieTypeNodeId := by decide

end FiveGLean.TS29244.NodeMsg
