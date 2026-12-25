/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.AssocDiscard
import FiveGLean.TS29244.AssocMsg

/-! # TS 29.244 PFCP Association messages (clause 7.4.4) tests -/

namespace FiveGLean.TS29244.AssocMsg

private def sampleUpState : PfcpNodeState :=
  { nodeId := "upf1.example"
    recoveryTimestamp := 1000
    upFeatures := { pfdm := true, papfd := true, loadControl := true, overloadControl := true } }

private def sampleCpState : PfcpNodeState :=
  { nodeId := "smf1.example"
    recoveryTimestamp := 2000
    cpFeatures := { papfd := true, loadControl := true, overloadControl := true } }

private def cpCtx : SenderContext :=
  { role := .cp
    cpSupportsAnyFeature := true
    bothSupportEpfar := true
    bothSupportUeIpUsage := true }

private def upCtx : SenderContext :=
  { role := .up
    upSupportsAnyFeature := true
    is5gUp := true
    upfInstanceIdAvailable := true
    ueIpPoolsConfigured := true
    perSliceUpResourceMgmt := true
    supportsOpConfigCaps := true
    configuredForIpups := true
    existingAssoc := true
    sessionsRetained := true }

private def validCpFeats : AssocCpFeatures :=
  { base := { papfd := true }, sset := true, mpas := true, epfar := true, ueIpUsageReporting := true }

private def validUpFeats : AssocUpFeatures :=
  { base := { pfdm := true, papfd := true }, un6dm := true, epfar := true,
    ueIpUsageReporting := true, perSliceUpResourceMgmt := true }

private def validClockDrift : ClockDriftControlInfo :=
  { requestedInfo := some { timeOffsetReporting := true, cumulativeRateRatioReporting := true }
    timeDomainNumbers := [0, 1]
    timeOffsetThreshold := some 100
    cumulativeRateRatioThreshold := some 50 }

private def validGtpuQos : GtpuPathQosControlInfo :=
  { remotePeers := [{ ipAddr := "192.0.2.10", networkInstance := some "internet" }]
    reportTrigger := some { periodic := true, thresholdBased := true }
    dscps := [46]
    measurementPeriod := some 10
    avgPacketDelayThreshold := some 25
    minWaitingTime := some 2 }

private def validProtoStamp : ProtocolSpecificConfigParams :=
  { protocol := some .stamp
    endpointPort := some 862
    stampSecurityMode := some { integrityProtected := true, confidentialityProtected := false }
    stampHmacKey := some [1, 2, 3, 4]
    stampReflectorMode := some .stateful }

private def validProtoTwamp : ProtocolSpecificConfigParams :=
  { protocol := some .twamp
    endpointPort := some 862
    owampTwampSecurityMode := some .authenticated
    owampTwampKeyPairs := [{ keyId := "k1", sharedSecret := [9, 8, 7] }] }

private def validN6Ctrl : N6DelayMeasControlInfo :=
  { controlId := some 7
    endpointAddrs := ["198.51.100.1"]
    networkInstance := some "n6-net"
    protocols := [.stamp, .twamp]
    protocolParams := some validProtoStamp
    reportingType := some .periodic
    measurementPeriod := some 30 }

private def validUeIpPool : UeIpPoolInfo :=
  { poolIdentities := ["pool-1", "pool-2"]
    networkInstance := some "internet"
    snssais := ["1-000001"]
    ipVersion := some .ipv4v6 }

private def validUeIpUsage : UeIpUsageInfo :=
  { seqNum := some 10
    usageMetric := some 65
    validityTimer := some 60
    numUeIpAddresses := some 1024
    networkInstance := some "internet"
    poolId := some "pool-1"
    snssai := some "1-000001" }

private def validSetupReqCp : AssocSetupRequest :=
  { nodeId := some "smf1.example"
    recoveryTimestamp := some 2000
    cpFeatures := some validCpFeats
    altSmfAddrs := [{ ipv4 := some "10.0.0.2" }]
    smfSetId := some "smf-set.example"
    sessionRetention := some { cpEntityIpAddrs := [] }
    gtpuPathQos := [validGtpuQos]
    clockDrift := [validClockDrift]
    n6DelayCtrl := [validN6Ctrl] }

private def validSetupReqUp : AssocSetupRequest :=
  { nodeId := some "upf1.example"
    recoveryTimestamp := some 1000
    upFeatures := some validUpFeats
    ueIpPools := [validUeIpPool]
    upfInstanceId := some "550e8400-e29b-41d4-a716-446655440000"
    flags := buildAssocSetupReqFlags upCtx
    n6DelayProtocols := some [.stamp, .twamp]
    opConfigCaps := ["cap-a", "cap-b"]
    packetInspection := some 3 }

-- Setup Request validation & acceptance (CP and UP senders)
#guard checkAssocSetupReq cpCtx validSetupReqCp == .ok
#guard checkAssocSetupReq upCtx validSetupReqUp == .ok

private def setupRes := recvAssocSetupRequest sampleUpState {} cpCtx upCtx validSetupReqCp
#guard setupRes.2.2.cause == some .requestAccepted
#guard setupRes.1.isAssociated "smf1.example" == true
#guard setupRes.2.2.flags == some { psrei := true, uupsi := true }
#guard setupRes.2.1.clockDrift.length == 1
#guard setupRes.2.1.gtpuPathQos.length == 1
#guard setupRes.2.1.n6DelayCtrl.length == 1

-- Missing mandatory IEs rejected with mandatoryIeMissing
#guard (recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with nodeId := none }).2.2.cause == some .mandatoryIeMissing
#guard (recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with recoveryTimestamp := none }).2.2.cause == some .mandatoryIeMissing

-- Missing conditional IEs rejected with conditionalIeMissing
#guard (recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with smfSetId := none }).2.2.cause == some .conditionalIeMissing
#guard (recvAssocSetupRequest sampleCpState {} upCtx cpCtx
  { validSetupReqUp with upFeatures := none }).2.2.cause == some .conditionalIeMissing
#guard (recvAssocSetupRequest sampleCpState {} upCtx cpCtx
  { validSetupReqUp with upfInstanceId := none }).2.2.cause == some .conditionalIeMissing
#guard (recvAssocSetupRequest sampleCpState {} upCtx cpCtx
  { validSetupReqUp with n6DelayProtocols := none }).2.2.cause == some .conditionalIeMissing

-- Unexpected IEs are discarded and the rest of the message is processed
#guard (recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with
    clockDrift := [{ validClockDrift with configuredTimeDomain := some true }] }).2.2.cause ==
  some .requestAccepted
#guard (recvAssocUpdateRequest setupRes.1 setupRes.2.1 upCtx
  { nodeId := some "smf1.example", cpFeatures := some validCpFeats,
    altSmfAddrs := [{ ipv4 := some "10.0.0.2" }] }).2.2.cause == some .requestAccepted
#guard (recvAssocSetupResponse cpCtx
  { nodeId := some "smf1.example", cause := some .requestAccepted,
    recoveryTimestamp := some 1000, cpFeatures := some validCpFeats,
    smfSetId := some "smf-set.example", packetInspection := some 3 }).2 == .ok
#guard (recvAssocUpdateResponse cpCtx
  { nodeId := some "smf1.example", cause := some .requestAccepted,
    upFeatures := some validUpFeats }).2 == .ok

-- An update without CP Function Features does not withdraw the features advertised earlier
#guard checkUpdateReqAltSmfAddrs { altSmfAddrs := [{ ipv4 := some "10.0.0.2" }] } == .ok
#guard checkUpdateReqAltSmfAddrs { cpFeatures := some {}, altSmfAddrs := [{ ipv4 := some "10.0.0.2" }] }
  == .err (.unexpectedIe ieTypeAlternativeSmfIp)
#guard checkUpdateReqSmfSetId { cpCtx with smfSetIdChanged := true }
  { smfSetId := some "smf-set.example" } == .ok
#guard (discardUnexpectedUpdateReq cpCtx
  { altSmfAddrs := [{ ipv4 := some "10.0.0.2" }] }).altSmfAddrs.length == 1

-- An optional IE with an invalid value is treated as absent (clause 7.6.8)
#guard checkAssocSetupReq cpCtx { validSetupReqCp with altSmfAddrs := [{}] } != .ok
private def setupInvalidOptional := recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with
    altSmfAddrs := [{}, { ipv4 := some "10.0.0.2" }]
    sessionRetention := some { cpEntityIpAddrs := [""] }
    flags := some {} }
#guard setupInvalidOptional.2.2.cause == some .requestAccepted
#guard (recvAssocUpdateRequest setupRes.1 setupRes.2.1 cpCtx
  { nodeId := some "smf1.example", altSmfAddrs := [{}], smfSetId := some "",
    flags := some {} }).2.2.cause == some .requestAccepted
-- A conditional IE that is expected is still refused when its value is invalid
#guard (recvAssocSetupRequest sampleUpState {} cpCtx upCtx
  { validSetupReqCp with smfSetId := some "" }).2.2.cause != some .requestAccepted

-- Session retention resolution
#guard resolveSessionRetention { cpEntityIpAddrs := [] } == .allSessions
#guard resolveSessionRetention { cpEntityIpAddrs := ["10.0.0.1"] } == .specificEntities ["10.0.0.1"]

-- Grouped IE checks
#guard checkClockDriftControlInfo validClockDrift == .ok
#guard checkClockDriftControlInfo { validClockDrift with configuredTimeDomain := some true } ==
  .err (.unexpectedIe ieTypeTimeDomainNumber)
#guard checkClockDriftControlInfo { validClockDrift with timeOffsetThreshold := none } ==
  .err (.missingConditional ieTypeTimeOffsetThreshold)
#guard shouldReportTimeOffset 10 100 110 == false
#guard shouldReportTimeOffset 10 100 111 == true
#guard shouldReportTimeOffset 10 (-5) 6 == true
#guard shouldReportTimeOffset 10 (-100) (-111) == true
#guard shouldReportRateRatio 10 (-5) 5 == false
#guard shouldReportRateRatio 10 5 (-6) == true

#guard checkGtpuPathQosControlInfo validGtpuQos false == .ok
#guard checkGtpuPathQosControlInfo { validGtpuQos with remotePeers := [] } false ==
  .err (.missingConditional ieTypeRemoteGtpuPeer)
#guard checkGtpuPathQosControlInfo { validGtpuQos with measurementPeriod := none } false ==
  .err (.missingConditional ieTypeMeasurementPeriod)
#guard canEmitGtpuReport 5 100 104 == false
#guard canEmitGtpuReport 5 100 105 == true

#guard checkProtocolSpecificConfig validProtoStamp == .ok
#guard checkProtocolSpecificConfig validProtoTwamp == .ok
#guard checkProtocolSpecificConfig { validProtoStamp with owampTwampSecurityMode := some .encrypted } ==
  .err (.unexpectedIe ieTypeOwampTwampSecurityMode)
#guard checkN6DelayMeasControlInfo validN6Ctrl == .ok
#guard checkN6DelayMeasControlInfo { validN6Ctrl with measurementPeriod := none } ==
  .err (.missingConditional ieTypeMeasurementPeriod)

#guard checkUeIpPoolInfo validUeIpPool == .ok
#guard checkUeIpPoolInfo { validUeIpPool with poolIdentities := [] } ==
  .err (.missingMandatory ieTypeUeIpPoolId)

#guard checkUeIpUsageInfo upCtx validUeIpUsage == .ok
#guard checkUeIpUsageInfo upCtx { validUeIpUsage with usageMetric := some 101 } ==
  .err (.invalidValue ieTypeMetric)
#guard ueIpUsageFull { validUeIpUsage with usageMetric := some 100 } == true
#guard isUeIpUsageValidAt 1000 validUeIpUsage 1059 == true
#guard isUeIpUsageValidAt 1000 validUeIpUsage 1060 == false

-- Update Request: replacement, stopAll, unassociated rejection, usage collation
private def updReqStop : AssocUpdateRequest :=
  { nodeId := some "smf1.example"
    flags := buildAssocUpdateReqFlags cpCtx true
    clockDriftUpdate := some .stopAll
    gtpuPathQosUpdate := some .stopAll
    n6DelayUpdate := some .stopAll }

private def updResOk := recvAssocUpdateRequest setupRes.1 setupRes.2.1
  { cpCtx with clockDriftNeedsMod := true, gtpuQosNeedsMod := true, n6DelayNeedsMod := true }
  updReqStop
#guard updResOk.2.2.cause == some .requestAccepted
#guard updResOk.2.1.clockDrift.isEmpty == true
#guard updResOk.2.1.gtpuPathQos.isEmpty == true
#guard updResOk.2.1.n6DelayCtrl.isEmpty == true

-- Unassociated peer rejected on Update Request
#guard (recvAssocUpdateRequest sampleUpState {} cpCtx { nodeId := some "unknown.example" }).2.2.cause ==
  some .noEstablishedPfcpAssoc

-- Release Request: missing Node ID, unassociated, valid release
#guard (recvAssocReleaseRequest setupRes.1 { nodeId := none }).2.cause == some .mandatoryIeMissing
#guard (recvAssocReleaseRequest setupRes.1 { nodeId := some "other.example" }).2.cause ==
  some .noEstablishedPfcpAssoc
private def relRes := recvAssocReleaseRequest setupRes.1 { nodeId := some "smf1.example" }
#guard relRes.2.cause == some .requestAccepted
#guard relRes.1.isAssociated "smf1.example" == false

-- Response validators
#guard checkAssocSetupResp upCtx
  { nodeId := some "upf1.example", cause := some .requestAccepted, recoveryTimestamp := some 1000,
    upFeatures := some validUpFeats, upfInstanceId := some "nf-1",
    n6DelayProtocols := some [.stamp], flags := some { psrei := true } } == .ok
#guard checkAssocUpdateResp cpCtx
  { nodeId := some "smf1.example", cause := some .requestAccepted, cpFeatures := some validCpFeats } == .ok
#guard checkAssocReleaseResp
  { nodeId := some "upf1.example", cause := some .requestAccepted } == .ok

-- Version Not Supported Response
private def vns := makeVersionNotSupported 77 1
#guard checkVersionNotSupportedBody vns == .ok
#guard (encodeVersionNotSupported vns).length == 8
#guard (encodeVersionNotSupported vns).head? == some 32
#guard checkVersionOrVns 2 77 1 == some vns
#guard checkVersionOrVns 1 77 1 == none

-- Kernel-checked examples
example : CauseValue.mandatoryIeMissing.toNat = 66 := by decide
example : CauseValue.conditionalIeMissing.toNat = 67 := by decide
example : CauseValue.requestAccepted.toNat = 1 := by decide
example : CauseValue.noEstablishedPfcpAssoc.toNat = 72 := by decide
example : (encodeClockDriftControlInfo validClockDrift).kind = ieTypeClockDriftCtrlInfo := by decide

end FiveGLean.TS29244.AssocMsg
