/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Functions

/-! # TS 29.244 PFCP general functions tests (clauses 5.3, 5.5, 5.6, 5.8, 5.10, 5.11, 5.12) -/

namespace FiveGLean.TS29244.Functions

private def cpNode : NodeIdVal := .fqdn "smf1.example"
private def upNode : NodeIdVal := .fqdn "upf1.example"
private def upNode2 : NodeIdVal := .ipv4 "10.2.0.2"

private def fullUpFeats : FuncUpFeatures :=
  { empu := true, ftup := true, pdiOpt := true, upidp := true,
    loadControl := true, overloadControl := true, ueIpUsageReport := true }

private def fullCpFeats : FuncCpFeatures :=
  { upidp := true, loadControl := true, overloadControl := true, ueIpUsageReport := true }

private def sampleCpFteid : FTeid :=
  { owner := .cp, ownerNode := cpNode.key, ip := "10.1.0.1", teid := 100 }

private def sampleUpFteid : FTeid :=
  { owner := .up, ownerNode := upNode.key, ip := "10.2.0.1", teid := 200 }

private def sampleRanFteid : FTeid :=
  { owner := .up, ownerNode := "gnb1.example", ip := "10.3.0.1", teid := 300 }

private def oldRanFteid : FTeid :=
  { owner := .up, ownerNode := "gnb0.example", ip := "10.3.0.0", teid := 299 }

/-! ## Clause 5.3: Data forwarding and End Marker tests -/

#guard tunnelGranularityAllowed .epc .perBearer == true
#guard tunnelGranularityAllowed .epc .perPduSession == false
#guard tunnelGranularityAllowed .gc5 .perPduSession == true
#guard isValidScenario3Tunnel .cpBuffering .epc .perBearer == true
#guard isValidScenario3Tunnel .cpBuffering .gc5 .perPduSession == true
#guard isValidScenario3Tunnel .cpBuffering .gc5 .perUpFunction == false
#guard isValidScenario12SharedTunnel .ueToFromCp .perUpFunction == true
#guard isValidScenario5Tunnel .cpCiot5gs .gc5 .perPduSession == true
#guard isValidScenario5Tunnel .cpCiot5gs .epc .perPduSession == false

-- Session context kinds
#guard SessionContextKind.validFor .epc (.pdnConnection (some 5)) == true
#guard SessionContextKind.validFor .epc .tdfSession == true
#guard SessionContextKind.validFor .gc5 .pduSession == true
#guard SessionContextKind.validFor .gc5 (.standalone "end-marker") == true

-- UP->CP encapsulation and CP lookup by F-TEID
private def cpLookupTbl : List CpFteidEntry :=
  [{ fteid := sampleCpFteid, seid := 1, pdrId := 1, pdnOrPduSessionId := 42, bearerId := some 5 }]
private def extQfi : GtpUExtHeader := { headerType := 0x85, contents := [1] }
private def extS5 : GtpUExtHeader := { headerType := 0x40, contents := [9] }
private def dlFromN9 : UserPlanePacket :=
  .gPdu { srcIp := "10.9.0.1", dstIp := "10.2.0.1", teid := 55, extHeaders := [extS5] } [1, 2, 3] none
private def forwardedToCp : UserPlanePacket :=
  scenario3ForwardUpToCp "10.2.0.1" sampleCpFteid [extQfi] dlFromN9

#guard isGtpUEncapsulated forwardedToCp == true
#guard identifyPdnBearerByFteid cpLookupTbl forwardedToCp == some (42, some 5)

-- Scenario 3 round-trip preserves extension headers
#guard match (scenario3ForwardCpToUp "10.1.0.1" sampleUpFteid forwardedToCp).bind
    (scenario3ForwardUpToRan "10.2.0.1" sampleRanFteid) with
  | some (.gPdu ranHdr _ _) => ranHdr.extHeaders == [extS5, extQfi]
  | _ => false

-- Clause 5.3.2: End Marker mode, SNDEM, and CP construction gated by response
#guard selectEndMarkerMode fullUpFeats true == .upConstructed
#guard selectEndMarkerMode { fullUpFeats with empu := false } true == .cpConstructed
#guard (sendCpEndMarkerIfSwitched none "10.1.0.1" sampleUpFteid sampleUpFteid oldRanFteid).isNone
#guard match sendCpEndMarkerIfSwitched (some .requestAccepted) "10.1.0.1" sampleUpFteid sampleUpFteid oldRanFteid with
  | some (.gPdu outer _ (some inner)) =>
    outer.dstIp == sampleUpFteid.ip && outer.teid == sampleUpFteid.teid &&
    inner.isEndMarker == true && inner.dstIp == oldRanFteid.ip && inner.teid == oldRanFteid.teid &&
    inner.srcIp == sampleUpFteid.ip
  | _ => false

private def baseFar : FarSpec :=
  { farId := 1, dstInterface := .access, applyAction := { forw := true } }
#guard (upModifyFarFteid baseFar .gtpuUdpIpv4 sampleRanFteid).switchedBeforeResponse == true
#guard ((requestUpEndMarkers fullUpFeats 1 [(baseFar, .gtpuUdpIpv4, sampleRanFteid)]).map
  fun r => r.updateFars.map (·.applyAction.sndem)) == some [true]

-- Clause 5.3.4: complete G-PDU forwarded when OHR absent
private def noOhrPdr : PdrSpec :=
  { pdrId := 10, srcInterface := .access, outerHeaderRemoval := none, farId := 1 }
#guard validScenario12Ohr true false noOhrPdr == true
#guard match scenario12ForwardUpToCp "10.2.0.1" sampleCpFteid noOhrPdr dlFromN9 with
  | .gPdu _ _ (some inner) => inner.teid == 55
  | _ => false

-- Clause 5.3.4.3: CP->UP nested G-PDU carrying downstream F-TEID
#guard match scenario12ForwardCpToUp "10.1.0.1" sampleUpFteid (some sampleRanFteid) [7, 8] with
  | .gPdu outer _ (some inner) => outer.teid == 200 && inner.teid == 300
  | _ => false

-- Clause 5.3.5: Scenario 5 DL rules validation
private def s5Pdr : PdrSpec :=
  { pdrId := 11, srcInterface := .core, outerHeaderRemoval := some .gtpuUdpIpv4, farId := 2 }
private def s5Far : FarSpec :=
  { farId := 2, dstInterface := .cpFunctionSide, outerHeaderCreation := some (.gtpuUdpIpv4, sampleCpFteid) }
#guard validScenario5UpToCpRules true false [s5Pdr] s5Far == true
#guard validScenario5UpToCpRules true true [s5Pdr] s5Far == false
#guard validScenario5UpToCpRules true false [noOhrPdr] s5Far == false

/-! ## Clause 5.5: F-TEID allocation and release tests -/

private def initPool : FteidPool := { upNodeId := upNode.key, upIp := "10.2.0.1" }

-- Reject CP-allocated F-TEID unless restoration
private def badAllocRes := allocateFteidsForRequest initPool 1
  [{ pdrId := 1, localFteidReq := { choose := false, explicitFteid := some sampleCpFteid } }]
#guard badAllocRes.cause == .invalidFteidAllocationOption

-- Restoration exception accepts explicit F-TEID
private def restoreAllocRes := allocateFteidsForRequest initPool 1
  [{ pdrId := 1, localFteidReq := { choose := false, explicitFteid := some sampleUpFteid }, isRestoration := true }]
#guard restoreAllocRes.cause == .requestAccepted
#guard restoreAllocRes.assigned.length == 1

-- CHOOSE ID shares the exact same UP-allocated F-TEID across PDR 1 and PDR 2,
-- while PDR 3 gets a distinct F-TEID
private def batchAllocRes := allocateFteidsForRequest initPool 1
  [ { pdrId := 1, localFteidReq := { choose := true, chooseId := some 7 } },
    { pdrId := 2, localFteidReq := { choose := true, chooseId := some 7 } },
    { pdrId := 3, localFteidReq := { choose := true, redundant := true } } ]
#guard batchAllocRes.cause == .requestAccepted
#guard match batchAllocRes.assigned with
  | [(_, f1), (_, f2), (_, f3)] =>
    f1 == f2 && f1.teid != f3.teid && f1.owner == .up && f3.redundant == true
  | _ => false

-- Releasing PDR 1 keeps shared F-TEID; releasing PDR 2 frees it
private def afterRel1 := releasePdrFteid batchAllocRes.pool 1 1
private def afterRel2 := releasePdrFteid afterRel1 1 2
#guard afterRel1.bindings.length == 2
#guard afterRel2.bindings.length == 1
#guard (releaseSessionFteids batchAllocRes.pool 1).bindings.isEmpty

-- PDRs referring to one Traffic Endpoint share its F-TEID, within one request and in a later
-- one, and removing the Traffic Endpoint frees it
private def teFirst := allocateFteidsForRequest initPool 1
  [ { pdrId := 1, trafficEndpointId := some 3, localFteidReq := { choose := true } },
    { pdrId := 2, trafficEndpointId := some 3, localFteidReq := { choose := true } } ]
private def teLater := allocateFteidsForRequest teFirst.pool 1
  [{ pdrId := 4, trafficEndpointId := some 3, localFteidReq := { choose := true } }]
#guard match teFirst.assigned, teLater.assigned with
  | [(_, f1), (_, f2)], [(_, f4)] => f1 == f2 && f1 == f4
  | _, _ => false
#guard teLater.pool.bindings.length == 1
#guard (releaseFteids teLater.pool 1 (.trafficEndpoint 3)).bindings.isEmpty

-- The CP request for a shared F-TEID gets the same F-TEID for both PDRs
#guard match (allocateFteidsForRequest initPool 1 (cpRequestSharedFteid [1, 2] 9)).assigned with
  | [(_, f1), (_, f2)] => f1 == f2
  | _ => false

/-! ## Clause 5.6: Session handling and delta modification tests -/

private def pdrInit : PdrSpec :=
  { pdrId := 1, srcInterface := .access, farId := 1, urrIds := [10, 11], qerIds := [20] }
private def rulesInit : FuncSessionRules :=
  { pdrs := [pdrInit]
    fars := [baseFar]
    urrs := [{ urrId := 10 }, { urrId := 11 }]
    qers := [{ qerId := 20 }]
    ruleIes := [(10, { ies := [(1, [[1], [2]]), (2, [[3]])] })] }

-- Delta clears URRs on PDR 1, removes URR 11, and removes all occurrences of IE type 1 on URR 10
private def rulesAfterMod := applySessionModDelta rulesInit
  { updatePdrs := [{ pdrId := 1, clearUrrIds := true }]
    removeUrrIds := [11]
    ieDeltas := [(10, [{ ieType := 1, nullLength := true }])] }
#guard (rulesAfterMod.pdrs.headD pdrInit).urrIds == []
#guard (rulesAfterMod.pdrs.headD pdrInit).qerIds == [20]
#guard rulesAfterMod.urrs.length == 1
#guard match assocLookup rulesAfterMod.ruleIes 10 with
  | some s => assocLookup s.ies 1 == none && assocLookup s.ies 2 == some [[3]]
  | none => false

/-! ## Clause 5.8: PFCP association tests -/

private def lookupUp : PeerLookupResult :=
  { peerNodeId := upNode, source := .nrf, addresses := ["10.2.0.1", "10.2.0.2"] }
#guard selectSetupDestIp lookupUp 0 == some "10.2.0.1"
#guard selectSetupDestIp lookupUp 1 == some "10.2.0.2"
#guard canUsePeerAddress lookupUp "10.2.0.2" == true
#guard canUsePeerAddress lookupUp "10.9.9.9" == false

private def sys0 : SystemState := { fteidPool := initPool }
#guard cpReceiveSessionMsg sys0 cpNode upNode == .noEstablishedPfcpAssociation
#guard upReceiveSessionMsg sys0 cpNode upNode == .noEstablishedPfcpAssociation
#guard (establishSession sys0 cpNode upNode "10.1.0.1" "10.2.0.1").2.1 == .noEstablishedPfcpAssociation

private def assocRes := establishAssociation sys0 cpNode upNode ["10.1.0.1"] ["10.2.0.1", "10.2.0.2"] fullCpFeats fullUpFeats
private def sys1 := assocRes.1
#guard assocRes.2 == .requestAccepted
-- Duplicate association for the same CP/UP pair is rejected even with different IPs
#guard (establishAssociation sys1 cpNode upNode ["10.1.0.9"] ["10.2.0.9"] fullCpFeats fullUpFeats).2 != .requestAccepted
-- Multiple distinct UP peers are allowed
#guard (establishAssociation sys1 cpNode upNode2 ["10.1.0.1"] ["10.2.0.2"] fullCpFeats fullUpFeats).2 == .requestAccepted

-- Post-setup CP and UP actions, Node ID consistency, and session lifecycle
private def sys2 := cpPostAssocSetup sys1 cpNode upNode fullCpFeats true
private def sys3 := upUpdateAssocState sys2 cpNode upNode fullUpFeats (some 40) (some 20) false false
private def sys4 := upReportUeIpUsage sys3 cpNode upNode
#guard match findAssociation sys4 cpNode upNode with
  | some a =>
    a.nodeParamsProvisioned && a.loadInfo == some 40 && a.overloadInfo == some 20 &&
    a.ueIpUsageReported &&
    validateNodeMsgNodeId a false .cp cpNode == .requestAccepted &&
    validateNodeMsgNodeId a false .cp upNode == .nodeIdMismatch &&
    validateNodeMsgNodeId a true .cp upNode == .requestAccepted
  | none => false

private def sessRes := establishSession sys4 cpNode upNode "10.1.0.1" "10.2.0.1" .pduSession
private def sys5 := sessRes.1
#guard sessRes.2.1 == .requestAccepted
#guard validateSessionFseid sys5 .up { entityIp := "10.2.0.1", seid := 1 } == true
#guard validateSessionFseid sys5 .up { entityIp := "10.2.0.1", seid := 99 } == false

-- Graceful shutdown blocks new sessions
private def sysShutdown := upUpdateAssocState sys5 cpNode upNode fullUpFeats (some 40) (some 20) true false
#guard (establishSession sysShutdown cpNode upNode "10.1.0.1" "10.2.0.1").2.1 == .gracefulShutdownInProgress

-- Deleting the session releases its F-SEID
private def sys6 := deleteSession sys5 1
#guard validateSessionFseid sys6 .up { entityIp := "10.2.0.1", seid := 1 } == false

/-! ## Clause 5.10: Error Indication handling tests -/

private def remoteEntries : List RemoteFteidEntry :=
  [{ remoteFteid := sampleRanFteid, seid := 1, pdrId := 1, farId := 2, bearerId := some 5 }]
private def gtpErr : GtpUErrorIndication :=
  { peerAddress := sampleRanFteid.ip, teidDataI := sampleRanFteid.teid }
private def errRptOpt := handleGtpUErrorIndication remoteEntries gtpErr
#guard errRptOpt == some { seid := 1, remoteFteid := sampleRanFteid }
#guard match errRptOpt with
  | some rpt =>
    handleEpcErrorIndicationReport remoteEntries .bufferDl rpt == .epcAction (.bufferDownlink 1 2) &&
    handleEpcErrorIndicationReport remoteEntries .removeBearer rpt == .epcAction (.deleteBearer 1 1 2) &&
    handleEpcErrorIndicationReport remoteEntries .removePdn rpt == .epcAction (.deletePdnConnection 1) &&
    handleGc5ErrorIndicationReport rpt == .gc5RestorationProcedure 1 sampleRanFteid
  | none => false

/-! ## Clause 5.11: User plane inactivity tests -/

private def inact0 : SessionInactivityState := provisionSessionInactivityTimer {} 10
#guard (tickSessionInactivity inact0 6).2 == none
#guard (tickSessionInactivity (tickSessionInactivity inact0 6).1 4).2 == some .upir
#guard (tickSessionInactivity (tickSessionInactivity inact0 6).1 4).1.timer == none
#guard (tickSessionInactivity (tickSessionInactivity inact0 6).1 4).1.packetProcessingActive == true
#guard (updateSessionInactivityTimer (tickSessionInactivity inact0 6).1 5).2 == some .upir
#guard usesUpdatedInactivityTimer (tickSessionInactivity inact0 6).1 20 == true

private def urrInact : UrrSpec := { urrId := 77, inactivityTimer := some 5 }
#guard (tickUrrInactivity fullCpFeats fullUpFeats urrInact 5).2 == some (.usarUpint 77)
#guard (tickUrrInactivity { fullCpFeats with upidp := false } fullUpFeats urrInact 5).2 == none

/-! ## Clause 5.12: Suspend and Resume Notification tests -/

private def srRules : FuncSessionRules :=
  { fars := [baseFar], qers := [{ qerId := 1, gateUl := .open, gateDl := .open }] }
#guard ((suspendSessionRules .farApplyAction srRules).fars.map farCanForward) == [false]
#guard ((resumeSessionRules .farApplyAction (suspendSessionRules .farApplyAction srRules)).fars.map farCanForward) == [true]
#guard ((suspendSessionRules .qerGateStatus srRules).qers.map qerCanForward) == [false]
#guard ((resumeSessionRules .qerGateStatus (suspendSessionRules .qerGateStatus srRules)).qers.map qerCanForward) == [true]

/-! ## Error Indication actions and partial updates -/

private def errRules : FuncSessionRules :=
  { fars := [baseFar], qers := [{ qerId := 1, gateDl := .closed }] }
#guard ((applyEpcErrorIndAction {} errRules (.bufferDownlink 1 baseFar.farId)).2.fars.map
  (fun f => (f.applyAction.buff, f.applyAction.forw, f.dstInterface == baseFar.dstInterface))) ==
  [(true, false, true)]
#guard (applyEpcErrorIndAction {} errRules (.deleteBearer 1 1 baseFar.farId)).2.fars == []
#guard ((applySessionModDelta errRules { updateQers := [{ qerId := 1, newGateUl := some .closed }] }
  ).qers.map (fun q => (q.gateUl, q.gateDl))) == [(.closed, .closed)]

end FiveGLean.TS29244.Functions
