/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Forwarding

/-! # TS 29.244 PFCP packet forwarding model tests (clauses 5.2.1, 5.2.3–5.2.6) -/

namespace FiveGLean.TS29244.Forwarding

private def fullCaps : UpForwardingFeatures :=
  { heeu := true, ushph := true, pdiOpt := true, ddds := true,
    dlbd := true, dbdm := true, udbc := true, mtEdt := true,
    mtSdt := true, edbnc := true, ddnDelay := true, extendedDlBuffering := true }

private def sampleUlPkt : UserPacket :=
  { packetId := 101
    dir := .uplink
    hdr :=
      { sourceInterface := 0
        outerLocalFTeid := 42
        outerIp := 0x0A000001
        innerUeIp := 0x0A010005
        innerSdfTag := 7
        innerDstIp := 0xC0A80110
        trafficEndpointId := some 1
        qfi := 9 }
    sizeBytes := 256 }

private def sampleDlPkt : UserPacket :=
  { packetId := 202
    dir := .downlink
    hdr :=
      { sourceInterface := 1
        innerUeIp := 0x0A010005
        innerDstIp := 0xEF010203
        mbsSessionId := some 55
        qfi := 5 }
    sizeBytes := 512 }

-- 1. PDI matching: omitted (wildcard), exact unmasked, and masked
#guard matchField none 123 == true
#guard matchField (some { value := 42 }) 42 == true
#guard matchField (some { value := 42 }) 43 == false
#guard matchField (some { value := 0xC0A80100, mask := some 0xFFFFFF00 }) 0xC0A80110 == true
#guard matchField (some { value := 0xC0A80100, mask := some 0xFFFFFF00 }) 0xC0A80210 == false

-- 2. Precedence selection: smaller numeric value wins; catch-all loses to specific PDR
private def pdrLow : Pdr :=
  { pdrId := 1, precedence := 200, dir := .uplink
    pdi := { outerLocalFTeid := some { value := 42 } }
    farId := some 10 }

private def pdrHigh : Pdr :=
  { pdrId := 2, precedence := 50, dir := .uplink
    pdi := { outerLocalFTeid := some { value := 42 }, innerSdfTag := some { value := 7 } }
    farId := some 11 }

private def pdrCatchAll : Pdr :=
  { pdrId := 99, precedence := 0, dir := .uplink
    pdi := {}
    farId := some 99
    isCatchAll := true }

#guard pdrCatchAll.effectivePrecedence == lowestPrecedence
#guard (selectHighestPrecedencePdr [pdrCatchAll, pdrLow, pdrHigh] sampleUlPkt).map (·.pdrId) == some 2
#guard (selectHighestPrecedencePdr [pdrCatchAll, pdrLow] sampleUlPkt).map (·.pdrId) == some 1
#guard (selectHighestPrecedencePdr [pdrHigh] sampleDlPkt).isNone

-- 3. FAR actions: drop forwards nothing, forward emits packet, buff+nocp notifies, dupl/mbs/rtx
private def farDrop : Far :=
  { farId := 1, applyAction := { drop := true }
    forwardingParams := some { destinationInterface := 1 } }

private def farForw : Far :=
  { farId := 2, applyAction := { forw := true, dupl := true }
    forwardingParams := some { destinationInterface := 1, outerHeaderTeid := some 100 }
    duplicatingParams := some { destinationInterface := 2 }
    headerEnrichment := [{ fieldName := "MSISDN", fieldValue := "33600000001" }] }

private def farBuffNocp : Far :=
  { farId := 3, applyAction := { buff := true, nocp := true, bdpn := true }
    barId := some 1 }

private def farMbs : Far :=
  { farId := 4, applyAction := { fssm := true, mbsu := true }
    mbsMulticastParams := some { llSsmAddress := 0xE8000001 }
    mbsUnicastParams := [{ peerIp := 0x0A020001, teid := 77 }, { peerIp := 0x0A020002, teid := 88 }] }

private def farDropRes := applyFarAction fullCaps .fiveGc farDrop sampleUlPkt
#guard farDropRes.dropped == true
#guard farDropRes.forwardedCount == 0

private def farForwRes := applyFarAction fullCaps .fiveGc farForw sampleUlPkt
#guard farForwRes.dropped == false
#guard farForwRes.forwarded.length == 1
#guard farForwRes.duplicated.length == 1
#guard (farForwRes.forwarded.head?.bind (·.2.headerTag)) == some "MSISDN=33600000001"

private def farBuffRes := applyFarAction fullCaps .fiveGc farBuffNocp sampleDlPkt
#guard farBuffRes.buffered.length == 1
#guard farBuffRes.notifications.contains .firstDlBuffered
#guard farBuffRes.notifications.contains .firstDlBufferedSdf

-- NOCP fires once per FAR in EPC, once per QFI for a FAR in 5GC
#guard nocpTriggered .epc { buff := true, nocp := true } .downlink true [] 5 == false
#guard nocpTriggered .fiveGc { buff := true, nocp := true } .downlink true [3] 5 == true
#guard nocpTriggered .fiveGc { buff := true, nocp := true } .downlink true [5] 5 == false

-- MBS multicast + unicast replication
private def farMbsRes := applyFarAction fullCaps .fiveGc farMbs sampleDlPkt
#guard farMbsRes.mbsMulticast.length == 1
#guard farMbsRes.mbsUnicast.length == 2

-- IP multicast join accept/deny
private def joinPkt : UserPacket :=
  { sampleUlPkt with hdr := { sampleUlPkt.hdr with isIpMulticastJoin := true } }
#guard evalIpMulticastJoin { ipma := true } joinPkt == some true
#guard evalIpMulticastJoin { ipmd := true } joinPkt == some false

-- Redundant transmission duplication & elimination
private def farDfrt : Far :=
  { farId := 5, applyAction := { forw := true, dfrt := true }
    forwardingParams := some { destinationInterface := 1 }
    redundantTxForwardingParams := some { secondaryPeerIp := 0x0A030001, secondaryTeid := 99 } }
#guard (applyFarAction fullCaps .fiveGc farDfrt sampleUlPkt).redundantForwarded.length == 1

private def farEdrt : Far :=
  { farId := 6, applyAction := { forw := true, edrt := true }
    forwardingParams := some { destinationInterface := 1 }
    redundantTxDetectionParams := some { windowSize := 16 } }
#guard (applyFarAction fullCaps .fiveGc farEdrt sampleUlPkt [101]).dropped == true
#guard (applyFarAction fullCaps .fiveGc farEdrt sampleUlPkt [101]).forwarded.isEmpty
#guard (applyFarAction fullCaps .fiveGc farEdrt sampleUlPkt []).dropped == false

-- Preserving FAR params across ApplyAction toggle
#guard (setFarApplyAction farForw { buff := true }).forwardingParams == farForw.forwardingParams
#guard (setFarApplyAction farForw { buff := true }).duplicatingParams == farForw.duplicatingParams

-- 4. BAR: buffering retains packets until release, extended buffering clears params, CP expiry sends DROBU
private def sampleBar : Bar :=
  { barId := 1
    dlBufferingDuration := some 60
    dlBufferingSuggestedPacketCount := some 2
    edbnPolicy := some { edbn := true } }

#guard (endExtendedBuffering sampleBar).dlBufferingDuration.isNone
#guard (endExtendedBuffering sampleBar).dlBufferingSuggestedPacketCount.isNone
#guard shouldNotifyDuringExtendedBuffering fullCaps sampleBar false [] 3 5 == true
#guard shouldNotifyDuringExtendedBuffering fullCaps sampleBar false [(3, 5)] 3 5 == false
#guard shouldNotifyDuringExtendedBuffering fullCaps sampleBar true [] 3 5 == false

private def buf1 := enqueueBufferedPacket {} (some sampleBar) 3 sampleDlPkt
private def buf2 := enqueueBufferedPacket buf1.1 (some sampleBar) 3 { sampleDlPkt with packetId := 203 }
private def buf3 := enqueueBufferedPacket buf2.1 (some sampleBar) 3 { sampleDlPkt with packetId := 204 }
#guard buf1.2 == true && buf2.2 == true && buf3.2 == false
#guard buf2.1.entries.length == 2

private def released := releaseBufferOnNewInstruction buf2.1 .forwardAll
#guard released.nextState.entries.isEmpty
#guard released.nextState.active == false
#guard released.toForward.length == 2
#guard released.toForward.all (·.alreadyProcessed)

private def cpExt := (cpKeepExtendedBufferingLocal fullCaps (some 120) true true).getD {}
#guard cpExt.keepNocp == true
#guard (cpHandleExtBufferExpiry 77 1 true cpExt 100).2.isNone
#guard (cpHandleExtBufferExpiry 77 1 true cpExt 120).2.isSome
#guard (cpHandleExtBufferExpiry 77 1 false cpExt 120).2.isNone
#guard (cpHandleExtBufferExpiry 77 1 true cpExt 120).1.sentDrobu == true

-- 5. QER: gating, rate limit, DL flow mark, SCI, Reflective QoS, correlation IDs
private def qerOpen : Qer :=
  { qerId := 1, correlationId := some 500, dlFlowMark := some 46, sciMark := some 3,
    qosControl := some { mbrKbps := some 1000, packetRateLimit := some 100 } }
private def qerClosedUl : Qer := { qerOpen with ulGate := .closed }

#guard applyQer qerClosedUl sampleUlPkt == .drop
#guard applyQer qerOpen sampleDlPkt 1500 10 == .drop
#guard match applyQer (enableReflectiveQos qerOpen) sampleDlPkt 500 10 with
  | .pass p => p.flowMark == some 46 && p.sciMark == some 3 && p.rqiMarked == true
  | .drop => false
#guard (disableReflectiveQos (enableReflectiveQos qerOpen)).rqi == false

private def pdrUlRqos := enableUlQosFlowBindingCheck pdrHigh 30
#guard pdrUlRqos.ulQosFlowBindingCheck == true
#guard (expireUlQosFlowBindingCheck pdrUlRqos 10).ulQosFlowBindingCheck == true
#guard (expireUlQosFlowBindingCheck pdrUlRqos 30).ulQosFlowBindingCheck == false

-- 6. Session provisioning, unmatched drop, MA-PDU MPTCP translation, deletion, combined Sxa/Sxb
private def s1 : ForwardingSession :=
  { seid := 1
    kind := .pdnConnection
    rat := .epc
    interface := .combinedSxaSxb
    supportsSgwU := true
    supportsPgwU := true
    pdrs := [{ pdrId := 1, precedence := 100, dir := .uplink
               pdi := { outerLocalFTeid := some { value := 42 } }
               farId := some 1, qerIds := [1], urrIds := [1] }]
    fars := [{ farId := 1, applyAction := { forw := true }
               forwardingParams := some { destinationInterface := 1 }
               barId := some 1 }]
    qers := [qerOpen]
    urrs := [{ urrId := 1 }]
    bars := [sampleBar] }

private def s2 : ForwardingSession :=
  { s1 with seid := 2, qers := [{ qerOpen with qerId := 9 }] }

#guard pdrProvisioningValid false s1 == true
#guard linkedTrafficEndpoint { pdiOpt := true } true [(.uplink, 1), (.downlink, 2)] .uplink ==
  some 2
#guard correlatedQersConsistent [s1, s2] 500 == true
#guard combinedSupportsBoth .combinedSxaSxb true true == true
#guard isCombinedSession s1 == true
#guard combinedSessionProvisioning s1 == true
#guard combinedConcurrentParams .combinedSxaSxb true true == true
#guard combinedConcurrentParams .sxa true true == false

-- Multi-session overlap: carry-on allows overlap and returns both sessions
private def pdrCarry : Pdr :=
  { pdrId := 1, precedence := 10, dir := .uplink
    pdi := { innerUeIp := some { value := 0x0A010005 }, detectionCarryOn := true }
    farId := some 1 }
private def sCarry1 : ForwardingSession := { s1 with seid := 10, pdrs := [pdrCarry] }
private def sCarry2 : ForwardingSession := { s1 with seid := 11, pdrs := [pdrCarry] }
#guard (lookupAcrossSessions [sCarry1, sCarry2] sampleUlPkt).length == 2

-- Unmatched packet dropped
private def upSt : UpForwardingState := { features := fullCaps, sessions := [(1, s1)] }
#guard (handlePacket upSt sampleDlPkt).map (·.dropped) == [true]
#guard (handlePacket upSt sampleDlPkt).all (·.farOutput.isNone)

-- MA-PDU MPTCP translation occurs before FAR forwarding
private def maRes := processMaPduPacket fullCaps s1 { translatedDstIp := 0x0B020304 } sampleUlPkt
#guard maRes.dropped == false
#guard match maRes.farOutput with
  | some o =>
    match o.forwarded with
    | [(_, p)] => p.hdr.innerDstIp == 0x0B020304 && p.mptcpTranslatedIp == some 0x0B020304
    | _ => false
  | none => false

-- Session deletion removes context and keeps only preconfigured rules
private def sPre : ForwardingSession :=
  { s1 with pdrs := [{ pdrHigh with preconfigured := true }, pdrLow] }
private def delRes := deleteSession { features := fullCaps, sessions := [(1, sPre)] } 1
#guard (assocLookup delRes.1.sessions 1).isNone
#guard (delRes.2.map (·.pdrs.length)) == some 1

-- Multi-CP rule ID independence
private def multiCp : MultiCpUpState :=
  { byCp := [("cp-a", { sessions := [(1, s1)] }),
             ("cp-b", { sessions := [(1, { s1 with fars := [farDrop] })] })] }
#guard (lookupFarByCp multiCp "cp-a" 1 1).map (·.applyAction.forw) == some true
#guard (lookupFarByCp multiCp "cp-b" 1 1).map (·.applyAction.drop) == some true

-- Example theorem check with decide
example : matchField (some { value := 0x0A010000, mask := some 0xFFFF0000 }) 0x0A010005 = true := by
  decide

-- DDPN: only the first discarded downlink packet of a PDR is notified
private def ddpnPdi : MatchPdi := { innerUeIp := some { value := 0x0A010005 } }

private def ddpnSession : ForwardingSession :=
  { seid := 1, kind := .pduSession, rat := .fiveGc, interface := .sxb
    pdrs := [{ pdrId := 1, precedence := 10, dir := .downlink, pdi := ddpnPdi, farId := some 1 }]
    fars := [{ farId := 1, applyAction := { drop := true, ddpn := true } }] }

private def ddpnFirst : PacketHandlingResult := handlePacketInSession fullCaps ddpnSession sampleDlPkt

#guard ddpnFirst.farOutput.map (·.notifications) == some [.firstDlDiscardedSdf]

#guard (ddpnFirst.updatedSession.bind fun s =>
  (handlePacketInSession fullCaps s sampleDlPkt).farOutput.map (·.notifications)) == some []

end FiveGLean.TS29244.Forwarding
