/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionProc

/-! # TS 29.244 association lifecycle, node report, session, reliable delivery, and bundling tests -/

namespace FiveGLean.TS29244

private def fullFeats : SessFeatures :=
  { epfar := true, mpas := true, psucc := true, bundling := true,
    ipups := true, upInitiatedAssoc := true, pfdm := true,
    loadControl := true, overloadControl := true }

private def baseCp : SessionProcState :=
  { nodeId := "smf1.example"
    localIp := "10.1.0.1"
    recoveryTimestamp := 100
    isUp := false
    features := fullFeats
    smfSetId := some "set-a" }

private def baseUp : SessionProcState :=
  { nodeId := "upf1.example"
    localIp := "10.2.0.1"
    recoveryTimestamp := 200
    isUp := true
    features := fullFeats
    isIpups := true
    nfInstanceId := some "nf-upf-1"
    ueIpPools := [{ networkInstance := "internet", sNssai := "1-000001", ipVersion := 4, poolIds := ["pool-1"] }]
    packetInspection := some ["dpi-l7"]
    operatorCaps := some ["cap-a"]
    configuredCpPeers := ["smf1.example"] }

-- Clause 6.2.6: CP cannot initiate session procedures before association setup
#guard cpCanInitiateSession baseCp "upf1.example" == false

-- CP-initiated Association Setup (version mismatch returns Version Not Supported)
private def cpSetupReqPair := buildCpAssocSetupReq baseCp
private def cpSetupReq := cpSetupReqPair.1
private def badVerReq : AssocSetupReqMsg := { cpSetupReq with protocolVersion := 2 }
#guard match (handleUpAssocSetupReq baseUp "10.1.0.1" badVerReq).2 with
  | .versionNotSupported r => r.header.sequence == cpSetupReq.header.sequence
  | .setupResponse _ => false

-- CP-initiated Association Setup (accepted, sets UUPSI and returns UP metadata)
private def upAfterSetupPair := handleUpAssocSetupReq baseUp "10.1.0.1" cpSetupReq
private def upAfterSetup := upAfterSetupPair.1
private def cpAfterSetup :=
  match upAfterSetupPair.2 with
  | .setupResponse r => handleCpAssocSetupResp baseCp "10.2.0.1" r
  | .versionNotSupported _ => baseCp

#guard cpCanInitiateSession cpAfterSetup "upf1.example" == true
#guard cpCanInitiateSession (cpInitiatedAssocSetup baseCp baseUp).1 "upf1.example" == true
#guard match upAfterSetupPair.2 with
  | .setupResponse r =>
    r.cause == .requestAccepted &&
    r.header.sequence == cpSetupReq.header.sequence &&
    r.uupsi == true &&
    r.nfInstanceId == some "nf-upf-1" &&
    r.psrei == false
  | .versionNotSupported _ => false

-- UP-initiated Association Setup fails for unconfigured CP peer, succeeds for configured peer
#guard (buildUpAssocSetupReq baseUp "unknown-cp.example").isNone
#guard match buildUpAssocSetupReq baseUp "smf1.example" with
  | some (req, _) =>
    req.uupsi == true &&
    match (handleCpAssocSetupReq baseCp "10.2.0.1" req).2 with
    | .setupResponse r => r.cause == .requestAccepted && r.header.sequence == req.header.sequence
    | .versionNotSupported _ => false
  | none => false

-- Clause 6.3.2: Session Establishment (all valid, atomic reject without PSUCC, partial with PSUCC)
private def goodPdr : PfcpRule := { ruleId := 1, kind := .pdr, pdi := some { sourceInterface := 0 }, refs := [(.far, 2)] }
private def goodFar : PfcpRule := { ruleId := 2, kind := .far, payload := [1] }
private def badUrr : PfcpRule := { ruleId := 3, kind := .urr, payload := [] }
private def validRule (r : PfcpRule) : Bool :=
  match r.kind with
  | .urr => !r.payload.isEmpty
  | _ => true

private def estReqOpt := buildCpSessionEstReq cpAfterSetup "upf1.example" [goodPdr, goodFar] true
private def defaultEstReq : SessionEstReqMsg :=
  { header := { messageType := 50, seid := some 0, sequence := 1 }
    nodeId := "smf1.example"
    cpFseid := { entityIp := "10.1.0.1", seid := 1 }
    rules := [] }
private def estReq : SessionEstReqMsg := (estReqOpt.getD (defaultEstReq, cpAfterSetup)).1
private def upWithSessPair := handleUpSessionEstReq upAfterSetup validRule estReq
private def upWithSess := upWithSessPair.1
private def upSeid : Seid := (upWithSessPair.2.upFseid.getD { entityIp := "", seid := 0 }).seid

#guard estReqOpt.isSome
#guard upWithSessPair.2.cause == .requestAccepted
#guard upWithSessPair.2.header.sequence == estReq.header.sequence
#guard (assocLookup upWithSess.sessions upSeid).isSome

-- Association re-setup with retention preserves requested session and sets PSREI=1
private def retenReq := (buildCpAssocSetupReq baseCp (some { cpEntityIps := ["10.1.0.1"] })).1
private def reSetupKeep := handleUpAssocSetupReq upWithSess "10.1.0.1" retenReq
#guard (assocLookup reSetupKeep.1.sessions upSeid).isSome
#guard match reSetupKeep.2 with
  | .setupResponse r => r.psrei == true
  | .versionNotSupported _ => false

-- Association re-setup without retention deletes existing sessions and sets PSREI=0
private def noRetenReq := (buildCpAssocSetupReq baseCp none).1
private def reSetupDrop := handleUpAssocSetupReq upWithSess "10.1.0.1" noRetenReq
#guard (assocLookup reSetupDrop.1.sessions upSeid).isNone
#guard match reSetupDrop.2 with
  | .setupResponse r => r.psrei == false
  | .versionNotSupported _ => false

-- Session Establishment without PSUCC rejects atomically with no session created
private def upNoPsucc : SessionProcState := { upAfterSetup with features := { upAfterSetup.features with psucc := false } }
private def partialEstReq : SessionEstReqMsg := { estReq with rules := [goodPdr, goodFar, badUrr] }
private def estReject := handleUpSessionEstReq upNoPsucc validRule partialEstReq
#guard estReject.1.sessions == upNoPsucc.sessions
#guard estReject.2.cause == .ruleError 3
#guard estReject.2.offendingRuleId == some (.urr, 3)
#guard estReject.2.upFseid.isNone

-- Session Establishment with mutual PSUCC accepts valid rule partially
private def estPartial := handleUpSessionEstReq upAfterSetup validRule partialEstReq
#guard estPartial.2.cause == .requestPartiallyAccepted
#guard estPartial.2.acceptedRuleIds == [(.far, 2), (.pdr, 1)]
#guard estPartial.2.failedRuleIds == [(.urr, 3)]

-- A reference to a rule that is not provisioned is refused, with or without PSUCC
private def orphanEstReq : SessionEstReqMsg := { estReq with rules := [goodPdr] }
#guard (handleUpSessionEstReq upAfterSetup validRule orphanEstReq).2.cause == .ruleError 1
#guard (handleUpSessionEstReq upAfterSetup validRule orphanEstReq).1.sessions.isEmpty

-- Two rules of different types may share a Rule ID
private def farOne : PfcpRule := { ruleId := 1, kind := .far }
#guard (handleUpSessionEstReq upAfterSetup validRule
  { estReq with rules := [{ goodPdr with refs := [(.far, 1)] }, farOne] }).2.cause ==
    .requestAccepted

-- A CP function without association cannot create a session
#guard (handleUpSessionEstReq baseUp validRule estReq).2.cause == noAssociationCause

-- The CP function learns the UP F-SEID from the response, then modifies the session
private def cpPending := (estReqOpt.getD (defaultEstReq, cpAfterSetup)).2
private def cpEst := (handleCpSessionEstResp cpPending 1 upWithSessPair.2).1
#guard ((assocLookup cpEst.sessions 1).map (·.remoteFseid)) == some upWithSessPair.2.upFseid
#guard ((assocLookup cpEst.sessions 1).map (·.rules)) ==
  ((assocLookup upWithSess.sessions upSeid).map (·.rules))
private def cpModPair := buildCpSessionModReq cpEst 1 [.remove .far 2]
#guard cpModPair.isSome
-- The CP rules do not change before the response
#guard ((cpModPair.bind fun p => assocLookup p.2.sessions 1).map (·.rules)) ==
  ((assocLookup cpEst.sessions 1).map (·.rules))
#guard match cpModPair with
  | some (req, cp1) =>
    let (up1, resp) := handleUpSessionModReq upWithSess req
    let (cp2, ok) := handleCpSessionModResp cp1 1 resp
    ok && (assocLookup cp2.sessions 1).map (·.rules) ==
      (assocLookup up1.sessions upSeid).map (·.rules)
  | none => false

-- Clause 6.3.3: Session Modification (duplicate rule ID guard, unknown SEID, remove strips PDR refs)
#guard modOpsNoDuplicateRuleIds [.create goodPdr, .remove .pdr 1] == false
#guard modOpsNoDuplicateRuleIds [.create goodPdr, .remove .far 1] == true

private def modUnknown : SessionModReqMsg :=
  { header := { messageType := msgTypeSessionModReq, seid := some 999, sequence := 7 }
    upFseid := { entityIp := "10.2.0.1", seid := 999 }
    ops := [.remove .far 2] }
#guard (handleUpSessionModReq upWithSess modUnknown).2.cause == .sessionContextNotFound
#guard (handleUpSessionModReq upWithSess modUnknown).2.header.seid == some 0

private def modRemoveFar : SessionModReqMsg :=
  { header := { messageType := msgTypeSessionModReq, seid := some upSeid, sequence := 8 }
    upFseid := { entityIp := "10.2.0.1", seid := upSeid }
    ops := [.remove .far 2] }
private def modRemoveRes := handleUpSessionModReq upWithSess modRemoveFar
#guard modRemoveRes.2.cause == .requestAccepted
#guard ((assocLookup modRemoveRes.1.sessions upSeid).map (·.rules.flatMap (·.refs))).getD [(.far, 99)] == []

-- Clause 6.3.4: Session Deletion (unknown rejected, valid deletes and returns usage reports)
private def upWithReport : SessionProcState :=
  match assocLookup upWithSess.sessions upSeid with
  | some ctx =>
    { upWithSess with
      sessions := assocSet upWithSess.sessions upSeid
        { ctx with pendingUsageReports := [{ urrId := 10, volume := 512 }] } }
  | none => upWithSess

private def delUnknown : SessionDelReqMsg :=
  { header := { messageType := msgTypeSessionDelReq, seid := some 999, sequence := 9 }
    upFseid := { entityIp := "10.2.0.1", seid := 999 } }
#guard (handleUpSessionDelReq upWithReport delUnknown).2.cause == .sessionContextNotFound
#guard (handleUpSessionDelReq upWithReport delUnknown).2.header.seid == some 0

private def delValid : SessionDelReqMsg :=
  { header := { messageType := msgTypeSessionDelReq, seid := some upSeid, sequence := 10 }
    upFseid := { entityIp := "10.2.0.1", seid := upSeid } }
private def delRes := handleUpSessionDelReq upWithReport delValid
#guard delRes.2.cause == .requestAccepted
#guard delRes.2.usageReports == [{ urrId := 10, volume := 512 }]
#guard (assocLookup delRes.1.sessions upSeid).isNone

-- Clause 6.2.7: Association Update (unknown Node ID, EPFAR release prep, URSS, draining)
private def updUnknown : AssocUpdateReqMsg :=
  { header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := 11 }
    nodeId := "stranger.example" }
#guard (handleUpAssocUpdateReq upWithSess updUnknown).2.cause == .unknownNodeId
#guard (handleCpAssocUpdateReq cpAfterSetup updUnknown).2.cause == .unknownNodeId

private def epfarUpd : AssocUpdateReqMsg :=
  { header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := 12 }
    nodeId := "smf1.example", releasePrepStart := true }
#guard (handleUpAssocUpdateReq upWithSess epfarUpd).1.pendingEpfarReports == [upSeid]

private def urssUpd : AssocUpdateReqMsg :=
  { header := { messageType := msgTypeAssocUpdateReq, seid := none, sequence := 13 }
    nodeId := "upf1.example", requestRelease := true, gracefulReleasePeriod := some 30, urssFlag := true }
private def cpAfterUrss := (handleCpAssocUpdateReq cpAfterSetup urssUpd).1
#guard cpAfterUrss.drainingPeers.contains "upf1.example"
#guard cpAfterUrss.pendingAssocReleases.contains "upf1.example"
#guard (buildCpSessionEstReq cpAfterUrss "upf1.example" [goodPdr]).isNone

-- Clause 6.2.8: Association Release with MPAS preserves sessions if peer SMF in set remains
private def upMpas : SessionProcState :=
  let a1 : SessionAssocRecord :=
    { peer := "smf1.example", recoveryTimestamp := 1, peerFeatures := fullFeats, smfSetId := some "set-a" }
  let a2 : SessionAssocRecord :=
    { peer := "smf2.example", recoveryTimestamp := 2, peerFeatures := fullFeats, smfSetId := some "set-a" }
  { upWithSess with associations := [("smf1.example", a1), ("smf2.example", a2)] }
private def relReq : AssocReleaseReqMsg :=
  { header := { messageType := msgTypeAssocReleaseReq, seid := none, sequence := 14 }
    nodeId := "smf1.example" }
#guard (handleUpAssocReleaseReq upMpas relReq).1.sessions.length == upMpas.sessions.length
#guard (handleUpAssocReleaseReq upWithSess relReq).1.sessions.isEmpty

-- Clause 6.2.9: Node Report echoes sequence and marks delivered
private def nrReq := (buildUpNodeReportReq upAfterSetup { reportKind := 1, remotePeerIp := some "10.9.9.9" }).1
private def nrResp := (handleCpNodeReportReq cpAfterSetup nrReq).2
#guard nrResp.header.sequence == nrReq.header.sequence
#guard (handleUpNodeReportResp upAfterSetup nrResp).2 == true

-- Clause 6.3.5: Session Report PSDBU marks session locally deleted in UP under mutual EPFAR
private def cpWithSess : SessionProcState :=
  { cpAfterSetup with
    sessions := [(1, { localFseid := { entityIp := "10.1.0.1", seid := 1 },
                       peer := "upf1.example", remoteFseid := some { entityIp := "10.2.0.1", seid := upSeid } })] }
private def srReq : SessionReportReqMsg :=
  { header := { messageType := msgTypeSessionReportReq, seid := some 1, sequence := 15 }
    cpFseid := { entityIp := "10.1.0.1", seid := 1 }
    report := { reportKind := 2, usageReports := [{ urrId := 1, volume := 42 }] }
    psdbu := true }
private def cpAfterSr := handleCpSessionReportReq cpWithSess srReq
#guard cpAfterSr.2.cause == .requestAccepted
#guard ((assocLookup cpAfterSr.1.sessions 1).map (·.locallyDeletedInUp)) == some true

-- Clause 6.4: Reliable delivery (unique seq, T1 retransmit preserves payload, exhaust notifies, dup/unmatched discard)
private def ep1 : PfcpEndpoint := { localIp := "10.1.0.1", localPort := 8805, remoteIp := "10.2.0.1" }
private def rHdr : Header := { messageType := msgTypeSessionEstReq, seid := some 0, sequence := 55 }
private def sQueued := (enqueueRequest baseCp ep1 rHdr [1, 2, 3] 100 5 1).getD baseCp
#guard (enqueueRequest sQueued ep1 rHdr [9] 101 5 1).isNone
private def sRetrans := onT1Expiry sQueued ep1 55 105
#guard match sRetrans.2 with
  | some r => r.header == rHdr && r.payload == [1, 2, 3] && r.retries == 1
  | none => false
private def sExhaust := onT1Expiry sRetrans.1 ep1 55 110
#guard sExhaust.2.isNone
#guard sExhaust.1.appNotifications == [(ep1, 55)]
private def sAck1 := onReceiveResponse sQueued ep1 rHdr
#guard sAck1.2 == true
#guard (onReceiveResponse sAck1.1 ep1 rHdr).2 == false
#guard (onReceiveResponse baseCp ep1 rHdr).2 == false
private def vnsHdr : Header := { messageType := msgTypeVersionNotSupportedResp, sequence := 999 }
#guard (onReceiveResponse sQueued ep1 vnsHdr).2 == true
#guard (onReceiveResponse sQueued ep1 { rHdr with sequence := 999 }).2 == false
#guard (onReceiveResponse (onReceiveResponse sQueued ep1 vnsHdr).1 ep1 vnsHdr).2 == false

-- Clause 6.5: Bundling rules
private def bSess1 : BundledMsgEntry := { header := { messageType := 50, seid := some 1, sequence := 1 }, peerIp := "10.2.0.1", payload := [] }
private def bSess2 : BundledMsgEntry := { header := { messageType := 52, seid := some 2, sequence := 2 }, peerIp := "10.2.0.1", payload := [] }
private def bOther : BundledMsgEntry := { header := { messageType := 52, seid := some 3, sequence := 3 }, peerIp := "10.2.0.2", payload := [] }
private def bNode  : BundledMsgEntry := { header := { messageType := 1, seid := none, sequence := 4 }, peerIp := "10.2.0.1", payload := [] }

#guard canBundleMessages false [bSess1, bSess2] == false
#guard canBundleMessages true [bSess1, bSess2] == true
#guard canBundleMessages true [bSess1, bOther] == false
#guard canBundleMessages true [bSess1, bNode] == false

-- Kernel-checked example
example : (buildMatchedResponseHeader msgTypeSessionDelResp (some 7)
    { messageType := msgTypeSessionDelReq, seid := some 7, sequence := 123 }).sequence = 123 := by
  decide

end FiveGLean.TS29244
