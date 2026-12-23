/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.NodeProc

/-! # TS 29.244 node-related procedures examples -/

namespace FiveGLean.TS29244

private def sampleUp : PfcpNodeState :=
  { nodeId := "upf1.example"
    recoveryTimestamp := 1000
    upFeatures := { pfdm := true, papfd := true, loadControl := true, overloadControl := true } }

private def sampleCp : PfcpNodeState :=
  { nodeId := "smf1.example"
    recoveryTimestamp := 2000
    config := { loadControlEnabled := true, overloadControlEnabled := true,
                useMessagePriority := true, defaultPriority := 8, metricChangeThreshold := 5 }
    cpFeatures := { papfd := true, loadControl := true, overloadControl := true } }

private def sessHdr : Header :=
  { messageType := 50, seid := some 1, sequence := 1 }

private def nodeHdr : Header :=
  { messageType := msgTypeHeartbeatReq, seid := none, sequence := 42 }

-- Association gating: no session-related message before association setup
#guard sampleUp.acceptsMessage "smf1.example" sessHdr == false
#guard sampleUp.acceptsMessage "smf1.example" nodeHdr == true

private def sampleUpAssoc : PfcpNodeState :=
  (handleHeartbeatResponse
    (assocSetup sampleUp "smf1.example" ["10.0.0.1", "10.0.0.2"] true) "smf1.example"
    { header := { messageType := msgTypeHeartbeatResp, seid := none, sequence := 0 },
      recoveryTimestamp := 2000 }).1

#guard sampleUpAssoc.acceptsMessage "smf1.example" sessHdr == true
#guard (heartbeatTargets sampleUpAssoc).length == 2
#guard (assocRelease sampleUpAssoc "smf1.example").acceptsMessage "smf1.example" sessHdr == false

-- Heartbeat from unknown peer always gets a response with matching seq and local timestamp
private def hbReq : HeartbeatRequest := { header := nodeHdr, recoveryTimestamp := 500 }
#guard (handleHeartbeatRequest sampleUp hbReq).2.header.sequence == 42
#guard (handleHeartbeatRequest sampleUp hbReq).2.recoveryTimestamp == 1000

-- Recovery timestamp change detects peer restart
private def hbRespSame : HeartbeatResponse :=
  { header := { messageType := msgTypeHeartbeatResp, seid := none, sequence := 1 },
    recoveryTimestamp := 2000 }
private def hbRespRestart : HeartbeatResponse :=
  { header := { messageType := msgTypeHeartbeatResp, seid := none, sequence := 2 },
    recoveryTimestamp := 2500 }

#guard (handleHeartbeatResponse sampleUpAssoc "smf1.example" hbRespSame).2 == false
-- An older timestamp is discarded
#guard (handleHeartbeatResponse sampleUpAssoc "smf1.example"
  { hbRespSame with recoveryTimestamp := 1500 }).2 == false
#guard (handleHeartbeatResponse sampleUpAssoc "smf1.example" hbRespRestart).2 == true
#guard (assocLookup (handleHeartbeatResponse sampleUpAssoc "smf1.example" hbRespRestart).1.associations
  "smf1.example").map (·.peerRestarted) == some true

-- Load control: LCSN increment iff payload changes, out-of-order ignored, reset accepted
private def lci1 : LoadControlInfo := publishLci none 40 [] (some 10)
private def lciSame : LoadControlInfo := publishLci (some lci1) 40 [] (some 20)
private def lci2 : LoadControlInfo := publishLci (some lci1) 55 [] (some 20)

#guard lci1.seqNum == 10
#guard lciSame.seqNum == 10
#guard lci2.seqNum == 20
#guard shouldAdvertiseMetricChange 5 40 42 == false
#guard shouldAdvertiseMetricChange 5 40 45 == true

private def lciTbl1 := recvLci [] "upf1.example" lci2 false
#guard assocLookup (recvLci lciTbl1 "upf1.example" lci1 false) "upf1.example" == some lci2
#guard assocLookup (recvLci lciTbl1 "upf1.example" lci1 true) "upf1.example" == some lci1

-- UPF selection evaluates LCI parameters
private def lciTblSel :=
  recvLci (recvLci [] "upf1.example" { seqNum := 1, metric := 70 })
    "upf2.example" { seqNum := 1, metric := 25 }
#guard selectUpf lciTblSel (·.metric) ["upf1.example", "upf2.example"] == some "upf2.example"

-- Critical optional extension parameters require confirmed peer support
private def nonCritExt : ExtParam := { paramId := 99, critical := false }
private def critExt : ExtParam := { paramId := 100, critical := true }
#guard canSendExtParams {} [nonCritExt] == true
#guard canSendExtParams {} [critExt] == false
#guard canSendExtParams { supportedCriticalParams := [100], source := .signalling } [critExt] == true

-- Overload control: scope, validity timer, Loss throttling, priority exemption
#guard ociTargetKey "10.0.1.5" none == .byEntity "10.0.1.5"
#guard ociTargetKey "10.0.1.5" (some "upf1.example") == .byNode "upf1.example"

private def oci1 : OverloadControlInfo := publishOci none 60 20 none [] (some 100)
private def ociTbl1 := recvOci [] (.byEntity "10.0.1.5") oci1 1000 false
#guard activeOci ociTbl1 (.byEntity "10.0.1.5") 1059 == some oci1
#guard activeOci ociTbl1 (.byEntity "10.0.1.5") 1060 == none
#guard (expireOci ociTbl1 1060).isEmpty == true

-- Loss algorithm: 50% on 4 requests drops 2 lowest-priority normal requests, exempts priority
private def batchMsgs : List CandidateMessage := [
  { header := { messageType := 50, seid := some 1, sequence := 1, priority := some 12 },
    isRequest := true, isPriorityTraffic := false },
  { header := { messageType := 50, seid := some 1, sequence := 2, priority := some 5 },
    isRequest := true, isPriorityTraffic := false },
  { header := { messageType := 50, seid := some 1, sequence := 3, priority := some 1 },
    isRequest := true, isPriorityTraffic := true },
  { header := { messageType := 50, seid := some 1, sequence := 4, priority := some 10 },
    isRequest := true, isPriorityTraffic := false, canRedirect := true },
  { header := { messageType := 51, seid := some 1, sequence := 5, priority := some 15 },
    isRequest := false }
]

private def batchRes := throttleBatch sampleCp.config 50 batchMsgs
#guard (batchRes.filter (fun p => !p.1.isRequest && p.2 == .send)).length == 1
#guard (batchRes.filter (fun p => p.1.isPriorityTraffic && p.2 == .send)).length == 1
#guard (batchRes.filter (fun p => p.2 != .send)).length == 2

-- Message priority defaulting & inheritance
#guard effectivePriority sampleCp.config true { messageType := 50, seid := some 1, sequence := 1 } == 8
#guard effectivePriority sampleCp.config false { messageType := 51, seid := some 1, sequence := 1 } (some 3) == 3

-- Inclusion policies
#guard shouldIncludeInfo (.periodic 2 3) false 1 50 == true
#guard shouldIncludeInfo (.periodic 2 3) false 3 50 == false
#guard shouldIncludeInfo (.messageSubset [50, 52]) false 0 50 == true
#guard shouldIncludeInfo (.messageSubset [50, 52]) false 0 1 == false

-- PFD management: global scope, atomic error without PAPFD, partial accept with PAPFD, app stop
private def pfdGood : AppPfds := { appId := "app-a", pfds := [{ pfdId := "p1", content := [1] }] }
private def pfdBad : AppPfds := { appId := "app-b", pfds := [{ pfdId := "p2", content := [] }] }
private def isPfdValid (a : AppPfds) : Bool := a.pfds.all (fun e => !e.content.isEmpty)

private def upWithPfd :=
  let (st, _, _) := handleNodePfdRequest { sampleUpAssoc with reportedActiveApps := ["app-a"] }
    "smf1.example" isPfdValid { appPfds := [pfdGood] }
  st

#guard upWithPfd.lookupPfd "smf1.example" "app-a" == some pfdGood.pfds
#guard upWithPfd.lookupPfd "other-smf.example" "app-a" == some pfdGood.pfds

-- Without PAPFD, partial error leaves table untouched
private def noPapfdRes :=
  handlePfdRequest upWithPfd.pfdTable ["app-a"] false true isPfdValid
    { appPfds := [{ appId := "app-c", pfds := [{ pfdId := "p3", content := [9] }] }, pfdBad] }
#guard noPapfdRes.1 == upWithPfd.pfdTable
#guard noPapfdRes.2.1.cause == .errorInvalid "app-b"

-- With PAPFD, valid entry is applied and invalid entry is reported
private def papfdRes :=
  handlePfdRequest upWithPfd.pfdTable ["app-a"] true true isPfdValid
    { appPfds := [{ appId := "app-c", pfds := [{ pfdId := "p3", content := [9] }] }, pfdBad] }
#guard papfdRes.2.1.cause == .requestPartiallyAccepted
#guard papfdRes.2.1.acceptedAppIds == ["app-c"]
#guard papfdRes.2.1.failedAppIds == ["app-b"]

-- Empty request clears all PFDs and emits app-stop report for active app
private def clearRes :=
  handlePfdRequest upWithPfd.pfdTable ["app-a"] true true isPfdValid { appPfds := [] }
#guard clearRes.1 == []
#guard clearRes.2.2 == ["app-a"]

-- Kernel-checked example
example : lossDropCount 100 10 = 10 := by decide

end FiveGLean.TS29244
