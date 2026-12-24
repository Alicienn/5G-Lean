/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetModProofs

/-!
# TS 24.501 clause 6.3.2: executable tests

Checks of the command builder, of the SMF machine (T3591, retransmissions, collisions), of the
back-off timers, of the QoS and EPS checks and of the UE decision.
-/

namespace FiveGLean.TS24501.SM.NetMod.Tests

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.IE.Sm
open FiveGLean.TS24501.SM.NetMod

/-! ## The command -/

-- PTI: echoed for a UE-triggered procedure, zero otherwise.
#guard (buildCommand { trigger := .ueRequested 7 }).pti == 7
#guard (buildCommand {}).pti == 0
-- SSC mode 3 relocation: cause #39; SSC mode 1: none.
#guard (buildCommand { ssc := .mode3, anchorRelocation := true }).cause == some 39
#guard (buildCommand { ssc := .mode1, anchorRelocation := true }).cause == none
-- Replaced S-NSSAI retained: Alternative S-NSSAI without cause #39.
#guard (buildCommand { snssaiReplace := true, replacedAvailable := true }).altSnssai ==
  some .replaced
#guard (buildCommand { snssaiReplace := true, replacedAvailable := true }).cause == none
-- Re-establishment on the alternative S-NSSAI of an SSC mode 3 session.
#guard (buildCommand { ssc := .mode3, snssaiReplace := true, reestablishOnAlternative := true }).cause
  == some 39
-- Always-on: URLLC, and S1 mode to N1 mode.
#guard (buildCommand { urllcFlow := true }).alwaysOn == some .required
#guard (buildCommand { urllcFlow := true, alwaysOnRequiredBefore := true }).alwaysOn == none
private def afterS1 : CmdFacts :=
  { trigger := .ueRequested 1, establishedInS1 := true, changedS1ToN1 := true }

#guard (buildCommand { afterS1 with alwaysOnRequestedByUe := true }).alwaysOn == some .notAllowed
#guard (buildCommand afterS1).alwaysOn == none
#guard (buildCommand { afterS1 with alwaysOnWanted := true }).alwaysOn == some .required
#guard (buildCommand { afterS1 with alwaysOnWanted := true, trigger := .network }).alwaysOn == none
#guard (buildCommand { afterS1 with alwaysOnWanted := true, ueModDoneSinceChange := true }).alwaysOn
  == none
-- RQ timer only with reflective QoS.
#guard (buildCommand { sessCaps := ⟨true, false⟩, rqTimerValue := some 30 }).rqTimer == some 30
#guard (buildCommand { rqTimerValue := some 30 }).rqTimer == none
#guard (buildCommand { trigger := .ueRequested 1, ueCaps := some ⟨true, false⟩, rqTimerValue := some 30 }).rqTimer == some 30
-- Port management information container needs the TPMIC bit.
#guard (buildCommand { portInfo := some [1] }).portContainer == none
#guard (buildCommand { portInfo := some [1], ueTpmic := true }).portContainer == some [1]
-- QoS flow descriptions for a new GBR flow.
#guard (buildCommand { newFlow := some { gbr := true } }).qosFlows
#guard !(buildCommand { newFlow := some {} }).qosFlows
#guard (buildCommand { newFlow := some { qfi := 5, fiveQi := 9 } }).describedNewFlow == some 5
-- Maximum number of packet filters in the S1 mode to N1 mode situation.
#guard maxFilters afterS1 .ipv4 (some 9) none == 9
#guard maxFilters afterS1 .unstructured (some 9) none == 16
#guard maxFilters {} .ipv4 none (some 12) == 12
-- Traffic segregation.
#guard bindSegregated (some 5) 1 [10, 11] == [(10, 5), (11, 5)]
#guard segregate [⟨1, [1, 2]⟩, ⟨2, [3]⟩] 9 [2, 3] == [⟨1, [1]⟩, ⟨2, []⟩, ⟨9, [2, 3]⟩]
-- MBS.
#guard (joinInfo { tmgi := 1, secured := true }).securityContainer
#guard (joinInfo { tmgi := 1, rejected := some .notStarted, backoff := some (.secs 5) }).backoff ==
  some (.secs 5)
#guard (joinInfo { tmgi := 1, rejected := some .outsideLocalArea, backoff := some (.secs 5) }).backoff
  == none
#guard (removeInfo 1 true (.other 3) false).rejection == some .released
-- EAS rediscovery with the ranges the UE supports.
#guard easIndication true true { v4 := [[1]], v6 := [[2]] } { v4 := true } ==
  some { v4 := [[1]] }
-- Service-level-AA.
#guard (buildCommand { c2Auth := true }).slaa.map (·.response.c2ar) == some .successful
#guard (buildCommand { uuaaReauth := true, uuaaSmSuccess := true }).slaa.map (·.response.slar)
  == some .successful
#guard (buildCommand { uuaaReauth := true }).slaa == none
#guard (buildCommand { c2Auth := true, uuaaReauth := true, uuaaSmSuccess := true }).slaa.map
  (fun a => (a.response.c2ar, a.response.slar))
  == some (.successful, .successful)

/-! ## The SMF machine -/

def cfg : SmfConfig := { t3591 := 2, t3593Default := 7 }
abbrev Mach := (Smf.machine cfg).toMachine ExpiryOrder.canonical
def run (is : List (TInput SmfIn)) := Mach.run Mach.init is
def cmd0 : Command := { pti := 0, qosRules := true, qosFlows := true }
def cmd39 : Command := { pti := 0, cause := some 39 }
def tick2 : List (TInput SmfIn) := [.tick, .tick]

-- Initiation.
#guard (run [.input (.start cmd0 false)]).2 == [.send cmd0]
#guard (run [.input (.start cmd0 false)]).1.st.state == .pduSessionModificationPending
-- Four retransmissions, abort on the fifth expiry.
#guard (run ([.input (.start cmd0 false)] ++ tick2 ++ tick2 ++ tick2 ++ tick2)).2 ==
  [.send cmd0, .resend cmd0, .resend cmd0, .resend cmd0, .resend cmd0]
#guard (run ([.input (.start cmd0 false)] ++ tick2 ++ tick2 ++ tick2 ++ tick2 ++ tick2)).2 ==
  [.send cmd0, .resend cmd0, .resend cmd0, .resend cmd0, .resend cmd0, .aborted, .markRules,
   .markFlows]
#guard (run ([.input (.start cmd0 false)] ++ tick2 ++ tick2 ++ tick2 ++ tick2 ++ tick2)).1.st.state
  == .pduSessionActive
#guard (run ([.input (.start cmd0 false)] ++ tick2 ++ tick2 ++ tick2 ++ tick2 ++ tick2)).1.st.rulesToSync
-- No timer left after the abort.
#guard !((run ([.input (.start cmd0 false)] ++ tick2 ++ tick2 ++ tick2 ++ tick2 ++ tick2)).1.timers.isRunning .t3591)
-- COMPLETE stops T3591; with cause #39 for SSC mode 3 T3593 starts (default value).
#guard !((run [.input (.start cmd0 false), .input (.complete none)]).1.timers.isRunning .t3591)
#guard ((run [.input (.start cmd39 true), .input (.complete none)]).1.timers.remaining .t3593)
  == some 7
#guard ((run [.input (.start { cmd39 with epco := { addressLifetime := some 40 } } true), .input (.complete none)]).1.timers.remaining .t3593)
  == some 40
#guard !((run [.input (.start cmd0 true), .input (.complete none)]).1.timers.isRunning .t3593)
#guard (run [.input (.start cmd0 false), .input (.complete (some [7]))]).2.contains
  (.handlePortContainer [7])
-- COMMAND REJECT.
#guard (run [.input (.start cmd0 false), .input (.commandReject 26)]).1.st.state ==
  .pduSessionActive
-- Collisions.
#guard (run [.input (.start cmd0 false), .input (.releaseRequest true)]).2 ==
  [.send cmd0, .aborted, .proceedRelease]
#guard (run [.input (.start cmd0 false), .input (.releaseRequest false)]).1.st.state ==
  .pduSessionModificationPending
#guard (run [.input (.start cmd0 false), .input (.modRequest true true)]).2 ==
  [.send cmd0, .proceedModRequest true]
#guard (run [.input (.start cmd0 false), .input (.establishmentRequest true true)]).2 ==
  [.send cmd0, .aborted, .proceedEstablishment]
#guard (run [.input (.start cmd0 false), .input (.establishmentRequest false true)]).2 ==
  [.send cmd0]
#guard (run [.input (.start cmd0 false), .input .upReestablishment]).2 ==
  [.send cmd0, .aborted, .proceedUpReestablishment]
-- Not forwarded, handover: abort, then re-initiate up to two times.
#guard (run [.input (.start cmd0 false), .input (.notForwarded true), .input .handoverEnded]).2 ==
  [.send cmd0, .aborted, .reinitiate]
#guard (run [.input (.start cmd0 false), .input (.notForwarded false), .input .handoverEnded]).2 ==
  [.send cmd0, .aborted]

/-! ## The UE: back-off timers -/

def bo (k : BoKind) (key : SessKey) : BoEntry :=
  { kind := k, key := k.proj key, scope := .registered, net := 1, status := .running }
def ctx0 (key : SessKey) : Ctx := { key := key, net := 1 }
def k1 : SessKey := { snssai := some 1, dnn := some 2 }

#guard (stopBackoffs (ctx0 k1) [bo .t3396 k1, bo .t3584 k1, bo .t3585 k1]) == []
#guard (stopBackoffs (ctx0 { dnn := some 2 }) [bo .t3396 { dnn := some 2 }]) == []
-- An emergency PDU session without DNN keeps the T3396 for no DNN.
#guard (stopBackoffs (ctx0 { emergency := true }) [bo .t3396 { emergency := true }]).length == 1
#guard (stopBackoffs (ctx0 { emergency := true }) [bo .t3585 { emergency := true }]).length == 1
-- Other DNN: unaffected.
#guard (stopBackoffs (ctx0 k1) [bo .t3396 { snssai := some 1, dnn := some 3 }]).length == 1

/-! ## The UE: always-on, stored values, protocol descriptions -/

#guard (alwaysOnAfter {} false (some .required)) == ({ requiredReceived := true }, true)
#guard (alwaysOnAfter { requiredReceived := true } false none).2
#guard !(alwaysOnAfter { requiredReceived := true } true none).2
#guard (storeRates true { smallDataRate := some 1 } { smallDataRate := some 2 }).smallDataRate == some 2
#guard (storeRates false { smallDataRate := some 1 } { smallDataRate := some 2 }).smallDataRate == some 1
#guard applyProtoDesc [(1, 5), (2, 6)] [(1, none), (3, some 7)] == [(2, 6), (3, 7)]
#guard applyEcn [1, 2, 3] [] == []
#guard applyEcn [1, 2, 3] [2] == [2]
#guard onRuleDeleted 1 [(1, 5), (2, 6)] [1, 2] == ([(2, 6)], [2])
#guard stopsT3581 7 (some 7) && !stopsT3581 0 (some 0) && !stopsT3581 7 (some 8)

/-! ## The UE: MBS -/

#guard (applyMbs {} { tmgi := 1, decision := .joinAccepted, startTime := true }).2 ==
  [.tmgiToLower 1, .startTimeToUpper 1]
#guard !(applyMbs {} { tmgi := 1, decision := .joinAccepted, startTime := true } false).2.contains
  (.startTimeToUpper 1)
#guard (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .notStarted, backoff := some (.secs 9) }).2 == [.startT3587 1 9]
#guard !(mayJoin (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .notStarted, backoff := some (.secs 9) }).1 1 true)
#guard !(mayJoin (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .notStarted, backoff := some .deactivated }).1 1 true)
#guard (mayJoin (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .notStarted, backoff := some .zero }).1 1 true)

-- a zero back-off value stops a running T3587 and lets the UE try again
def mbsRunning : MbsSt := { backoffs := [(1, .running 9)] }
def rejectWith (v : ModRel.BoVal) : MbsInfo :=
  { tmgi := 1, decision := .joinRejected, rejection := some .notStarted, backoff := some v }

#guard (applyMbs mbsRunning (rejectWith .zero)).2 == [.stopT3587 1]
#guard mayJoin (applyMbs mbsRunning (rejectWith .zero)).1 1 false
#guard (applyMbs mbsRunning (rejectWith .deactivated)).2 == [.stopT3587 1]
#guard !mayJoin (applyMbs mbsRunning (rejectWith .deactivated)).1 1 true
#guard !(mayJoin (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .outsideLocalArea }).1 1 false)
#guard (mayJoin (applyMbs {} { tmgi := 1, decision := .joinRejected, rejection := some .outsideLocalArea }).1 1 true)
#guard (applyMbs { joined := [1], lower := [1] } { tmgi := 1, decision := .removed, rejection := some .released }).1.released == [1]
#guard t3587AfterPowerOff 10 4 == some 6
#guard t3587AfterPowerOff 4 10 == none

/-! ## The UE: re-establishment after cause #39 -/

def old1 : OldSession := { psi := 5, assocAccess := .nonThreeGpp, pduType := 1, dnn := some 3, snssai := 10, mappedSnssai := some 20, acceptedSnssai := 11 }
#guard reestablishAccesses old1 == [.nonThreeGpp]
#guard reestablishAccesses { old1 with ma := true, bothAccesses := true, rxAccess := .threeGpp } ==
  [.threeGpp]
#guard reestablishAccesses { old1 with ma := true, bothAccesses := true, samePlmn := false, rxAccess := .nonThreeGpp } == [.nonThreeGpp, .threeGpp]
#guard reestablishAccesses { old1 with ma := true, upAccess := .threeGpp } == [.threeGpp]
#guard (reestablish [1, 2] old1 none).map (·.psi) == some 3
#guard (reestablish [1, 2] old1 none).map (·.oldPsi) == some 5
#guard (reestablish [] old1 none).map (·.snssai) == some 10
#guard (reestablish [] old1 (some ⟨.alternative, 40, some 41⟩)).map (·.snssai) == some 11
#guard (reestablish [] old1 (some ⟨.alternative, 40, some 41⟩)).map (·.alternative) == some (some 40)
#guard (reestablish [] old1 (some ⟨.alternative, 40, some 41⟩)).map (·.alternativeMapped)
  == some (some 41)
#guard (reestablish [] old1 (some ⟨.replaced, 40, some 41⟩)).map (·.snssai) == some 40
#guard (reestablish [] old1 (some ⟨.replaced, 40, some 41⟩)).map (·.mappedSnssai) == some (some 41)
#guard (reestablish (List.range' 1 15) old1 none).isNone

/-! ## The UE: EPS bearer contexts -/

def e0 (op : EpsOp) : EpsFacts := { op := op }
#guard contextVerdict { e0 .create with existsHere := true } == .ok
#guard contextVerdict { e0 .create with existsElsewhere := true } == .deleteContext 85
#guard contextVerdict (e0 .delete) == .ok
#guard contextVerdict (e0 .modify) == .deleteContext 85
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, deleteTftOnDedicated := true }
  == .deleteContext 41
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, emptyFilterList := true }
  == .deleteContext 42
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, conflictingFilter := true }
  == .deleteContext 44
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, duplicateIdsWithOld := true, duplicateIdsInRequest := true } == .deleteContext 45
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, duplicateIdsInRequest := true } == .deleteContext 45
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, duplicateIdsWithOld := true }
  == .ok
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, duplicatePrecedence := true, oldDuplicateInDefault := true } == .deleteContext 45
#guard contextVerdict { e0 .modify with existsHere := true, hasTft := true, duplicatePrecedence := true }
  == .ok
#guard combinedCause [83, 7, 41] == some 83
#guard combinedCause [7] == none
#guard createWithoutFlow [1, 2, 3] [2] [3] == [1]
#guard dropEpsContexts [1, 2] (fun _ => false)
#guard !dropEpsContexts [1, 2] (fun e => e == 2)
#guard (ebiAction { unstructured := true, ueN1ToS1 := true } true).deleteWith85
#guard !(ebiAction { unstructured := true, ueN1ToS1 := true, ueNonIpPdn := true } true).removeEbi
#guard (ebiAction { disasterRoaming := true } true).dropMappedEpsIe
#guard !(ebiAction { disasterRoaming := true, emergency := true } true).dropMappedEpsIe
#guard updateAssoc [(1, 4), (2, 5)] [(1, 6)] [5] == [(1, 6)]

/-! ## The UE: QoS rules and flow descriptions -/

def mkRule (qri : UInt8) (op : RuleOp) (dqr : Bool) (ids : List (Fin 16)) (prec : UInt8)
    (qfi : Fin 64) : QosRule :=
  { qri := qri, op := op, dqr := dqr, pfs := .ids ids, tail := some (prec, some (false, qfi)) }

def pf (id : Fin 16) : PacketFilter := { dir := .bidirectional, id := id, comps := [.protocolId 6] }
def mkRuleF (qri : UInt8) (op : RuleOp) (dqr : Bool) (fs : List PacketFilter) (prec : UInt8)
    (qfi : Fin 64) : QosRule :=
  { qri := qri, op := op, dqr := dqr, pfs := .filters fs, tail := some (prec, some (false, qfi)) }

def defRule : QosRule := mkRuleF 1 .create true [{ pf 1 with comps := [.matchAll] }] 255 1
def otherRule : QosRule := mkRuleF 2 .create false [pf 2] 100 1
def fd (q : Fin 64) (op : FlowOp) : QosFlowDescription := { qfi := q, op := op, e := false, params := [] }
def c0 : QCtx := { existingRules := [defRule, otherRule], existingFlows := [fd 1 .create] }

-- Case 4: delete the default QoS rule: release with #83.
#guard qosVerdict c0 [mkRule 1 .delete true [] 0 1] [] == .release 83
-- Case 11: delete of a missing rule is not an error.
#guard qosVerdict c0 [mkRule 9 .delete false [] 0 1] [] == .accept []
-- Case 1: modify the default QoS rule with DQR = not default: reject #83.
#guard qosVerdict c0 [mkRuleF 1 .modifyAdd false [pf 3] 255 1] [] == .reject 83
-- Case 8: modify a missing rule: reject #83.
#guard qosVerdict c0 [mkRuleF 9 .modifyAdd false [pf 3] 90 1] [] == .reject 83
-- Case 7: create with an existing non-default identifier is replaced.
#guard qosVerdict c0 [mkRuleF 2 .create false [pf 3] 100 1] [] == .accept []
-- Case 7: create with the identifier of the default rule is rejected.
#guard qosVerdict c0 [mkRuleF 1 .create false [pf 3] 90 1] [] == .reject 83
-- Case 5: same precedence as a non-default rule: accept, then delete the old rule with #83.
#guard qosVerdict c0 [mkRuleF 3 .create false [pf 3] 100 1] [] == .accept [.deleteRule 2 83]
-- Case b1: IP type, empty list.
#guard qosVerdict c0 [mkRuleF 3 .create false [] 90 1] [] == .reject 84
-- Case b2: delete with non-empty list.
#guard qosVerdict c0 [mkRuleF 2 .delete false [pf 3] 0 1] [] == .reject 84
-- Case c1: semantic error in a packet filter.
#guard qosVerdict { c0 with pfSemanticError := fun _ => true } [mkRuleF 3 .create false [pf 3] 90 1] []
  == .reject 44
-- Case d1: duplicate packet filter identifiers in the message.
#guard qosVerdict c0 [mkRuleF 3 .create false [pf 3, pf 3] 90 1] [] == .reject 45
-- Case a9 (NB-N1): non-default rule gets deleted after the COMPLETE.
#guard qosVerdict { c0 with nbN1 := true } [mkRuleF 3 .create false [pf 3] 90 1] [] ==
  .accept [.deleteRule 3 83]
-- Case a10 (Unstructured): non-default rule gets deleted after the COMPLETE.
#guard qosVerdict { c0 with pduType := .unstructured } [mkRule 3 .create false [] 90 1] [] ==
  .accept [.deleteRule 3 83]
-- Case b7 (GBR without a flow description): delete the rule when another valid rule exists.
#guard qosVerdict { c0 with isGbr5qi := fun q => q == 5, existingFlows := [] }
  [mkRuleF 3 .create false [pf 3] 90 5, mkRuleF 4 .create false [pf 4] 80 1] [] ==
  .accept [.deleteRule 3 84]
-- Case b7 on the default rule: accept, then release after the completion.
#guard qosVerdict { c0 with isGbr5qi := fun q => q == 5, existingRules := [], existingFlows := [] }
  [mkRuleF 3 .create true [pf 3] 90 5, mkRuleF 4 .create false [pf 4] 80 1] [] ==
  .accept [.releaseAfterCompletion 84]
#guard deletionRequestCause [.releaseAfterCompletion 84] [] == none
-- Case b7 with no other valid rule: reject #84.
#guard qosVerdict { c0 with isGbr5qi := fun q => q == 5, existingFlows := [] }
  [mkRuleF 3 .create false [pf 3] 90 5] [] == .reject 84
-- Flow descriptions: a14 delete of a missing one is fine; a13 modify of a missing one is rejected.
#guard qosVerdict c0 [] [fd 7 .delete] == .accept []
#guard qosVerdict c0 [] [fd 7 .modify] == .reject 83
#guard qosVerdict c0 [] [fd 1 .create] == .accept []
-- a15 (NB-N1): a flow that is not the default one is deleted after the COMPLETE.
#guard qosVerdict { c0 with nbN1 := true } [] [fd 7 .create] == .accept [.deleteFlow 7 83]
-- b8: GBR flow without the mandatory parameters.
#guard qosVerdict { c0 with isGbr5qi := fun q => q == 7 } [] [fd 7 .create] == .reject 84
#guard deletionRequestCause [.deleteRule 3 83] [42] == some 83

/-! ## The UE decision -/

def cmdPlain : Command := { pti := 0 }
def ui : UeIn := { state := .pduSessionActive, cmd := cmdPlain }
#guard (ueHandle { ui with state := .pduSessionInactive }).outs == [.status 43]
#guard (ueHandle ui).outs == [.complete false]
#guard (ueHandle { ui with portToDeliver := true }).outs == [.complete true]
#guard (ueHandle { ui with cmd := { pti := 7 }, ownPti := some 7 }).outs == [.stopT3581, .complete false]
#guard (ueHandle { ui with state := .pduSessionModificationPending, ownSameSession := true }).outs ==
  [.abortOwnModification, .complete false]
#guard (ueHandle { ui with state := .pduSessionModificationPending, ownSameSession := true, cmd := { pti := 3 } }).outs == [.complete false]
#guard (ueHandle { ui with cmd := { pti := 0, qosRules := true }, ruleLimitExceeded := true }).outs
  == [.commandReject 26 true]
#guard (ueHandle { ui with cmd := { pti := 0 }, ruleLimitExceeded := true }).outs != [.commandReject 26 true]
#guard (ueHandle { ui with cmd := cmd39, noResourcesForReestablishment := true }).outs ==
  [.commandReject 26 true]
#guard (ueHandle { ui with qos := .reject 83 }).outs == [.commandReject 83 true]
#guard (ueHandle { ui with qos := .release 83 }).outs == [.release 83]
#guard (ueHandle { ui with qos := .accept [.deleteRule 3 84] }).outs == [.complete false, .followUpRequest 84 [.deleteRule 3 84] []]
#guard (ueHandle { ui with qos := .accept [.deleteRule 3 83, .releaseAfterCompletion 84] }).outs ==
  [.complete false, .release 84]
#guard (ueHandle { ui with epsDeletions := [(5, 85)] }).outs == [.complete false, .followUpRequest 85 [] [(5, 85)]]
#guard (ueHandle { ui with ebi85 := true }).outs == [.complete false, .followUpRequest 85 [] []]
#guard (ueHandle ui).state == .pduSessionActive

end FiveGLean.TS24501.SM.NetMod.Tests
