/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EpsProofs

/-!
# Tests of the Eps modules (clauses 6.1.3, 6.1.4, 6.1.4A, 6.1.5)
-/

namespace FiveGLean.TS24501.SM.Eps

open FiveGLean.TS24501.SM FiveGLean.TS24501.IE.Sm

/-! ## Type and address mappings -/

#guard pduToPdn true .ethernet = some .ethernet
#guard pduToPdn false .ethernet = some .nonIp
#guard pduToPdn true .unstructured = some .nonIp
#guard pduToPdn true .ipv4v6 = some .ipv4v6
#guard pduToPdn true .reserved = none
#guard pdnToPdu none .nonIp = .unstructured
#guard pdnToPdu (some .ethernet) .nonIp = .ethernet
#guard pdnToPdu (some .unstructured) .nonIp = .unstructured
#guard pdnToPdu none .ethernet = .ethernet

private def addr4 : PduAddress := ⟨.ipv4 [10, 0, 0, 1], none⟩

#guard pduAddrToPdn .ipv4 addr4 = .ip addr4
#guard pduAddrToPdn .ethernet addr4 = .zero
#guard pdnAddrToPdu .ipv4 (.ip addr4) = some addr4
#guard pdnAddrToPdu .nonIp (.ip addr4) = none
#guard dnnToApn true [1, 2] = none
#guard dnnToApn false [1, 2] = some [1, 2]

/-! ## Bearer states -/

#guard mappedBearerState .wb .wb .pduSessionActive false = some .active
#guard mappedBearerState .wb .nb .pduSessionActive true = some .active
#guard mappedBearerState .wb .nb .pduSessionActive false = some .inactive
#guard mappedBearerState .nb .nb .pduSessionActive false = none
#guard mappedBearerState .wb .wb .pduSessionInactive true = some .inactive
#guard mappedBearerState .wb .wb .pduSessionModificationPending true = some .active
#guard sessionStateOfBearer .active = .pduSessionActive
#guard sessionStateOfBearer .inactive = .pduSessionInactive

/-! ## Sessions and requests -/

private def sess : Session :=
  ⟨5, .ipv4v6, some addr4, [3, 0x61, 3, 0x61], false, some [1], .mode1, false, false, false,
    true, false⟩

#guard interworkable sess
#guard !interworkable { sess with ladn := true }
#guard !interworkable { sess with ssc := .mode3 }
#guard !interworkable { sess with multiHomedIpv6 := true }
#guard (pdnConnReqOfSession true sess).map (·.requestType) = some .handover
#guard (pdnConnReqOfSession true { sess with emergency := true }).map (·.apn) = some none
#guard (pdnConnReqOfSession true { sess with ma := true, on3gpp := true }).map (·.atsssRequest) =
  some true
#guard transferRequestType ⟨.ipv4, none, [1], false, 4, none, true⟩ = .maPduRequest
#guard transferRequestType ⟨.ipv4, none, [1], true, 4, none, true⟩ = .existingEmergencyPduSession
#guard (pduEstReqOfPdn ⟨.nonIp, none, [1], false, 4, some [9], false⟩).pduSessionType = .unstructured
#guard (pduEstReqOfPdn ⟨.ipv4, none, [1], true, 4, some [9], false⟩).snssai = none
#guard homeAddrToPduType true true = some .ipv4v6
#guard homeAddrToPduType false false = none
#guard mayRequestHandover [[1]] ⟨true, false, [1], false, 3, some [2]⟩ = false
#guard mayRequestHandover [[2]] ⟨true, false, [1], false, 3, some [2]⟩ = true
#guard otherAccessOptions false = [.release, .transfer]
#guard otherAccessOptions true = [.keep, .release, .transfer]

/-! ## Clean-up and allocation -/

private def recs : List SessionRec :=
  [⟨1, true, false, false, true⟩, ⟨2, true, false, false, false⟩, ⟨3, true, true, true, false⟩,
   ⟨4, false, true, false, false⟩]

#guard sessionsToRelease true recs = [2]
#guard sessionsToRelease false recs = [2, 3]
#guard sessionsWithDerivedRulesDeleted recs = [1]
#guard connectionsToRelease [(1, true), (2, false)] = [2]
#guard allocatePsi false (List.range 15) = some 15
#guard allocatePsi true (List.range 15) = none
#guard allocatePsi true [1, 2] = some 3
#guard assumedPacketFilters none = 16
#guard assumedPacketFilters (some 100) = 100
#guard deemedFeatures true true = [.psDataOff, .localAddressInTft]
#guard deemedFeatures false true = []
#guard flowDescAction false true true = .associate
#guard flowDescAction false false true = .release
#guard noDefaultBearerOutcome { sess with ma := true, on3gpp := true, onNon3gpp := true } =
  .releaseOver3gpp
#guard noDefaultBearerOutcome sess = .releaseSession

/-! ## S1 mode to N1 mode -/

private def dflt : S1Default :=
  ⟨.ipv4v6, none, .ip addr4, [7], false, .active, some 5, some [1], some ⟨⟨6, 1⟩, ⟨6, 1⟩⟩, 2,
    none, false⟩

#guard (newSessionOfDefault dflt).map (·.state) = some .pduSessionActive
#guard (newSessionOfDefault { dflt with state := .inactive }).map (·.state) =
  some .pduSessionInactive
#guard (newSessionOfDefault dflt).map (·.ssc) = some .mode1
#guard (newSessionOfDefault { dflt with maUserPlane := true }) = none
#guard (newSessionOfDefault { dflt with emergency := true }).map (·.dnn) = some none
#guard dflt.interworking
#guard !{ dflt with flowDescs := 0 }.interworking
#guard (pdnsWithoutInterworking [dflt, { dflt with psi := none }]).length = 1
#guard createFlowOrRule { sess with ma := true, onNon3gpp := true } true true = false
#guard createFlowOrRule { sess with ma := true, onNon3gpp := true } true false = true
#guard createFlowOrRule { sess with ma := true, onNon3gpp := false } true true = true
#guard createFlowOrRule { sess with ma := true, onNon3gpp := true } false true = true
#guard (releaseUnassociatedFlows ⟨[⟨1, 9, 10, false, some 5, [1], false⟩], [⟨9, 5⟩, ⟨7, 5⟩]⟩).flows
  = [⟨9, 5⟩]

/-! ## Flow map -/

#guard removeFlow [(1, 5), (2, 5), (3, 6)] 1 = [(2, 5), (3, 6)]
#guard orphanedBearers [(1, 5), (2, 5), (3, 6)] (removeFlow [(1, 5), (2, 5), (3, 6)] 1) = []
#guard orphanedBearers [(1, 5), (2, 5), (3, 6)] (removeFlow [(1, 5), (2, 5), (3, 6)] 3) = [6]
#guard releaseBearer [(1, 5), (3, 6)] 5 = [(3, 6)]
#guard replaceAssoc [(1, 5)] 1 6 = [(1, 6)]

#guard flowsToRelease [(1, true), (2, false)] = [2]
#guard maSessionAmbrAtS1N1 none true (some ⟨⟨6, 1⟩, ⟨6, 1⟩⟩) none = none
#guard (maSessionAmbrAtS1N1 none false (some ⟨⟨6, 1⟩, ⟨6, 1⟩⟩) none).isSome
#guard smfDeterminesAlwaysOn true false
#guard (applyMapped [] [⟨5, .create, false, [⟨1, [9]⟩]⟩, ⟨6, .create, false, []⟩,
  ⟨5, .modify, false, [⟨3, [7]⟩]⟩]).map (fun b => (b.ebi, b.tft)) = [(6, none), (5, some [7])]
#guard (applyMapped [] [⟨5, .create, false, []⟩, ⟨5, .delete, false, []⟩]) = []

/-! ## QoS validator -/

private def ctxMod : Ctx := ⟨.modify, 5, true, .ipv4, none, fun q => q == 1⟩
private def ctxDef : Ctx := ⟨.actDefault, 5, true, .ipv4, none, fun q => q == 1⟩

private def r1 : RuleRec := ⟨1, 9, 10, false, some 5, [1], false⟩
private def rDef : RuleRec := ⟨2, 9, 255, true, some 5, [1], true⟩
private def st : Store := ⟨[r1, rDef], [⟨9, 5⟩]⟩

private def rin (op : RuleOp) (qri : Nat) (dqr : Bool) (prec : Nat) (pfs : List Nat) : RuleIn :=
  ⟨op, qri, dqr, prec, 9, pfs, 0, false, false, false⟩

private def cause (r : Result) : Option Nat := r.cause.map (·.value.toNat)

-- valid creation: no cause
#guard cause (validate .first ctxMod st [.rule (rin .create 3 false 20 [1])]) = none
-- delete the default rule: semantic error in QoS operation (#83), case 4
#guard cause (validate .first ctxMod st [.rule (rin .delete 2 true 255 [])]) = some 83
-- empty packet filter list for create on IPv4: syntactical error (#84), case b1
#guard cause (validate .first ctxMod st [.rule (rin .create 3 false 20 [])]) = some 84
-- duplicate packet filter identifiers in a create: #45
#guard cause (validate .first ctxMod st [.rule (rin .create 3 false 20 [1, 1])]) = some 45
-- semantic error in a packet filter: #44
#guard cause (validate .first ctxMod st
  [.rule { rin .create 3 false 20 [1] with pfSemantic := true }]) = some 44
-- case 9: delete of an unknown rule is not an error
#guard cause (validate .first ctxMod st [.rule (rin .delete 7 false 20 [])]) = none
-- case 5: same precedence as a non-default rule associated with this bearer: replace, no error
#guard cause (validate .first ctxMod st [.rule (rin .create 3 false 10 [1])]) = none
#guard (verdict ctxMod st (.rule (rin .create 3 false 10 [1]))).act = .proceedReplaceOld
-- case 7: create with an existing qri, non-default: replaced
#guard (verdict ctxMod st (.rule (rin .create 1 false 30 [1]))).act = .proceedReplaceOld
-- ... but with the DQR bit set: #83
#guard cause (validate .first ctxMod st [.rule (rin .create 1 true 30 [1])]) = some 83
-- GBR QFI without a flow description: #84 (case b6A)
#guard cause (validate .first ctxMod ⟨[], []⟩ [.rule { rin .create 3 false 20 [1] with qfi := 1 }]) =
  some 84
-- flow description of another bearer in the activation: #84
#guard (flowEbiCheck ctxDef ⟨.create, 9, some 6, false, false⟩).cause = some causeSynQos
#guard (flowEbiCheck ctxDef ⟨.create, 9, none, false, false⟩).cause = none
-- a flow description with the bearer's identity, or none, is stored for the bearer
#guard (validate .first ctxDef ⟨[], []⟩ [.flow ⟨.create, 9, none, false, false⟩]).store.flows =
  [⟨9, 5⟩]
-- with another bearer's identity nothing is stored and the message is answered with #84
#guard cause (validate .first ctxDef ⟨[], []⟩ [.flow ⟨.create, 9, some 6, false, false⟩]) = some 84
#guard (validate .first ctxDef ⟨[], []⟩ [.flow ⟨.create, 9, some 6, false, false⟩]).store.flows = []
-- activation: a non-create operation on the default rule: #83; on a non-default rule: deleted
#guard cause (validate .first ctxDef st [.rule (rin .modifyKeep 2 true 255 [])]) = some 83
#guard (verdict ctxDef st (.rule (rin .modifyKeep 1 false 10 []))).act = .deleteRule
-- activation of the default bearer without a default rule in the message: #83
#guard cause (validate .first ctxDef ⟨[], []⟩ [.rule (rin .create 3 false 20 [1])]) = some 83
-- activation: error in a packet filter deletes the rule and reports #45
#guard (verdict ctxDef ⟨[], []⟩ (.rule { rin .create 3 false 20 [1] with pfCodingError := true })) =
  ⟨.deleteRuleCause, some causeSynPf⟩
-- a single cause even with several errors
#guard (validate .first ctxMod st
  [.rule (rin .create 3 false 20 [1, 1]), .rule (rin .delete 2 true 255 [])]).cause.isSome
#guard onlyOneParameter true false
#guard !onlyOneParameter true true

/-! ## State machines -/

#guard ueRun .pduSessionInactive [.sendEstablishmentRequest, .receiveEstablishmentAccept] =
  some .pduSessionActive
#guard ueRun .pduSessionInactive
  [.sendEstablishmentRequest, .receiveEstablishmentAccept, .sendModificationRequest,
   .receiveModificationReject, .sendReleaseRequest, .receiveReleaseCommand] =
  some .pduSessionInactive
#guard ueRun .pduSessionInactive [.receiveEstablishmentAccept] = none
#guard netRun .pduSessionInactive
  [.receiveEstablishmentRequestAccept, .sendModificationCommand, .receiveModificationComplete,
   .sendReleaseCommand, .receiveReleaseComplete] = some .pduSessionInactive
#guard ueTimer .pduSessionActivePending = some .t3580
#guard netTimer .pduSessionInactivePending = some .t3592

/- Replacing old rules or packet filters keeps the rule being modified. -/

def qosCtx : Ctx := ⟨.modify, 5, true, .ipv4, none, fun _ => false⟩
def qosStore : Store :=
  ⟨[⟨1, 9, 10, false, some 5, [1, 2], false⟩, ⟨2, 9, 20, false, some 5, [3], false⟩], []⟩
/-- Adds packet filter 2 again to rule 1. -/
def addDup : Item := .rule ⟨.modifyAdd, 1, false, 10, 9, [2], 0, false, false, false⟩
/-- Changes rule 1 to the precedence of rule 2. -/
def takePrecedence : Item := .rule ⟨.modifyAdd, 1, false, 20, 9, [4], 0, false, false, false⟩

#guard (verdict qosCtx qosStore addDup).act = .proceedReplaceOld
#guard (qosStore.apply qosCtx addDup (verdict qosCtx qosStore addDup)).rules.map
    (fun e => (e.qri, e.pfIds)) = [(1, [2, 1]), (2, [3])]
#guard (verdict qosCtx qosStore takePrecedence).act = .proceedReplaceOld
#guard (qosStore.apply qosCtx takePrecedence (verdict qosCtx qosStore takePrecedence)).rules.map
    (fun e => (e.qri, e.precedence, e.pfIds)) = [(1, 20, [4, 1, 2])]

/- A normal activation of a default bearer with a GBR rule and its flow description reports no
cause and stores the rule for the bearer. -/

def actCtx : Ctx := ⟨.actDefault, 5, true, .ipv4, none, fun q => q == 1⟩
def gbrItems : List Item :=
  [.rule ⟨.create, 1, true, 255, 1, [1], 0, false, false, false⟩,
   .flow ⟨.create, 1, some 5, false, false⟩]

#guard (validate Pick.first actCtx ⟨[], []⟩ gbrItems).cause = none
#guard (validate Pick.first actCtx ⟨[], []⟩ gbrItems).store.rules.map (·.flowEbi) = [some 5]
#guard (validate Pick.first actCtx ⟨[], []⟩ (gbrItems.take 1)).cause = some causeSynQos

/- A flow description that names another EPS bearer is deleted with its rules, with #84. -/

def otherEbi : Item := .flow ⟨.modify, 9, some 6, false, false⟩

#guard (validate Pick.first qosCtx qosStore [otherEbi]).cause = some causeSynQos
#guard (validate Pick.first qosCtx qosStore [otherEbi]).store.rules = []

end FiveGLean.TS24501.SM.Eps
