/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.EpsTft
import FiveGLean.TS24501.SM.EstProofs

/-!
# Tests of the UE-requested PDU session establishment (clauses 6.4.1.1 to 6.4.1.3, 6.4.1.5A)
-/

namespace FiveGLean.TS24501.SM.Est.Tests

open FiveGLean.Core FiveGLean.TS24501.IE.Sm

def newReq : Intent := ⟨.new, false, .threeGpp⟩

/-! ## Start conditions -/

#guard mayRequest {} newReq
#guard refusal { ladnOutside := true } newReq = some .ladnOutside
#guard refusal { regEmergency := fun _ => true } newReq = some .nonEmergencyWhileEmergencyReg
-- the ban is on the current access only
#guard mayRequest { regEmergency := fun a => a == .threeGpp } ⟨.new, false, .nonThreeGpp⟩
#guard refusal { hasEmergencyPdu := true } ⟨.new, true, .threeGpp⟩ = some .secondEmergency
-- an emergency PDU session may be transferred even if one exists
#guard mayRequest { hasEmergencyPdu := true } ⟨.handover, true, .nonThreeGpp⟩
#guard refusal { atsssSupported := false } ⟨.maNew, false, .threeGpp⟩ = some .maWithoutAtsss
#guard refusal { psDataOffActivated := true } ⟨.handover, false, .threeGpp⟩ = some .psDataOffTransfer
#guard mayRequest { psDataOffActivated := true, usesExemptService := true } ⟨.handover, false, .threeGpp⟩
#guard refusal { nbN1 := true, upCiot := true, upCount := 1, upMax := 1 } newReq = some .upResourcesFull
#guard mayRequest { nbN1 := true, upCiot := true, upCount := 1, upMax := 2 } newReq
#guard refusal { cpCiot := true, cpOnlyReceived := true } ⟨.handover, false, .nonThreeGpp⟩ = some .cpOnlyTransfer
#guard refusal { snssaiAllowed := fun a => a == .threeGpp } ⟨.handover, false, .nonThreeGpp⟩
  = some .snssaiNotAllowedForTarget
#guard refusal { snssaiAllowed := fun _ => false, snssaiPartial3gpp := true, taInAllowedList := false }
  ⟨.handover, false, .threeGpp⟩ = some .snssaiPartialTaNotAllowed
#guard mayRequest { snssaiAllowed := fun _ => false, snssaiPartial3gpp := true, taInAllowedList := true }
  ⟨.handover, false, .threeGpp⟩
#guard refusal { emergencyInCell := false } ⟨.handover, true, .threeGpp⟩ = some .emergencyNotSupportedInCell

/-! ## Identifiers -/

#guard allocId { usedIds := [1, 2, 3] } = some 4
#guard allocId { device := .n5cw, usedIds := List.range 15 |>.map (· + 1) |>.filter (· ≠ 15) } = none
#guard allocId { device := .twif } = some 15
#guard allocId { device := .twif, usedIds := [15] } = none
#guard allocPti { usedPtis := [1, 2] } = some 3

/-! ## The request -/

def req1 : Option Request := buildRequest {} newReq { chosenType := .ipv4, sscRequest := some .mode2 }

#guard (req1.map (·.pti)) = some 1
#guard (req1.bind (·.sessionType)) = some .ipv4
#guard (req1.bind (·.sscMode)) = some .mode2
#guard (req1.bind (·.info.requestType)) = some .initialRequest
#guard (req1.bind (·.pduId)) = some 1

-- Ethernet cannot request SSC mode 3
#guard (buildRequest {} newReq { chosenType := .ethernet, sscRequest := some .mode3 }).bind (·.sscMode) = none
-- emergency
def reqEm : Option Request :=
  buildRequest {} ⟨.new, true, .threeGpp⟩
    { ipCapability := .both, chosenType := .ipv4, sscRequest := some .mode3,
      chosenDnn := none, onboarding := false }
#guard (reqEm.bind (·.sscMode)) = some .mode1
#guard (reqEm.bind (·.sessionType)) = some .ipv4v6
#guard (reqEm.bind (·.info.requestType)) = some .initialEmergencyRequest
#guard (reqEm.map (·.info.snssai)) = some none
-- handover keeps the stored PDU session ID and has request type "existing PDU session"
def reqHo : Option Request := buildRequest {} ⟨.handover, false, .nonThreeGpp⟩ { storedId := some 5 }
#guard (reqHo.bind (·.pduId)) = some 5
#guard (reqHo.bind (·.info.requestType)) = some .existingPduSession
#guard (reqHo.bind (·.sessionType)) = none
-- MA PDU session
def reqMa : Option Request := buildRequest {} ⟨.maNew, false, .threeGpp⟩ { mptcp := true, atsssLl := 1, supportsPdnAsMaUp := true }
#guard (reqMa.bind (·.info.requestType)) = some .maPduRequest
#guard (reqMa.map (·.epco)) = some [.atsssRequest]
#guard (reqMa.bind (·.capability)).map (fun c => c.ext.map (·.1.mptcp)) = some (some true)
-- upgrade
def reqUp : Option Request := buildRequest {} ⟨.maUpgrade, false, .threeGpp⟩ {}
#guard (reqUp.bind (·.info.maInfo)) = some .networkUpgradeAllowed
#guard (reqUp.bind (·.info.requestType)) = some .initialRequest
-- refused request
#guard (buildRequest { ladnOutside := true } newReq {}).isNone
-- packet filters above 16
#guard (maxPf { maxPacketFilters := 32 } .ipv4).isSome
#guard (maxPf { maxPacketFilters := 16 } .ipv4).isNone
#guard (maxPf { maxPacketFilters := 32 } .unstructured).isNone
-- DNN selection
#guard chooseDnn { matchingNonDefault := some none, appDnn := some ⟨[1]⟩ } = none
#guard chooseDnn { appDnn := some ⟨[1]⟩ } = some ⟨[1]⟩
#guard chooseDnn {} = none
-- EPCO
#guard epco newReq { dnsAddresses := true } .ipv4 = [.dnsIpv4Request]
#guard epco newReq { dnsAddresses := true } .ipv4v6 = [.dnsIpv4Request, .dnsIpv6Request]
#guard epco newReq { psDataOffSupported := true, psDataOffActivated := true } .ipv4
  = [.psDataOffStatus true]
#guard epco ⟨.handover, false, .threeGpp⟩ { psDataOffSupported := true } .ipv4 = []

/-! ## The SMF -/

def rule1 : QosRule := ⟨1, .create, true, .filters [⟨.bidirectional, 1, [.matchAll]⟩], some (255, some (false, 1))⟩
def view1 : ReqView :=
  { requestType := .initialRequest, sessionType := some .ipv4v6, sscMode := none, capability := none,
    maxPacketFilters := 16, alwaysOnRequested := false, epco := [], ipHc := false, ehc := false,
    slaa := false, onboarding := false, napsFromAmf := false, snssai := none, dnn := none,
    alternativeSnssai := none, maUpgradeAllowed := false }

#guard (selectType (some .ipv4v6) { limit := some .ipv4 }) = (.ipv4, some ⟨50⟩)
#guard (selectType (some .ipv4v6) { limit := some .ipv6 }) = (.ipv6, some ⟨51⟩)
#guard (selectType (some .ipv4v6) {}) = (.ipv4v6, none)
#guard selectSsc false .ethernet (some .mode3) {} = .mode1
#guard selectSsc false .ipv4 (some .mode3) {} = .mode3
#guard selectSsc true .ipv4 (some .mode3) {} = .mode1
#guard (smfAccept view1 { qosRules := [rule1] } false false).map (·.pduType) = some .ipv4v6
#guard (smfAccept view1 { qosRules := [rule1], limit := some .ipv4 } false false).map (·.cause) = some (some ⟨50⟩)
#guard (smfAccept { view1 with maxPacketFilters := 0 } { qosRules := [rule1] } false false).isNone
#guard (smfAccept { view1 with alwaysOnRequested := true } {} false false).map (·.alwaysOn) = some (some ⟨false⟩)
#guard (smfAccept view1 { alwaysOnNeeded := true } false false).map (·.alwaysOn) = some (some ⟨true⟩)
#guard (smfAccept { view1 with requestType := .initialEmergencyRequest } { defaultSsc := .mode3 } false false).map (·.ssc) = some .mode1
#guard (smfAccept view1 { cpOnly := true } false false).map (·.cpOnly) = some true
#guard (smfAccept view1 { maSession := true } false false).map (·.atsss.isSome) = some true
#guard (smfAccept view1 {} false false).map (·.atsss.isSome) = some false
#guard (smfAccept view1 {} false false).bind (·.pduAddress) =
  some ⟨.ipv4v6 [0, 0, 0, 0, 0, 0, 0, 1] [10, 0, 0, 1], none⟩
-- the DNN received with the request is in the ACCEPT
#guard (smfAccept { view1 with dnn := some ⟨[1]⟩ } {} false false).map (·.dnn) = some (some ⟨[1]⟩)

/-! ## QoS checks -/

def rule2 : QosRule :=
  ⟨2, .create, false, .filters [⟨.bidirectional, 1, [.protocolId 6]⟩], some (254, some (false, 2))⟩

def okFlow : QosFlowDescription := ⟨1, .create, false, [.fiveQi 9]⟩

#guard qosActions {} [rule1] [] = []
-- no default rule
#guard qosActions {} [{ rule1 with dqr := false }] [] = [.release 83]
-- second default rule: semantic error (1)
#guard qosActions {} [rule1, { rule1 with qri := 2, tail := some (254, some (false, 1)) }] [] = [.release 83]
-- modify instead of create on a non-default rule
#guard qosActions {} [rule1, { rule1 with qri := 2, op := .modifyAdd, dqr := false }] []
  = [.deleteRule 2 83]
-- NB-N1 mode, non-default rule
#guard qosActions { nbN1 := true } [rule1, rule2] [] = [.deleteRule 2 83]
#guard qosActions {} [rule1, rule2] [] = []
-- empty packet filter list of an IP session
#guard qosActions {} [{ rule1 with pfs := .filters [] }] [] = [.release 84]
-- identical precedences
#guard qosActions {} [rule1, { rule2 with tail := some (255, some (false, 2)) }] [] = [.release 83]
-- flow description with a modify operation
#guard qosActions {} [rule1] [{ okFlow with op := .modify }] = [.deleteFlow 1 83]
-- GBR flow without mandatory parameters
-- the flow of the default QoS rule: release; another flow: delete the flow and its rules
#guard qosActions { isGbr5qi := fun n => n == 1 } [rule1] [{ okFlow with params := [.fiveQi 1] }]
  = [.release 84]
#guard qosActions { isGbr5qi := fun n => n == 5 } [rule1] [{ okFlow with qfi := 2, params := [.fiveQi 5] }]
  = [.deleteFlowAndRules 2 84]

/-! ## The UE machine -/

def hooks0 : Hooks :=
  { reject := fun s _ _ =>
      ({ s with state := .pduSessionInactive, pt := .procedureTransactionInactive, txn := none },
       [.stop .t3580], [])
    expiry := fun s _ =>
      ({ s with state := .pduSessionInactive, pt := .procedureTransactionInactive, txn := none },
       [.stop .t3580], []) }

def cfg0 : Config := { hooks := hooks0, timers := ueDefaults 1 }

theorem hooks0_wf : hooks0.Wf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t c; exact ⟨fun _ => ⟨rfl, rfl, by simp [hooks0]⟩, fun t h => by simp [hooks0] at h⟩
  · intro s t; exact ⟨fun _ => ⟨rfl, rfl, by simp [hooks0]⟩, fun t h => by simp [hooks0] at h⟩
  · intro s p m; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro s p c; exact ⟨rfl, rfl, rfl, rfl⟩

def s0 : TState UeSt UeTimer := ⟨{}, Timers.empty, 0⟩

def acc1 : AcceptMsg := { pduType := .ipv4, ssc := .mode1, qosRules := [rule1], ambr := ⟨⟨6, 1⟩, ⟨6, 1⟩⟩ }

def run1 := (ue cfg0).handleEvent s0 (.input (.start {} newReq { chosenType := .ipv4 }))

#guard run1.1.st.state == .pduSessionActivePending
#guard run1.1.st.pt == .procedureTransactionPending
#guard run1.1.timers.isRunning .t3580
#guard run1.1.timers.remaining .t3580 == some 16
#guard run1.2.length == 1

def run2 := (ue cfg0).handleEvent run1.1 (.input (.accept 1 acc1))

#guard run2.1.st.state == .pduSessionActive
#guard !run2.1.timers.isRunning .t3580
#guard run2.1.st.txn.isNone
#guard run2.1.st.stored.rules == [rule1]
#guard run2.1.st.stored.ambr == some acc1.ambr
#guard run2.2 == [.established]

-- a wrong PTI is ignored by the default hooks (clause 6.4.1.7)
def run2' := (ue cfg0).handleEvent run1.1 (.input (.accept 9 acc1))
#guard run2'.1.st.state == .pduSessionActivePending
#guard run2'.1.timers.isRunning .t3580

-- the reject hook ends the transaction
def run3 := (ue cfg0).handleEvent run1.1 (.input (.reject 1 26))
#guard run3.1.st.state == .pduSessionInactive
#guard !run3.1.timers.isRunning .t3580

-- a refused request sends nothing
def run4 := (ue cfg0).handleEvent s0 (.input (.start { ladnOutside := true } newReq {}))
#guard run4.2 == [.refused .ladnOutside]
#guard !run4.1.timers.isRunning .t3580

-- a full run with the clock: T3580 expires after 16 ticks and the hook ends the procedure
def runExp := ((ue cfg0).toMachine ExpiryOrder.canonical)
#guard (runExp.run runExp.init
    ([TInput.input (In.start {} newReq { chosenType := .ipv4 })] ++ TimedMachine.ticks 16)).1.st.txn.isNone
#guard (runExp.run runExp.init
    ([TInput.input (In.start {} newReq { chosenType := .ipv4 })] ++ TimedMachine.ticks 15)).1.st.txn.isSome

/-! ## Handling the ACCEPT -/

def reqLit : Request :=
  { pti := 1, integrity := ⟨.kbps64, .kbps64⟩, sessionType := none, sscMode := none,
    capability := none, maxPf := none, alwaysOn := none, dnContainer := none, epco := [],
    ipHc := false, ehc := false, dsTtMac := none, residence := none, portMgmt := none,
    suggestedIid := none, slaa := none, mbs := none, pairId := none, rsn := none,
    urspReport := false, info := {} }


def accCfg : AccCfg := {}
def stored0 : Stored := {}

#guard (handle accCfg newReq reqLit .ipv4 stored0 acc1).alwaysOn == false
#guard (handle accCfg newReq reqLit .ipv4 stored0 { acc1 with alwaysOn := some ⟨true⟩ }).alwaysOn
#guard (handle accCfg newReq reqLit .ipv4 stored0 { acc1 with cpOnly := true }).inds.contains .controlPlaneOnly
-- IPv4v6 requested, IPv4 selected with #50: lockout
#guard (handle accCfg newReq reqLit .ipv4v6 stored0 { acc1 with cause := some ⟨50⟩ }).lockout == .ipv4Only
#guard (handle accCfg newReq reqLit .ipv4v6 stored0 acc1).inds.contains (.mayRequestOtherIpVersion .ipv6)
#guard (otherSession .ipv4v6 reqLit.info acc1).map (·.type) = some .ipv6
#guard (otherSession .ipv4 reqLit.info acc1).isNone
#guard Lockout.ipv4Only.blocks .ipv6
#guard !Lockout.ipv4Only.blocks .ipv4
#guard (Lockout.ipv4Only.reset .switchOff) == .none
-- handover replaces the stored QoS rules
#guard (handle accCfg ⟨.handover, false, .nonThreeGpp⟩ reqLit .ipv4
    { rules := [{ rule1 with qri := 7 }] } acc1).stored.rules == [rule1]
-- an MTU is passed up
#guard (handle accCfg newReq reqLit .ipv4 stored0 { acc1 with epco := [.ipv4LinkMtu 1400] }).inds.contains
  (.mtu (.ipv4LinkMtu 1400))
-- QoS error: no default rule
#guard (handle accCfg newReq reqLit .ipv4 stored0 { acc1 with qosRules := [{ rule1 with dqr := false }] }).actions
  == [.release 83]
-- interworking not possible for Ethernet without non-IP PDN: the EBI is removed
#guard (handle { supportsS1 := true, supportsNonIpPdn := false } newReq reqLit .ethernet stored0
  { acc1 with pduType := .ethernet, flows := some [⟨1, .create, true, [.epsBearerId 5]⟩] }).stored.flows
  == [⟨1, .create, true, []⟩]
-- disaster roaming: mapped contexts deleted locally
#guard (handle { disasterRoaming := true } newReq reqLit .ipv4 stored0
  { acc1 with mapped := some [⟨5, .create, false, []⟩] }).stored.mapped == []
-- no mapped context goes with the default QoS rule: the stored EBIs are deleted
#guard (handle accCfg newReq reqLit .ipv4 stored0
  { acc1 with flows := some [⟨2, .create, true, [.epsBearerId 5]⟩], mapped := some [⟨5, .create, false, []⟩] }).stored.flows
  == [⟨2, .create, true, []⟩]
-- second access of an MA PDU session: the stored rules are replaced, except with a PDN leg
#guard (handle accCfg ⟨.maOtherAccess, false, .nonThreeGpp⟩ reqLit .ipv4
    { rules := [{ rule1 with qri := 7 }] } acc1).stored.rules == [rule1]
#guard (handle { pdnLeg := true } ⟨.maOtherAccess, false, .nonThreeGpp⟩ reqLit .ipv4
    { rules := [{ rule1 with qri := 7 }] } acc1).stored.rules == [{ rule1 with qri := 7 }, rule1]
-- C2 communication: the service-level-AA contents are forwarded
#guard (handle { c2 := true } newReq reqLit .ipv4 stored0
  { acc1 with serviceLevelAa := some [1] }).inds.contains (.serviceLevelAaContainer [1])
-- combined modification request
#guard (combine 85 [.deleteRule 1 83, .deleteEps 5 41]).2.map (·.cause) == some 85
#guard (combine 85 [.deleteRule 1 83]).2 == none
#guard (combine 12 [.deleteRule 1 83, .deleteEps 5 41]).2 == none

/-! ## EPS bearer identities across PDU sessions -/

def mappedCtx (ebi : Fin 16) : MappedEpsBearerContext := ⟨ebi, .create, false, []⟩

def accEbi : AcceptMsg :=
  { acc1 with flows := some [⟨1, .create, true, [.epsBearerId 5]⟩], mapped := some [mappedCtx 5] }

#guard otherSessionEbis [(1, [mappedCtx 5]), (2, [mappedCtx 6])] 1 == [6]
-- the EBI 5 is used by a context of another PDU session: the new context is deleted with #85
#guard (handle accCfg newReq reqLit .ipv4 stored0 accEbi [5]).actions.contains (.deleteEps 5 85)
#guard !(handle accCfg newReq reqLit .ipv4 stored0 accEbi [6]).actions.contains (.deleteEps 5 85)
-- the EBI 5 is used by a context of this PDU session: no error, the old context is deleted
#guard storeMapped [] [mappedCtx 5, mappedCtx 6] [⟨5, .create, true, []⟩]
  == [mappedCtx 6, ⟨5, .create, true, []⟩]
#guard storeMapped [5] [mappedCtx 5] [⟨5, .create, true, []⟩] == [mappedCtx 5]

-- a new MA PDU session can be requested as always-on too
#guard (buildRequest {} ⟨.maNew, false, .threeGpp⟩ { alwaysOn := true }).map (·.alwaysOn) = some (some ⟨true⟩)

/-! ## Further rules -/

def mbs1 : MbsRequest := ⟨.join, .tmgi [1, 2, 3, 4, 5, 6]⟩
def mbs2 : MbsRequest := ⟨.leave, .ssmIpv4 [10, 0, 0, 1] [232, 1, 1, 1]⟩
#guard (mbsContainer newReq { mbs := some ⟨[mbs1, mbs2]⟩ }).map (·.sessions.map (·.op)) = some [.join, .join]
#guard (mbsContainer newReq { mbs := some ⟨[mbs1]⟩, mbsOutsideArea := fun _ => true }).isNone
#guard (mbsContainer ⟨.maUpgrade, false, .threeGpp⟩ { mbs := some ⟨[mbs1]⟩ }).isSome
#guard (mbsContainer ⟨.handover, false, .threeGpp⟩ { mbs := some ⟨[mbs1]⟩ }).isSome
#guard (mbsContainer ⟨.handover, false, .nonThreeGpp⟩ { mbs := some ⟨[mbs1]⟩ }).isNone
#guard (mbsContainer ⟨.maOtherAccess, false, .nonThreeGpp⟩ { mbs := some ⟨[mbs1]⟩ }).isNone
#guard sessionType ⟨.new, true, .threeGpp⟩ { ipCapability := .v4Only } = some .ipv4
#guard sessionType ⟨.new, true, .threeGpp⟩ { ipCapability := .unknown, emergencyIpPolicy := .ipv6 }
  = some .ipv4v6
#guard t3587AfterSwitchOn true 10 4 == some 6
#guard t3587AfterSwitchOn true 10 10 == none
#guard sdrcInUse false (some [1]) (some [2]) == some [1]
#guard sdrcInUse true (some [1]) (some [2]) == some [2]
#guard (smfAccept view1 { hasGbrFlow := true } false false).isNone
#guard (smfAccept view1 { hasGbrFlow := true, flows := some [] } false false).isSome
#guard (smfAccept { view1 with epco := [.dnsIpv4Request] } { dnsServers := some [8, 8, 8, 8] } false false).map (·.epco)
  == some [.dnsServers [8, 8, 8, 8]]
#guard (smfAccept { view1 with epco := [] } { dnsServers := some [8, 8, 8, 8] } false false).map (·.epco) == some []
#guard refusal { maSnssaiNotInBoth := true } ⟨.maNew, false, .threeGpp⟩ = some .maSnssaiNotInBoth
#guard effectiveDnn none (some ⟨[1]⟩) == some ⟨[1]⟩

/-! ## Clause 6.4.1.5A -/

#guard maxUpResources true == 2
#guard maxUpResources false == 1
#guard (releaseCandidates [⟨1, true⟩, ⟨2, false⟩]).map (·.id) == [2]
#guard (releaseForExceptionData (·.head?) 1 [⟨1, false⟩]).map (·.id) == some 1
#guard (releaseForExceptionData (·.head?) 2 [⟨1, false⟩]).isNone

/-! ## TFT errors of a mapped EPS bearer context -/

-- "Create new TFT" with one bidirectional filter on the protocol identifier
#guard tftCheck {} [0x21, 0x31, 10, 2, 0x30, 17] == none
-- "Delete existing TFT"
#guard tftCheck {} [0x40] == some .semanticOperation
-- empty packet filter list, and a list shorter than announced
#guard tftCheck {} [0x20] == some .syntacticalOperation
#guard tftCheck {} [0x22, 0x31, 10, 2, 0x30, 17] == some .syntacticalOperation
-- only a downlink filter on a dedicated bearer
#guard tftCheck { dedicated := true } [0x21, 0x11, 10, 2, 0x30, 17] == some .pfSemantic
#guard tftCheck {} [0x21, 0x11, 10, 2, 0x30, 17] == none
-- two filters with the same identifier
#guard tftCheck {} [0x22, 0x31, 10, 2, 0x30, 17, 0x31, 11, 2, 0x30, 6] == some .pfDuplicateIds
-- the precedence of a filter of the default bearer, or of another one
#guard tftCheck { old := [(10, true)] } [0x21, 0x31, 10, 2, 0x30, 17] ==
  some .pfDuplicatePrecedenceOldDefault
#guard tftCheck { old := [(10, false)] } [0x21, 0x31, 10, 2, 0x30, 17] ==
  some .pfDuplicatePrecedenceOldNonDefault
-- reserved component type
#guard tftCheck {} [0x21, 0x31, 10, 2, 0x99, 1] == some .pfOther

end FiveGLean.TS24501.SM.Est.Tests
