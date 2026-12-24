/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.ModRelBehaviour
import FiveGLean.TS24501.SM.ModRelProofs

/-!
# TS 24.501 clauses 6.4.2 and 6.4.3: tests

Executable scenarios (`#guard`) of the UE machine (T3581 and T3582 over time, reject handling,
collisions), of the request contents, of the back-off table and of the SMF.
-/

namespace FiveGLean.TS24501.SM.ModRel.Tests

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel

def cfg0 : Config := { timers := ueDefaults 1 }

def key0 : SessKey := { snssai := some 1, dnn := some 7 }

def info0 : SessInfo := { psi := 5, bo := { key := key0, net := 1 } }

abbrev S := TState UeSt UeTimer

def mach (cfg : Config := cfg0) (info : SessInfo := info0) :=
  (machine cfg info).toMachine ExpiryOrder.canonical

def run (is : List (TInput Input)) (cfg : Config := cfg0) (info : SessInfo := info0) :
    S × List Out :=
  let m := mach cfg info
  m.run m.init is

def inp (i : Input) : TInput Input := .input i

def ticks (n : Nat) : List (TInput Input) := List.replicate n .tick

def count (p : Out → Bool) (os : List Out) : Nat := (os.filter p).length

def isSendMod : Out → Bool | .sendMod .. => true | _ => false
def isSendRel : Out → Bool | .sendRel .. => true | _ => false

def facts (p : Purpose) : ModFacts :=
  { init := { purpose := p }, psi := 5, pduType := .ipv4 }

/-! ## Modification: start, T3581, retransmissions -/

def r1 := run [inp (.startMod (facts .generic) false)]

#guard r1.1.st.sess == .pduSessionModificationPending
#guard r1.1.timers.isRunning .t3581
#guard r1.1.timers.remaining .t3581 == some 16
#guard r1.1.st.used == [1]
#guard match r1.2 with
  | [.sendMod t false] => t.msg.pti == 1 && t.psi == 5 && t.requestType == some .modificationRequest
  | _ => false

-- Four retransmissions, abort on the fifth expiry.
def r2 := run (inp (.startMod (facts .generic) false) :: ticks (16 * 5))
#guard count isSendMod r2.2 == 5
#guard r2.1.st.mod.isNone
#guard !r2.1.timers.isRunning .t3581
#guard r2.2.contains (.releasePti 1)
#guard r2.1.st.sess == .pduSessionActive
#guard r2.1.st.used == []

-- Before the fifth expiry the procedure is still going on.
def r3 := run (inp (.startMod (facts .generic) false) :: ticks (16 * 4 - 1))
#guard count isSendMod r3.2 == 4
#guard r3.1.st.mod.isSome

-- A reject with a PTI of another transaction is ignored.
def r4 := run [inp (.startMod (facts .generic) false), inp (.rxModReject 9 { cause := 31 })]
#guard r4.1.st.mod.isSome && r4.2.contains .ignoreMsg

-- A reject stops T3581 and releases the PTI.
def r5 := run [inp (.startMod (facts .generic) false), inp (.rxModReject 1 { cause := 95 })]
#guard r5.1.st.mod.isNone && !r5.1.timers.isRunning .t3581 && r5.1.st.used == []
#guard r5.1.st.sess == .pduSessionActive
#guard r5.2.contains (.releasePti 1)

-- Cause #43: local release of the PDU session.
def r6 := run [inp (.startMod (facts .generic) false), inp (.rxModReject 1 { cause := 43 })]
#guard r6.1.st.sess == .pduSessionInactive && r6.2.contains .localRelease

-- Cause #26 with a deactivated back-off: no further modification (but PS data off passes).
def r7 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 26, value := some .deactivated })]
#guard r7.1.st.table.length == 1
#guard (run (inp (.startMod (facts .generic) false) :: inp (.rxModReject 1 { cause := 26, value := some .deactivated }) ::
    [inp (.startMod (facts .generic) false)])).2.contains .refused
#guard !((run (inp (.startMod (facts .generic) false) :: inp (.rxModReject 1 { cause := 26, value := some .deactivated }) ::
    [inp (.startMod (facts .psDataOff) false)])).2.contains .refused)
-- A reject with #26 and a timer value starts the back-off; an event ends a deactivated one.
def r8 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 26, value := some .deactivated }),
  inp (.boEvent .switchOff)]
#guard r8.1.st.table.isEmpty
-- The value zero stops the timer.
def r9 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 67, value := some .zero })]
#guard r9.1.st.table.isEmpty

-- Collision with the N1 NAS signalling connection release: immediate retransmission.
def r10 := run [inp (.startMod (facts .generic) true), inp .n1Release]
#guard count isSendMod r10.2 == 2 && r10.1.timers.remaining .t3581 == some 16
-- ... not when the original procedure was not over an existing N1 connection.
def r11 := run [inp (.startMod (facts .generic) false), inp .n1Release]
#guard count isSendMod r11.2 == 1

-- Network-requested release during the modification.
def r12 := run [inp (.startMod (facts .generic) false), inp (.rxRelCommand 5 0 none)]
#guard r12.1.st.mod.isNone && !r12.1.timers.isRunning .t3581 && r12.2.contains .proceedNetRelease

-- Not forwarded (routing failure): abort.
def r13 := run [inp (.startMod (facts .generic) false), inp (.notFwdMod 5 .routing)]
#guard r13.1.st.mod.isNone && !r13.1.timers.isRunning .t3581

-- Emergency PDU session: refused unless item e) or an error case.
#guard (run [inp (.startMod { facts .generic with init := { purpose := .generic, emergency := true } } false)]).2 == [.refused]
#guard (run [inp (.startMod { facts .s1Capabilities with init := { purpose := .s1Capabilities, emergency := true } } false)]).2.any isSendMod

-- Revoking reflective QoS while a back-off timer blocks: release instead.
def r14 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 26, value := some .deactivated }),
  inp (.startMod (facts .revokeRqos) false)]
#guard count isSendRel r14.2 == 1 && r14.1.st.rel.isSome && r14.1.st.sess == .pduSessionInactivePending

/-! ## Release -/

def q1 := run [inp (.startRel (some 36) false false)]
#guard q1.1.timers.remaining .t3582 == some 16
#guard q1.2 == [.sendRel 5 1 (some 36) false]
#guard q1.1.st.sess == .pduSessionInactivePending

def q2 := run (inp (.startRel (some 36) false false) :: ticks (16 * 5))
#guard count isSendRel q2.2 == 5
#guard q2.2.contains .localRelease && q2.2.contains (.register [.threeGpp]) && q2.2.contains (.releasePti 1)
#guard q2.1.st.rel.isNone && q2.1.st.sess == .pduSessionInactive

def q3 := run [inp (.startRel none false false), inp (.rxRelReject 1)]
#guard q3.1.st.sess == .pduSessionInactive && !q3.1.timers.isRunning .t3582
#guard q3.2.contains .localRelease && q3.2.contains (.releasePti 1)

-- With MBS sessions the UE leaves them locally.
def q4 := run [inp (.startRel none false false), inp (.rxRelReject 1)] cfg0 { info0 with hasMbs := true }
#guard q4.2.contains .leaveMbs

-- Mandatory cause missing: refused.
#guard (run [inp (.startRel none true false)]).2 == [.refused]

-- Release is allowed while a back-off timer is running.
def q5 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 26, value := some .deactivated }), inp (.startRel none false false)]
#guard q5.1.st.rel.isSome

-- Collision with a network-requested release (PTI unassigned): abort the UE-requested one.
def q6 := run [inp (.startRel none false false), inp (.rxRelCommand 5 0 none)]
#guard q6.1.st.rel.isNone && !q6.1.timers.isRunning .t3582 && q6.2.contains .proceedNetRelease
-- An MA PDU session with resources on another access: both procedures proceed.
def q7 := run [inp (.startRel none false false), inp (.rxRelCommand 5 0 (some .nonThreeGpp))] cfg0
  { info0 with ma := true, upAccesses := [.threeGpp, .nonThreeGpp] }
#guard q7.1.st.rel.isSome && q7.1.timers.isRunning .t3582
-- A modification command for the released PDU session is ignored.
#guard (run [inp (.startRel none false false), inp (.rxModCommand 5)]).2.contains .ignoreMsg
-- Routing failure.
def q8 := run [inp (.startRel none false false), inp (.notFwdRel 5 .routing)]
#guard q8.2.contains (.register [.threeGpp]) && q8.1.st.rel.isNone
-- Service area restrictions: delay or local release.
#guard (run [inp (.startRel none false false), inp (.notFwdRel 5 .serviceArea)]).2.contains .delayRelease
-- the delayed release is started once the UE is no longer restricted
#guard (run [inp (.startRel (some 36) false false), inp (.notFwdRel 5 .serviceArea),
  inp .serviceAreaAllowed]).1.st.rel.map (·.cause) == some (some 36)
#guard (run [inp .serviceAreaAllowed]).1.st.rel.isNone

#guard (run [inp (.startRel none false false), inp (.notFwdRel 5 .serviceArea)]
  { cfg0 with delayReleaseOnServiceArea := false }).2.contains (.registerNext [.threeGpp])
-- MA PDU session: registration over each access with user plane resources.
#guard (run (inp (.startRel none false false) :: ticks (16 * 5)) cfg0
  { info0 with ma := true, upAccesses := [.threeGpp, .nonThreeGpp] }).2.contains
    (.register [.threeGpp, .nonThreeGpp])

/-! ## Request contents -/

-- PTI allocation.
#guard allocPti [] == some 1
#guard allocPti [1, 2, 4] == some 3
#guard allocPti (List.range' 1 254) == none

-- PS data off: no request type, the EPCO carries the status.
def fHc : ModFacts := { facts .s1Capabilities with s1Ctx := true, ipHcNegotiable := true }

-- header compression is negotiated after the S1 to N1 change when it applies
#guard (run [inp (.interSystemChangeToN1 fHc)]).2.any fun
  | .sendMod tx _ => tx.msg.ipHc && !tx.msg.ethHc
  | _ => false
#guard (run [inp (.interSystemChangeToN1 { fHc with ipHcNegotiable := false })]).2.isEmpty

def fPs : ModFacts := { facts .psDataOff with psDataOffStatus := some true }
#guard (transportOf fPs (buildContent fPs 3)).requestType == none
#guard (buildContent fPs 3).epco.psDataOff == some true

-- Specific QoS handling.
def fQos : ModFacts := { facts .qosHandling with
  qosRules := [{ op := .create, bindDedicated := true }, { op := .modify, existingQri := 2 },
               { op := .delete, existingQri := 3, ueCreated := false }],
  qosFlows := [{ existingQfi := some 5 }, {}, {}] }
#guard (buildContent fQos 1).qosRules == [⟨.create, 0, true⟩, ⟨.modify, 2, false⟩]
#guard (buildContent fQos 1).qosFlows == [⟨5⟩, ⟨0⟩]

-- Reflective QoS revocation: the bit is "not supported", never "supported" afterwards.
#guard (buildContent (facts .revokeRqos) 1).cap.rqos == some false
#guard rqosAllowed true (some true) == some false

-- MBS join.
def mbsEs : List MbsEntry := [⟨.tmgi 77, false⟩, ⟨.ssmIpv4 1 2, true⟩]
def fMbs : ModFacts := { facts .mbs with mbsOp := some MbsOp.join, mbsEntries := mbsEs }
#guard (buildContent fMbs 1).mbs == some ⟨.join, [⟨.tmgi, some 77, none, none⟩]⟩

-- S1 mode context: always-on, integrity protection maximum data rate, DNS requests.
def fS1a : ModFacts := { facts .s1Capabilities with pduType := PduType.ipv4v6, s1Ctx := true }
def fS1b' : ModFacts := { fS1a with indicateAlwaysOn := true, indicateIntegrityRate := true }
def fS1c : ModFacts := { fS1b' with dnsSupport := true, indicateRqos := some true }
def fS1 : ModFacts := { fS1c with indicateMh6 := some true }
#guard (buildContent fS1 1).alwaysOn && (buildContent fS1 1).integrityRate
#guard (buildContent fS1 1).epco.dnsV4 && (buildContent fS1 1).epco.dnsV6
#guard (buildContent fS1 1).cap.rqos == some true && (buildContent fS1 1).cap.mh6 == some true
#guard !(buildContent { fS1 with init := { fS1.init with cpOnly := true } } 1).alwaysOn
#guard !(buildContent { fS1 with pduType := .ipv4 } 1).epco.dnsV6

-- Non-3GPP devices: the IE stands alone; a suspension has no connection information.
def fDev : ModFacts := { facts .non3gppDevice with devices := [⟨1, true⟩, ⟨2, false⟩], tpmicSupported := true }
#guard (buildContent fDev 1) == { pti := 1, non3gppDev := [⟨1, true⟩, ⟨2, false⟩] }

-- Initiation decisions.
#guard initDecision { purpose := .s1Capabilities, blocked := true } == .deferUntilTimersExpire
#guard initDecision { purpose := .s1Capabilities, nonAllowedService := true } == .deferUntilNormalService
#guard initDecision { purpose := .generic, ladn := true, outsideLadnArea := true } == .refused
#guard initDecision { purpose := .psDataOff, ladn := true, outsideLadnArea := true, blocked := true } == .start
#guard initDecision { purpose := .qosHandling, cpOnly := true } == .refused

/-! ## Back-off table -/

def ctx1 : Ctx := { key := key0, net := 1, equivNets := [2] }
def att (m : OutMsg) (net : Nat := 1) : Attempt := { key := key0, msg := m, net := net }
def blk (t : Table) (a : Attempt) : Bool := blocks false (fun a b => a == b) t a

-- in an SNPN with equivalent SNPNs, T3396 covers them and no other SNPN
def snpnT3396 : Table :=
  (onReject { key := key0, net := 1, equivNets := [2], snpn := true, supportsEqSnpn := true }
    { cause := 26, value := some (.secs 9) } []).table

#guard blk snpnT3396 { key := key0, msg := .estReq, net := 2 }
#guard !blk snpnT3396 { key := key0, msg := .estReq, net := 9 }
#guard applyEvent snpnT3396 (.snpnEntryUpdated 2) == []

-- in a PLMN, T3396 covers every PLMN, except for an LADN DNN
def plmnT3396 (ladn : Bool) : Table :=
  (onReject { key := key0, net := 1, equivNets := [2], ladnDnn := ladn }
    { cause := 26, value := some (.secs 9) } []).table

#guard blk (plmnT3396 false) { key := key0, msg := .estReq, net := 9 }
#guard blk (plmnT3396 true) { key := key0, msg := .estReq, net := 2 }
#guard !blk (plmnT3396 true) { key := key0, msg := .estReq, net := 9 }

-- T3396: DNN only; blocks the establishment and the modification for the same DNN.
def t1 := (onReject ctx1 { cause := 26, value := some (.secs 100) } []).table
#guard t1.map (·.kind) == [BoKind.t3396] && t1.map (·.key) == [{ dnn := some 7 }]
#guard blk t1 (att .estReq) && blk t1 (att (.modReq false)) && blk t1 (att .ciot)
#guard !blk t1 (att (.modReq true))
#guard !blk t1 { att .estReq with key := { dnn := some 7, emergency := true } }
#guard !blk t1 { att .estReq with key := { dnn := some 8 } }
-- T3584: [S-NSSAI, DNN]; T3585: S-NSSAI.
def t2 := (onReject ctx1 { cause := 67, value := some (.secs 100) } []).table
#guard t2.map (·.kind) == [BoKind.t3584] && blk t2 (att .estReq)
#guard !blk t2 { att .estReq with key := { snssai := some 2, dnn := some 7 } }
def t3 := (onReject ctx1 { cause := 69, value := some (.secs 100) } []).table
#guard t3.map (·.kind) == [BoKind.t3585] && t3.map (·.key) == [{ snssai := some 1 }]
#guard blk t3 { att .estReq with key := { snssai := some 1, dnn := some 9 } }
-- A PLMN change does not stop the timer. T3396 is kept per DNN, so it still blocks in the other
-- PLMN (clause 6.2.7); T3584 applies to the registered PLMN only.
#guard applyEvent t1 .plmnChange == t1
#guard blk t1 (att .estReq 2)
#guard !blk t2 (att .estReq 2)
-- ABO bit: all PLMNs.
def t4 := (onReject ctx1 { cause := 69, value := some (.secs 100), abo := true } []).table
#guard blk t4 (att .estReq 2)
-- New value replaces the running timer of the same combination.
#guard (onReject ctx1 { cause := 26, value := some (.secs 50) } t1).table.length == 1
-- Deactivated: until an event.
def t5 := (onReject ctx1 { cause := 26, value := some .deactivated } []).table
#guard blk t5 (att .estReq)
#guard !blk (applyEvent t5 (.recv { dnn := some 7 })) (att .estReq)
#guard blk (applyEvent t5 .plmnChange) (att .estReq)
#guard !blk (applyEvent t5 .usimRemoved) (att .estReq)
-- Expiry removes a running timer.
#guard (t1.map fun e => applyEvent t1 (.expired e)) == [[]]
-- Generic back-off (#31 with a value): modification only, N1 mode only.
def t6 := (onReject ctx1 { cause := 31, value := some (.secs 100) } []).table
#guard t6.map (·.kind) == [BoKind.generic]
#guard blk t6 (att (.modReq false)) && !blk t6 (att .estReq) && !blk t6 { att (.modReq false) with rat := .s1 }
-- #32 without Back-off timer value IE: the default 12 minutes, or the SM retry timer.
def t7 := (onReject ctx1 { cause := 32 } []).table
#guard t7.map (·.secs) == [720]
#guard (onReject ctx1 { cause := 33, inHomePlmn := true, smRetry := some 60 } []).table.map (·.secs) == [60]
#guard (onReject ctx1 { cause := 33, inHomePlmn := false, smRetry := some 60 } []).table.map (·.secs) == [720]
-- Equivalent networks when re-attempt there is not allowed.
#guard (onReject ctx1 { cause := 31, value := some (.secs 100), eplmnNotAllowed := true } []).table.length == 2
-- #46, #87 and the QoS causes ignore the value.
#guard (onReject ctx1 { cause := 46, value := some (.secs 100) } []) == { table := [], ladnWait := true }
#guard (onReject ctx1 { cause := 87, value := some (.secs 100) } []).passCauseUp
#guard (onReject ctx1 { cause := 37, value := some (.secs 100) } []).table.isEmpty
-- #26 without value: nothing.
#guard (onReject ctx1 { cause := 26 } []).table.isEmpty
-- Power off.
#guard restoreAfterPowerOff 100 (some 30) == some 70
#guard restoreAfterPowerOff 100 (some 100) == none
#guard restoreAfterPowerOff 100 none == some 100
-- LADN.
#guard ladnMaySend true true false == false && ladnMaySend true true true == true
-- Re-initiation after expiry for a PDN connection established in S1 mode.
def fS1b : ModFacts := { facts .s1Capabilities with s1Ctx := true }
def u1 := run [inp (.startMod fS1b false),
  inp (.rxModReject 1 { cause := 26, value := some (.secs 10) })]
#guard u1.1.st.reinit.isSome
def u2 := run ([inp (.startMod fS1b false),
  inp (.rxModReject 1 { cause := 26, value := some (.secs 10) })] ++
  (u1.1.st.table.map fun e => inp (.boEvent (.expired e))))
#guard u2.2.contains .reinitMod && u2.1.st.mod.isSome && u2.1.timers.isRunning .t3581
-- T3584 and T3585 re-initiate only when they are associated with no S-NSSAI.
def slicedEntry (kind : BoKind) (snssai : Option Nat) : BoEntry :=
  { kind := kind, key := { snssai := snssai, dnn := some 1 }, scope := .registered, net := 1
    status := .running }
#guard reinitAfterExpiry true (slicedEntry .t3584 none)
#guard !reinitAfterExpiry true (slicedEntry .t3584 (some 1))
#guard !reinitAfterExpiry true (slicedEntry .t3585 (some 1))
#guard !reinitAfterExpiry true (slicedEntry .generic none)
-- A deferred modification (item e) while blocked).
def u3 := run [inp (.startMod (facts .generic) false),
  inp (.rxModReject 1 { cause := 26, value := some (.secs 10) }),
  inp (.startMod { fS1b with init := { fS1b.init with purpose := .s1Capabilities } } false)]
#guard u3.2.contains .deferred && u3.1.st.deferred.isSome

/-! ## SMF -/

def pol := Policy.first
def sm0 : SmfModIn := { state := .pduSessionActive }
#guard smfMod pol sm0 == .startNetMod false
#guard smfMod pol { sm0 with portContainer := true } == .startNetMod true
#guard smfMod pol { sm0 with state := .pduSessionInactive } == .sendModReject 43 true
#guard smfMod pol { sm0 with outsideLadn := true } == .sendModReject 46 true
#guard smfMod pol { sm0 with filtersOfNetwork := true } == .sendModReject 44 true
#guard smfMod pol { sm0 with maRequestRejected := true } == .sendModReject 33 true
#guard smfMod pol { sm0 with deviceUnavailable := true } == .sendModReject 87 true
#guard smfMod pol { sm0 with maUnspecified := true } == .sendModReject 95 true
#guard smfMod pol { sm0 with ptiInUse := true } == .sendModReject 35 true
#guard smfMod pol { sm0 with exemption := some .dnnBased } == .sendModReject 26 true
#guard smfMod pol { sm0 with exemption := some .snssaiAndDnn } == .sendModReject 67 true
#guard smfMod pol { sm0 with exemption := some .snssaiOnly } == .sendModReject 69 true
#guard smfMod pol { sm0 with exemption := some .dnnBased, psDataOffChange := true } == .startNetMod false
#guard smfMod pol { sm0 with outsideLadn := true, psDataOffChange := true } == .startNetMod false
#guard smfMod pol { sm0 with exemption := some .dnnBased, highPriority := true } == .sendModReject 26 false
#guard smfMod pol { sm0 with exemption := some .dnnBased, emergencyRequestType := true } == .sendModReject 26 false
#guard smfMod pol { sm0 with emergencySession := true } == .sendModReject 31 true
#guard smfMod pol { sm0 with emergencySession := true, cause := some 44 } == .startNetMod false
#guard smfMod pol { sm0 with emergencySession := true, itemE := true } == .startNetMod false
#guard smfMod pol { sm0 with emergencySession := true, cause := some 26 } == .sendModReject 31 true
#guard smfMod pol { sm0 with notForwardedCause := some 31 } == .sendModReject 31 true
-- A mandated cause excludes the causes of the SMF's own choice.
#guard modCandidates { sm0 with outsideLadn := true, otherCauses := [26] } == [46]
#guard assignedQfis 9 [⟨.create, 0, true⟩, ⟨.modify, 3, false⟩, ⟨.create, 0, false⟩] == [9, 9]

def sr0 : SmfRelIn := { state := .pduSessionActive }
#guard smfRel pol sr0 == .startNetRel
#guard smfRel pol { sr0 with state := .pduSessionInactive } == .sendRelReject 43
#guard smfRel pol { sr0 with ptiInUse := true } == .sendRelReject 35
#guard smfRel pol { sr0 with protocolError := some 100 } == .sendRelReject 100
#guard smfRel pol { sr0 with protocolError := some 50 } == .startNetRel

-- ATSSS: UE with active-standby LL and MPTCP, DNN allowing everything.
def ueA : UeAtsss := { ll := .activeStandby, steering := { mptcp := true, mpquicE := true } }
def dnnA : DnnAtsss := { ll := .any, steering := { mptcp := true, mpquicE := true } }
#guard smfAtsss ueA dnnA == some (⟨{ mptcp := true }, .restricted⟩, ⟨{ mptcp := true }, .activeStandby⟩)
#guard smfAtsss ueA { dnnA with rttWithoutPmf := true } ==
  some (⟨{ mptcp := true }, .any⟩, ⟨{ mptcp := true }, .activeStandby⟩)
#guard smfAtsss { ll := .any, steering := {} } dnnA == some (⟨{}, .any⟩, ⟨{}, .any⟩)
#guard smfAtsss { ll := .none, steering := { mpquicIp := true } } { ll := .none, steering := { mpquicIp := true } } ==
  some (⟨{ mpquicIp := true }, .none⟩, ⟨{ mpquicIp := true }, .none⟩)

-- revoking reflective QoS under a timer releases the session, also outside the LADN service area
#guard initDecision { purpose := .revokeRqos, ladn := true, outsideLadnArea := true, blocked := true }
  == .initiateRelease

end FiveGLean.TS24501.SM.ModRel.Tests
