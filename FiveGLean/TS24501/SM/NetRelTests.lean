/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetRelUe
import FiveGLean.TS24501.SM.NetRelSmf

/-!
# TS 24.501 clause 6.3.3: tests

Executable scenarios (`#guard`) of the command builder, the SMF machine (T3592 over time,
collisions), the UE handler and the back-off timers.
-/

namespace FiveGLean.TS24501.SM.NetRel.Tests

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetRel

/-! ## The command (clause 6.3.3.2) -/

def f0 : RelFacts := { psi := 5 }
def pol : Policy := Policy.first

-- Default: the reason of the release, PTI "no PTI", no Access type IE.
#guard (buildCmd pol f0).cause == 36
#guard (buildCmd pol f0).pti == 0
#guard (buildCmd pol f0).accessType == none
-- SSC mode 2 relocation: #39.
#guard (buildCmd pol { f0 with ssc := .mode2, ssc2Relocation := true }).cause == 39
-- SSC mode 3 does not mandate it.
#guard (buildCmd pol { f0 with ssc := .mode3, ssc2Relocation := true }).cause == 36
-- Slice replacement: #39 and the Alternative S-NSSAI IE.
#guard (buildCmd pol { f0 with slice := .replace }).altSnssai == some {}
#guard (buildCmd pol { f0 with slice := .replace }).cause == 39
#guard (buildCmd pol { f0 with slice := .replaceReestablish 9 }).altSnssai == some ⟨some 9⟩
#guard (buildCmd pol { f0 with ssc := .mode3, slice := .replace }).altSnssai == none
-- UE-requested release: PTI of the request, no Access type IE.
#guard (buildCmd pol { f0 with uePti := some 7, accessType := some .nonThreeGpp }).pti == 7
#guard (buildCmd pol { f0 with uePti := some 7, accessType := some .nonThreeGpp }).accessType == none
#guard (buildCmd pol { f0 with accessType := some .nonThreeGpp }).accessType == some .nonThreeGpp
-- LADN, UAS.
#guard (buildCmd pol { f0 with ladnOut := true }).cause == 46
#guard (buildCmd pol { f0 with uuaaReauth := true, uuaaUnsuccessful := true }).cause == 29
#guard (buildCmd pol { f0 with uuaaReauth := true, uuaaUnsuccessful := true }).slaa == some { slarFailed := true }
#guard (buildCmd pol { f0 with c2Session := true, c2AuthRevoked := true }).slaa == some { c2arFailed := true }
#guard (buildCmd pol { f0 with uuaaReauth := true, uuaaUnsuccessful := true, c2Session := true, c2AuthRevoked := true }).slaa
  == some { slarFailed := true, c2arFailed := true }
-- NB-N1 move: the choice of the SMF.
#guard (buildCmd pol { f0 with nbMove := some .reactivate }).cause == 39
#guard (buildCmd pol { f0 with nbMove := some (.other 38) }).cause == 38
-- Back-off timer value IE.
#guard (buildCmd pol { f0 with reason := 26, backoff := some (.secs 60) }).backoff == some (.secs 60)
#guard (buildCmd pol { f0 with reason := 26, backoff := some (.secs 60), highPriority := true }).backoff == none
#guard (buildCmd pol { f0 with reason := 67, backoff := some (.secs 60), reqType := some .initialEmergencyRequest }).backoff == none
#guard (buildCmd pol { f0 with reason := 69, backoff := some (.secs 60), congestionAbo := some true }).congestionAbo == some true
#guard (buildCmd pol { f0 with reason := 29, backoff := some .deactivated, highPriority := true }).backoff == some .deactivated
#guard (buildCmd pol { f0 with reason := 38, backoff := some (.secs 60) }).backoff == none
-- N1 SM delivery skip.
#guard skipIndication true (buildCmd pol f0)
#guard !skipIndication false (buildCmd pol f0)
#guard !skipIndication true (buildCmd pol { f0 with ssc := .mode2, ssc2Relocation := true, accessType := some .threeGpp })
#guard skipIndication true (buildCmd pol { f0 with ssc := .mode2, ssc2Relocation := true })
-- MBS.
#guard mbsRemoved true (buildCmd pol f0)
#guard mbsRemoved true (buildCmd pol { f0 with accessType := some .threeGpp })
#guard !mbsRemoved true (buildCmd pol { f0 with accessType := some .nonThreeGpp })

section Smf
open FiveGLean.TS24501.SM.NetRel.Smf
/-! ## The SMF machine -/

def scfg : SmfConfig := { pol := pol, timers := smfDefaults 1 }
def info1 : SmfInfo := { psi := 5 }
def info2 : SmfInfo := { psi := 5, ma := true, up := [.threeGpp, .nonThreeGpp] }

abbrev S := TState SmfSt SmfTimer

def smach (info : SmfInfo := info1) := (machine scfg info).toMachine ExpiryOrder.canonical
def run (is : List (TInput Input)) (info : SmfInfo := info1) : S × List Out :=
  let m := smach info
  m.run m.init is
def inp (i : Input) : TInput Input := .input i
def ticks (n : Nat) : List (TInput Input) := List.replicate n .tick
def count (p : Out → Bool) (os : List Out) : Nat := (os.filter p).length
def isSend : Out → Bool | .sendCmd .. => true | _ => false

def r1 := run [inp (.start f0)]
#guard r1.1.st.state == .pduSessionInactivePending
#guard r1.1.timers.remaining .t3592 == some 16
#guard count isSend r1.2 == 1
-- COMPLETE stops T3592 and releases.
def r2 := run [inp (.start f0), inp (.rxComplete 5)]
#guard r2.1.st.state == .pduSessionInactive
#guard !r2.1.timers.isRunning .t3592
#guard r2.2.contains .released
-- Four retransmissions, abort on the fifth expiry.
def r3 := run (inp (.start f0) :: ticks (16 * 5))
#guard count isSend r3.2 == 5
#guard r3.2.contains .aborted && r3.2.contains .localRelease
#guard r3.1.st.state == .pduSessionInactive
#guard !r3.1.timers.isRunning .t3592
def r4 := run (inp (.start f0) :: ticks (16 * 4 - 1))
#guard count isSend r4.2 == 4
#guard r4.1.st.pend.isSome
-- Skip indication.
def r5 := run [inp (.start { f0 with skipAllowed := true }), inp (.n1Skipped 5)]
#guard r5.1.st.state == .pduSessionInactive
#guard !r5.1.timers.isRunning .t3592
def r6 := run [inp (.start f0), inp (.n1Skipped 5)]
#guard r6.1.st.state == .pduSessionInactivePending
#guard r6.1.timers.isRunning .t3592
-- Collisions.
def r7 := run [inp (.start f0), inp (.rxModReq 5), inp (.rxRelReq 5), inp (.reestablishUp 5)]
#guard r7.2.contains .ignoreModReq && r7.2.contains .ignoreRelReq && r7.2.contains .noReestablish
#guard r7.1.st.state == .pduSessionInactivePending
-- MA PDU session: both procedures proceed, if resources on the other access.
def r8 := run [inp (.start { f0 with accessType := some .threeGpp }), inp (.rxRelReq 5)] info2
#guard r8.2.contains .proceedBoth
def r9 := run [inp (.start { f0 with accessType := some .threeGpp }), inp (.rxComplete 5)] info2
#guard r9.1.st.state == .pduSessionActive
#guard r9.1.st.info.up == [.nonThreeGpp]
#guard r9.2.contains (.accessReleased .threeGpp)
-- The release of an access that is the only one releases the session.
def r10 := run [inp (.start { f0 with accessType := some .threeGpp }), inp (.rxComplete 5)]
  { psi := 5, ma := true, up := [.threeGpp] }
#guard r10.1.st.state == .pduSessionInactive
-- Request with an assigned PTI (UE-requested release).
def r11 := run [inp (.start { f0 with uePti := some 3 }), inp (.rxRelReq 5)]
#guard r11.2.contains .uePtiRelReq
-- No release in progress: nothing is ignored on purpose.
def r12 := run [inp (.reestablishUp 5), inp (.rxModReq 5)]
#guard r12.2.contains .reestablishAllowed
-- Second start is refused.
def r13 := run [inp (.start f0), inp (.start f0)]
#guard r13.2.contains .refused

end Smf

section Ue
open FiveGLean.TS24501.SM.NetRel.Ue
/-! ## The UE handler -/

def key0 : SessKey := { snssai := some 1, dnn := some 7 }
def ctx0 : Ctx := { key := key0, net := 1 }
def ui0 : UeInfo := { psi := 5, bo := ctx0, up := [], ssc := .mode2, mapped := some 11, dnn := some 7 }
def ui2 : UeInfo := { ui0 with ma := true, up := [.threeGpp, .nonThreeGpp], hasMbs := true, registered := [.threeGpp, .nonThreeGpp] }
def st0 (i : UeInfo := ui0) : UeSt := { info := i }
def ucfg : Config := {}
def cmd0 : Cmd := { psi := 5, pti := 0, cause := 36 }

def u1 := rxCmd ucfg (st0) cmd0
#guard u1.1.sess == .pduSessionInactive
#guard u1.2.2.contains (.sendComplete 5 0) && u1.2.2.contains .releaseSession
-- Inactive PDU session: 5GSM STATUS #43.
def u2 := rxCmd ucfg { st0 with sess := .pduSessionInactive } cmd0
#guard u2.2.2 == [.sendStatus 5 43]
-- MA PDU session, resources on both accesses.
def u3 := rxCmd ucfg (st0 ui2) { cmd0 with accessType := some .threeGpp }
#guard u3.1.sess == .pduSessionActive
#guard u3.1.info.up == [.nonThreeGpp]
#guard u3.2.2.contains (.releaseAccess .threeGpp) && u3.2.2.contains .leaveMbs
def u4 := rxCmd ucfg (st0 ui2) { cmd0 with accessType := some .nonThreeGpp }
#guard !u4.2.2.contains .leaveMbs
-- Only the indicated access, or no Access type IE: released.
def u5 := rxCmd ucfg (st0 { ui2 with up := [.threeGpp] }) { cmd0 with accessType := some .threeGpp }
#guard u5.1.sess == .pduSessionInactive && u5.2.2.contains .leaveMbs
def u6 := rxCmd ucfg (st0 ui2) cmd0
#guard u6.1.sess == .pduSessionInactive
-- Resources on another single access: no error, nothing released.
def u7 := rxCmd ucfg (st0 { ui2 with up := [.nonThreeGpp] }) { cmd0 with accessType := some .threeGpp }
#guard u7.1.sess == .pduSessionActive && u7.1.info.up == [.nonThreeGpp]
#guard u7.2.2.contains (.sendComplete 5 0)
-- #46 releases the PDU session.
def u8 := rxCmd ucfg (st0 ui2) { cmd0 with cause := 46, accessType := some .threeGpp }
#guard u8.1.sess == .pduSessionInactive
-- UE-requested release in progress: T3582 stopped, PTI retained, retransmission recognised.
def u9 := rxCmd ucfg { st0 with sess := .pduSessionInactivePending, uePti := some 3 }
  { cmd0 with pti := 3 }
#guard u9.2.1 == [.stop .t3582]
#guard u9.1.uePti == none && u9.1.retained == [3]
#guard u9.2.2.contains (.retainPti 3) && u9.2.2.contains (.sendComplete 5 3)
def u10 := rxCmd ucfg { u9.1 with sess := .pduSessionActive } { cmd0 with pti := 3 }
#guard u10.2.2 == [.sendComplete 5 3] && u10.1.sess == .pduSessionActive
-- Cause #39: re-establishment with the session parameters; Alternative S-NSSAI.
def u11 := rxCmd ucfg (st0) { cmd0 with cause := 39, altSnssai := some ⟨some 9⟩ }
#guard u11.2.2.contains (.reestablish ⟨.ipv4, .mode2, some 7, some 1, some 11, some ⟨some 9⟩⟩)
-- The DNN associated with the session is sent, also when the UE provided none.
#guard (reestReq { ui0 with bo := { ctx0 with key := { snssai := some 1 } } } cmd0).dnn == some 7
def u12 := rxCmd { ucfg with reactivate := false } (st0) { cmd0 with cause := 39 }
#guard u12.2.2.all fun | .reestablish _ => false | _ => true
-- Service-level-AA response of #29.
def u13 := rxCmd ucfg (st0) { cmd0 with cause := 29, slaa := some { slarFailed := true } }
#guard u13.2.2.contains (.forwardSlaa { slarFailed := true })
-- Slice deregistration inactivity timer of an on-demand S-NSSAI.
-- Only non-3GPP user-plane resources: a release over 3GPP access still leaves the MBS sessions.
#guard mbsLeft { ui2 with up := [.nonThreeGpp] } (.alreadyReleased .threeGpp)

def od (os : List (Bool × List Access)) : UeInfo := { ui0 with onDemandOthers := some os }
#guard (rxCmd ucfg (st0 (od [])) cmd0).2.2.contains (.startSliceTimer .threeGpp)
#guard !(rxCmd ucfg (st0 (od [(false, [])])) cmd0).2.2.contains (.startSliceTimer .threeGpp)
def odMa (os : List (Bool × List Access)) : UeInfo := { ui2 with onDemandOthers := some os }
#guard (rxCmd ucfg (st0 (odMa [])) cmd0).2.2.filter (fun | .startSliceTimer _ => true | _ => false)
  == [.startSliceTimer .threeGpp, .startSliceTimer .nonThreeGpp]
#guard (rxCmd ucfg (st0 (odMa [])) { cmd0 with accessType := some .nonThreeGpp }).2.2.contains
  (.startSliceTimer .nonThreeGpp)
-- Different PSI: not for this session.
#guard (rxCmd ucfg (st0) { cmd0 with psi := 6 }).2.2 == []

end Ue

section Bo
open FiveGLean.TS24501.SM.NetRel.Ue
/-! ## Back-off timers -/

def mkE (k : BoKind) (key : SessKey) (st : BoStatus := .running) (sc : BoScope := .registered) :
    ModRel.BoEntry := { kind := k, key := key, scope := sc, net := 1, status := st, secs := 10 }
def tbl : Table := [mkE .t3396 { dnn := some 7 }, mkE .t3584 key0, mkE .t3585 { snssai := some 1 }]
-- Without Back-off timer value IE: all three timers are stopped.
#guard onCommand ctx0 cmd0 tbl == []
-- #39 ignores the value.
#guard onCommand ctx0 { cmd0 with cause := 39, backoff := some (.secs 5) } tbl == []
-- Other session: untouched.
#guard onCommand { ctx0 with key := { snssai := some 2, dnn := some 8 } } cmd0 tbl == tbl
-- #26 with value: T3396 restarted, the others untouched.
def t1 := onCommand ctx0 { cmd0 with cause := 26, backoff := some (.secs 30) } tbl
#guard t1.length == 3
#guard t1.any fun e => e.kind == .t3396 && e.secs == 30
#guard t1.any fun e => e.kind == .t3584 && e.secs == 10
-- #67 deactivated.
def t2 := onCommand ctx0 { cmd0 with cause := 67, backoff := some .deactivated } tbl
#guard t2.any fun e => e.kind == .t3584 && e.status == .deactivated
-- #69 zero: stopped, no new timer.
def t3 := onCommand ctx0 { cmd0 with cause := 69, backoff := some .zero } tbl
#guard !t3.any fun e => e.kind == .t3585
#guard t3.length == 2
-- ABO bit: all PLMNs.
def t4 := onCommand ctx0 { cmd0 with cause := 69, backoff := some (.secs 5), congestionAbo := some true } []
#guard t4.map (·.scope) == [.allNets]
-- Emergency PDU session without DNN never stops the timer of "no DNN".
def keyE : SessKey := { snssai := some 1, dnn := none, emergency := true }
def tE : Table := [mkE .t3396 { dnn := none }]
#guard onCommand { ctx0 with key := keyE } cmd0 tE == tE
-- Cause #29: a timer per [network, DNN, S-NSSAI].
def a1 := onAuth ctx0 { cmd0 with cause := 29, backoff := some (.secs 60) } []
#guard authBlocks a1 1 (some 7) (some 1)
#guard !authBlocks a1 1 (some 8) (some 1) && !authBlocks a1 2 (some 7) (some 1)
#guard onAuth ctx0 { cmd0 with cause := 29, backoff := some .zero } [] == []
-- A zero value removes a running timer of the same combination.
#guard onAuth ctx0 { cmd0 with cause := 29, backoff := some .zero } a1 == []
#guard onAuth ctx0 { cmd0 with cause := 29 } [] == []
#guard applyAuth a1 .plmnChange == a1 && applyAuth a1 .interSystemChange == a1
#guard applyAuth a1 .switchOff == [] && applyAuth a1 .usimRemoved == []
#guard (applyAuth (onAuth ctx0 { cmd0 with cause := 29, backoff := some .deactivated } []) .otherAccessRegistration).length == 1
def att : Attempt := { key := key0, msg := .estReq, net := 1 }
#guard attemptBlocked false (fun a b => a == b) [] a1 att
#guard !attemptBlocked false (fun a b => a == b) [] a1 { att with msg := .modReq false }
#guard attemptBlocked false (fun a b => a == b) t1 [] att
#guard mayResend { cmd0 with cause := 26 } && mayResend { cmd0 with backoff := some .zero }
#guard !mayResend { cmd0 with backoff := some (.secs 1) }
-- Timer restart after power off.
#guard restoreTimer 100 (some 30) == some 70
#guard restoreTimer 100 (some 200) == none
#guard restoreTimer 100 none == some 100

end Bo

end FiveGLean.TS24501.SM.NetRel.Tests
