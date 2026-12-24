/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthProofs
import FiveGLean.TS24501.SM.NetAuthStatusAbort
import FiveGLean.TS24501.SM.EstTests

/-!
# TS 24.501 clauses 6.3.1, 6.3.1A, 6.5 and 6.6: tests

Executable scenarios (`#guard`) of the SMF machine (T3590 and T3594 over time), of the UE
handlers and of the remote UE report machine (T3586).
-/

namespace FiveGLean.TS24501.SM.NetAuth.Tests

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.TS24501.SM.NetAuth

def scfg : SmfConfig := { timers := smfDefaults 1 }
def ucfg : UeConfig := { timers := ueDefaults 1 }

def key0 : SessKey := { snssai := some 1, dnn := some 7 }
def ctx0 : Ctx := { key := key0, net := 1 }

def smf0 (sess : NetState := .pduSessionActive) : SmfSt := { psi := 5, sess := sess }
def ue0 : UeSt := { psi := 5, ctx := ctx0 }

def smfRun (init : SmfSt) (is : List (TInput SmfIn)) : TState SmfSt SmfTimer × List SmfOut :=
  let m := (smfMachine scfg init).toMachine ExpiryOrder.canonical
  m.run m.init is

def ueRun (init : UeSt) (is : List (TInput UeIn)) : TState UeSt UeTimer × List Out :=
  let m := (ueMachine ucfg init).toMachine ExpiryOrder.canonical
  m.run m.init is

def sIn (i : SmfIn) : TInput SmfIn := .input i
def uIn (i : UeIn) : TInput UeIn := .input i
def ticks {α : Type} (n : Nat) : List (TInput α) := List.replicate n .tick

def isCmd : SmfOut → Bool | .sendCommand .. => true | _ => false
def isRep : Out → Bool | .sendReport .. => true | _ => false
def cnt {α : Type} (p : α → Bool) (l : List α) : Nat := (l.filter p).length

/-! ## EAP: T3590 -/

def eap1 := smfRun (smf0 .pduSessionActivePending) [sIn (.start .eap [1, 2] none)]
#guard eap1.1.timers.remaining .t3590 == some 15
#guard eap1.2 == [.sendCommand .eap 5 0 [1, 2] none false]

-- four retransmissions, abort on the fifth expiry
def eap2 := smfRun (smf0) (sIn (.start .eap [1, 2] none) :: ticks (15 * 5))
#guard cnt isCmd eap2.2 == 5
#guard eap2.2.getLast? == some (.abortAa .eap)
#guard eap2.1.st.proc == none
#guard !eap2.1.timers.isRunning .t3590

-- the complete message stops the timer
def eap3 := smfRun smf0 [sIn (.start .eap [1] none), sIn (.rxComplete .eap [9])]
#guard eap3.2 == [.sendCommand .eap 5 0 [1] none false, .toDn .eap [9]]
#guard !eap3.1.timers.isRunning .t3590

-- emergency: refused
#guard (smfRun { smf0 with emergency := true } [sIn (.start .eap [1] none)]).2 == [.refused]
-- collision with a release request
def eap4 := smfRun smf0 [sIn (.start .eap [1] none), sIn (.rxRelRequest 5)]
#guard eap4.2.getLast? == some .proceedRelease
#guard !eap4.1.timers.isRunning .t3590
-- outcomes
#guard (smfRun (smf0 .pduSessionActivePending) [sIn (.result .eap .success [7])]).2 ==
  [.deliver .estAccept [7]]
#guard (smfRun smf0 [sIn (.result .eap .success [7])]).2 == [.sendAuthResult 5 0 [7]]
#guard (smfRun smf0 [sIn (.result .eap .failure [7])]).2 == [.deliver .relCommand [7]]
#guard (smfRun smf0 [sIn (.result .serviceLevel .success [7])]).2 == [.deliver .modCommand [7]]

/-! ## Service-level: T3594 -/

def sla1 := smfRun (smf0 .pduSessionActivePending) [sIn (.start .serviceLevel [3] (some 2))]
#guard sla1.1.timers.remaining .t3594 == some 15
#guard sla1.2 == [.sendCommand .serviceLevel 5 0 [3] (some 2) false]
def sla2 := smfRun (smf0 .pduSessionActivePending)
  (sIn (.start .serviceLevel [3] (some 2)) :: ticks (15 * 5))
#guard cnt isCmd sla2.2 == 5
#guard sla2.2.getLast? == some (.sendEstReject 29)
-- after the establishment: abort without establishment reject
def sla3 := smfRun smf0 (sIn (.start .serviceLevel [3] none) :: ticks (15 * 5))
#guard sla3.2.getLast? == some (.abortAa .serviceLevel)
-- a payload type is ignored for EAP
#guard (smfRun smf0 [sIn (.start .eap [3] (some 2))]).2 == [.sendCommand .eap 5 0 [3] none false]

/-! ## UE side of the authentication -/

def bo (kind : BoKind) (key : SessKey) : BoEntry :=
  { kind := kind, key := kind.proj key, scope := .registered, net := 1, status := .running, secs := 60 }

def ueB : UeSt := { ue0 with table := [bo .t3396 key0, bo .t3584 key0, bo .t3585 key0,
  bo .t3396 { snssai := some 1, dnn := some 8 }] }

def u1 := ueRun ueB [uIn (.rxNet .authCommand [1] none)]
#guard u1.1.st.table.length == 1
#guard u1.2 == [.passToUpper .eap [1] none]
def u2 := ueRun ueB [uIn (.rxNet .slaCommand [1] (some 4)), uIn (.upperResponse .serviceLevel [8])]
#guard u2.2 == [.passToUpper .serviceLevel [1] (some 4), .sendComplete .serviceLevel 5 0 [8] (some 4)]
#guard u2.1.st.awaiting == none
-- a deactivated timer stays after a service-level command, an authentication command ends it
def ueD : UeSt := { ue0 with table := [{ bo .t3396 key0 with status := .deactivated }] }
#guard (ueRun ueD [uIn (.rxNet .slaCommand [1] none)]).1.st.table.length == 1
#guard (ueRun ueD [uIn (.rxNet .authCommand [1] none)]).1.st.table.length == 0
-- no response without a command
#guard (ueRun ue0 [uIn (.upperResponse .eap [8])]).2 == [.refused]
-- the result does not stop timers
#guard (ueRun ueB [uIn (.rxNet .authResult [1] none)]).1.st.table.length == 4
-- inactive session
#guard (ueRun { ue0 with sess := .pduSessionInactive } [uIn (.rxNet .authResult [1] none)]).2 ==
  [.sendStatus 5 0 43]
-- release collision
#guard (ueRun { ue0 with sess := .pduSessionInactivePending }
  [uIn (.rxNet .slaCommand [1] none)]).2 == [.ignoreMsg, .proceedRelease]
-- the service-level inactive case is a parameter
#guard (ueRun { ue0 with sess := .pduSessionInactive } [uIn (.rxNet .slaCommand [1] none)]).2 ==
  [.sendStatus 5 0 43]

/-! ## 5GSM status -/

#guard (ueRun ue0 [uIn (.rxStatus 43 0)]).1.st.sess == .pduSessionInactive
#guard (ueRun ue0 [uIn (.rxStatus 43 0)]).2 == [.abortProcedures (.byPsi 5), .localRelease]
#guard (ueRun ue0 [uIn (.rxStatus 47 3)]).2 == [.abortProcedures (.byPti 3)]
#guard (ueRun ue0 [uIn (.rxStatus 81 3)]).2 == [.abortProcedures (.byPti 3)]
#guard (ueRun ue0 [uIn (.rxStatus 97 0)]).2 == [.abortProcedures (.byPsi 5)]
#guard (ueRun ue0 [uIn (.rxStatus 97 9)]).2 == [.abortProcedures (.byPti 9)]
#guard (ueRun ue0 [uIn (.rxStatus 96 0)]).2 == [.noAction 96]
#guard (ueRun ue0 [uIn (.rxStatus 96 0)]).1.st.sess == .pduSessionActive
#guard (smfRun smf0 [sIn (.rxStatus 43 0)]).1.st.sess == .pduSessionInactive
#guard (smfRun smf0 [sIn (.rxStatus 43 0)]).2 == [.abortProcedures (.byPsi 5), .localRelease 5]
#guard (smfRun { smf0 with estAccepts := [(3, 5)] } [sIn (.rxStatus 47 3)]).2 ==
  [.abortProcedures (.byPti 3), .localRelease 5]
#guard (smfRun { smf0 with estAccepts := [(3, 5)] } [sIn (.rxStatus 47 4)]).2 ==
  [.abortProcedures (.byPti 4)]
#guard (smfRun smf0 [sIn (.rxStatus 81 4)]).2 == [.abortProcedures (.byPti 4)]
#guard (smfRun smf0 [sIn (.rxStatus 96 0)]).2 == [.abortProcedures (.byPsi 5)]
#guard (smfRun smf0 [sIn (.rxStatus 111 0)]).2 == [.implementationDependent 111]
-- an authentication in progress is aborted by a status on its PDU session
def st1 := smfRun smf0 [sIn (.start .eap [1] none), sIn (.rxStatus 97 0)]
#guard st1.2.getLast? == some (.abortAa .eap)
#guard !st1.1.timers.isRunning .t3590

/-! ## Remote UE report -/

def ri : RemoteUeInfo :=
  { sec := .userPlane, up64 := true, id := [1], hplmn := (some 262),
    ipv4Allocated := true, udp := (some (1000, 2000)), tcp := none }

#guard (buildReport 5 [ri] []).connected ==
  [{ kind := .upPruk, id := [1], hplmn := some 262, udpRange := some (1000, 2000) }]
#guard idKind { ri with sec := .controlPlane } == .cpPruk
#guard idKind { ri with emergencyRsc := true, byPei := true } == .pei
#guard (remoteCtx { ri with sec := .controlPlane }).hplmn == none
#guard (remoteCtx { ri with ipv4Allocated := false }).udpRange == none

def rep1 := ueRun ue0 [uIn (.startReport [ri] [] true)]
#guard rep1.1.timers.remaining .t3586 == some 8
#guard rep1.2 == [.sendReport (buildReport 5 [ri] []) 1 false]
#guard rep1.1.st.used == [1]
-- two retransmissions, abort on the third expiry
def rep2 := ueRun ue0 (uIn (.startReport [ri] [] false) :: ticks (8 * 3))
#guard cnt isRep rep2.2 == 3
#guard rep2.2.getLast? == some .reportAborted
#guard rep2.1.st.rep == none && rep2.1.st.used == []
#guard !rep2.1.timers.isRunning .t3586
-- response
def rep3 := ueRun ue0 [uIn (.startReport [ri] [] false), uIn (.rxReportResponse 1 (some [5]))]
#guard rep3.2.getLast? == some (.reportDone (some [5]))
#guard !rep3.1.timers.isRunning .t3586
-- wrong PTI
#guard (ueRun ue0 [uIn (.startReport [ri] [] false), uIn (.rxReportResponse 2 none)]).1.timers.isRunning .t3586
-- blocked by a back-off timer
#guard (ueRun ueB [uIn (.startReport [ri] [] false)]).2 == [.refused]
-- release command collision
def rep4 := ueRun ue0 [uIn (.startReport [ri] [] false), uIn (.rxRelCommand 5)]
#guard rep4.2.getLast? == some .proceedNetRelease
#guard !rep4.1.timers.isRunning .t3586
-- N1 release: immediate retransmission
def rep5 := ueRun ue0 [uIn (.startReport [ri] [] true), uIn .n1Release]
#guard cnt isRep rep5.2 == 2
#guard cnt isRep (ueRun ue0 [uIn (.startReport [ri] [] false), uIn .n1Release]).2 == 1
-- a status aborts the report
def rep6 := ueRun ue0 [uIn (.startReport [ri] [] false), uIn (.rxStatus 47 1)]
#guard rep6.2.getLast? == some .reportAborted
#guard !rep6.1.timers.isRunning .t3586
-- SMF
#guard (smfRun smf0 [sIn (.rxReport 3 (some [1]))]).2 == [.reportResponse 5 3 (some [1])]
#guard (smfRun (smf0 .pduSessionInactive) [sIn (.rxReport 3 none)]).2 == [.sendStatus 5 0 43]
#guard (smfRun (smf0 .pduSessionInactivePending) [sIn (.rxReport 3 none)]).2 ==
  [.abortReport, .proceedRelease]

#guard pcoCarrierOk "Extended protocol configuration options"
#guard !pcoCarrierOk "Protocol configuration options"

/-! ## The procedures aborted by a STATUS -/

def estPending : Est.UeSt :=
  { state := .pduSessionActivePending, pt := .procedureTransactionPending,
    txn := some ⟨Est.Tests.newReq, Est.Tests.reqLit, .ipv4⟩ }

def modRelPending : ModRel.UeSt :=
  { info := { psi := 5, bo := { key := key0, net := 1 } }, sess := .pduSessionInactivePending,
    rel := some { pti := 7, cause := none }, used := [7] }

def afterStatus (cause pti : Nat) := ueOnStatus ue0 estPending modRelPending cause pti

-- #47 for the PTI of the release: T3582 stops, the release ends, the establishment goes on
#guard (afterStatus 47 7).2.2.2.1 == [.stop .t3582]
#guard (afterStatus 47 7).2.2.1.rel.isNone && (afterStatus 47 7).2.1.1.txn.isSome
#guard (afterStatus 47 7).2.2.1.sess == .pduSessionActive
-- #43: every procedure of the PDU session ends and the session is inactive
#guard (afterStatus 43 0).2.1.2.1 == [.stop .t3580] && (afterStatus 43 0).2.2.2.1 == [.stop .t3582]
#guard (afterStatus 43 0).2.1.1.state == .pduSessionInactive
#guard (afterStatus 43 0).2.2.1.sess == .pduSessionInactive
-- another cause: nothing is aborted
#guard (afterStatus 26 7).2.1.1.txn.isSome && (afterStatus 26 7).2.2.1.rel.isSome

def smfModPending : NetMod.SmfSt :=
  { state := .pduSessionModificationPending, cmd := some { pti := 7 } }

#guard (smfOnStatus smf0 smfModPending { info := { psi := 5 } } 81 7).2.1.2 == [.stop .t3591]
#guard (smfOnStatus smf0 smfModPending { info := { psi := 5 } } 81 7).2.1.1.cmd.isNone
#guard (smfOnStatus smf0 smfModPending { info := { psi := 5 } } 81 8).2.1.1.cmd.isSome
#guard (smfOnStatus smf0 {} { info := { psi := 5 }, pend := some { cmd := { psi := 5, pti := 7, cause := 36 } } }
  97 7).2.2.2 == [.stop .t3592]
#guard (smfOnStatus smf0 smfModPending { info := { psi := 5 } } 43 0).2.1.1.state
  == .pduSessionInactive
#guard (smfOnStatus smf0 smfModPending { info := { psi := 5 } } 43 0).2.1.2 == [.stop .t3591]

end FiveGLean.TS24501.SM.NetAuth.Tests
