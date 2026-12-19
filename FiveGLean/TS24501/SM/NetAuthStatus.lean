/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthAa

/-!
# TS 24.501 clause 6.5: 5GSM status procedure

Both the UE and the SMF can send a 5GSM STATUS message to report an error condition detected
upon receipt of 5GSM protocol data (clause 6.5.1, no requirement). This module gives the
reaction to its receipt by the 5GSM cause:

* UE (clause 6.5.2): #43 abort the procedures of the PDU session, release it locally and make
  it PDU SESSION INACTIVE; #47, #81 abort the procedure of the PTI; #97 abort the procedure of
  the PTI or of the PDU session; any other cause: no state transition and no specific action;
* SMF (clause 6.5.3): #43 abort and release locally; #47 abort the procedure of the PTI and, if
  the PTI relates to a PDU SESSION ESTABLISHMENT ACCEPT, release that PDU session locally;
  #81 abort; #96 and #97 abort the procedure of the PTI or of the PDU session; other causes:
  implementation dependent.

The procedures of other clauses are aborted through the output `abortProcedures`; the procedures
of this clause (the remote UE report at the UE, the authentication at the SMF) are aborted here,
with their timers.
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-- "The PTI or PDU session ID": the procedure of the PTI when the message carries an assigned
PTI, the procedures of the PDU session otherwise (AMB 24501-SM-NetAuth-3). -/
def targetOf (pti psi : Nat) : Target :=
  if Gen.Pti.valid pti then .byPti pti else .byPsi psi

/-- Abort the remote UE report procedure of the UE if the target concerns it: stop T3586 and
release the PTI. -/
def abortRep (st : UeSt) (t : Target) : UeStep :=
  match st.rep with
  | some r =>
    if t.matches r.pti st.psi then
      ({ st with rep := none, used := st.used.erase r.pti }, [.stop .t3586], [.reportAborted])
    else (st, [], [])
  | none => (st, [], [])

/-- Receipt of a 5GSM STATUS message at the UE, with the PTI of the message. -/
@[req "REQ-24501-6.5.2-001" "REQ-24501-6.5.2-002" "REQ-24501-6.5.2-003" "REQ-24501-6.5.2-004"
  "REQ-24501-6.5.2-005" "REQ-24501-6.5.2-006"]
def ueStatus (st : UeSt) (cause pti : Nat) : UeStep :=
  if cause == ModRel.Cause.invalidPsi then
    let r := abortRep st (.byPsi st.psi)
    ({ r.1 with sess := .pduSessionInactive, used := [], awaiting := none }, r.2.1,
     [.abortProcedures (.byPsi st.psi), .localRelease] ++ r.2.2)
  else if cause == Cause.ptiMismatch || cause == Cause.invalidPtiValue then
    let r := abortRep st (.byPti pti)
    ({ r.1 with used := r.1.used.erase pti }, r.2.1, .abortProcedures (.byPti pti) :: r.2.2)
  else if cause == Cause.msgTypeNonExistent then
    let t := targetOf pti st.psi
    let r := abortRep st t
    (r.1, r.2.1, .abortProcedures t :: r.2.2)
  else (st, [], [.noAction cause])

/-- Abort the authentication procedure of the SMF if the target concerns it. Its command
carries no PTI, so only a target by PDU session reaches it. -/
def smfAbortAa (st : SmfSt) (t : Target) : SmfStep :=
  match st.proc with
  | some p =>
    if t.matches noPti st.psi then
      ({ st with proc := none }, [.stop p.kind.timer], [.abortAa p.kind])
    else (st, [], [])
  | none => (st, [], [])

/-- Receipt of a 5GSM STATUS message at the SMF, with the PTI of the message. -/
@[req "REQ-24501-6.5.3-001" "REQ-24501-6.5.3-002" "REQ-24501-6.5.3-003" "REQ-24501-6.5.3-004"
  "REQ-24501-6.5.3-005" "REQ-24501-6.5.3-006" "REQ-24501-6.5.3-007"]
def smfStatus (st : SmfSt) (cause pti : Nat) : SmfStep :=
  if cause == ModRel.Cause.invalidPsi then
    let t := targetOf pti st.psi
    let r := smfAbortAa st (.byPsi st.psi)
    ({ r.1 with sess := .pduSessionInactive, estAccepts := [] }, r.2.1,
     [.abortProcedures t] ++ r.2.2 ++ [.localRelease st.psi])
  else if cause == Cause.ptiMismatch then
    let rel := (st.estAccepts.find? fun e => e.1 == pti).map (·.2)
    let st' := { st with estAccepts := st.estAccepts.filter fun e => e.1 != pti
                         sess := if rel == some st.psi then .pduSessionInactive else st.sess }
    (st', [], .abortProcedures (.byPti pti) :: (rel.toList.map SmfOut.localRelease))
  else if cause == Cause.invalidPtiValue then
    ({ st with estAccepts := st.estAccepts.filter fun e => e.1 != pti }, [],
     [.abortProcedures (.byPti pti)])
  else if cause == ModRel.Cause.invalidMandatoryInfo || cause == Cause.msgTypeNonExistent then
    let t := targetOf pti st.psi
    let r := smfAbortAa st t
    ({ r.1 with estAccepts := st.estAccepts.filter fun e => !t.matches e.1 e.2 },
     r.2.1, .abortProcedures t :: r.2.2)
  else (st, [], [.implementationDependent cause])

end FiveGLean.TS24501.SM.NetAuth
