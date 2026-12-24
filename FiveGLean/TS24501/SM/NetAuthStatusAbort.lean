/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthStatus
import FiveGLean.TS24501.SM.EstUe
import FiveGLean.TS24501.SM.ModRelRelUe
import FiveGLean.TS24501.SM.NetModSmf
import FiveGLean.TS24501.SM.NetRelSmf

/-!
# TS 24.501 clause 6.5: the 5GSM procedures aborted by a 5GSM STATUS message

`ueStatus` and `smfStatus` give the reaction of the receiving entity and ask, through
`abortProcedures`, to abort the procedures of a PTI or of a PDU session. This module applies that
request to the procedure machines of the establishment (clause 6.4.1), of the UE-requested
modification and release (clauses 6.4.2 and 6.4.3) and of the network-requested modification and
release (clauses 6.3.2 and 6.3.3): each pending procedure that the target concerns ends and its
timer is stopped.

An aborted procedure that leaves the PDU session in existence returns it to PDU SESSION ACTIVE;
the specification only says to abort (AMB 24501-SM-NetAuth-6).
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.Spec

/-- The targets the procedure machines are asked to abort. -/
def abortTargets (outs : List Out) : List Target :=
  outs.filterMap fun
    | .abortProcedures t => some t
    | _ => none

/-- The abort of the establishment pending on the PDU session `psi`: the PTI is released and
T3580 stopped. -/
def abortEst (t : Target) (psi : Nat) (s : Est.UeSt) : Est.HookResult :=
  match s.txn with
  | some x =>
    if t.matches x.req.pti psi then
      ({ s with txn := none, pt := .procedureTransactionInactive, state := .pduSessionInactive },
       [.stop .t3580], [])
    else (s, [], [])
  | none => (s, [], [])

/-- The abort of the UE-requested modification: T3581 is stopped and the PTI released. -/
def abortMod (t : Target) (st : ModRel.UeSt) : ModRel.Step :=
  match st.mod with
  | some m =>
    if t.matches m.pti st.info.psi then
      ({ st with mod := none, used := st.used.erase m.pti,
                 sess := if st.sess == .pduSessionModificationPending then .pduSessionActive
                         else st.sess },
       [.stop .t3581], [])
    else (st, [], [])
  | none => (st, [], [])

/-- The abort of the UE-requested release: T3582 is stopped and the PTI released. -/
def abortRelease (t : Target) (st : ModRel.UeSt) : ModRel.Step :=
  match st.rel with
  | some r =>
    if t.matches r.pti st.info.psi then
      let st' := ModRel.abortRel st r true
      ({ st' with sess := if st.sess == .pduSessionInactivePending then .pduSessionActive
                          else st.sess }, [.stop .t3582], [])
    else (st, [], [])
  | none => (st, [], [])

/-- Both UE-requested procedures of clauses 6.4.2 and 6.4.3. -/
def abortModRel (t : Target) (st : ModRel.UeSt) : ModRel.Step :=
  let m := abortMod t st
  let r := abortRelease t m.1
  (r.1, m.2.1 ++ r.2.1, m.2.2 ++ r.2.2)

/-- The reaction of the UE to a 5GSM STATUS, applied to the 5GSM status procedure state and to
the pending establishment, modification and release procedures of the PDU session. After #43 the
PDU session is PDU SESSION INACTIVE in all of them. -/
@[req "REQ-24501-6.5.2-002" "REQ-24501-6.5.2-003" "REQ-24501-6.5.2-004" "REQ-24501-6.5.2-005"]
def ueOnStatus (st : UeSt) (est : Est.UeSt) (mr : ModRel.UeSt) (cause pti : Nat) :
    UeStep × Est.HookResult × ModRel.Step :=
  let a := ueStatus st cause pti
  let ts := abortTargets a.2.2
  let e : Est.HookResult := ts.foldl (fun acc t =>
    let b := abortEst t st.psi acc.1
    (b.1, acc.2.1 ++ b.2.1, acc.2.2 ++ b.2.2)) (est, [], [])
  let m : ModRel.Step := ts.foldl (fun acc t =>
    let b := abortModRel t acc.1
    (b.1, acc.2.1 ++ b.2.1, acc.2.2 ++ b.2.2)) (mr, [], [])
  if cause == ModRel.Cause.invalidPsi then
    (a, ({ e.1 with state := .pduSessionInactive }, e.2),
     ({ m.1 with sess := .pduSessionInactive }, m.2))
  else (a, e, m)

/-- The abort of the network-requested modification pending on the PDU session `psi`: T3591 is
stopped. -/
def abortSmfMod (t : Target) (psi : Nat) (st : NetMod.SmfSt) :
    NetMod.SmfSt × List (TimerCmd SmfTimer) :=
  match st.cmd with
  | some c =>
    if t.matches c.pti psi then (NetMod.Smf.abortProc st, [.stop .t3591]) else (st, [])
  | none => (st, [])

/-- The abort of the network-requested release pending: T3592 is stopped and the PDU session
stays. -/
def abortSmfRel (t : Target) (st : NetRel.Smf.SmfSt) :
    NetRel.Smf.SmfSt × List (TimerCmd SmfTimer) :=
  match st.pend with
  | some p =>
    if t.matches p.cmd.pti p.cmd.psi then
      ({ st with pend := none,
                 state := if st.state == .pduSessionInactivePending then .pduSessionActive
                          else st.state }, [.stop .t3592])
    else (st, [])
  | none => (st, [])

/-- The targets of the SMF. -/
def smfAbortTargets (outs : List SmfOut) : List Target :=
  outs.filterMap fun
    | .abortProcedures t => some t
    | _ => none

/-- The reaction of the SMF to a 5GSM STATUS with #43: every pending procedure is aborted and
the PDU session is released locally. -/
def smfOnStatusInvalidPsi (a : SmfStep) (md : NetMod.SmfSt × List (TimerCmd SmfTimer))
    (rl : NetRel.Smf.SmfSt × List (TimerCmd SmfTimer)) :
    SmfStep × (NetMod.SmfSt × List (TimerCmd SmfTimer)) ×
      (NetRel.Smf.SmfSt × List (TimerCmd SmfTimer)) :=
  (a, ({ md.1 with state := .pduSessionInactive }, md.2),
   ({ rl.1 with state := .pduSessionInactive }, rl.2))

/-- The reaction of the SMF to a 5GSM STATUS, applied to the status procedure state and to the
pending network-requested modification and release of the PDU session. -/
@[req "REQ-24501-6.5.3-003" "REQ-24501-6.5.3-005" "REQ-24501-6.5.3-006" "REQ-24501-6.5.3-007"]
def smfOnStatus (st : SmfSt) (md : NetMod.SmfSt) (rl : NetRel.Smf.SmfSt) (cause pti : Nat) :
    SmfStep × (NetMod.SmfSt × List (TimerCmd SmfTimer)) ×
      (NetRel.Smf.SmfSt × List (TimerCmd SmfTimer)) :=
  let a := smfStatus st cause pti
  let ts := smfAbortTargets a.2.2
  let m := ts.foldl (fun acc t => let b := abortSmfMod t st.psi acc.1; (b.1, acc.2 ++ b.2)) (md, [])
  let r := ts.foldl (fun acc t => let b := abortSmfRel t acc.1; (b.1, acc.2 ++ b.2)) (rl, [])
  if cause == ModRel.Cause.invalidPsi then smfOnStatusInvalidPsi a m r else (a, m, r)

/-- #43: the pending network-requested modification and release concerned by the PTI or the PDU
session are aborted and their timers stopped, and the PDU session is released locally. -/
@[req "REQ-24501-6.5.3-002"]
theorem smfOnStatus_invalidPsi (st : SmfSt) (md : NetMod.SmfSt) (rl : NetRel.Smf.SmfSt) (pti : Nat) :
    let r := smfOnStatus st md rl ModRel.Cause.invalidPsi pti
    (∀ c, md.cmd = some c → (targetOf pti st.psi).matches c.pti st.psi = true →
        r.2.1.1.cmd = none ∧ r.2.1.2 = [.stop .t3591]) ∧
      (∀ p, rl.pend = some p → (targetOf pti st.psi).matches p.cmd.pti p.cmd.psi = true →
        r.2.2.1.pend = none ∧ r.2.2.2 = [.stop .t3592]) ∧
      r.2.1.1.state = .pduSessionInactive ∧ r.2.2.1.state = .pduSessionInactive ∧
      .localRelease st.psi ∈ r.1.2.2 := by
  have haa : ∀ t, smfAbortTargets (smfAbortAa st t).2.2 = [] := by
    intro t
    unfold smfAbortAa smfAbortTargets
    split
    · split <;> simp
    · simp
  have hts : smfAbortTargets (smfStatus st ModRel.Cause.invalidPsi pti).2.2 = [targetOf pti st.psi] := by
    simp only [smfAbortTargets] at haa
    simp [smfStatus, smfAbortTargets, List.filterMap_append, haa]
  refine ⟨fun c hc hm => ?_, fun p hp hm => ?_, ?_, ?_, ?_⟩
  · simp [smfOnStatus, smfOnStatusInvalidPsi, hts, abortSmfMod, hc, hm, NetMod.Smf.abortProc]
  · simp [smfOnStatus, smfOnStatusInvalidPsi, hts, abortSmfRel, hp, hm]
  · simp [smfOnStatus, smfOnStatusInvalidPsi]
  · simp [smfOnStatus, smfOnStatusInvalidPsi]
  · simp [smfOnStatus, smfOnStatusInvalidPsi, smfStatus]

end FiveGLean.TS24501.SM.NetAuth
