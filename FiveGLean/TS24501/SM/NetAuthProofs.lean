/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.NetAuthMachine

/-!
# TS 24.501 clauses 6.3.1, 6.3.1A, 6.5 and 6.6: theorems

* authentication: emergency PDU sessions are never authenticated, the commands carry no PTI,
  the right timer is started, retransmission bound (four, then abort), completion stops the
  timer, collision with a release, delivery of the outcome, back-off timers stopped, the UE
  answers only what the upper layers were asked;
* status: the reaction to each cause, totality (every cause has a defined reaction);
* remote UE report: start conditions, retransmission bound (two, then abort), PTI handling.
-/

namespace FiveGLean.TS24501.SM.NetAuth

open FiveGLean.Core FiveGLean.TS24501.SM FiveGLean.TS24501.SM.ModRel FiveGLean.Spec

/-! ## Authentication, SMF side -/

theorem commandPti_eq : commandPti = noPti := rfl
theorem completePti_eq : completePti = noPti := rfl

theorem aaAllowed_emergency : aaAllowed true = false := rfl

/-- No authentication starts for an emergency PDU session. -/
theorem smfStart_emergency (cfg : SmfConfig) (st : SmfSt) (k : AaKind) (p : Payload)
    (ty : Option Nat) (h : st.emergency = true) :
    smfStart cfg st k p ty = (st, [], [.refused]) := by
  unfold smfStart
  split <;> simp [aaAllowed, h]

/-- A started procedure starts exactly the timer of its kind and sends one command with the
PTI "no procedure transaction identity assigned". -/
theorem smfStart_ok (cfg : SmfConfig) (st : SmfSt) (k : AaKind) (p : Payload)
    (ty : Option Nat) (ph : Phase) (hph : phaseOf st.sess = some ph)
    (he : st.emergency = false) (hn : st.proc = none) :
    (smfStart cfg st k p ty).2.1 = [.start k.timer (cfg.timers k.timer)] ∧
    ∃ ty', (smfStart cfg st k p ty).2.2 = [.sendCommand k st.psi noPti p ty' false] := by
  simp only [smfStart, hph, he, hn, aaAllowed]
  cases k
  · exact ⟨rfl, none, rfl⟩
  · exact ⟨rfl, ty, rfl⟩

/-- At most one procedure at a time. -/
theorem smfStart_busy (cfg : SmfConfig) (st : SmfSt) (p0 : Proc) (k : AaKind) (p : Payload)
    (ty : Option Nat) (h : st.proc = some p0) :
    smfStart cfg st k p ty = (st, [], [.refused]) := by
  unfold smfStart
  split <;> simp [h]

/-- The completion stops the timer of the procedure and ends it. -/
theorem smfRxComplete_stops (st : SmfSt) (p : Proc) (pl : Payload) (h : st.proc = some p) :
    smfRxComplete st p.kind pl = ({ st with proc := none }, [.stop p.kind.timer],
      [.toDn p.kind pl]) := by
  simp [smfRxComplete, h]

/-- Retransmission: below the bound the command is resent and the timer restarted. -/
theorem smfExpiry_retx (cfg : SmfConfig) (st : SmfSt) (p : Proc) (h : st.proc = some p)
    (hl : p.retx < maxRetransmissions) :
    smfExpiry cfg st p.kind.timer =
      ({ st with proc := some { p with retx := p.retx + 1 } },
       [.start p.kind.timer (cfg.timers p.kind.timer)],
       [.sendCommand p.kind st.psi noPti p.payload p.payloadType true]) := by
  simp [smfExpiry, h, hl, commandPti, Gen.ptiToSend, noPti, Gen.noPti]

/-- On the fifth expiry (four retransmissions made) the procedure is aborted. -/
theorem smfExpiry_abort (cfg : SmfConfig) (st : SmfSt) (p : Proc) (h : st.proc = some p)
    (hl : ¬ p.retx < maxRetransmissions) :
    (smfExpiry cfg st p.kind.timer).1.proc = none ∧
    (smfExpiry cfg st p.kind.timer).2.1 = [] ∧
    SmfOut.abortAa p.kind ∈ (smfExpiry cfg st p.kind.timer).2.2 := by
  simp [smfExpiry, h, hl]

/-- The retransmission counter never exceeds four. -/
theorem smfExpiry_retx_le (cfg : SmfConfig) (st : SmfSt) (t : SmfTimer) (p q : Proc)
    (hp : st.proc = some p) (hle : p.retx ≤ maxRetransmissions)
    (hq : (smfExpiry cfg st t).1.proc = some q) : q.retx ≤ maxRetransmissions := by
  unfold smfExpiry at hq
  rw [hp] at hq
  simp only at hq
  split at hq
  · simp [hp] at hq; subst hq; exact hle
  · split at hq
    · simp at hq; subst hq; simp [maxRetransmissions] at *; omega
    · simp at hq

/-- An expiry of another timer does nothing. -/
theorem smfExpiry_other (cfg : SmfConfig) (st : SmfSt) (p : Proc) (t : SmfTimer)
    (h : st.proc = some p) (ht : p.kind.timer ≠ t) : smfExpiry cfg st t = (st, [], []) := by
  simp [smfExpiry, h, ht]

/-- Collision with the release of the same PDU session: abort and proceed with the release. -/
theorem smfRelRequest_collision (st : SmfSt) (p : Proc) (h : st.proc = some p) :
    smfRelRequest st st.psi = ({ st with proc := none }, [.stop p.kind.timer],
      [.abortAa p.kind, .proceedRelease]) := by
  simp [smfRelRequest, h]

theorem smfRelRequest_other (st : SmfSt) (psi : Nat) (h : psi ≠ st.psi) :
    smfRelRequest st psi = (st, [], []) := by
  unfold smfRelRequest
  split <;> simp [h]

/-- During the establishment the outcome goes in the ESTABLISHMENT ACCEPT or REJECT. -/
theorem delivery_during (k : AaKind) :
    delivery k .during .success = .estAccept ∧ delivery k .during .failure = .estReject :=
  ⟨rfl, rfl⟩

/-- After the establishment a failure always releases the PDU session. -/
theorem delivery_after_failure (k : AaKind) : delivery k .after .failure = .relCommand := rfl

theorem delivery_after_success :
    delivery .eap .after .success = .authResult ∧
    delivery .serviceLevel .after .success = .modCommand := ⟨rfl, rfl⟩

/-- The result ends the procedure. -/
theorem smfResult_ends (st : SmfSt) (k : AaKind) (res : Result) (p : Payload) (ph : Phase)
    (h : phaseOf st.sess = some ph) : (smfResult st k res p).1.proc = none := by
  simp [smfResult, h]

/-- The AUTHENTICATION RESULT message carries the EAP-success message and no PTI. -/
theorem smfResult_authResult (st : SmfSt) (p : Payload) (h : st.sess = .pduSessionActive) :
    (smfResult st .eap .success p).2.2 = [.sendAuthResult st.psi noPti p] := by
  simp [smfResult, h, phaseOf, delivery, commandPti, Gen.ptiToSend, noPti, Gen.noPti]

/-! ## Authentication, UE side -/

/-- After a command, no back-off timer of the session remains. -/
theorem stopBackoff_clears (c : Ctx) (t : Table) (e : BoEntry) (he : e ∈ stopBackoff c t) :
    e.hits c .t3396 = false ∧ e.hits c .t3584 = false ∧ e.hits c .t3585 = false := by
  simp only [stopBackoff, stopFor, List.mem_filter, Bool.not_eq_true'] at he
  exact ⟨he.1.1.2, he.1.2, he.2⟩

/-- The UE only removes timers. -/
theorem stopBackoff_subset (c : Ctx) (t : Table) : ∀ e ∈ stopBackoff c t, e ∈ t := by
  intro e he
  simp only [stopBackoff, stopFor, List.mem_filter] at he
  exact he.1.1.1

/-- After a service-level command, no running back-off timer of the session remains. -/
theorem stopRunningBackoff_clears (c : Ctx) (t : Table) (e : BoEntry)
    (he : e ∈ stopRunningBackoff c t) (hr : e.status = .running) :
    e.hits c .t3396 = false ∧ e.hits c .t3584 = false ∧ e.hits c .t3585 = false := by
  simp only [stopRunningBackoff, List.mem_filter, hr, Bool.not_eq_true', beq_self_eq_true,
    Bool.true_and, Bool.or_eq_false_iff] at he
  exact ⟨he.2.1.1, he.2.1.2, he.2.2⟩

/-- A service-level command leaves the deactivated timers in place. -/
theorem stopRunningBackoff_keeps_deactivated (c : Ctx) (t : Table) (e : BoEntry) (he : e ∈ t)
    (hd : e.status = .deactivated) : e ∈ stopRunningBackoff c t := by
  simp [stopRunningBackoff, he, hd]

theorem ueRx_inactive (cfg : UeConfig) (st : UeSt) (c : NetCmd) (p : Payload)
    (ty : Option Nat) (h : st.sess = .pduSessionInactive) (hc : c ≠ .slaCommand) :
    ueRx cfg st c p ty = (st, [], [.sendStatus st.psi noPti ModRel.Cause.invalidPsi]) := by
  simp [ueRx, h, hc]

theorem ueRx_collision (cfg : UeConfig) (st : UeSt) (c : NetCmd) (p : Payload)
    (ty : Option Nat) (h : st.sess = .pduSessionInactivePending) :
    ueRx cfg st c p ty = (st, [], [.ignoreMsg, .proceedRelease]) := by
  simp [ueRx, h]

/-- A command in an active session stops the back-off timers, passes the payload up and makes
the UE await the response. -/
theorem ueRx_command (cfg : UeConfig) (st : UeSt) (p : Payload) (ty : Option Nat)
    (h : st.sess = .pduSessionActive) :
    ueRx cfg st .authCommand p ty =
      ({ st with table := stopBackoff st.ctx st.table, awaiting := some (.eap, none) }, [],
       [.passToUpper .eap p none]) ∧
    ueRx cfg st .slaCommand p ty =
      ({ st with table := stopRunningBackoff st.ctx st.table
                 awaiting := some (.serviceLevel, ty) },
       [], [.passToUpper .serviceLevel p ty]) := by
  simp [ueRx, h]

/-- The result message does not touch the timers. -/
theorem ueRx_result (cfg : UeConfig) (st : UeSt) (p : Payload) (ty : Option Nat)
    (h : st.sess = .pduSessionActive) :
    ueRx cfg st .authResult p ty = (st, [], [.passToUpper .eap p none]) := by
  simp [ueRx, h]

/-- The UE answers only a command that is awaiting a response, once. -/
theorem ueComplete_once (st : UeSt) (k : AaKind) (p : Payload) (ty : Option Nat)
    (h : st.awaiting = some (k, ty)) :
    ueComplete st k p = ({ st with awaiting := none }, [],
      [.sendComplete k st.psi noPti p ty]) := by
  simp [ueComplete, h, completePti, commandPti, Gen.ptiToSend, noPti, Gen.noPti]

theorem ueComplete_none (st : UeSt) (k : AaKind) (p : Payload) (h : st.awaiting = none) :
    ueComplete st k p = (st, [], [.refused]) := by
  simp [ueComplete, h]

/-! ## Status procedure -/

theorem ueStatus_other (st : UeSt) (cause pti : Nat) (h1 : cause ≠ 43) (h2 : cause ≠ 47)
    (h3 : cause ≠ 81) (h4 : cause ≠ 97) :
    ueStatus st cause pti = (st, [], [.noAction cause]) := by
  simp [ueStatus, ModRel.Cause.invalidPsi, Cause.ptiMismatch, Cause.invalidPtiValue,
    Cause.msgTypeNonExistent, h1, h2, h3, h4]

theorem ueStatus_43 (st : UeSt) (pti : Nat) :
    (ueStatus st 43 pti).1.sess = .pduSessionInactive ∧
    Out.localRelease ∈ (ueStatus st 43 pti).2.2 ∧
    Out.abortProcedures (.byPsi st.psi) ∈ (ueStatus st 43 pti).2.2 := by
  simp [ueStatus, ModRel.Cause.invalidPsi]

theorem ueStatus_47 (st : UeSt) (pti : Nat) :
    Out.abortProcedures (.byPti pti) ∈ (ueStatus st 47 pti).2.2 ∧
    (ueStatus st 47 pti).1.sess = st.sess := by
  simp only [ueStatus, ModRel.Cause.invalidPsi, Cause.ptiMismatch, abortRep]
  simp
  split <;> (try split) <;> simp

theorem abortRep_psi (st : UeSt) (t : Target) : (abortRep st t).1.psi = st.psi := by
  unfold abortRep
  split
  · split <;> simp
  · simp

/-- The PDU session identity of the UE never changes. -/
theorem ueStatus_psi (st : UeSt) (cause pti : Nat) : (ueStatus st cause pti).1.psi = st.psi := by
  unfold ueStatus
  split_ifs <;> simp [abortRep_psi]

/-- A status that aborts the remote UE report stops T3586. -/
theorem ueStatus_stops_report (st : UeSt) (r : RepCtx) (h : st.rep = some r) (cause : Nat)
    (hc : cause = 43) :
    TimerCmd.stop .t3586 ∈ (ueStatus st cause r.pti).2.1 := by
  subst hc
  simp [ueStatus, ModRel.Cause.invalidPsi, abortRep, h, Target.matches]

theorem smfStatus_other (st : SmfSt) (cause pti : Nat) (h1 : cause ≠ 43) (h2 : cause ≠ 47)
    (h3 : cause ≠ 81) (h4 : cause ≠ 96) (h5 : cause ≠ 97) :
    smfStatus st cause pti = (st, [], [.implementationDependent cause]) := by
  simp [smfStatus, ModRel.Cause.invalidPsi, ModRel.Cause.invalidMandatoryInfo,
    Cause.ptiMismatch, Cause.invalidPtiValue, Cause.msgTypeNonExistent, h1, h2, h3, h4, h5]

theorem smfStatus_43 (st : SmfSt) (pti : Nat) :
    (smfStatus st 43 pti).1.sess = .pduSessionInactive ∧
    SmfOut.localRelease st.psi ∈ (smfStatus st 43 pti).2.2 := by
  simp [smfStatus, ModRel.Cause.invalidPsi, smfAbortAa]

/-- #47 for the PTI of an ESTABLISHMENT ACCEPT: the PDU session is released locally. -/
theorem smfStatus_47_accept (st : SmfSt) (pti psi : Nat) (hfirst : (st.estAccepts.find? fun e => e.1 == pti) = some (pti, psi)) :
    SmfOut.localRelease psi ∈ (smfStatus st 47 pti).2.2 := by
  simp [smfStatus, ModRel.Cause.invalidPsi, Cause.ptiMismatch, hfirst]

/-! ## Remote UE report -/

/-- The report is not started while a congestion back-off timer of the session is running. -/
theorem ueStartReport_blocked (cfg : UeConfig) (st : UeSt) (a b : List RemoteUeInfo) (o : Bool)
    (h : reportBlocked st.ctx st.table = true) :
    ueStartReport cfg st a b o = (st, [], [.refused]) := by
  simp [ueStartReport, h]

/-- A started report allocates a fresh PTI, starts T3586 and sends the report. -/
theorem ueStartReport_ok (cfg : UeConfig) (st : UeSt) (a b : List RemoteUeInfo) (o : Bool)
    (r : UeStep) (h : ueStartReport cfg st a b o = r) (hs : r.2.2 ≠ [.refused]) :
    r.2.1 = [.start .t3586 (cfg.timers .t3586)] ∧ r.1.rep.isSome ∧
    ∃ pti, pti ∉ st.used ∧ r.2.2 = [.sendReport (buildReport st.psi a b) pti false] ∧
      r.1.used = pti :: st.used := by
  subst h
  unfold ueStartReport at *
  split at hs
  · simp at hs
  · rename_i hn
    split at hs
    · simp at hs
    · rename_i pti hp
      have hf := allocPti_fresh hp
      refine ⟨?_, ?_, pti, ?_, ?_, ?_⟩
      · simp [hn]
      · simp [hn]
      · exact hf
      · simp [hn]
      · simp [hn]

/-- The response stops T3586. -/
theorem ueRxResponse_stops (st : UeSt) (r : RepCtx) (h : st.rep = some r) (e : Option Payload) :
    ueRxResponse st r.pti e = ({ st with rep := none, used := st.used.erase r.pti },
      [.stop .t3586], [.reportDone e]) := by
  simp [ueRxResponse, h]

/-- Two retransmissions at most, then abort on the third expiry. -/
theorem ueRepExpiry_retx (cfg : UeConfig) (st : UeSt) (r : RepCtx) (h : st.rep = some r)
    (hl : r.retx < maxReportRetx) :
    ueRepExpiry cfg st = ({ st with rep := some { r with retx := r.retx + 1, lastByExpiry := true } },
      [.start .t3586 (cfg.timers .t3586)], [.sendReport r.report r.pti true]) := by
  simp [ueRepExpiry, h, hl]

theorem ueRepExpiry_abort (cfg : UeConfig) (st : UeSt) (r : RepCtx) (h : st.rep = some r)
    (hl : ¬ r.retx < maxReportRetx) :
    ueRepExpiry cfg st = ({ st with rep := none, used := st.used.erase r.pti }, [],
      [.reportAborted]) := by
  simp [ueRepExpiry, h, hl]

theorem ueRepExpiry_retx_le (cfg : UeConfig) (st : UeSt) (r q : RepCtx) (h : st.rep = some r)
    (hle : r.retx ≤ maxReportRetx) (hq : (ueRepExpiry cfg st).1.rep = some q) :
    q.retx ≤ maxReportRetx := by
  unfold ueRepExpiry at hq
  rw [h] at hq
  simp only at hq
  split at hq
  · simp at hq; subst hq; simp [maxReportRetx] at *; omega
  · simp at hq

/-- Collision with the release of the same PDU session. -/
theorem ueRepRelCommand_collision (st : UeSt) (r : RepCtx) (h : st.rep = some r) :
    ueRepRelCommand st r.report.psi =
      ({ st with rep := none, used := st.used.erase r.pti }, [.stop .t3586],
       [.reportAborted, .proceedNetRelease]) := by
  simp [ueRepRelCommand, h]

/-- The SMF echoes the PTI of the report. -/
theorem smfRxReport_pti (st : SmfSt) (pti : Nat) (e : Option Payload)
    (h1 : st.sess ≠ .pduSessionInactive) (h2 : st.sess ≠ .pduSessionInactivePending) :
    smfRxReport st pti e = (st, [], [.reportResponse st.psi pti e]) := by
  simp [smfRxReport, h1, h2, Gen.ptiToSend]

theorem smfRxReport_inactive (st : SmfSt) (pti : Nat) (e : Option Payload)
    (h : st.sess = .pduSessionInactive) :
    smfRxReport st pti e = (st, [], [.sendStatus st.psi noPti 43]) := by
  simp [smfRxReport, h, ModRel.Cause.invalidPsi]

theorem smfRxReport_release (st : SmfSt) (pti : Nat) (e : Option Payload)
    (h : st.sess = .pduSessionInactivePending) :
    smfRxReport st pti e = (st, [], [.abortReport, .proceedRelease]) := by
  simp [smfRxReport, h]

theorem pcoCarrierOk_iff (n : String) : pcoCarrierOk n = true ↔ n = pcoIeName := by
  simp [pcoCarrierOk]

end FiveGLean.TS24501.SM.NetAuth
